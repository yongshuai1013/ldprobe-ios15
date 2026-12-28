import Compression
import Darwin
import Foundation
import Security
import UIKit
import UniformTypeIdentifiers

// MARK: - Logging

final class ProbeLog {
    static let shared = ProbeLog()

    private let lock = NSLock()
    private var buffer = ""
    private var running = false
    let fileURL: URL? = FileManager.default
        .urls(for: .documentDirectory, in: .userDomainMask)
        .first?
        .appendingPathComponent("probe.txt")
    weak var textView: UITextView?
    var onRunningStateChanged: ((Bool) -> Void)?

    var isRunning: Bool {
        lock.lock()
        defer { lock.unlock() }
        return running
    }

    func beginRunIfIdle() -> Bool {
        lock.lock()
        if running {
            lock.unlock()
            return false
        }
        running = true
        buffer = ""
        lock.unlock()
        if let fileURL {
            try? Data().write(to: fileURL, options: .atomic)
        }
        DispatchQueue.main.async { [weak self] in
            self?.textView?.text = ""
            self?.onRunningStateChanged?(true)
        }
        return true
    }

    func finishRun() {
        lock.lock()
        running = false
        let finalText = buffer
        lock.unlock()
        if let fileURL {
            try? Data(finalText.utf8).write(to: fileURL, options: .atomic)
        }
        DispatchQueue.main.async { [weak self] in
            guard let self else { return }
            self.textView?.text = finalText
            self.onRunningStateChanged?(false)
        }
    }

    func snapshot() -> String {
        lock.lock()
        defer { lock.unlock() }
        return buffer
    }

    func log(_ line: String) {
        let entry = line + "\n"
        lock.lock()
        buffer += entry
        let snapshot = buffer
        lock.unlock()
        if let fileURL {
            try? Data(snapshot.utf8).write(to: fileURL, options: .atomic)
        }
        DispatchQueue.main.async { [weak self] in
            guard let self, let view = self.textView else { return }
            view.text = snapshot
            let end = NSRange(location: (snapshot as NSString).length, length: 0)
            view.scrollRangeToVisible(end)
        }
    }
}

// MARK: - Interface scanning

struct InterfaceAddress {
    let name: String
    let family: Int32
    let ip: String
    let netmask: String?
    let flags: UInt32
    let scopeID: UInt32

    var isUp: Bool { flags & UInt32(IFF_UP) != 0 }
    var isRunning: Bool { flags & UInt32(IFF_RUNNING) != 0 }
    var isLoopback: Bool { flags & UInt32(IFF_LOOPBACK) != 0 }
    var isPointToPoint: Bool { flags & UInt32(IFF_POINTOPOINT) != 0 }
    var isCellular: Bool { name.hasPrefix("pdp") }
    var isTunnel: Bool { name.hasPrefix("utun") || name.hasPrefix("ipsec") }
    var isHotspotBridge: Bool { name.hasPrefix("bridge") }

    var roleTag: String {
        if name == "en0" { return "wifi" }
        if isHotspotBridge { return "hotspot-bridge" }
        if isCellular { return "cellular" }
        if isTunnel { return "tunnel" }
        if isLoopback { return "loopback" }
        return "other"
    }
}

func flagDescription(_ flags: UInt32) -> String {
    var names: [String] = []
    if flags & UInt32(IFF_UP) != 0 { names.append("UP") }
    if flags & UInt32(IFF_RUNNING) != 0 { names.append("RUNNING") }
    if flags & UInt32(IFF_LOOPBACK) != 0 { names.append("LOOPBACK") }
    if flags & UInt32(IFF_POINTOPOINT) != 0 { names.append("POINTOPOINT") }
    if flags & UInt32(IFF_BROADCAST) != 0 { names.append("BROADCAST") }
    if flags & UInt32(IFF_MULTICAST) != 0 { names.append("MULTICAST") }
    return names.joined(separator: "|")
}

/// Safely copies a BSD `sockaddr` (which may be unaligned or truncated for
/// `ifa_netmask`) into a zero-initialized typed socket address struct.
private func copySockaddr<T>(_ source: UnsafePointer<sockaddr>, as type: T.Type) -> T? {
    let saLen = Int(source.pointee.sa_len)
    guard saLen > 0 else { return nil }
    let value = UnsafeMutablePointer<T>.allocate(capacity: 1)
    defer { value.deallocate() }
    memset(value, 0, MemoryLayout<T>.size)
    let copyCount = min(saLen, MemoryLayout<T>.size)
    memcpy(value, source, copyCount)
    return value.pointee
}

/// Extracts Darwin's KAME embedded scope ID from link-local IPv6 addresses
/// (`fe80::/10` / `ff02::/16`) and clears bytes 2..3 so `inet_ntop` emits
/// canonical IPv6 text rather than `fe80:<scope>::...`.
private func normalizeIPv6Address(_ rawAddress: in6_addr, scopeID: UInt32, interfaceName: String?) -> (in6_addr, UInt32) {
    var addr = rawAddress
    var resolvedScope = scopeID
    withUnsafeMutableBytes(of: &addr) { bytes in
        guard bytes.count == 16 else { return }
        let isLinkLocal = bytes[0] == 0xFE && (bytes[1] & 0xC0) == 0x80
        let isLinkLocalMulticast = bytes[0] == 0xFF && (bytes[1] & 0x0F) == 0x02
        if isLinkLocal || isLinkLocalMulticast {
            let embedded = (UInt32(bytes[2]) << 8) | UInt32(bytes[3])
            if resolvedScope == 0, embedded != 0 {
                resolvedScope = embedded
            }
            bytes[2] = 0
            bytes[3] = 0
            if resolvedScope == 0, let interfaceName {
                resolvedScope = if_nametoindex(interfaceName)
            }
        }
    }
    return (addr, resolvedScope)
}

func readInterfaces() -> [InterfaceAddress] {
    var result: [InterfaceAddress] = []
    var ifap: UnsafeMutablePointer<ifaddrs>?
    guard getifaddrs(&ifap) == 0, let first = ifap else { return result }
    defer { freeifaddrs(ifap) }
    var cursor: UnsafeMutablePointer<ifaddrs>? = first
    while let pointer = cursor {
        let entry = pointer.pointee
        defer { cursor = entry.ifa_next }
        guard let addr = entry.ifa_addr else { continue }
        let family = Int32(addr.pointee.sa_family)
        let name = String(cString: entry.ifa_name)
        let flags = entry.ifa_flags

        if family == AF_INET {
            guard Int(addr.pointee.sa_len) >= MemoryLayout<sockaddr_in>.size,
                  let sin = copySockaddr(addr, as: sockaddr_in.self) else { continue }
            var raw = sin.sin_addr
            var text = [CChar](repeating: 0, count: Int(INET_ADDRSTRLEN))
            guard inet_ntop(AF_INET, &raw, &text, socklen_t(text.count)) != nil else { continue }
            var mask: String?
            if let maskPointer = entry.ifa_netmask,
               let maskSin = copySockaddr(maskPointer, as: sockaddr_in.self) {
                var maskRaw = maskSin.sin_addr
                var maskText = [CChar](repeating: 0, count: Int(INET_ADDRSTRLEN))
                if inet_ntop(AF_INET, &maskRaw, &maskText, socklen_t(maskText.count)) != nil {
                    mask = String(cString: maskText)
                }
            }
            result.append(InterfaceAddress(
                name: name,
                family: family,
                ip: String(cString: text),
                netmask: mask,
                flags: flags,
                scopeID: 0
            ))
        } else if family == AF_INET6 {
            guard Int(addr.pointee.sa_len) >= MemoryLayout<sockaddr_in6>.size,
                  let sin6 = copySockaddr(addr, as: sockaddr_in6.self) else { continue }
            let normalized = normalizeIPv6Address(sin6.sin6_addr, scopeID: sin6.sin6_scope_id, interfaceName: name)
            var raw = normalized.0
            var text = [CChar](repeating: 0, count: Int(INET6_ADDRSTRLEN))
            guard inet_ntop(AF_INET6, &raw, &text, socklen_t(text.count)) != nil else { continue }
            var mask: String?
            if let maskPointer = entry.ifa_netmask,
               let maskSin6 = copySockaddr(maskPointer, as: sockaddr_in6.self) {
                var maskRaw = maskSin6.sin6_addr
                var maskText = [CChar](repeating: 0, count: Int(INET6_ADDRSTRLEN))
                if inet_ntop(AF_INET6, &maskRaw, &maskText, socklen_t(maskText.count)) != nil {
                    mask = String(cString: maskText)
                }
            }
            result.append(InterfaceAddress(
                name: name,
                family: family,
                ip: String(cString: text),
                netmask: mask,
                flags: flags,
                scopeID: normalized.1
            ))
        }
    }
    return result
}

// MARK: - Local echo listener

final class EchoListener {
    private var fd: Int32 = -1
    private(set) var port: UInt16 = 0
    private var stopped = false
    private let stateLock = NSLock()
    private let loopGroup = DispatchGroup()

    init(family: Int32) {
        let socketFD = socket(family, SOCK_STREAM, 0)
        guard socketFD >= 0 else {
            ProbeLog.shared.log("listener socket(family=\(family)) failed errno=\(errno)")
            return
        }
        var reuse: Int32 = 1
        setsockopt(socketFD, SOL_SOCKET, SO_REUSEADDR, &reuse, socklen_t(MemoryLayout<Int32>.size))

        if family == AF_INET6 {
            var off: Int32 = 0
            setsockopt(socketFD, IPPROTO_IPV6, IPV6_V6ONLY, &off, socklen_t(MemoryLayout<Int32>.size))
            var address = sockaddr_in6()
            address.sin6_len = UInt8(MemoryLayout<sockaddr_in6>.size)
            address.sin6_family = sa_family_t(AF_INET6)
            address.sin6_port = 0
            address.sin6_addr = in6addr_any
            let rc = withUnsafePointer(to: &address) { pointer in
                pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) {
                    bind(socketFD, $0, socklen_t(MemoryLayout<sockaddr_in6>.size))
                }
            }
            guard rc == 0, listen(socketFD, 32) == 0 else {
                ProbeLog.shared.log("listener6 bind/listen errno=\(errno)")
                close(socketFD)
                return
            }
            var bound = sockaddr_in6()
            var length = socklen_t(MemoryLayout<sockaddr_in6>.size)
            _ = withUnsafeMutablePointer(to: &bound) { pointer in
                pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) { getsockname(socketFD, $0, &length) }
            }
            port = UInt16(bigEndian: bound.sin6_port)
        } else {
            var address = sockaddr_in()
            address.sin_len = UInt8(MemoryLayout<sockaddr_in>.size)
            address.sin_family = sa_family_t(AF_INET)
            address.sin_port = 0
            address.sin_addr.s_addr = INADDR_ANY
            let rc = withUnsafePointer(to: &address) { pointer in
                pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) {
                    bind(socketFD, $0, socklen_t(MemoryLayout<sockaddr_in>.size))
                }
            }
            guard rc == 0, listen(socketFD, 32) == 0 else {
                ProbeLog.shared.log("listener4 bind/listen errno=\(errno)")
                close(socketFD)
                return
            }
            var bound = sockaddr_in()
            var length = socklen_t(MemoryLayout<sockaddr_in>.size)
            _ = withUnsafeMutablePointer(to: &bound) { pointer in
                pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) { getsockname(socketFD, $0, &length) }
            }
            port = UInt16(bigEndian: bound.sin_port)
        }

        fd = socketFD
        ProbeLog.shared.log("listener family=\(family == AF_INET6 ? "AF_INET6" : "AF_INET") port=\(port)")
        loopGroup.enter()
        DispatchQueue.global(qos: .userInitiated).async { [weak self] in
            defer { self?.loopGroup.leave() }
            self?.acceptLoop(listenFD: socketFD, family: family)
        }
    }

    private func isStopped() -> Bool {
        stateLock.lock()
        defer { stateLock.unlock() }
        return stopped
    }

    private func acceptLoop(listenFD: Int32, family: Int32) {
        while !isStopped() {
            var descriptor = pollfd(fd: listenFD, events: Int16(POLLIN), revents: 0)
            let polled = poll(&descriptor, 1, 50)
            if polled <= 0 { continue }
            if (descriptor.revents & Int16(POLLNVAL | POLLERR)) != 0 { break }
            if isStopped() { break }

            let client: Int32
            if family == AF_INET6 {
                var peer = sockaddr_in6()
                var length = socklen_t(MemoryLayout<sockaddr_in6>.size)
                client = withUnsafeMutablePointer(to: &peer) { pointer in
                    pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) { accept(listenFD, $0, &length) }
                }
            } else {
                var peer = sockaddr_in()
                var length = socklen_t(MemoryLayout<sockaddr_in>.size)
                client = withUnsafeMutablePointer(to: &peer) { pointer in
                    pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) { accept(listenFD, $0, &length) }
                }
            }
            if client >= 0 {
                serve(client)
            }
        }
    }

    private func serve(_ client: Int32) {
        defer { close(client) }
        var noSigPipe: Int32 = 1
        setsockopt(client, SOL_SOCKET, SO_NOSIGPIPE, &noSigPipe, socklen_t(MemoryLayout<Int32>.size))
        var timeout = timeval(tv_sec: 0, tv_usec: 400_000)
        setsockopt(client, SOL_SOCKET, SO_RCVTIMEO, &timeout, socklen_t(MemoryLayout<timeval>.size))
        setsockopt(client, SOL_SOCKET, SO_SNDTIMEO, &timeout, socklen_t(MemoryLayout<timeval>.size))
        var bytes = [UInt8](repeating: 0, count: 64)
        let count = recv(client, &bytes, bytes.count, 0)
        if count > 0 {
            _ = "PONG".withCString { Darwin.send(client, $0, 4, 0) }
        }
    }

    func stop() {
        let fdToClose: Int32
        stateLock.lock()
        if stopped || fd < 0 {
            stateLock.unlock()
            return
        }
        stopped = true
        fdToClose = fd
        fd = -1
        stateLock.unlock()

        _ = shutdown(fdToClose, SHUT_RDWR)
        loopGroup.wait()
        close(fdToClose)
    }

    deinit {
        stop()
    }
}

// MARK: - Socket diagnostics

enum SocketKind {
    case ipv4
    case ipv6Mapped
    case ipv6
}

enum ResponseMode {
    case connectOnly
    case rawEcho
    case lockdownFramed
}

func formatSocketAddress(_ storage: sockaddr_storage) -> String {
    let family = Int32(storage.ss_family)
    if family == AF_INET {
        var sin = sockaddr_in()
        withUnsafeBytes(of: storage) { raw in
            guard raw.count >= MemoryLayout<sockaddr_in>.size else { return }
            withUnsafeMutableBytes(of: &sin) { dst in
                dst.copyBytes(from: raw.prefix(MemoryLayout<sockaddr_in>.size))
            }
        }
        var rawAddr = sin.sin_addr
        var text = [CChar](repeating: 0, count: Int(INET_ADDRSTRLEN))
        _ = inet_ntop(AF_INET, &rawAddr, &text, socklen_t(text.count))
        return "\(String(cString: text)):\(UInt16(bigEndian: sin.sin_port))"
    }
    if family == AF_INET6 {
        var sin6 = sockaddr_in6()
        withUnsafeBytes(of: storage) { raw in
            guard raw.count >= MemoryLayout<sockaddr_in6>.size else { return }
            withUnsafeMutableBytes(of: &sin6) { dst in
                dst.copyBytes(from: raw.prefix(MemoryLayout<sockaddr_in6>.size))
            }
        }
        let normalized = normalizeIPv6Address(sin6.sin6_addr, scopeID: sin6.sin6_scope_id, interfaceName: nil)
        var rawAddr = normalized.0
        var text = [CChar](repeating: 0, count: Int(INET6_ADDRSTRLEN))
        _ = inet_ntop(AF_INET6, &rawAddr, &text, socklen_t(text.count))
        let scopeSuffix = normalized.1 != 0 ? "%\(normalized.1)" : ""
        return "[\(String(cString: text))\(scopeSuffix)]:\(UInt16(bigEndian: sin6.sin6_port))"
    }
    return "family=\(family)"
}

func socketAddressName(_ fd: Int32, peer: Bool) -> String {
    var storage = sockaddr_storage()
    var length = socklen_t(MemoryLayout<sockaddr_storage>.size)
    let rc = withUnsafeMutablePointer(to: &storage) { pointer in
        pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) { address in
            peer ? getpeername(fd, address, &length) : getsockname(fd, address, &length)
        }
    }
    return rc == 0 ? formatSocketAddress(storage) : "?"
}

private func sendAll(_ fd: Int32, data: Data, timeoutMs: Int32) -> (ok: Bool, err: Int32) {
    let deadline = ProcessInfo.processInfo.systemUptime + Double(max(1, timeoutMs)) / 1000.0
    var offset = 0
    return data.withUnsafeBytes { raw -> (Bool, Int32) in
        guard let base = raw.baseAddress else { return (true, 0) }
        while offset < data.count {
            let written = Darwin.send(fd, base.advanced(by: offset), data.count - offset, 0)
            if written > 0 {
                offset += written
                continue
            }
            let err = errno
            if err == EINTR { continue }
            if err == EAGAIN || err == EWOULDBLOCK {
                let remainingMs = Int32(max(1, Int((deadline - ProcessInfo.processInfo.systemUptime) * 1000.0)))
                if ProcessInfo.processInfo.systemUptime >= deadline {
                    return (false, ETIMEDOUT)
                }
                var descriptor = pollfd(fd: fd, events: Int16(POLLOUT), revents: 0)
                let polled = poll(&descriptor, 1, remainingMs)
                if polled <= 0 {
                    return (false, polled == 0 ? ETIMEDOUT : errno)
                }
                continue
            }
            return (false, err)
        }
        return (true, 0)
    }
}

private enum RecvOutcome {
    case data(Data)
    case eof(partial: Data)
    case timeout(partial: Data)
    case error(Int32, partial: Data)
}

private func recvResponse(
    _ fd: Int32,
    mode: ResponseMode,
    expectContains: String?,
    timeoutMs: Int32
) -> RecvOutcome {
    let deadline = ProcessInfo.processInfo.systemUptime + Double(max(1, timeoutMs)) / 1000.0
    let maxBytes = 65_536
    var collected = Data()
    var chunk = [UInt8](repeating: 0, count: 2048)
    let expectBytes = expectContains.map { Data($0.utf8) }

    while true {
        let now = ProcessInfo.processInfo.systemUptime
        if now >= deadline {
            return .timeout(partial: collected)
        }
        let remainingMs = Int32(max(1, Int((deadline - now) * 1000.0)))
        var descriptor = pollfd(fd: fd, events: Int16(POLLIN), revents: 0)
        let polled = poll(&descriptor, 1, remainingMs)
        if polled == 0 {
            return .timeout(partial: collected)
        }
        if polled < 0 {
            if errno == EINTR { continue }
            return .error(errno, partial: collected)
        }

        let count = recv(fd, &chunk, chunk.count, 0)
        if count > 0 {
            collected.append(contentsOf: chunk[0 ..< count])
            switch mode {
            case .lockdownFramed:
                if collected.count >= 4 {
                    let bodyLength = collected.withUnsafeBytes { raw -> Int in
                        let be = raw.loadUnaligned(as: UInt32.self)
                        return Int(UInt32(bigEndian: be))
                    }
                    let targetLength = min(maxBytes, 4 + max(0, bodyLength))
                    if collected.count >= targetLength {
                        return .data(collected)
                    }
                }
            case .rawEcho:
                if let expectBytes {
                    if collected.range(of: expectBytes) != nil {
                        return .data(collected)
                    }
                } else {
                    return .data(collected)
                }
            case .connectOnly:
                return .data(collected)
            }
            if collected.count >= maxBytes {
                return .data(collected)
            }
        } else if count == 0 {
            return collected.isEmpty ? .eof(partial: collected) : .data(collected)
        } else {
            let err = errno
            if err == EINTR { continue }
            if err == EAGAIN || err == EWOULDBLOCK { continue }
            return .error(err, partial: collected)
        }
    }
}

@discardableResult
func attempt(
    _ label: String,
    destination: String,
    port: UInt16,
    kind: SocketKind,
    sourceBind: String? = nil,
    sourceV6: String? = nil,
    sourceScopeID: UInt32 = 0,
    bindLo0: Bool = false,
    scopeID: UInt32 = 0,
    payload: Data = Data(),
    mode: ResponseMode = .rawEcho,
    expectContains: String? = nil,
    connectTimeoutMs: Int32 = 500,
    readTimeoutMs: Int32 = 700
) -> Bool {
    let log = ProbeLog.shared.log
    let family = kind == .ipv4 ? AF_INET : AF_INET6
    let fd = socket(family, SOCK_STREAM, 0)
    guard fd >= 0 else {
        log("TEST \(label) | socket errno=\(errno)")
        return false
    }
    defer { close(fd) }

    var noSigPipe: Int32 = 1
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &noSigPipe, socklen_t(MemoryLayout<Int32>.size))

    if family == AF_INET6 {
        var v6only: Int32 = kind == .ipv6 ? 1 : 0
        setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &v6only, socklen_t(MemoryLayout<Int32>.size))
    }

    if bindLo0 {
        var index = if_nametoindex("lo0")
        if index != 0 {
            if family == AF_INET6 {
                setsockopt(fd, IPPROTO_IPV6, IPV6_BOUND_IF, &index, socklen_t(MemoryLayout<UInt32>.size))
            } else {
                setsockopt(fd, IPPROTO_IP, IP_BOUND_IF, &index, socklen_t(MemoryLayout<UInt32>.size))
            }
        }
    }

    if let sourceV6 {
        var source = sockaddr_in6()
        source.sin6_len = UInt8(MemoryLayout<sockaddr_in6>.size)
        source.sin6_family = sa_family_t(AF_INET6)
        source.sin6_scope_id = sourceScopeID
        guard sourceV6.withCString({ inet_pton(AF_INET6, $0, &source.sin6_addr) }) == 1 else {
            log("TEST \(label) | bad sourceV6")
            return false
        }
        let rc = withUnsafePointer(to: &source) { pointer in
            pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) {
                bind(fd, $0, socklen_t(MemoryLayout<sockaddr_in6>.size))
            }
        }
        if rc != 0 {
            log("TEST \(label) | srcbind errno=\(errno)")
            return false
        }
    } else if let sourceBind {
        if kind == .ipv4 {
            var source = sockaddr_in()
            source.sin_len = UInt8(MemoryLayout<sockaddr_in>.size)
            source.sin_family = sa_family_t(AF_INET)
            guard sourceBind.withCString({ inet_pton(AF_INET, $0, &source.sin_addr) }) == 1 else {
                log("TEST \(label) | bad sourceBind")
                return false
            }
            let rc = withUnsafePointer(to: &source) { pointer in
                pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) {
                    bind(fd, $0, socklen_t(MemoryLayout<sockaddr_in>.size))
                }
            }
            if rc != 0 {
                log("TEST \(label) | srcbind errno=\(errno)")
                return false
            }
        } else {
            var source = sockaddr_in6()
            source.sin6_len = UInt8(MemoryLayout<sockaddr_in6>.size)
            source.sin6_family = sa_family_t(AF_INET6)
            let mapped = "::ffff:\(sourceBind)"
            guard mapped.withCString({ inet_pton(AF_INET6, $0, &source.sin6_addr) }) == 1 else {
                log("TEST \(label) | bad mapped sourceBind")
                return false
            }
            let rc = withUnsafePointer(to: &source) { pointer in
                pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) {
                    bind(fd, $0, socklen_t(MemoryLayout<sockaddr_in6>.size))
                }
            }
            if rc != 0 {
                log("TEST \(label) | srcbind errno=\(errno)")
                return false
            }
        }
    }

    let flags = fcntl(fd, F_GETFL, 0)
    _ = fcntl(fd, F_SETFL, flags | O_NONBLOCK)

    var connectResult: Int32 = 0
    if kind == .ipv4 {
        var address = sockaddr_in()
        address.sin_len = UInt8(MemoryLayout<sockaddr_in>.size)
        address.sin_family = sa_family_t(AF_INET)
        address.sin_port = port.bigEndian
        guard destination.withCString({ inet_pton(AF_INET, $0, &address.sin_addr) }) == 1 else {
            log("TEST \(label) | bad destination")
            return false
        }
        connectResult = withUnsafePointer(to: &address) { pointer in
            pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) {
                connect(fd, $0, socklen_t(MemoryLayout<sockaddr_in>.size))
            }
        }
    } else {
        var address = sockaddr_in6()
        address.sin6_len = UInt8(MemoryLayout<sockaddr_in6>.size)
        address.sin6_family = sa_family_t(AF_INET6)
        address.sin6_port = port.bigEndian
        address.sin6_scope_id = scopeID
        guard destination.withCString({ inet_pton(AF_INET6, $0, &address.sin6_addr) }) == 1 else {
            log("TEST \(label) | bad destination")
            return false
        }
        connectResult = withUnsafePointer(to: &address) { pointer in
            pointer.withMemoryRebound(to: sockaddr.self, capacity: 1) {
                connect(fd, $0, socklen_t(MemoryLayout<sockaddr_in6>.size))
            }
        }
    }

    if connectResult != 0 {
        let error = errno
        if error != EINPROGRESS && error != EWOULDBLOCK {
            log("TEST \(label) | connect errno=\(error)")
            return false
        }
        var descriptor = pollfd(fd: fd, events: Int16(POLLOUT), revents: 0)
        let polled = poll(&descriptor, 1, connectTimeoutMs)
        if polled <= 0 {
            log("TEST \(label) | connect timeout")
            return false
        }
        var socketError: Int32 = 0
        var length = socklen_t(MemoryLayout<Int32>.size)
        _ = getsockopt(fd, SOL_SOCKET, SO_ERROR, &socketError, &length)
        if socketError != 0 {
            log("TEST \(label) | connect SO_ERROR=\(socketError)")
            return false
        }
    }

    let localName = socketAddressName(fd, peer: false)
    let peerName = socketAddressName(fd, peer: true)

    if mode == .connectOnly {
        log("TEST \(label) | connected local=\(localName) peer=\(peerName)")
        return true
    }

    if !payload.isEmpty {
        let sendResult = sendAll(fd, data: payload, timeoutMs: readTimeoutMs)
        if !sendResult.ok {
            log("TEST \(label) | connected local=\(localName) peer=\(peerName) send errno=\(sendResult.err)")
            return false
        }
    }

    switch recvResponse(fd, mode: mode, expectContains: expectContains, timeoutMs: readTimeoutMs) {
    case let .data(data):
        let matched: Bool
        if let expectContains {
            matched = data.range(of: Data(expectContains.utf8)) != nil
        } else {
            matched = true
        }
        let bodyData = (mode == .lockdownFramed && data.count > 4) ? data.dropFirst(4) : data[...]
        let preview = (String(data: bodyData, encoding: .utf8) ?? "")
            .replacingOccurrences(of: "\n", with: " ")
            .replacingOccurrences(of: "\t", with: " ")
            .prefix(120)
        log("TEST \(label) | connected local=\(localName) peer=\(peerName) recv=\(data.count) expect=\(matched) text=\(preview)")
        return matched
    case let .eof(partial):
        log("TEST \(label) | connected local=\(localName) peer=\(peerName) recv=0 partial=\(partial.count) (peer closed)")
        return false
    case let .timeout(partial):
        log("TEST \(label) | connected local=\(localName) peer=\(peerName) recv=timeout partial=\(partial.count)")
        return false
    case let .error(err, partial):
        log("TEST \(label) | connected local=\(localName) peer=\(peerName) recv=-1 errno=\(err) partial=\(partial.count)")
        return false
    }
}

func queryTypeFrame() -> Data {
    let xml = "<?xml version=\"1.0\" encoding=\"UTF-8\"?>"
        + "<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" "
        + "\"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">"
        + "<plist version=\"1.0\"><dict><key>Request</key><string>QueryType</string></dict></plist>"
    let body = Data(xml.utf8)
    var length = UInt32(body.count).bigEndian
    var frame = Data(bytes: &length, count: 4)
    frame.append(body)
    return frame
}

/// Checks whether a sandboxed app can resolve and open a `utun` kernel control
/// socket (`PF_SYSTEM = 32`, `SYSPROTO_CONTROL = 2`,
/// `CTLIOCGINFO = _IOWR('N', 3, struct ctl_info) = 0xc0644e03`).
func probeUTunControl() -> String {
    let fd = socket(32, SOCK_DGRAM, 2)
    guard fd >= 0 else { return "PF_SYSTEM socket errno=\(errno)" }
    defer { close(fd) }

    // struct ctl_info { uint32_t ctl_id; char ctl_name[96]; }
    let info = UnsafeMutableRawPointer.allocate(byteCount: 100, alignment: 4)
    defer { info.deallocate() }
    memset(info, 0, 100)
    _ = "com.apple.net.utun_control".withCString { name in
        strlcpy(info.advanced(by: 4).assumingMemoryBound(to: CChar.self), name, 96)
    }
    guard ioctl(fd, UInt(0xc0644e03), info) == 0 else {
        return "CTLIOCGINFO errno=\(errno)"
    }
    let controlID = info.load(fromByteOffset: 0, as: UInt32.self)

    // struct sockaddr_ctl (32 bytes on Darwin)
    var control = [UInt8](repeating: 0, count: 32)
    control[0] = 32
    control[1] = 32 // AF_SYSTEM
    control[2] = 2  // AF_SYS_CONTROL
    control[3] = 0
    control[4] = UInt8(controlID & 0xff)
    control[5] = UInt8((controlID >> 8) & 0xff)
    control[6] = UInt8((controlID >> 16) & 0xff)
    control[7] = UInt8((controlID >> 24) & 0xff)

    let rc = control.withUnsafeBytes { raw -> Int32 in
        guard let base = raw.baseAddress else { return -1 }
        return base.withMemoryRebound(to: sockaddr.self, capacity: 1) {
            connect(fd, $0, socklen_t(control.count))
        }
    }
    if rc != 0 {
        return "socket OK, ctl_id=\(controlID), utun connect errno=\(errno)"
    }
    return "socket OK, ctl_id=\(controlID), utun connect succeeded"
}

// MARK: - Probe sequence

func runProbes() {
    guard ProbeLog.shared.beginRunIfIdle() else { return }
    defer { ProbeLog.shared.finishRun() }

    let log = ProbeLog.shared.log
    log("== LDProbe ==")
    log("time=\(Int(Date().timeIntervalSince1970)) ios=\(UIDevice.current.systemVersion)")

    let all = readInterfaces()
    log("--- interfaces ---")
    let interestingV6: Set<String> = ["lo0", "en0", "bridge100", "awdl0", "llw0", "nan0"]
    for item in all {
        if item.family == AF_INET {
            log("IF4 \(item.name) [\(item.roleTag)] \(item.ip) mask=\(item.netmask ?? "-") flags=\(flagDescription(item.flags))")
        } else if item.family == AF_INET6 && (interestingV6.contains(item.name) || item.isCellular || item.isHotspotBridge) {
            log("IF6 \(item.name) [\(item.roleTag)] \(item.ip) scope=\(item.scopeID) flags=\(flagDescription(item.flags))")
        }
    }

    let nonLoopbackV4 = all.filter { $0.family == AF_INET && !$0.isLoopback && !$0.ip.hasPrefix("127.") }
    let nonP2P = nonLoopbackV4
        .filter { !$0.isPointToPoint && !$0.isTunnel && !$0.isCellular }
        .sorted { ($0.isUp ? 0 : 1, $0.name) < ($1.isUp ? 0 : 1, $1.name) }
    let cellularP2P = nonLoopbackV4.filter { $0.isCellular }
    let tunnels = nonLoopbackV4.filter { $0.isTunnel }
    log("non-P2P IPv4 candidates: \(nonP2P.map { "\($0.name)[\($0.roleTag)]=\($0.ip)" }.joined(separator: ", "))")
    log("cellular P2P IPv4 candidates: \(cellularP2P.map { "\($0.name)=\($0.ip)" }.joined(separator: ", "))")
    log("tunnel IPv4 interfaces (out of no-VPN scope): \(tunnels.map { "\($0.name)=\($0.ip)" }.joined(separator: ", "))")

    let ping = Data("PING".utf8)
    log("--- IPv4 self-listener tests (ephemeral port != 62078) ---")
    let listener4 = EchoListener(family: AF_INET)
    let echoPort = listener4.port
    if echoPort != 0 {
        attempt("echo v4 127.0.0.1 <- no src", destination: "127.0.0.1", port: echoPort, kind: .ipv4, payload: ping, expectContains: "PONG")
        attempt("echo v4 127.0.0.2 <- no src (alt loopback)", destination: "127.0.0.2", port: echoPort, kind: .ipv4, payload: ping, expectContains: "PONG", connectTimeoutMs: 350)
        for item in nonP2P.prefix(3) {
            attempt("echo v4 127.0.0.1 <- src \(item.name)", destination: "127.0.0.1", port: echoPort, kind: .ipv4, sourceBind: item.ip, payload: ping, expectContains: "PONG")
            attempt("echo v4 \(item.name)IP <- no src", destination: item.ip, port: echoPort, kind: .ipv4, payload: ping, expectContains: "PONG")
            attempt("echo v4 0.0.0.0 <- src \(item.name)", destination: "0.0.0.0", port: echoPort, kind: .ipv4, sourceBind: item.ip, payload: ping, expectContains: "PONG")
            attempt("echo map 0.0.0.0 <- src \(item.name) lo0", destination: "::ffff:0.0.0.0", port: echoPort, kind: .ipv6Mapped, sourceBind: item.ip, bindLo0: true, payload: ping, expectContains: "PONG")
        }
        for item in cellularP2P.prefix(2) {
            attempt("echo v4 127.0.0.1 <- src \(item.name)", destination: "127.0.0.1", port: echoPort, kind: .ipv4, sourceBind: item.ip, payload: ping, expectContains: "PONG")
            attempt("echo v4 \(item.name)IP <- no src", destination: item.ip, port: echoPort, kind: .ipv4, payload: ping, expectContains: "PONG")
            attempt("echo v4 \(item.name)IP <- src \(item.name)", destination: item.ip, port: echoPort, kind: .ipv4, sourceBind: item.ip, payload: ping, expectContains: "PONG")
            attempt("echo v4 0.0.0.0 <- src \(item.name)", destination: "0.0.0.0", port: echoPort, kind: .ipv4, sourceBind: item.ip, payload: ping, expectContains: "PONG")
            attempt("echo map 0.0.0.0 <- src \(item.name) lo0", destination: "::ffff:0.0.0.0", port: echoPort, kind: .ipv6Mapped, sourceBind: item.ip, bindLo0: true, payload: ping, expectContains: "PONG")
        }
    }
    listener4.stop()

    log("--- lockdownd port 62078 tests ---")
    let frame = queryTypeFrame()
    let expectLockdown = "com.apple.mobile.lockdown"
    var directReachable = false
    var wifiDirect = false
    var hotspotBridgeDirect = false
    var otherDirect = false
    for item in nonP2P.prefix(3) {
        let hitTarget = attempt(
            "LD map \(item.name)IP <- no src lo0",
            destination: "::ffff:\(item.ip)",
            port: 62078,
            kind: .ipv6Mapped,
            bindLo0: true,
            payload: frame,
            mode: .lockdownFramed,
            expectContains: expectLockdown,
            connectTimeoutMs: 600,
            readTimeoutMs: 900
        )
        let hitZero = attempt(
            "LD map 0.0.0.0 <- src \(item.name) lo0",
            destination: "::ffff:0.0.0.0",
            port: 62078,
            kind: .ipv6Mapped,
            sourceBind: item.ip,
            bindLo0: true,
            payload: frame,
            mode: .lockdownFramed,
            expectContains: expectLockdown,
            connectTimeoutMs: 600,
            readTimeoutMs: 900
        )
        if hitTarget || hitZero {
            directReachable = true
            if item.name == "en0" { wifiDirect = true }
            else if item.isHotspotBridge { hotspotBridgeDirect = true }
            else { otherDirect = true }
        }
    }

    attempt(
        "LD map 0.0.0.0 <- no src lo0 (loopback source)",
        destination: "::ffff:0.0.0.0",
        port: 62078,
        kind: .ipv6Mapped,
        bindLo0: true,
        payload: frame,
        mode: .lockdownFramed,
        expectContains: expectLockdown,
        connectTimeoutMs: 600,
        readTimeoutMs: 700
    )

    for item in cellularP2P.prefix(2) {
        attempt("LD map \(item.name)IP <- no src lo0", destination: "::ffff:\(item.ip)", port: 62078, kind: .ipv6Mapped, bindLo0: true, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 600, readTimeoutMs: 700)
        attempt("LD map \(item.name)IP <- src \(item.name) lo0", destination: "::ffff:\(item.ip)", port: 62078, kind: .ipv6Mapped, sourceBind: item.ip, bindLo0: true, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 600, readTimeoutMs: 700)
        attempt("LD map 0.0.0.0 <- src \(item.name) lo0", destination: "::ffff:0.0.0.0", port: 62078, kind: .ipv6Mapped, sourceBind: item.ip, bindLo0: true, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 600, readTimeoutMs: 700)
    }

    log("--- sandbox port 62078 negative controls ---")
    attempt("LD v4 127.0.0.1 <- no src (sandbox)", destination: "127.0.0.1", port: 62078, kind: .ipv4, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 500, readTimeoutMs: 500)
    attempt("LD v4 0.0.0.0 <- no src (sandbox)", destination: "0.0.0.0", port: 62078, kind: .ipv4, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 500, readTimeoutMs: 500)
    if let firstNonP2P = nonP2P.first {
        attempt("LD v4 \(firstNonP2P.name)IP <- no src (sandbox)", destination: firstNonP2P.ip, port: 62078, kind: .ipv4, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 500, readTimeoutMs: 500)
    }
    if let firstPdp = cellularP2P.first {
        attempt("LD v4 \(firstPdp.name)IP <- no src (sandbox)", destination: firstPdp.ip, port: 62078, kind: .ipv4, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 500, readTimeoutMs: 500)
    }
    attempt("LD map 127.0.0.1 <- no src (sandbox)", destination: "::ffff:127.0.0.1", port: 62078, kind: .ipv6Mapped, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 500, readTimeoutMs: 500)
    attempt("LD v6 ::1 <- no src (sandbox)", destination: "::1", port: 62078, kind: .ipv6, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 500, readTimeoutMs: 500)
    attempt("LD v6 :: <- no src (sandbox)", destination: "::", port: 62078, kind: .ipv6, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 500, readTimeoutMs: 500)

    log("--- IPv6 diagnostics ---")
    let listener6 = EchoListener(family: AF_INET6)
    let echoPort6 = listener6.port
    if echoPort6 != 0 {
        attempt("echo6 ::1 <- no src", destination: "::1", port: echoPort6, kind: .ipv6, payload: ping, expectContains: "PONG")
        attempt("echo6 :: <- no src", destination: "::", port: echoPort6, kind: .ipv6, payload: ping, expectContains: "PONG")
        if let en0V6 = all.first(where: { $0.family == AF_INET6 && $0.name == "en0" }) {
            attempt("echo6 en0 <- no src", destination: en0V6.ip, port: echoPort6, kind: .ipv6, scopeID: en0V6.scopeID, payload: ping, expectContains: "PONG")
        }
        for item in all.filter({ $0.family == AF_INET6 && $0.isCellular }).prefix(2) {
            attempt("echo6 \(item.name) <- no src", destination: item.ip, port: echoPort6, kind: .ipv6, scopeID: item.scopeID, payload: ping, expectContains: "PONG")
        }
        if let llw = all.first(where: { $0.family == AF_INET6 && $0.name == "llw0" && $0.ip.lowercased().hasPrefix("fe80:") }) {
            let llwScope = llw.scopeID != 0 ? llw.scopeID : if_nametoindex("llw0")
            attempt("echo6 :: <- src llw0", destination: "::", port: echoPort6, kind: .ipv6, sourceV6: llw.ip, sourceScopeID: llwScope, payload: ping, expectContains: "PONG")
            attempt("echo6 llw0IP <- no src", destination: llw.ip, port: echoPort6, kind: .ipv6, scopeID: llwScope, payload: ping, expectContains: "PONG")
            attempt("LD v6 llw0IP <- no src (sandbox)", destination: llw.ip, port: 62078, kind: .ipv6, scopeID: llwScope, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 500, readTimeoutMs: 500)
            attempt("LD v6 :: <- src llw0 (sandbox)", destination: "::", port: 62078, kind: .ipv6, sourceV6: llw.ip, sourceScopeID: llwScope, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 500, readTimeoutMs: 500)
            attempt("LD map 0.0.0.0 <- srcV6 llw0 (cross-family)", destination: "::ffff:0.0.0.0", port: 62078, kind: .ipv6Mapped, sourceV6: llw.ip, sourceScopeID: llwScope, payload: frame, mode: .lockdownFramed, expectContains: expectLockdown, connectTimeoutMs: 500, readTimeoutMs: 500)
        }
    }
    listener6.stop()

    log("--- local RSD / remotepairingdeviced port checks ---")
    attempt("RSD v4 127.0.0.1:49152", destination: "127.0.0.1", port: 49152, kind: .ipv4, mode: .connectOnly, connectTimeoutMs: 400)
    attempt("RSD v4 127.0.0.1:49153", destination: "127.0.0.1", port: 49153, kind: .ipv4, mode: .connectOnly, connectTimeoutMs: 400)
    if let firstNonP2P = nonP2P.first {
        attempt("RSD v4 \(firstNonP2P.name)IP:49152", destination: firstNonP2P.ip, port: 49152, kind: .ipv4, mode: .connectOnly, connectTimeoutMs: 400)
    }

    log("--- capability diagnostics ---")
    let raw4 = socket(AF_INET, SOCK_RAW, IPPROTO_TCP)
    log("CAP raw AF_INET socket: \(raw4 >= 0 ? "created" : "errno=\(errno)")")
    if raw4 >= 0 { close(raw4) }
    let raw6 = socket(AF_INET6, SOCK_RAW, IPPROTO_TCP)
    log("CAP raw AF_INET6 socket: \(raw6 >= 0 ? "created" : "errno=\(errno)")")
    if raw6 >= 0 { close(raw6) }
    let route = socket(AF_ROUTE, SOCK_RAW, 0)
    log("CAP AF_ROUTE socket: \(route >= 0 ? "created (route writes not attempted)" : "errno=\(errno)")")
    if route >= 0 { close(route) }
    log("CAP PF_SYSTEM/utun: \(probeUTunControl())")

    log(
        "SUMMARY directReachable=\(directReachable) wifiDirect=\(wifiDirect) hotspotBridgeDirect=\(hotspotBridgeDirect) "
            + "otherDirect=\(otherDirect) nonP2P=\(nonP2P.count) cellularP2P=\(cellularP2P.count) tunnels=\(tunnels.count)"
    )
    log("=== DONE ===")
}

// MARK: - UIKit shell

final class ProbeViewController: UIViewController {
    private lazy var rerunButton = UIBarButtonItem(
        title: "Re-run",
        style: .plain,
        target: self,
        action: #selector(handleRerun)
    )
    private lazy var copyButton = UIBarButtonItem(
        title: "Copy",
        style: .plain,
        target: self,
        action: #selector(handleCopy)
    )
    private lazy var shareButton = UIBarButtonItem(
        barButtonSystemItem: .action,
        target: self,
        action: #selector(handleShare)
    )

    override func viewDidLoad() {
        super.viewDidLoad()
        title = "Lockdown Probe"
        view.backgroundColor = .systemBackground
        let pairButton = UIBarButtonItem(title: "Pairing", style: .plain, target: self, action: #selector(handleImportPairing))
        let ipaButton = UIBarButtonItem(title: "IPA", style: .plain, target: self, action: #selector(handleImportIPA))
        let installButton = UIBarButtonItem(title: "Install", style: .plain, target: self, action: #selector(handleInstallStage2))
        navigationItem.leftBarButtonItems = [rerunButton, pairButton, ipaButton, installButton]
        navigationItem.rightBarButtonItems = [shareButton, copyButton]

        let textView = UITextView()
        textView.translatesAutoresizingMaskIntoConstraints = false
        textView.isEditable = false
        textView.isSelectable = true
        textView.font = UIFont.monospacedSystemFont(ofSize: 11, weight: .regular)
        textView.textContainerInset = UIEdgeInsets(top: 12, left: 8, bottom: 12, right: 8)
        view.addSubview(textView)
        NSLayoutConstraint.activate([
            textView.leadingAnchor.constraint(equalTo: view.leadingAnchor),
            textView.trailingAnchor.constraint(equalTo: view.trailingAnchor),
            textView.topAnchor.constraint(equalTo: view.safeAreaLayoutGuide.topAnchor),
            textView.bottomAnchor.constraint(equalTo: view.bottomAnchor)
        ])

        ProbeLog.shared.textView = textView
        ProbeLog.shared.onRunningStateChanged = { [weak self] isRunning in
            self?.rerunButton.isEnabled = !isRunning
            self?.title = isRunning ? "Probing…" : "Lockdown Probe"
        }
        rerunButton.isEnabled = !ProbeLog.shared.isRunning
        textView.text = ProbeLog.shared.snapshot()
    }

    @objc private func handleRerun() {
        DispatchQueue.global(qos: .userInitiated).async {
            runProbes()
        }
    }

    @objc private func handleCopy() {
        UIPasteboard.general.string = ProbeLog.shared.snapshot()
        copyButton.title = "Copied"
        DispatchQueue.main.asyncAfter(deadline: .now() + 1.2) { [weak self] in
            self?.copyButton.title = "Copy"
        }
    }

    @objc private func handleShare() {
        var items: [Any] = []
        if let fileURL = ProbeLog.shared.fileURL,
           FileManager.default.fileExists(atPath: fileURL.path) {
            items.append(fileURL)
        } else {
            items.append(ProbeLog.shared.snapshot())
        }
        let sheet = UIActivityViewController(activityItems: items, applicationActivities: nil)
        sheet.popoverPresentationController?.barButtonItem = shareButton
        present(sheet, animated: true)
    }
}

final class SceneDelegate: UIResponder, UIWindowSceneDelegate {
    var window: UIWindow?

    func scene(
        _ scene: UIScene,
        willConnectTo session: UISceneSession,
        options connectionOptions: UIScene.ConnectionOptions
    ) {
        guard let windowScene = scene as? UIWindowScene else { return }
        let window = UIWindow(windowScene: windowScene)
        window.rootViewController = UINavigationController(rootViewController: ProbeViewController())
        window.makeKeyAndVisible()
        self.window = window
    }
}

@main
final class AppDelegate: UIResponder, UIApplicationDelegate {
    func application(
        _ application: UIApplication,
        didFinishLaunchingWithOptions launchOptions: [UIApplication.LaunchOptionsKey: Any]? = nil
    ) -> Bool {
        DispatchQueue.global(qos: .userInitiated).asyncAfter(deadline: .now() + 0.3) {
            runProbes()
        }
        return true
    }
}

// MARK: - Stage 2: lockdown install over mapped loopback

enum Stage2Error: Error, CustomStringConvertible {
    case msg(String)
    var description: String { if case let .msg(s) = self { return s }; return "?" }
}
func s2log(_ s: String) { ProbeLog.shared.log("S2 \(s)") }

struct Pairing {
    let hostID: String
    let systemBUID: String
    let hostCertDER: Data
    let rootCertDER: Data?
    let hostKeyPKCS8: Data
}

func pemDER(_ data: Data) -> Data? {
    guard let text = String(data: data, encoding: .utf8) else { return data }
    let lines = text.split(separator: "\n").map(String.init)
        .filter { !$0.hasPrefix("-----") && !$0.contains(":") }
    return Data(base64Encoded: lines.joined())
}

func loadPairing(_ url: URL) throws -> Pairing {
    let raw = try Data(contentsOf: url)
    guard let dict = try PropertyListSerialization.propertyList(from: raw, format: nil) as? [String: Any],
          let hostID = dict["HostID"] as? String,
          let buid = dict["SystemBUID"] as? String,
          let hostCert = dict["HostCertificate"] as? Data,
          let hostKey = dict["HostPrivateKey"] as? Data,
          let certDER = pemDER(hostCert), let keyDER = pemDER(hostKey)
    else { throw Stage2Error.msg("pairing plist missing HostID/SystemBUID/HostCertificate/HostPrivateKey") }
    let rootDER = (dict["RootCertificate"] as? Data).flatMap(pemDER)
    return Pairing(hostID: hostID, systemBUID: buid, hostCertDER: certDER,
                   rootCertDER: rootDER, hostKeyPKCS8: keyDER)
}

// Minimal DER reader: returns (tag, contentRange, totalLength)
func derRead(_ d: Data, _ off: Int) -> (UInt8, Range<Int>, Int)? {
    guard off + 2 <= d.count else { return nil }
    let tag = d[off]
    var pos = off + 1
    var len = Int(d[pos]); pos += 1
    if len & 0x80 != 0 {
        let n = len & 0x7f
        guard n > 0, n <= 4, pos + n <= d.count else { return nil }
        len = 0
        for i in 0..<n { len = (len << 8) | Int(d[pos + i]) }
        pos += n
    }
    guard pos + len <= d.count else { return nil }
    return (tag, pos..<(pos + len), pos + len - off)
}

func pkcs1FromPKCS8(_ d: Data) -> Data? {
    guard let outer = derRead(d, 0), outer.0 == 0x30 else { return nil }
    var pos = outer.1.lowerBound
    guard let version = derRead(d, pos) else { return nil }
    pos += version.2
    guard let alg = derRead(d, pos) else { return nil }
    pos += alg.2
    guard let oct = derRead(d, pos), oct.0 == 0x04 else { return nil }
    return d.subdata(in: oct.1)
}

func makeIdentity(_ p: Pairing) throws -> SecIdentity {
    guard let cert = SecCertificateCreateWithData(nil, p.hostCertDER as CFData) else {
        throw Stage2Error.msg("SecCertificateCreateWithData failed")
    }
    guard let pkcs1 = pkcs1FromPKCS8(p.hostKeyPKCS8) else {
        throw Stage2Error.msg("cannot extract PKCS1 key from PKCS8")
    }
    let attrs: [String: Any] = [
        kSecAttrKeyType as String: kSecAttrKeyTypeRSA,
        kSecAttrKeyClass as String: kSecAttrKeyClassPrivate,
        kSecAttrKeySizeInBits as String: 2048,
    ]
    var cfErr: Unmanaged<CFError>?
    guard let key = SecKeyCreateWithData(pkcs1 as CFData, attrs as CFDictionary, &cfErr) else {
        throw Stage2Error.msg("SecKeyCreateWithData failed \(String(describing: cfErr?.takeRetainedValue()))")
    }
    // Private but long-standing: SecIdentityCreateWithCertificate
    typealias Fn = @convention(c) (CFAllocator?, SecCertificate, SecKey,
        UnsafeMutablePointer<SecIdentity?>) -> OSStatus
    let secHandle = dlopen("/System/Library/Frameworks/Security.framework/Security", RTLD_NOW)
    let sym = secHandle.flatMap { dlsym($0, "SecIdentityCreateWithCertificate") }
        ?? dlsym(UnsafeMutableRawPointer(bitPattern: -2), "SecIdentityCreateWithCertificate")
    if let sym {
        let fn = unsafeBitCast(sym, to: Fn.self)
        var identity: SecIdentity?
        let status = fn(nil, cert, key, &identity)
        if status == errSecSuccess, let identity {
            s2log("identity via SecIdentityCreateWithCertificate")
            return identity
        }
        s2log("SecIdentityCreateWithCertificate status=\(status), trying PKCS12")
    } else {
        s2log("SecIdentityCreateWithCertificate symbol missing, trying PKCS12")
    }
    do {
        return try identityViaPKCS12(p)
    } catch {
        s2log("PKCS12 identity failed (\(error)), trying keychain")
        return try identityViaKeychain(cert: cert, key: key, certDER: p.hostCertDER)
    }
}

// Fallback: put cert+key in the keychain under one label, then query
// kSecClassIdentity and match by certificate DER.
func identityViaKeychain(cert: SecCertificate, key: SecKey, certDER: Data) throws -> SecIdentity {
    let label = "ldprobe-host"
    for cls in [kSecClassIdentity, kSecClassCertificate, kSecClassKey] {
        SecItemDelete([kSecClass as String: cls,
                       kSecAttrLabel as String: label] as CFDictionary)
    }
    var keyStatus = SecItemAdd([
        kSecClass as String: kSecClassKey,
        kSecValueRef as String: key,
        kSecAttrLabel as String: label,
        kSecAttrApplicationTag as String: Data(label.utf8),
    ] as CFDictionary, nil)
    s2log("keychain add key status=\(keyStatus)")
    if keyStatus == errSecDuplicateItem { keyStatus = errSecSuccess }
    let certStatus = SecItemAdd([
        kSecClass as String: kSecClassCertificate,
        kSecValueRef as String: cert,
        kSecAttrLabel as String: label,
    ] as CFDictionary, nil)
    s2log("keychain add cert status=\(certStatus)")
    var result: CFTypeRef?
    let qStatus = SecItemCopyMatching([
        kSecClass as String: kSecClassIdentity,
        kSecMatchLimit as String: kSecMatchLimitAll,
        kSecReturnRef as String: true,
    ] as CFDictionary, &result)
    s2log("keychain identity query status=\(qStatus)")
    if qStatus == errSecSuccess, let list = result as? [SecIdentity] {
        s2log("keychain identities=\(list.count)")
        for identity in list {
            var c: SecCertificate?
            if SecIdentityCopyCertificate(identity, &c) == errSecSuccess, let c,
               (SecCertificateCopyData(c) as Data) == certDER {
                s2log("identity via keychain")
                return identity
            }
        }
    }
    throw Stage2Error.msg("keychain identity failed addKey=\(keyStatus) addCert=\(certStatus) query=\(qStatus)")
}

func derTLV(_ tag: UInt8, _ content: Data) -> Data {
    var out = Data([tag])
    let len = content.count
    if len < 128 {
        out.append(UInt8(len))
    } else {
        var tmp: [UInt8] = []
        var v = len
        while v > 0 { tmp.insert(UInt8(v & 0xff), at: 0); v >>= 8 }
        out.append(UInt8(0x80 | tmp.count))
        out.append(contentsOf: tmp)
    }
    out.append(content)
    return out
}
func derOID(_ bytes: [UInt8]) -> Data { derTLV(0x06, Data(bytes)) }
func derSeq(_ parts: [Data]) -> Data { derTLV(0x30, parts.reduce(Data(), +)) }
func derCtx0(_ inner: Data) -> Data { derTLV(0xa0, inner) }

func sha1(_ data: Data) -> Data {
    var h: [UInt32] = [0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0]
    var msg = [UInt8](data)
    let bitLen = UInt64(msg.count) * 8
    msg.append(0x80)
    while msg.count % 64 != 56 { msg.append(0) }
    for i in (0..<8).reversed() { msg.append(UInt8((bitLen >> UInt64(i * 8)) & 0xff)) }
    func rol(_ x: UInt32, _ n: UInt32) -> UInt32 { (x << n) | (x >> (32 - n)) }
    for chunkStart in stride(from: 0, to: msg.count, by: 64) {
        var w = [UInt32](repeating: 0, count: 80)
        for i in 0..<16 {
            let j = chunkStart + i * 4
            w[i] = UInt32(msg[j]) << 24 | UInt32(msg[j + 1]) << 16
                | UInt32(msg[j + 2]) << 8 | UInt32(msg[j + 3])
        }
        for i in 16..<80 { w[i] = rol(w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16], 1) }
        var (a, b, c, d, e) = (h[0], h[1], h[2], h[3], h[4])
        for i in 0..<80 {
            let (f, k): (UInt32, UInt32)
            switch i {
            case 0..<20: (f, k) = ((b & c) | (~b & d), 0x5a827999)
            case 20..<40: (f, k) = (b ^ c ^ d, 0x6ed9eba1)
            case 40..<60: (f, k) = ((b & c) | (b & d) | (c & d), 0x8f1bbcdc)
            default: (f, k) = (b ^ c ^ d, 0xca62c1d6)
            }
            let tmp = rol(a, 5) &+ f &+ e &+ k &+ w[i]
            (e, d, c, b, a) = (d, c, rol(b, 30), a, tmp)
        }
        h[0] = h[0] &+ a; h[1] = h[1] &+ b; h[2] = h[2] &+ c
        h[3] = h[3] &+ d; h[4] = h[4] &+ e
    }
    var out = Data()
    for v in h { for i in (0..<4).reversed() { out.append(UInt8((v >> UInt32(i * 8)) & 0xff)) } }
    return out
}

func hmacSHA1(key: Data, data: Data) -> Data {
    var k = [UInt8](key)
    if k.count > 64 { k = [UInt8](sha1(Data(k))) }
    k += [UInt8](repeating: 0, count: 64 - k.count)
    let ipad = Data(k.map { $0 ^ 0x36 })
    let opad = Data(k.map { $0 ^ 0x5c })
    return sha1(opad + sha1(ipad + data))
}

// PKCS#12 KDF (RFC 7292 B.2), SHA-1, for the MAC key (ID=3)
func pkcs12KDF(password: String, salt: Data, iterations: Int, keyLen: Int) -> Data {
    let v = 64, u = 20
    let d = Data(repeating: 3, count: v)
    func expand(_ src: Data) -> Data {
        if src.isEmpty { return Data() }
        let total = v * ((src.count + v - 1) / v)
        var out = Data()
        while out.count < total { out.append(src) }
        return out.prefix(total)
    }
    var pwd = Data()
    for unit in password.utf16 { pwd.append(UInt8(unit >> 8)); pwd.append(UInt8(unit & 0xff)) }
    pwd.append(contentsOf: [0, 0])
    var iData = expand(salt) + expand(pwd)
    var out = Data()
    let blocks = (keyLen + u - 1) / u
    for block in 0..<blocks {
        var a = sha1(d + iData)
        for _ in 1..<iterations { a = sha1(a) }
        out.append(a)
        if block == blocks - 1 { break }
        var b = Data()
        while b.count < v { b.append(a) }
        b = b.prefix(v)
        // I_j = (I_j + B + 1) mod 2^v per v-byte block
        var next = Data()
        for start in stride(from: 0, to: iData.count, by: v) {
            var blk = [UInt8](iData[start..<(start + v)])
            var carry = 1
            for idx in (0..<v).reversed() {
                let sum = Int(blk[idx]) + Int(b[idx]) + carry
                blk[idx] = UInt8(sum & 0xff); carry = sum >> 8
            }
            next.append(contentsOf: blk)
        }
        iData = next
    }
    return out.prefix(keyLen)
}

func identityViaPKCS12(_ p: Pairing) throws -> SecIdentity {
    // OIDs: data 1.2.840.113549.1.7.1, keyBag .12.10.1.1,
    // certBag .12.10.1.3, x509 cert .9.22.1 (all under 1.2.840.113549)
    let oidData = derOID([0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x07, 0x01])
    let oidKeyBag = derOID([0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x0c, 0x0a, 0x01, 0x01])
    let oidCertBag = derOID([0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x0c, 0x0a, 0x01, 0x03])
    let oidX509 = derOID([0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x16, 0x01])
    // localKeyId (1.2.840.113549.1.9.21) shared by key+cert bags so
    // SecPKCS12Import can pair them into one identity.
    let oidLocalKeyID = derOID([0x2a, 0x86, 0x48, 0x86, 0xf7, 0x0d, 0x01, 0x09, 0x15])
    let keyID = sha1(p.hostCertDER)
    let bagAttrs = derTLV(0x31, derSeq([oidLocalKeyID, derTLV(0x31, derTLV(0x04, keyID))]))
    let keyBag = derSeq([oidKeyBag, derCtx0(p.hostKeyPKCS8), bagAttrs])
    let certBagInner = derSeq([oidX509, derCtx0(derTLV(0x04, p.hostCertDER))])
    let certBag = derSeq([oidCertBag, derCtx0(certBagInner), bagAttrs])
    let safeContents = derSeq([keyBag, certBag])
    let contentInfo = derSeq([oidData, derCtx0(derTLV(0x04, safeContents))])
    let authSafe = derSeq([contentInfo])
    // MacData: SecPKCS12Import rejects a PFX with no MAC (-26275).
    let passphrase = "ldprobe"
    let salt = Data([0x4c, 0x44, 0x50, 0x72, 0x6f, 0x62, 0x65, 0x31])
    let iterations = 2048
    let macKey = pkcs12KDF(password: passphrase, salt: salt,
                           iterations: iterations, keyLen: 20)
    let mac = hmacSHA1(key: macKey, data: authSafe)
    let oidSHA1 = derOID([0x2b, 0x0e, 0x03, 0x02, 0x1a])
    let digestInfo = derSeq([derSeq([oidSHA1, derTLV(0x05, Data())]), derTLV(0x04, mac)])
    let macData = derSeq([digestInfo, derTLV(0x04, salt),
                          derTLV(0x02, Data([UInt8(iterations >> 8), UInt8(iterations & 0xff)]))])
    let pfx = derSeq([
        derTLV(0x02, Data([3])),
        derSeq([oidData, derCtx0(derTLV(0x04, authSafe))]),
        macData,
    ])
    let options: [String: Any] = [kSecImportExportPassphrase as String: passphrase]
    var items: CFArray?
    let status = SecPKCS12Import(pfx as CFData, options as CFDictionary, &items)
    // status==0 with no identity seen on device: parse via NSArray/
    // NSDictionary directly; bridging CFArray of CFDictionary (holding
    // SecIdentity CF values) to [[String: Any]] can fail wholesale.
    guard status == errSecSuccess, let list = items as NSArray? else {
        throw Stage2Error.msg("SecPKCS12Import status=\(status) items=\(items == nil ? "nil" : "non-nil")")
    }
    s2log("PKCS12 import ok items=\(list.count)")
    for (i, raw) in list.enumerated() {
        guard let dict = raw as? NSDictionary else {
            s2log("PKCS12 item \(i) not a dict: \(type(of: raw))")
            continue
        }
        let keys = dict.allKeys.map { "\($0)" }.joined(separator: ",")
        s2log("PKCS12 item \(i) keys=[\(keys)]")
        if let obj = dict.object(forKey: kSecImportItemIdentity as String) {
            let cf = obj as CFTypeRef
            s2log("PKCS12 item \(i) identity typeID=\(CFGetTypeID(cf)) want=\(SecIdentityGetTypeID())")
            if CFGetTypeID(cf) == SecIdentityGetTypeID() {
                s2log("identity via PKCS12 import")
                return cf as! SecIdentity
            }
        }
    }
    throw Stage2Error.msg("SecPKCS12Import status=0 but no identity in \(list.count) item(s)")
}

final class S2Conn {
    let fd: Int32
    var ssl: SSLContext?
    init(fd: Int32) { self.fd = fd }
    deinit { close(fd) }

    func writeAll(_ data: Data) throws {
        if let ssl {
            var offset = 0
            while offset < data.count {
                var processed = 0
                let status = data.withUnsafeBytes { raw -> OSStatus in
                    SSLWrite(ssl, raw.baseAddress!.advanced(by: offset),
                             data.count - offset, &processed)
                }
                if status != errSecSuccess && status != errSSLWouldBlock {
                    throw Stage2Error.msg("SSLWrite status=\(status)")
                }
                offset += processed
                if processed == 0 && status == errSSLWouldBlock { usleep(20000) }
            }
            return
        }
        var offset = 0
        while offset < data.count {
            let n = data.withUnsafeBytes { raw in
                Darwin.send(fd, raw.baseAddress!.advanced(by: offset), data.count - offset, 0)
            }
            if n > 0 { offset += n; continue }
            if errno == EINTR { continue }
            throw Stage2Error.msg("send errno=\(errno)")
        }
    }

    func readExact(_ count: Int) throws -> Data {
        var out = Data()
        var buf = [UInt8](repeating: 0, count: 65536)
        while out.count < count {
            let want = min(buf.count, count - out.count)
            if let ssl {
                var processed = 0
                let status = SSLRead(ssl, &buf, want, &processed)
                if processed > 0 { out.append(contentsOf: buf[0..<processed]); continue }
                if status == errSSLWouldBlock { usleep(20000); continue }
                throw Stage2Error.msg("SSLRead status=\(status) got=\(out.count)/\(count)")
            }
            let n = recv(fd, &buf, want, 0)
            if n > 0 { out.append(contentsOf: buf[0..<n]); continue }
            if n == 0 { throw Stage2Error.msg("EOF got=\(out.count)/\(count)") }
            if errno == EINTR { continue }
            throw Stage2Error.msg("recv errno=\(errno) got=\(out.count)/\(count)")
        }
        return out
    }
}

private let s2SSLRead: SSLReadFunc = { refcon, data, length in
    let fd = Int32(Int(bitPattern: refcon))
    let want = length.pointee
    let n = recv(fd, data, want, 0)
    if n > 0 {
        length.pointee = n
        return n == want ? errSecSuccess : errSSLWouldBlock
    }
    length.pointee = 0
    if n == 0 { return errSSLClosedGraceful }
    return errno == EAGAIN || errno == EWOULDBLOCK ? errSSLWouldBlock : errSSLClosedAbort
}
private let s2SSLWrite: SSLWriteFunc = { refcon, data, length in
    let fd = Int32(Int(bitPattern: refcon))
    let want = length.pointee
    let n = Darwin.send(fd, data, want, 0)
    if n > 0 {
        length.pointee = n
        return n == want ? errSecSuccess : errSSLWouldBlock
    }
    length.pointee = 0
    return errno == EAGAIN || errno == EWOULDBLOCK ? errSSLWouldBlock : errSSLClosedAbort
}

extension S2Conn {
    func startTLS(identity: SecIdentity, rootCertDER: Data?) throws {
        guard let ctx = SSLCreateContext(nil, .clientSide, .streamType) else {
            throw Stage2Error.msg("SSLCreateContext nil")
        }
        SSLSetIOFuncs(ctx, s2SSLRead, s2SSLWrite)
        SSLSetConnection(ctx, UnsafeMutableRawPointer(bitPattern: Int(fd)))
        SSLSetSessionOption(ctx, .breakOnServerAuth, true)
        var certs: [Any] = [identity]
        if let rootCertDER, let root = SecCertificateCreateWithData(nil, rootCertDER as CFData) {
            certs.append(root)
        }
        let setStatus = SSLSetCertificate(ctx, certs as CFArray)
        if setStatus != errSecSuccess {
            throw Stage2Error.msg("SSLSetCertificate status=\(setStatus)")
        }
        var status = SSLHandshake(ctx)
        var rounds = 0
        while status == OSStatus(-9841) || status == errSSLWouldBlock {
            rounds += 1
            if rounds > 200 { throw Stage2Error.msg("TLS handshake loop") }
            if status == errSSLWouldBlock { usleep(20000) }
            status = SSLHandshake(ctx)
        }
        guard status == errSecSuccess else {
            throw Stage2Error.msg("TLS handshake status=\(status)")
        }
        ssl = ctx
        // Case name differs across SDKs; 0 is kSSLProtocolUnknown.
        var negotiated = SSLProtocol(rawValue: 0)!
        _ = SSLGetNegotiatedProtocolVersion(ctx, &negotiated)
        s2log("TLS handshake OK version=\(negotiated)")
    }
}

func s2Connect(port: UInt16, label: String = "") throws -> S2Conn {
    let en0 = readInterfaces().first {
        $0.family == AF_INET && $0.name == "en0" && $0.isUp
    }
    guard let en0 else { throw Stage2Error.msg("no en0 IPv4 (Wi-Fi off?)") }
    let fd = socket(AF_INET6, SOCK_STREAM, 0)
    guard fd >= 0 else { throw Stage2Error.msg("socket errno=\(errno)") }
    var noSig: Int32 = 1
    setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &noSig, socklen_t(MemoryLayout<Int32>.size))
    var v6only: Int32 = 0
    setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &v6only, socklen_t(MemoryLayout<Int32>.size))
    var index = if_nametoindex("lo0")
    setsockopt(fd, IPPROTO_IPV6, IPV6_BOUND_IF, &index, socklen_t(MemoryLayout<UInt32>.size))
    var tv = timeval(tv_sec: 15, tv_usec: 0)
    setsockopt(fd, SOL_SOCKET, SO_RCVTIMEO, &tv, socklen_t(MemoryLayout<timeval>.size))
    setsockopt(fd, SOL_SOCKET, SO_SNDTIMEO, &tv, socklen_t(MemoryLayout<timeval>.size))
    var addr = sockaddr_in6()
    addr.sin6_len = UInt8(MemoryLayout<sockaddr_in6>.size)
    addr.sin6_family = sa_family_t(AF_INET6)
    addr.sin6_port = port.bigEndian
    let dest = "::ffff:\(en0.ip)"
    guard dest.withCString({ inet_pton(AF_INET6, $0, &addr.sin6_addr) }) == 1 else {
        close(fd); throw Stage2Error.msg("bad dest \(dest)")
    }
    let rc = withUnsafePointer(to: &addr) { ptr in
        ptr.withMemoryRebound(to: sockaddr.self, capacity: 1) {
            connect(fd, $0, socklen_t(MemoryLayout<sockaddr_in6>.size))
        }
    }
    guard rc == 0 else {
        let e = errno; close(fd)
        throw Stage2Error.msg("connect \(dest):\(port) errno=\(e)")
    }
    s2log("connected \(dest):\(port) via lo0")
    // Measurement: source shape afcd/lockdownd actually see. No source
    // bind was set, only IPV6_BOUND_IF=lo0, so local may not be en0 IP.
    s2log("sock \(label) local=\(socketAddressName(fd, peer: false)) "
        + "peer=\(socketAddressName(fd, peer: true))")
    return S2Conn(fd: fd)
}

func s2SendPlist(_ conn: S2Conn, _ dict: [String: Any]) throws {
    let body = try PropertyListSerialization.data(
        fromPropertyList: dict, format: .xml, options: 0)
    var len = UInt32(body.count).bigEndian
    var frame = Data(bytes: &len, count: 4)
    frame.append(body)
    try conn.writeAll(frame)
}

func s2ReadPlist(_ conn: S2Conn) throws -> [String: Any] {
    let head = try conn.readExact(4)
    let len = head.withUnsafeBytes { Int(UInt32(bigEndian: $0.loadUnaligned(as: UInt32.self))) }
    guard len > 0, len < 16_777_216 else { throw Stage2Error.msg("plist len=\(len)") }
    let body = try conn.readExact(len)
    guard let dict = try PropertyListSerialization.propertyList(from: body, format: nil)
        as? [String: Any]
    else { throw Stage2Error.msg("plist not dict") }
    return dict
}

final class S2Lockdown {
    let conn: S2Conn
    let pairing: Pairing
    let identity: SecIdentity
    init(pairing: Pairing) throws {
        self.pairing = pairing
        self.identity = try makeIdentity(pairing)
        self.conn = try s2Connect(port: 62078, label: "lockdown")
        try s2SendPlist(conn, ["Request": "QueryType", "Label": "LDProbe"])
        let qt = try s2ReadPlist(conn)
        s2log("QueryType -> \(qt["Type"] ?? qt)")
        try s2SendPlist(conn, [
            "Request": "StartSession", "Label": "LDProbe",
            "HostID": pairing.hostID, "SystemBUID": pairing.systemBUID,
        ])
        let resp = try s2ReadPlist(conn)
        if let err = resp["Error"] { throw Stage2Error.msg("StartSession Error=\(err)") }
        guard (resp["EnableSessionSSL"] as? Bool) == true else {
            throw Stage2Error.msg("StartSession no EnableSessionSSL: \(resp)")
        }
        s2log("StartSession OK, upgrading TLS")
        try conn.startTLS(identity: identity, rootCertDER: pairing.rootCertDER)
    }

    func startService(_ name: String) throws -> S2Conn {
        try s2SendPlist(conn, ["Request": "StartService", "Service": name, "Label": "LDProbe"])
        let resp = try s2ReadPlist(conn)
        if let err = resp["Error"] { throw Stage2Error.msg("StartService \(name) Error=\(err)") }
        guard let port = (resp["Port"] as? NSNumber)?.uint16Value else {
            throw Stage2Error.msg("StartService \(name) no Port: \(resp)")
        }
        let ssl = (resp["EnableServiceSSL"] as? Bool) ?? false
        s2log("StartService \(name) port=\(port) ssl=\(ssl)")
        let svc = try s2Connect(port: port, label: name)
        if ssl { try svc.startTLS(identity: identity, rootCertDER: pairing.rootCertDER) }
        return svc
    }
}

final class S2AFC {
    let conn: S2Conn
    var packetNum: UInt64 = 0
    init(_ conn: S2Conn) { self.conn = conn }

    @discardableResult
    func packet(op: UInt64, headerPayload: Data, payload: Data = Data()) throws
        -> (op: UInt64, headerPayload: Data, payload: Data)
    {
        packetNum += 1
        var head = Data()
        for v in [UInt64(0x4141_504c_3641_4643),
                  UInt64(40 + headerPayload.count + payload.count),
                  UInt64(40 + headerPayload.count), packetNum, op] {
            var le = v.littleEndian
            head.append(Data(bytes: &le, count: 8))
        }
        do {
            try conn.writeAll(head + headerPayload + payload)
        } catch {
            throw Stage2Error.msg("AFC op=\(op) write: \(error)")
        }
        let rhead = try conn.readExact(40)
        func u64(_ off: Int) -> UInt64 {
            rhead.withUnsafeBytes {
                UInt64(littleEndian: $0.loadUnaligned(fromByteOffset: off, as: UInt64.self))
            }
        }
        guard u64(0) == 0x4141_504c_3641_4643 else {
            throw Stage2Error.msg("AFC bad magic")
        }
        let entire = Int(u64(8)), headerLen = Int(u64(16)), rop = u64(32)
        guard entire >= headerLen, headerLen >= 40, entire < 67_108_864 else {
            throw Stage2Error.msg("AFC bad lengths entire=\(entire) header=\(headerLen)")
        }
        let rhp = try conn.readExact(headerLen - 40)
        let rpay = try conn.readExact(entire - headerLen)
        if rop == 1 { // Status
            let code = rhp.count >= 8 ? rhp.withUnsafeBytes {
                UInt64(littleEndian: $0.loadUnaligned(as: UInt64.self))
            } : 0
            if code != 0 { throw Stage2Error.msg("AFC status=\(code) op=\(op)") }
        }
        return (rop, rhp, rpay)
    }

    // Measurement first packet: GetDeviceInfo (op 11) instead of
    // MakeDir. If this also drops with -9806, the rejection is at
    // connection level (peer/cert), not MakeDir path shape.
    func getDeviceInfo() throws {
        let resp = try packet(op: 11, headerPayload: Data())
        let body = resp.headerPayload + resp.payload
        let fields = body.split(separator: 0).prefix(8).map {
            String(data: Data($0), encoding: .utf8) ?? "?"
        }
        s2log("AFC GetDeviceInfo ok rop=\(resp.op) bytes=\(body.count) "
            + "fields=\(fields.joined(separator: "|"))")
    }

    func upload(_ data: Data, to path: String) throws {
        // AFC paths are NUL-terminated C strings in the header payload
        // (libimobiledevice sends strlen(path)+1). Without the NUL,
        // afcd drops the connection after MakeDir and the failure only
        // surfaces as SSLWrite -9806 on the next packet (FileOpen).
        do {
            _ = try packet(op: 9, headerPayload: Data("PublicStaging\0".utf8)) // MakeDir
            s2log("AFC MakeDir PublicStaging ok")
        } catch {
            s2log("AFC MakeDir PublicStaging: \(error) (continuing)")
        }
        var openPayload = Data()
        var mode = UInt64(3).littleEndian // WrOnly
        openPayload.append(Data(bytes: &mode, count: 8))
        openPayload.append(Data((path + "\0").utf8))
        let opened = try packet(op: 13, headerPayload: openPayload) // FileOpen
        guard opened.headerPayload.count >= 8 else {
            throw Stage2Error.msg("AFC FileOpen no fd")
        }
        let fd = opened.headerPayload.withUnsafeBytes {
            UInt64(littleEndian: $0.loadUnaligned(as: UInt64.self))
        }
        s2log("AFC open \(path) fd=\(fd) bytes=\(data.count)")
        var fdLE = fd.littleEndian
        let fdData = Data(bytes: &fdLE, count: 8)
        var offset = 0
        while offset < data.count {
            let chunk = data.subdata(in: offset..<min(offset + 65_536, data.count))
            _ = try packet(op: 16, headerPayload: fdData, payload: chunk) // Write
            offset += chunk.count
            s2log("AFC uploaded \(offset)/\(data.count)")
        }
        _ = try packet(op: 20, headerPayload: fdData) // FileClose
        s2log("AFC upload complete")
    }
}

func ipaBundleID(_ ipa: Data) -> String? {
    // Scan local file headers for Payload/<App>.app/Info.plist
    var pos = 0
    while pos + 30 <= ipa.count {
        let sig = ipa.withUnsafeBytes {
            $0.loadUnaligned(fromByteOffset: pos, as: UInt32.self)
        }
        guard sig == 0x0403_4b50 else { break }
        func u16(_ o: Int) -> Int {
            ipa.withUnsafeBytes { Int($0.loadUnaligned(fromByteOffset: pos + o, as: UInt16.self)) }
        }
        func u32(_ o: Int) -> Int {
            ipa.withUnsafeBytes { Int($0.loadUnaligned(fromByteOffset: pos + o, as: UInt32.self)) }
        }
        let method = u16(8), compSize = u32(18)
        let nameLen = u16(26), extraLen = u16(28)
        let nameStart = pos + 30
        guard nameStart + nameLen <= ipa.count else { break }
        let name = String(data: ipa.subdata(in: nameStart..<(nameStart + nameLen)),
                          encoding: .utf8) ?? ""
        let dataStart = nameStart + nameLen + extraLen
        let parts = name.split(separator: "/")
        if parts.count == 3, parts[0] == "Payload", parts[2] == "Info.plist",
           compSize > 0, dataStart + compSize <= ipa.count {
            let comp = ipa.subdata(in: dataStart..<(dataStart + compSize))
            var plain: Data?
            if method == 0 { plain = comp }
            if method == 8 {
                var dst = [UInt8](repeating: 0, count: 1_048_576)
                let n = comp.withUnsafeBytes { src in
                    compression_decode_buffer(&dst, dst.count,
                        src.baseAddress!.assumingMemoryBound(to: UInt8.self),
                        comp.count, nil, COMPRESSION_ZLIB)
                }
                if n > 0 { plain = Data(dst[0..<n]) }
            }
            if let plain,
               let dict = try? PropertyListSerialization.propertyList(
                   from: plain, format: nil) as? [String: Any] {
                return dict["CFBundleIdentifier"] as? String
            }
            return nil
        }
        if compSize == 0 && (u16(6) & 0x08) != 0 { break } // data descriptor, give up
        pos = dataStart + compSize
    }
    return nil
}

func stage2DocumentsURL(_ name: String) -> URL {
    FileManager.default.urls(for: .documentDirectory, in: .userDomainMask)[0]
        .appendingPathComponent(name)
}

func runStage2Install() {
    guard ProbeLog.shared.beginRunIfIdle() else { return }
    defer { ProbeLog.shared.finishRun() }
    s2log("=== STAGE2 INSTALL ===")
    do {
        let pairingURL = stage2DocumentsURL("pairing.plist")
        let ipaURL = stage2DocumentsURL("test.ipa")
        guard FileManager.default.fileExists(atPath: pairingURL.path) else {
            throw Stage2Error.msg("no pairing.plist imported yet")
        }
        guard FileManager.default.fileExists(atPath: ipaURL.path) else {
            throw Stage2Error.msg("no test.ipa imported yet")
        }
        let pairing = try loadPairing(pairingURL)
        let ipa = try Data(contentsOf: ipaURL)
        let bundleID = ipaBundleID(ipa)
        s2log("pairing HostID=\(pairing.hostID) ipa bytes=\(ipa.count) bundle=\(bundleID ?? "?")")
        let lockdown = try S2Lockdown(pairing: pairing)
        let afcConn = try lockdown.startService("com.apple.afc")
        let afc = S2AFC(afcConn)
        var afcProbeError: String?
        do {
            try afc.getDeviceInfo()
        } catch {
            afcProbeError = "\(error)"
            s2log("AFC GetDeviceInfo FAILED: \(error) "
                + "(continuing to installation_proxy contrast)")
        }
        // Contrast: same peer/cert shape against another service.
        // Proxy replies + AFC drops = afcd-specific; both drop =
        // every service rejects this self-peer connection shape.
        do {
            let probe = try lockdown.startService(
                "com.apple.mobile.installation_proxy")
            var probeOptions: [String: Any] = [:]
            if let bundleID { probeOptions["CFBundleIdentifier"] = bundleID }
            try s2SendPlist(probe, ["Command": "Lookup",
                                    "ClientOptions": probeOptions])
            let resp = try s2ReadPlist(probe)
            let keys = resp.keys.sorted().joined(separator: ",")
            let count = (resp["LookupResult"] as? [String: Any])?.count ?? -1
            s2log("proxy Lookup contrast ok keys=[\(keys)] "
                + "error=\(resp["Error"] ?? "none") lookupCount=\(count)")
        } catch {
            s2log("proxy Lookup contrast FAILED: \(error)")
        }
        if let afcProbeError {
            throw Stage2Error.msg("AFC first packet (GetDeviceInfo) "
                + "failed: \(afcProbeError); see proxy contrast above")
        }
        try afc.upload(ipa, to: "PublicStaging/idevice.ipa")
        let proxy = try lockdown.startService("com.apple.mobile.installation_proxy")
        var options: [String: Any] = [:]
        if let bundleID { options["CFBundleIdentifier"] = bundleID }
        try s2SendPlist(proxy, [
            "Command": "Install", "ClientOptions": options,
            "PackagePath": "PublicStaging/idevice.ipa",
        ])
        while true {
            let resp = try s2ReadPlist(proxy)
            s2log("install resp: \(resp)")
            if let err = resp["Error"] {
                throw Stage2Error.msg("Install Error=\(err) \(resp["ErrorDescription"] ?? "")")
            }
            if (resp["Status"] as? String) == "Complete" {
                s2log("=== STAGE2 INSTALL COMPLETE ===")
                return
            }
        }
    } catch {
        s2log("STAGE2 FAILED: \(error)")
    }
}

var stage2PickerTarget = "pairing.plist"

extension ProbeViewController: UIDocumentPickerDelegate {
    @objc func handleImportPairing() { pickFile(target: "pairing.plist") }
    @objc func handleImportIPA() { pickFile(target: "test.ipa") }
    @objc func handleInstallStage2() {
        DispatchQueue.global(qos: .userInitiated).async { runStage2Install() }
    }
    func pickFile(target: String) {
        stage2PickerTarget = target
        let types: [UTType] = target.hasSuffix(".ipa")
            ? [UTType(filenameExtension: "ipa") ?? .data]
            : [UTType(filenameExtension: "plist") ?? .data, .data]
        let picker = UIDocumentPickerViewController(forOpeningContentTypes: types, asCopy: true)
        picker.delegate = self
        present(picker, animated: true)
    }
    func documentPicker(_ controller: UIDocumentPickerViewController,
                        didPickDocumentsAt urls: [URL]) {
        guard let src = urls.first else { return }
        let dst = stage2DocumentsURL(stage2PickerTarget)
        do {
            if FileManager.default.fileExists(atPath: dst.path) {
                try FileManager.default.removeItem(at: dst)
            }
            try FileManager.default.copyItem(at: src, to: dst)
            let size = (try? FileManager.default.attributesOfItem(
                atPath: dst.path)[.size] as? NSNumber)?.intValue ?? -1
            ProbeLog.shared.log("S2 imported \(stage2PickerTarget) bytes=\(size)")
        } catch {
            ProbeLog.shared.log("S2 import failed: \(error)")
        }
    }
}
