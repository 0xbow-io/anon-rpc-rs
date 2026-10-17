import { type Connection as CoreConnection } from '@kpstreams/core';
export interface ListenOptions {
    port: number;
    /** Public bind address; defaults to '0.0.0.0' (dual-stack wildcard). */
    address?: string;
    /** Persisted self-signed cert/key paths (created on first run). */
    certPath?: string;
    keyPath?: string;
    /**
     * "if-available" serves WebRTC alone where @infisical/quic has no native
     * build, rather than failing (anon-rpc-rs patch). QUIC is served otherwise.
     */
    quic?: 'if-available';
}
export interface Listener {
    readonly certhash: string;
    readonly port: number;
    /** Format a dial address "ip:port:certhash" (IPv6 hosts are bracketed). */
    address(ip: string): string;
    /** Resolve the next connected peer (either transport). */
    accept(opts?: {
        signal?: AbortSignal;
    }): Promise<CoreConnection>;
    close(): Promise<void>;
}
export declare function listen(opts: ListenOptions): Promise<Listener>;
