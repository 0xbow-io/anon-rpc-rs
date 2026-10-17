export interface DemuxOptions {
    /** Public bind host: '' / '0.0.0.0' / '::' → dual-stack wildcard; else a literal. */
    host: string;
    port: number;
    webrtcPort: number;
    quicPort: number;
    /** Drop a client's NAT socket after this much inactivity. */
    idleMs?: number;
    /**
     * The certhash digest the WebRTC backend derives its ICE passwords from;
     * with it, binding responses carry the client's real address (anon-rpc-rs
     * patch).
     */
    digest?: Uint8Array;
}
export interface Demux {
    close(): void;
}
export declare function startDemux(opts: DemuxOptions): Promise<Demux>;
