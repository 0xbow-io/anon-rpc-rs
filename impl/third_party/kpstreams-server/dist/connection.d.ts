import { PeerConnection } from 'node-datachannel';
import type { Connection as CoreConnection, ConnCloseInfo, Stream, KpsReason, OpenStreamOptions, AcceptStreamOptions } from '@kpstreams/core';
export declare class Connection implements CoreConnection {
    #private;
    /** Resolves at mutual HELLO (SPEC §8) — accept MUST NOT surface before it. */
    readonly ready: Promise<void>;
    readonly remoteAddress: {
        ip: string;
        port: number;
    };
    constructor(pc: PeerConnection, remote: {
        ip: string;
        port: number;
    });
    get closed(): Promise<ConnCloseInfo>;
    openStream(opts?: OpenStreamOptions): Promise<Stream>;
    acceptStream(opts?: AcceptStreamOptions): Promise<Stream>;
    close(reason?: KpsReason): Promise<void>;
    sendDatagram(data: Uint8Array, opts?: {
        signal?: AbortSignal;
    }): Promise<void>;
    receiveDatagram(opts?: {
        signal?: AbortSignal;
    }): Promise<Uint8Array>;
}
