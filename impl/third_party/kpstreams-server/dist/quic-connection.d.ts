import { type Connection as CoreConnection, type Stream as CoreStream, type ConnCloseInfo, type KpsReason, type OpenStreamOptions, type AcceptStreamOptions } from '@kpstreams/core';
import type { QUICConnection } from '@infisical/quic';
export declare class QuicConnection implements CoreConnection {
    #private;
    readonly closed: Promise<ConnCloseInfo>;
    /** The peer's UDP endpoint (see the core Connection.remoteAddress doc). */
    get remoteAddress(): {
        ip: string;
        port: number;
    };
    constructor(qc: QUICConnection);
    openStream(opts?: OpenStreamOptions): Promise<CoreStream>;
    acceptStream(opts?: AcceptStreamOptions): Promise<CoreStream>;
    close(_reason?: KpsReason): Promise<void>;
    sendDatagram(data: Uint8Array, opts?: {
        signal?: AbortSignal;
    }): Promise<void>;
    receiveDatagram(opts?: {
        signal?: AbortSignal;
    }): Promise<Uint8Array>;
}
