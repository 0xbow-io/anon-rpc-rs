import { type Stream as CoreStream, type StreamCloseInfo, type KpsReason } from '@kpstreams/core';
import type { QUICStream } from '@infisical/quic';
export declare function errorOpenHalves(qs: unknown): void;
export declare class QuicStream implements CoreStream {
    #private;
    readonly readable: ReadableStream<Uint8Array>;
    readonly writable: WritableStream<Uint8Array>;
    readonly closed: Promise<StreamCloseInfo>;
    constructor(qs: QUICStream);
    closeWrite(): Promise<void>;
    cancelRead(reason?: KpsReason): Promise<void>;
    resetWrite(reason?: KpsReason): Promise<void>;
    close(): Promise<void>;
}
