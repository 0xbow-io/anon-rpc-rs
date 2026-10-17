import type { Connection as CoreConnection } from '@kpstreams/core';
import type { Identity } from './identity.js';
export interface QUICBackend {
    /** The loopback port the QUIC server actually bound (it self-assigns). */
    readonly port: number;
    close(): Promise<void>;
}
export declare function startQUICBackend(args: {
    identity: Identity;
    host: string;
    onConnection: (conn: CoreConnection) => void;
}): Promise<QUICBackend>;
