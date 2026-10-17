import type { Connection as CoreConnection } from '@kpstreams/core';
import type { Identity } from './identity.js';
export interface WebRTCBackend {
    close(): void;
}
export declare function startWebRTCBackend(args: {
    identity: Identity;
    host: string;
    port: number;
    onConnection: (conn: CoreConnection) => void;
}): WebRTCBackend;
