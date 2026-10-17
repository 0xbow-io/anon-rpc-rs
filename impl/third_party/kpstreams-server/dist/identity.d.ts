import 'reflect-metadata';
export interface Identity {
    certPath: string;
    keyPath: string;
    /** sha256 of the certificate DER — the certhash digest (also the DTLS fingerprint). */
    digest: Uint8Array;
    /** the `uEi...` multibase multihash advertised in the address. */
    certhash: string;
}
export declare function loadOrCreateIdentity(certPath?: string, keyPath?: string): Promise<Identity>;
