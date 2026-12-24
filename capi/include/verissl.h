/* C API for verissl: SHA-256, SHA-224, SHA-3, SHAKE, SM3, SM4-ECB, BLAKE2s, BLAKE2b, SHA-1 and MD5 (legacy), SipHash, HMAC-SHA256, HKDF-SHA256, ChaCha20, Poly1305, ChaCha20-Poly1305
 * and X25519, each proven correct in Lean (see the repository README). The C glue in capi/ is
 * not proven. Inputs of length 0 may be NULL. */
#ifndef VERISSL_H
#define VERISSL_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

void verissl_sha256(const uint8_t *msg, size_t msg_len, uint8_t out[32]);
void verissl_sha224(const uint8_t *msg, size_t msg_len, uint8_t out[28]);
void verissl_sha1(const uint8_t *msg, size_t msg_len, uint8_t out[20]);
void verissl_sm3(const uint8_t *msg, size_t msg_len, uint8_t out[32]);
/* SM4-ECB without padding: len must be a multiple of 16. Returns 1, or 0 for a bad length. */
int verissl_sm4_ecb_encrypt(const uint8_t key[16], const uint8_t *data, size_t len, uint8_t *out);
int verissl_sm4_ecb_decrypt(const uint8_t key[16], const uint8_t *data, size_t len, uint8_t *out);
/* BLAKE2s, keyed (key_len <= 32) or not, with optional 8-byte salt and personalization (NULL for
 * zeros), out_len 1 to 32. Returns 1, or 0 for a bad key or output length. */
int verissl_blake2s(const uint8_t *key, size_t key_len, const uint8_t *salt, const uint8_t *personal,
                    const uint8_t *msg, size_t msg_len, uint8_t *out, size_t out_len);
/* BLAKE2b, keyed (key_len <= 64) or not, with optional 16-byte salt and personalization (NULL for
 * zeros), out_len 1 to 64. Returns 1, or 0 for a bad key or output length. */
int verissl_blake2b(const uint8_t *key, size_t key_len, const uint8_t *salt, const uint8_t *personal,
                    const uint8_t *msg, size_t msg_len, uint8_t *out, size_t out_len);
/* The Keccak sponge: rate a multiple of 8 up to 200, domain byte ds (0x06 SHA-3, 0x1f SHAKE, 0x01
 * Keccak). Returns 1, or 0 for a bad rate. */
int verissl_keccak(size_t rate, uint8_t ds, const uint8_t *msg, size_t msg_len, uint8_t *out, size_t out_len);
void verissl_sha3_224(const uint8_t *msg, size_t msg_len, uint8_t out[28]);
void verissl_sha3_256(const uint8_t *msg, size_t msg_len, uint8_t out[32]);
void verissl_sha3_384(const uint8_t *msg, size_t msg_len, uint8_t out[48]);
void verissl_sha3_512(const uint8_t *msg, size_t msg_len, uint8_t out[64]);
void verissl_shake128(const uint8_t *msg, size_t msg_len, uint8_t *out, size_t out_len);
void verissl_shake256(const uint8_t *msg, size_t msg_len, uint8_t *out, size_t out_len);
void verissl_ripemd160(const uint8_t *msg, size_t msg_len, uint8_t out[20]);
void verissl_md5(const uint8_t *msg, size_t msg_len, uint8_t out[16]);
void verissl_hmac_sha256(const uint8_t *key, size_t key_len, const uint8_t *msg, size_t msg_len,
                         uint8_t out[32]);
void verissl_hkdf_sha256_extract(const uint8_t *salt, size_t salt_len, const uint8_t *ikm,
                                 size_t ikm_len, uint8_t out[32]);
/* Returns 1, or 0 when out_len > 8160. */
int verissl_hkdf_sha256_expand(const uint8_t *prk, size_t prk_len, const uint8_t *info,
                               size_t info_len, uint8_t *out, size_t out_len);
/* out may equal in. */
void verissl_chacha20(const uint8_t key[32], const uint8_t nonce[12], uint32_t counter,
                      const uint8_t *in, size_t len, uint8_t *out);
void verissl_poly1305(const uint8_t key[32], const uint8_t *msg, size_t msg_len, uint8_t out[16]);
void verissl_chacha20_poly1305_seal(const uint8_t key[32], const uint8_t nonce[12],
                                    const uint8_t *aad, size_t aad_len, const uint8_t *pt,
                                    size_t pt_len, uint8_t *ct, uint8_t tag[16]);
/* Returns 1 and writes ct_len bytes to pt, or 0 (writing nothing) when the tag does not match. */
int verissl_chacha20_poly1305_open(const uint8_t key[32], const uint8_t nonce[12],
                                   const uint8_t *aad, size_t aad_len, const uint8_t *ct,
                                   size_t ct_len, const uint8_t tag[16], uint8_t *pt);
/* SipHash-c-d with an 8- or 16-byte tag; SipHash-2-4 is c = 2, d = 4. */
void verissl_siphash(const uint8_t key[16], const uint8_t *msg, size_t msg_len, size_t c, size_t d,
                     uint8_t out[8]);
void verissl_siphash128(const uint8_t key[16], const uint8_t *msg, size_t msg_len, size_t c, size_t d,
                        uint8_t out[16]);
void verissl_x25519(uint8_t out[32], const uint8_t scalar[32], const uint8_t u[32]);

/* BoringSSL-compatible names (built with the default "compat" feature). The OpenSSL-compatible
 * SHA256, SHA224, SHA1, MD5, RIPEMD160, HMAC and EVP_sha256 are declared by OpenSSL's own <openssl/sha.h>, <openssl/hmac.h>
 * and <openssl/evp.h>. Only EVP_sha256() is accepted as a digest. */
#ifndef VERISSL_NO_COMPAT
typedef struct evp_md_st EVP_MD;
const EVP_MD *EVP_sha256(void);
int X25519(uint8_t out_shared_key[32], const uint8_t private_key[32],
           const uint8_t peer_public_value[32]);
void X25519_public_from_private(uint8_t out_public_value[32], const uint8_t private_key[32]);
uint64_t SIPHASH_24(const uint64_t key[2], const uint8_t *input, size_t input_len);
void CRYPTO_chacha_20(uint8_t *out, const uint8_t *in, size_t in_len, const uint8_t key[32],
                      const uint8_t nonce[12], uint32_t counter);
int HKDF(uint8_t *out_key, size_t out_len, const EVP_MD *digest, const uint8_t *secret,
         size_t secret_len, const uint8_t *salt, size_t salt_len, const uint8_t *info,
         size_t info_len);
int HKDF_extract(uint8_t *out_key, size_t *out_len, const EVP_MD *digest, const uint8_t *secret,
                 size_t secret_len, const uint8_t *salt, size_t salt_len);
int HKDF_expand(uint8_t *out_key, size_t out_len, const EVP_MD *digest, const uint8_t *prk,
                size_t prk_len, const uint8_t *info, size_t info_len);
#endif

#ifdef __cplusplus
}
#endif

#endif
