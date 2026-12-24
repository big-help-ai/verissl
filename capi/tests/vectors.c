/* RFC test vectors through the C API and the BoringSSL-compatible names. */
#include "verissl.h"
#include <stdio.h>
#include <string.h>

static int fails = 0;
static void unhex(const char *s, uint8_t *out) {
  for (size_t i = 0; s[2 * i]; i++) sscanf(s + 2 * i, "%2hhx", &out[i]);
}
static void expect(const char *what, const uint8_t *got, const char *want) {
  uint8_t w[256];
  size_t n = strlen(want) / 2;
  unhex(want, w);
  if (memcmp(got, w, n) != 0) { printf("FAIL %s\n", what); fails++; }
}

int main(void) {
  uint8_t a[32], b[32], out[128], out2[128];
  size_t n;

  /* RFC 7748 section 6.1 */
  unhex("77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a", a);
  unhex("de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f", b);
  X25519_public_from_private(out, a);
  expect("X25519_public_from_private", out, "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a");
  if (!X25519(out, a, b)) { printf("FAIL X25519 returned 0\n"); fails++; }
  expect("X25519", out, "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742");
  verissl_x25519(out2, a, b);
  expect("verissl_x25519", out2, "4a5d9d5ba4ce2de1728e3bf480350f25e07e21c947d19e3376f09b3c1e161742");
  memset(b, 0, 32);
  if (X25519(out, a, b)) { printf("FAIL X25519 accepted a zero result\n"); fails++; }

  /* SM3: the standard's first example */
  verissl_sm3((const uint8_t *)"abc", 3, out);
  expect("verissl_sm3", out, "66c7f0f462eeedd9d1f2d46bdc10e4e24167c4875cf2f7a2297da02b8f4ba8e0");

  /* SHA-3 and SHAKE (FIPS 202 examples) */
  verissl_sha3_256((const uint8_t *)"abc", 3, out);
  expect("verissl_sha3_256", out, "3a985da74fe225b2045c172d6bd390bd855f086e3e9d525b46bfe24511431532");
  verissl_shake128(NULL, 0, out, 32);
  expect("verissl_shake128", out, "7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26");
  if (verissl_keccak(137, 0x06, NULL, 0, out, 32)) { printf("FAIL keccak accepted rate 137\n"); fails++; }

  /* SM4: GB/T 32907-2016 appendix A example 1 (key = plaintext), both directions */
  unhex("0123456789abcdeffedcba9876543210", a);
  if (!verissl_sm4_ecb_encrypt(a, a, 16, out)) fails++;
  expect("verissl_sm4_ecb_encrypt", out, "681edf34d206965e86b3e94f536e4246");
  if (!verissl_sm4_ecb_decrypt(a, out, 16, out2)) fails++;
  expect("verissl_sm4_ecb_decrypt", out2, "0123456789abcdeffedcba9876543210");
  if (verissl_sm4_ecb_encrypt(a, a, 15, out)) { printf("FAIL sm4 accepted 15 bytes\n"); fails++; }

  /* BLAKE2s: RFC 7693 appendix B, and the keyed reference vector (key 00..1f, empty message) */
  if (!verissl_blake2s(NULL, 0, NULL, NULL, (const uint8_t *)"abc", 3, out, 32)) fails++;
  expect("verissl_blake2s", out, "508c5e8c327c14e2e1a72ba34eeb452f37458b209ed63a294d999b4c86675982");
  for (int i = 0; i < 32; i++) a[i] = (uint8_t)i;
  if (!verissl_blake2s(a, 32, NULL, NULL, NULL, 0, out, 32)) fails++;
  expect("verissl_blake2s keyed", out, "48a8997da407876b3d79c0d92325ad3b89cbb754d86ab71aee047ad345fd2c49");
  if (verissl_blake2s(a, 33, NULL, NULL, NULL, 0, out, 32)) { printf("FAIL blake2s accepted a 33-byte key\n"); fails++; }

  /* BLAKE2b: RFC 7693 appendix A, and the keyed reference vector (key 00..3f, empty message) */
  if (!verissl_blake2b(NULL, 0, NULL, NULL, (const uint8_t *)"abc", 3, out, 64)) fails++;
  expect("verissl_blake2b", out, "ba80a53f981c4d0d6a2797b69f12f6e94c212f14685ac4b74b12bb6fdbffa2d17d87c5392aab792dc252d5de4533cc9518d38aa8dbf1925ab92386edd4009923");
  uint8_t k64[65];
  for (int i = 0; i < 65; i++) k64[i] = (uint8_t)i;
  if (!verissl_blake2b(k64, 64, NULL, NULL, NULL, 0, out, 64)) fails++;
  expect("verissl_blake2b keyed", out, "10ebb67700b1868efb4417987acf4690ae9d972fb7a590c2f02871799aaa4786b5e996e8f0f4eb981fc214b005f42d2ff4233499391653df7aefcbc13fc51568");
  if (verissl_blake2b(k64, 65, NULL, NULL, NULL, 0, out, 64)) { printf("FAIL blake2b accepted a 65-byte key\n"); fails++; }

  /* SipHash reference vectors: key 00..0f, message 00..0e (the paper's example) and empty */
  uint8_t sk[16], sm[15];
  for (int i = 0; i < 16; i++) sk[i] = (uint8_t)i;
  for (int i = 0; i < 15; i++) sm[i] = (uint8_t)i;
  uint64_t skw[2] = {0x0706050403020100ULL, 0x0f0e0d0c0b0a0908ULL};
  if (SIPHASH_24(skw, sm, 15) != 0xa129ca6149be45e5ULL) { printf("FAIL SIPHASH_24\n"); fails++; }
  verissl_siphash(sk, sm, 15, 2, 4, out);
  expect("verissl_siphash", out, "e545be4961ca29a1");
  verissl_siphash128(sk, NULL, 0, 2, 4, out);
  expect("verissl_siphash128", out, "a3817f04ba25a8e66df67214c7550293");

  /* RFC 5869 test case 1 */
  uint8_t ikm[22], salt[13], info[10];
  memset(ikm, 0x0b, sizeof ikm);
  for (int i = 0; i < 13; i++) salt[i] = (uint8_t)i;
  for (int i = 0; i < 10; i++) info[i] = (uint8_t)(0xf0 + i);
  const char *okm = "3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865";
  if (!HKDF(out, 42, EVP_sha256(), ikm, sizeof ikm, salt, sizeof salt, info, sizeof info)) fails++;
  expect("HKDF", out, okm);
  if (!HKDF_extract(out2, &n, EVP_sha256(), ikm, sizeof ikm, salt, sizeof salt) || n != 32) fails++;
  expect("HKDF_extract", out2, "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5");
  if (!HKDF_expand(out, 42, EVP_sha256(), out2, 32, info, sizeof info)) fails++;
  expect("HKDF_expand", out, okm);
  if (verissl_hkdf_sha256_expand(out2, 32, info, sizeof info, out, 8161)) { printf("FAIL expand over max\n"); fails++; }

  /* RFC 8439 section 2.5.2 */
  unhex("85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b", a);
  const char *msg = "Cryptographic Forum Research Group";
  verissl_poly1305(a, (const uint8_t *)msg, strlen(msg), out);
  expect("verissl_poly1305", out, "a8061dc1305136c6c22b8baf0c0127a9");

  /* RFC 8439 section 2.4.2 (first 16 bytes), in place */
  for (int i = 0; i < 32; i++) a[i] = (uint8_t)i;
  uint8_t nonce[12] = {0, 0, 0, 0, 0, 0, 0, 0x4a, 0, 0, 0, 0};
  const char *pt = "Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it.";
  size_t pt_len = strlen(pt);
  memcpy(out, pt, pt_len);
  CRYPTO_chacha_20(out, out, pt_len, a, nonce, 1);
  expect("CRYPTO_chacha_20", out, "6e2e359a2568f98041ba0728dd0d6981");
  verissl_chacha20(a, nonce, 1, (const uint8_t *)pt, pt_len, out2);
  if (memcmp(out, out2, pt_len)) { printf("FAIL verissl_chacha20\n"); fails++; }

  /* RFC 8439 section 2.8.2 */
  unhex("808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f", a);
  uint8_t n2[12], aad[12], tag[16];
  unhex("070000004041424344454647", n2);
  unhex("50515253c0c1c2c3c4c5c6c7", aad);
  verissl_chacha20_poly1305_seal(a, n2, aad, 12, (const uint8_t *)pt, pt_len, out, tag);
  expect("seal", out, "d31a8d34648e60db7b86afbc53ef7ec2");
  expect("seal tag", tag, "1ae10b594f09e26a7e902ecbd0600691");
  if (!verissl_chacha20_poly1305_open(a, n2, aad, 12, out, pt_len, tag, out2) || memcmp(out2, pt, pt_len)) {
    printf("FAIL open\n"); fails++;
  }
  tag[0] ^= 1;
  if (verissl_chacha20_poly1305_open(a, n2, aad, 12, out, pt_len, tag, out2)) { printf("FAIL open accepted a bad tag\n"); fails++; }

  printf(fails ? "%d failures\n" : "all vectors pass\n", fails);
  return fails != 0;
}
