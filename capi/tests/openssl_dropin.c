/* Written only against OpenSSL's API. capi/test.sh links it once against real libcrypto and once
 * against verissl (and nothing else), and checks that both print the same output. */
/* OpenSSL 3 deprecates MD5() and RIPEMD160() but still exports them; the test calls them like legacy
 * code does. */
#define OPENSSL_SUPPRESS_DEPRECATED
#include <openssl/evp.h>
#include <openssl/hmac.h>
#include <openssl/md5.h>
#include <openssl/ripemd.h>
#include <openssl/sha.h>
#include <stdio.h>
#include <string.h>

static void hex(const unsigned char *p, size_t n) {
  for (size_t i = 0; i < n; i++) printf("%02x", p[i]);
  printf("\n");
}

int main(void) {
  static unsigned char buf[1000];
  for (size_t i = 0; i < sizeof buf; i++) buf[i] = (unsigned char)(i * 7 + 3);
  size_t lens[] = {0, 1, 55, 56, 63, 64, 65, 119, 120, 1000};
  unsigned char md[32];
  unsigned int md_len = 0;
  for (size_t i = 0; i < sizeof lens / sizeof lens[0]; i++) {
    hex(SHA256(buf, lens[i], md), 32);
    hex(SHA224(buf, lens[i], md), 28);
    hex(SHA1(buf, lens[i], md), 20);
    hex(MD5(buf, lens[i], md), 16);
    hex(RIPEMD160(buf, lens[i], md), 20);
    for (int key_len = 0; key_len <= 130; key_len += 65) {
      if (!HMAC(EVP_sha256(), buf + 500, key_len, buf, lens[i], md, &md_len)) return 1;
      hex(md, md_len);
    }
  }
  hex(SHA256((const unsigned char *)"abc", 3, NULL), 32); /* static output buffer */
  hex(SHA224((const unsigned char *)"abc", 3, NULL), 28);
  hex(SHA1((const unsigned char *)"abc", 3, NULL), 20);
  hex(MD5((const unsigned char *)"abc", 3, NULL), 16);
  hex(RIPEMD160((const unsigned char *)"abc", 3, NULL), 20);
  return 0;
}
