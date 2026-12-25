/*
 * Deterministic from-scratch C verifier for CensusBound(2, 9):
 *   1. Constructs N_2 -> antichain-pruned subset DFA (720,067 states, width 530).
 *   2. Moore-minimizes to 18,237 states (non-loop DAG depth 11).
 *   3. Exhaustive product-DFS yields all 161,956 minimal non-words (max len 9).
 *   4. Verifies inv(T(W)) > 2 and inv(T(W)) <= 3 across all 161,956 minimal
 *      non-words and canonicalizes all 1,328 IC_3 isomorphism classes
 *      (order counts 22, 1235, 70, 1; overfull counts 0, 280, 12, 1 -> 293).
 *   5. Prints deterministic summary and SHA-256 digests to stdout (timing goes
 *      to stderr so stdout is byte-reproducible across replays).
 */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define N_VEC 4
#define N_LET 8
#define N_CLS 16

static inline int popcnt64(uint64_t x) { return __builtin_popcountll(x); }
static inline int ctz32(uint32_t x) { return __builtin_ctz(x); }
static inline int gf2_dot(int a, int b) { return __builtin_popcount((unsigned)(a & b)) & 1; }
static inline int cls_id(int x, int y) { return (x << 2) | y; }
static inline int ft_id(int x, int y, int nb) { return (((x << 2) | y) << 1) | nb; }

/* Pack NFA state (yz, cm, fm) into 64 bits: bits 48..49 yz, 32..47 cm, 0..31 fm */
static inline uint64_t pack_q(int yz, uint32_t cm, uint32_t fm) {
    return ((uint64_t)yz << 48) | ((uint64_t)cm << 32) | (uint64_t)fm;
}
static inline int q_yz(uint64_t q) { return (int)(q >> 48); }
static inline uint32_t q_cm(uint64_t q) { return (uint32_t)((q >> 32) & 0xFFFFu); }
static inline uint32_t q_fm(uint64_t q) { return (uint32_t)(q & 0xFFFFFFFFu); }

static uint32_t z_bad[4][32];
static uint32_t inner_bad[16][16];

static void init_tables(void) {
    for (int yz = 0; yz < N_VEC; yz++) {
        for (int x1 = 0; x1 < N_VEC; x1++) {
            for (int y1 = 0; y1 < N_VEC; y1++) {
                for (int n1 = 0; n1 < 2; n1++) {
                    int q1 = n1 ^ gf2_dot(yz, y1);
                    uint32_t mask = 0;
                    for (int x2 = 0; x2 < N_VEC; x2++) {
                        for (int y2 = 0; y2 < N_VEC; y2++) {
                            int e12 = gf2_dot(x1, x2) ^ gf2_dot(y1, y2);
                            for (int n2 = 0; n2 < 2; n2++) {
                                int q2 = n2 ^ gf2_dot(yz, y2);
                                if ((q1 == 1 && e12 == 0 && q2 == 0) ||
                                    (q1 == 0 && e12 == 1 && q2 == 1)) {
                                    mask |= 1u << ft_id(x2, y2, n2);
                                }
                            }
                        }
                    }
                    z_bad[yz][ft_id(x1, y1, n1)] = mask;
                }
            }
        }
    }
    for (int c1 = 0; c1 < N_CLS; c1++) {
        int x1 = c1 >> 2, y1 = c1 & 3;
        for (int c2 = 0; c2 < N_CLS; c2++) {
            int x2 = c2 >> 2, y2 = c2 & 3;
            int e12 = gf2_dot(x1, x2) ^ gf2_dot(y1, y2);
            uint32_t mask = 0;
            for (int x3 = 0; x3 < N_VEC; x3++) {
                for (int y3 = 0; y3 < N_VEC; y3++) {
                    int e23 = gf2_dot(x2, x3) ^ gf2_dot(y2, y3);
                    int e13 = gf2_dot(x1, x3) ^ gf2_dot(y1, y3);
                    if (e12 == e23 && e12 != e13) {
                        mask |= 1u << ft_id(x3, y3, 0);
                        mask |= 1u << ft_id(x3, y3, 1);
                    }
                }
            }
            inner_bad[c1][c2] = mask;
        }
    }
}

typedef struct {
    uint64_t offset;
    uint32_t len;
    uint64_t hash;
} SubState;

static uint64_t *arena = NULL;
static size_t arena_used = 0, arena_cap = 0;

static SubState *sub_states = NULL;
static uint32_t *sub_trans = NULL;
static size_t sub_cnt = 0, sub_cap = 0;

static int32_t *ht = NULL;
static size_t ht_mask = 0;

static inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

static void ensure_arena(size_t need) {
    if (arena_used + need <= arena_cap) return;
    size_t ncap = arena_cap ? arena_cap * 2 : (1ULL << 24);
    while (ncap < arena_used + need) ncap *= 2;
    arena = (uint64_t *)realloc(arena, ncap * sizeof(uint64_t));
    if (!arena) { perror("realloc arena"); exit(2); }
    arena_cap = ncap;
}

static void rehash_sub(size_t new_cap) {
    ht = (int32_t *)malloc(new_cap * sizeof(int32_t));
    if (!ht) { perror("malloc ht"); exit(2); }
    memset(ht, -1, new_cap * sizeof(int32_t));
    ht_mask = new_cap - 1;
    for (size_t i = 0; i < sub_cnt; i++) {
        size_t idx = (size_t)sub_states[i].hash & ht_mask;
        while (ht[idx] >= 0) idx = (idx + 1) & ht_mask;
        ht[idx] = (int32_t)i;
    }
}

static uint32_t intern_substate(const uint64_t *arr, uint32_t len) {
    uint64_t h = splitmix64(len + 1);
    for (uint32_t i = 0; i < len; i++) {
        h ^= splitmix64(arr[i] + (uint64_t)i * 0x517cc1b727220a95ULL);
    }
    if ((sub_cnt + 1) * 2 >= (ht_mask + 1)) {
        free(ht);
        rehash_sub((ht_mask + 1) * 2);
    }
    size_t idx = (size_t)h & ht_mask;
    while (ht[idx] >= 0) {
        int32_t sid = ht[idx];
        SubState *st = &sub_states[sid];
        if (st->hash == h && st->len == len &&
            (len == 0 || memcmp(arena + st->offset, arr, (size_t)len * sizeof(uint64_t)) == 0)) {
            return (uint32_t)sid;
        }
        idx = (idx + 1) & ht_mask;
    }
    if (sub_cnt == sub_cap) {
        sub_cap = sub_cap ? sub_cap * 2 : (1 << 20);
        sub_states = (SubState *)realloc(sub_states, sub_cap * sizeof(SubState));
        sub_trans = (uint32_t *)realloc(sub_trans, sub_cap * N_LET * sizeof(uint32_t));
        if (!sub_states || !sub_trans) { perror("realloc sub"); exit(2); }
    }
    ensure_arena(len);
    uint64_t off = arena_used;
    if (len) memcpy(arena + off, arr, (size_t)len * sizeof(uint64_t));
    arena_used += len;
    uint32_t sid = (uint32_t)sub_cnt++;
    sub_states[sid].offset = off;
    sub_states[sid].len = len;
    sub_states[sid].hash = h;
    ht[idx] = (int32_t)sid;
    return sid;
}

static int cmp_u64_pop(const void *pa, const void *pb) {
    uint64_t a = *(const uint64_t *)pa;
    uint64_t b = *(const uint64_t *)pb;
    int ya = q_yz(a), yb = q_yz(b);
    if (ya != yb) return ya - yb;
    int pca = popcnt64(a & 0xFFFFFFFFFFFFULL);
    int pcb = popcnt64(b & 0xFFFFFFFFFFFFULL);
    if (pca != pcb) return pca - pcb;
    if (a < b) return -1;
    if (a > b) return 1;
    return 0;
}

typedef struct {
    uint32_t s[8];
    uint64_t nbits;
    uint8_t buf[64];
    size_t pos;
} Sha256;

static const uint32_t K256[64] = {
    0x428a2f98u,0x71374491u,0xb5c0fbcfu,0xe9b5dba5u,0x3956c25bu,0x59f111f1u,0x923f82a4u,0xab1c5ed5u,
    0xd807aa98u,0x12835b01u,0x243185beu,0x550c7dc3u,0x72be5d74u,0x80deb1feu,0x9bdc06a7u,0xc19bf174u,
    0xe49b69c1u,0xefbe4786u,0x0fc19dc6u,0x240ca1ccu,0x2de92c6fu,0x4a7484aau,0x5cb0a9dcu,0x76f988dau,
    0x983e5152u,0xa831c66du,0xb00327c8u,0xbf597fc7u,0xc6e00bf3u,0xd5a79147u,0x06ca6351u,0x14292967u,
    0x27b70a85u,0x2e1b2138u,0x4d2c6dfcu,0x53380d13u,0x650a7354u,0x766a0abbu,0x81c2c92eu,0x92722c85u,
    0xa2bfe8a1u,0xa81a664bu,0xc24b8b70u,0xc76c51a3u,0xd192e819u,0xd6990624u,0xf40e3585u,0x106aa070u,
    0x19a4c116u,0x1e376c08u,0x2748774cu,0x34b0bcb5u,0x391c0cb3u,0x4ed8aa4au,0x5b9cca4fu,0x682e6ff3u,
    0x748f82eeu,0x78a5636fu,0x84c87814u,0x8cc70208u,0x90befffeu,0xa4506cebu,0xbef9a3f7u,0xc67178f2u
};

static inline uint32_t rotr32(uint32_t x, int n) { return (x >> n) | (x << (32 - n)); }

static void sha256_block(Sha256 *c, const uint8_t *blk) {
    uint32_t w[64];
    for (int i = 0; i < 16; i++) {
        w[i] = ((uint32_t)blk[4*i]<<24)|((uint32_t)blk[4*i+1]<<16)|((uint32_t)blk[4*i+2]<<8)|blk[4*i+3];
    }
    for (int i = 16; i < 64; i++) {
        uint32_t s0 = rotr32(w[i-15],7) ^ rotr32(w[i-15],18) ^ (w[i-15]>>3);
        uint32_t s1 = rotr32(w[i-2],17) ^ rotr32(w[i-2],19) ^ (w[i-2]>>10);
        w[i] = w[i-16] + s0 + w[i-7] + s1;
    }
    uint32_t a=c->s[0],b=c->s[1],d=c->s[2],dd=c->s[3],e=c->s[4],f=c->s[5],g=c->s[6],h=c->s[7];
    for (int i = 0; i < 64; i++) {
        uint32_t S1 = rotr32(e,6) ^ rotr32(e,11) ^ rotr32(e,25);
        uint32_t ch = (e & f) ^ ((~e) & g);
        uint32_t t1 = h + S1 + ch + K256[i] + w[i];
        uint32_t S0 = rotr32(a,2) ^ rotr32(a,13) ^ rotr32(a,22);
        uint32_t maj = (a & b) ^ (a & d) ^ (b & d);
        uint32_t t2 = S0 + maj;
        h = g; g = f; f = e; e = dd + t1; dd = d; d = b; b = a; a = t1 + t2;
    }
    c->s[0]+=a;c->s[1]+=b;c->s[2]+=d;c->s[3]+=dd;c->s[4]+=e;c->s[5]+=f;c->s[6]+=g;c->s[7]+=h;
}

static void sha256_init(Sha256 *c) {
    c->s[0]=0x6a09e667u; c->s[1]=0xbb67ae85u; c->s[2]=0x3c6ef372u; c->s[3]=0xa54ff53au;
    c->s[4]=0x510e527fu; c->s[5]=0x9b05688cu; c->s[6]=0x1f83d9abu; c->s[7]=0x5be0cd19u;
    c->nbits = 0; c->pos = 0;
}

static void sha256_update(Sha256 *c, const void *data, size_t len) {
    const uint8_t *p = (const uint8_t *)data;
    c->nbits += (uint64_t)len * 8ULL;
    while (len > 0) {
        size_t take = 64 - c->pos;
        if (take > len) take = len;
        memcpy(c->buf + c->pos, p, take);
        c->pos += take; p += take; len -= take;
        if (c->pos == 64) { sha256_block(c, c->buf); c->pos = 0; }
    }
}

static void sha256_final_hex(Sha256 *c, char out[65]) {
    uint8_t pad = 0x80;
    uint64_t nbits = c->nbits;
    c->buf[c->pos++] = pad;
    if (c->pos > 56) {
        while (c->pos < 64) c->buf[c->pos++] = 0;
        sha256_block(c, c->buf);
        c->pos = 0;
    }
    while (c->pos < 56) c->buf[c->pos++] = 0;
    for (int i = 7; i >= 0; i--) c->buf[c->pos++] = (uint8_t)((nbits >> (i * 8)) & 0xFFu);
    sha256_block(c, c->buf);
    for (int i = 0; i < 8; i++) sprintf(out + 8*i, "%08x", c->s[i]);
    out[64] = '\0';
}

static uint32_t *min_trans = NULL;
static uint32_t n_min = 0, start_min = 0;
static int *dag_memo = NULL;

static int compute_depth(uint32_t u) {
    if (dag_memo[u] >= 0) return dag_memo[u];
    int best = 0;
    for (int a = 0; a < N_LET; a++) {
        uint32_t v = min_trans[(size_t)u * N_LET + a];
        if (v != u) {
            int d = 1 + compute_depth(v);
            if (d > best) best = d;
        }
    }
    dag_memo[u] = best;
    return best;
}

typedef struct {
    uint8_t len;
    uint8_t w[10];
} Word;

static Word *min_words = NULL;
static size_t mw_cnt = 0, mw_cap = 0;

static void dfs_minwords(uint32_t state, const uint32_t *dels, int n_dels, uint8_t *pref, int depth) {
    for (int a = 0; a < N_LET; a++) {
        uint32_t ns = min_trans[(size_t)state * N_LET + a];
        if (ns == state) continue;
        uint32_t ndels[32];
        int nd = 0;
        ndels[nd++] = state;
        int has_dead = (state == 0);
        for (int i = 0; i < n_dels; i++) {
            uint32_t dnext = min_trans[(size_t)dels[i] * N_LET + a];
            if (dnext == 0) { has_dead = 1; break; }
            int dup = 0;
            for (int j = 0; j < nd; j++) if (ndels[j] == dnext) { dup = 1; break; }
            if (!dup) ndels[nd++] = dnext;
        }
        if (has_dead) continue;
        pref[depth] = (uint8_t)a;
        if (ns == 0) {
            if (mw_cnt == mw_cap) {
                mw_cap = mw_cap ? mw_cap * 2 : (1 << 18);
                min_words = (Word *)realloc(min_words, mw_cap * sizeof(Word));
                if (!min_words) { perror("realloc min_words"); exit(2); }
            }
            min_words[mw_cnt].len = (uint8_t)(depth + 1);
            memcpy(min_words[mw_cnt].w, pref, (size_t)(depth + 1));
            mw_cnt++;
        } else {
            dfs_minwords(ns, ndels, nd, pref, depth + 1);
        }
    }
}

static int find_labelling(const uint16_t *out, int n, int k) {
    int deg[16];
    int order[16];
    for (int i = 0; i < n; i++) {
        deg[i] = __builtin_popcount((unsigned)out[i]);
        order[i] = i;
    }
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            int da = abs(2 * deg[order[i]] - (n - 1));
            int db = abs(2 * deg[order[j]] - (n - 1));
            if (db > da) { int tmp = order[i]; order[i] = order[j]; order[j] = tmp; }
        }
    }
    int maxc = 1 << k;
    int col[16];
    uint16_t mod_out[16];
    uint16_t mod_in[16];
    int cand[16];
    for (int i = 0; i < n; i++) cand[i] = 0;
    int sp = 0;
    while (sp >= 0) {
        if (sp == n) return 1;
        int v = order[sp];
        int c = cand[sp];
        int placed = 0;
        while (c < maxc) {
            uint16_t mo = 0, mi = 0;
            for (int p = 0; p < sp; p++) {
                int u = order[p];
                int flip = __builtin_popcount((unsigned)(c & col[p])) & 1;
                int v_to_u = ((out[v] >> u) & 1) ^ flip;
                if (v_to_u) mo |= (uint16_t)(1u << p);
                else        mi |= (uint16_t)(1u << p);
            }
            int bad = 0;
            uint16_t tmp = mo;
            while (tmp) {
                int up = __builtin_ctz(tmp);
                tmp &= (uint16_t)(tmp - 1);
                if (mod_out[up] & mi) { bad = 1; break; }
            }
            if (!bad) {
                tmp = mi;
                while (tmp) {
                    int up = __builtin_ctz(tmp);
                    tmp &= (uint16_t)(tmp - 1);
                    if (mod_in[up] & mo) { bad = 1; break; }
                }
            }
            if (!bad) {
                col[sp] = c;
                mod_out[sp] = mo;
                mod_in[sp] = mi;
                cand[sp] = c + 1;
                sp++;
                if (sp < n) cand[sp] = 0;
                placed = 1;
                break;
            }
            c++;
        }
        if (!placed) {
            cand[sp] = 0;
            sp--;
        }
    }
    return 0;
}

static uint64_t canonical_code(const uint16_t *out, int n) {
    int deg[16];
    uint32_t sig[16];
    for (int i = 0; i < n; i++) deg[i] = __builtin_popcount((unsigned)out[i]);
    for (int i = 0; i < n; i++) {
        int outs = 0, ins = 0;
        for (int j = 0; j < n; j++) {
            if (i == j) continue;
            if ((out[i] >> j) & 1) outs += (1 << deg[j]) * 31 + deg[j];
            else ins += (1 << deg[j]) * 17 + deg[j];
        }
        sig[i] = (uint32_t)((deg[i] << 24) ^ (outs * 2654435761u) ^ (ins * 2246822519u));
    }
    int order[16];
    for (int i = 0; i < n; i++) order[i] = i;
    for (int i = 0; i < n; i++) {
        for (int j = i + 1; j < n; j++) {
            if (sig[order[j]] < sig[order[i]]) { int t = order[i]; order[i] = order[j]; order[j] = t; }
        }
    }
    int group_start[16], group_end[16];
    for (int i = 0; i < n; ) {
        int j = i;
        while (j < n && sig[order[j]] == sig[order[i]]) j++;
        for (int t = i; t < j; t++) { group_start[t] = i; group_end[t] = j; }
        i = j;
    }
    uint64_t best = UINT64_MAX;
    int perm[16], used = 0;
    int stack_i[16];
    for (int i = 0; i < n; i++) stack_i[i] = group_start[i];
    uint64_t partial[16];
    partial[0] = 0;
    int sp = 0;
    while (sp >= 0) {
        if (sp == n) {
            if (partial[n] < best) best = partial[n];
            sp--;
            used &= ~(1 << perm[sp]);
            continue;
        }
        int g = stack_i[sp];
        int found = 0;
        while (g < group_end[sp]) {
            int v = order[g++];
            if ((used >> v) & 1) continue;
            uint64_t row = 0;
            for (int p = 0; p < sp; p++) {
                if ((out[perm[p]] >> v) & 1) row |= 1ULL << p;
            }
            int bit_off = (sp * (sp - 1)) / 2;
            int total_bits = bit_off + sp;
            uint64_t hcode = partial[sp] | (row << (45 - total_bits));
            if (hcode > best) continue;
            perm[sp] = v;
            used |= 1 << v;
            stack_i[sp] = g;
            partial[sp + 1] = hcode;
            sp++;
            if (sp < n) stack_i[sp] = group_start[sp];
            found = 1;
            break;
        }
        if (!found) {
            stack_i[sp] = group_start[sp];
            sp--;
            if (sp >= 0) used &= ~(1 << perm[sp]);
        }
    }
    return best;
}

static int cmp_word(const void *pa, const void *pb) {
    const Word *a = (const Word *)pa, *b = (const Word *)pb;
    if (a->len != b->len) return (int)a->len - (int)b->len;
    return memcmp(a->w, b->w, a->len);
}

static int cmp_u64(const void *pa, const void *pb) {
    uint64_t a = *(const uint64_t *)pa, b = *(const uint64_t *)pb;
    return (a < b) ? -1 : (a > b ? 1 : 0);
}

int main(void) {
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    init_tables();

    rehash_sub(1ULL << 21);
    uint64_t init_arr[4];
    for (int yz = 0; yz < N_VEC; yz++) init_arr[yz] = pack_q(yz, 0, 0);
    (void)intern_substate(init_arr, N_VEC);

    uint64_t *cand_buf = (uint64_t *)malloc(16384 * sizeof(uint64_t));
    size_t cand_cap = 16384;
    uint32_t max_width = N_VEC;

    for (size_t sid = 0; sid < sub_cnt; sid++) {
        uint64_t off = sub_states[sid].offset;
        uint32_t len = sub_states[sid].len;
        if (len > max_width) max_width = len;

        for (int a = 0; a < N_LET; a++) {
            int x = a >> 1, nb = a & 1;
            size_t nc = 0;
            for (uint32_t i = 0; i < len; i++) {
                uint64_t q = arena[off + i];
                int yz = q_yz(q);
                uint32_t cm = q_cm(q);
                uint32_t fm = q_fm(q);
                for (int y = 0; y < N_VEC; y++) {
                    int ft = ft_id(x, y, nb);
                    if ((fm >> ft) & 1u) continue;
                    int c2 = cls_id(x, y);
                    uint32_t ncm = cm | (1u << c2);
                    uint32_t nfm = fm | z_bad[yz][ft];
                    uint32_t tmp = cm;
                    while (tmp) {
                        int c1 = ctz32(tmp);
                        tmp &= tmp - 1u;
                        nfm |= inner_bad[c1][c2];
                    }
                    if (nc == cand_cap) {
                        cand_cap *= 2;
                        cand_buf = (uint64_t *)realloc(cand_buf, cand_cap * sizeof(uint64_t));
                    }
                    cand_buf[nc++] = pack_q(yz, ncm, nfm);
                }
            }
            uint32_t kept_len = 0;
            if (nc > 0) {
                qsort(cand_buf, nc, sizeof(uint64_t), cmp_u64_pop);
                for (size_t i = 0; i < nc; i++) {
                    uint64_t st = cand_buf[i];
                    if (i > 0 && st == cand_buf[i - 1]) continue;
                    int yz = q_yz(st);
                    int dom = 0;
                    for (int k = (int)kept_len - 1; k >= 0; k--) {
                        uint64_t kt = cand_buf[k];
                        if (q_yz(kt) != yz) break;
                        if ((kt & st) == kt) { dom = 1; break; }
                    }
                    if (!dom) cand_buf[kept_len++] = st;
                }
            }
            uint32_t nsid = intern_substate(cand_buf, kept_len);
            sub_trans[sid * N_LET + a] = nsid;
        }
    }
    free(cand_buf);
    free(arena); arena = NULL;

    uint32_t dead_sub = UINT32_MAX;
    for (size_t i = 0; i < sub_cnt; i++) {
        if (sub_states[i].len == 0) { dead_sub = (uint32_t)i; break; }
    }

    uint32_t *part = (uint32_t *)malloc(sub_cnt * sizeof(uint32_t));
    uint32_t *new_part = (uint32_t *)malloc(sub_cnt * sizeof(uint32_t));
    for (size_t i = 0; i < sub_cnt; i++) part[i] = (i == dead_sub) ? 0u : 1u;

    size_t sig_ht_cap = 1ULL << 21;
    while (sig_ht_cap < sub_cnt * 2) sig_ht_cap *= 2;
    int32_t *sig_ht = (int32_t *)malloc(sig_ht_cap * sizeof(int32_t));
    uint32_t *sigs = (uint32_t *)malloc(sub_cnt * 9 * sizeof(uint32_t));
    int rounds = 0;
    uint32_t n_part = 2;

    while (1) {
        memset(sig_ht, -1, sig_ht_cap * sizeof(int32_t));
        uint32_t cur_cnt = 0;
        size_t smask = sig_ht_cap - 1;
        for (size_t s = 0; s < sub_cnt; s++) {
            uint32_t row[9];
            row[0] = part[s];
            uint64_t h = splitmix64(row[0] + 1);
            for (int a = 0; a < N_LET; a++) {
                row[1 + a] = part[sub_trans[s * N_LET + a]];
                h ^= splitmix64((uint64_t)row[1 + a] + (uint64_t)(a + 1) * 0x9e3779b97f4a7c15ULL);
            }
            size_t idx = (size_t)h & smask;
            int32_t found = -1;
            while (sig_ht[idx] >= 0) {
                uint32_t id = (uint32_t)sig_ht[idx];
                if (memcmp(&sigs[(size_t)id * 9], row, 9 * sizeof(uint32_t)) == 0) {
                    found = (int32_t)id;
                    break;
                }
                idx = (idx + 1) & smask;
            }
            if (found < 0) {
                found = (int32_t)cur_cnt;
                memcpy(&sigs[(size_t)cur_cnt * 9], row, 9 * sizeof(uint32_t));
                sig_ht[idx] = found;
                cur_cnt++;
            }
            new_part[s] = (uint32_t)found;
        }
        rounds++;
        int same = (cur_cnt == n_part) && (memcmp(part, new_part, sub_cnt * sizeof(uint32_t)) == 0);
        uint32_t *tmp = part; part = new_part; new_part = tmp;
        n_part = cur_cnt;
        if (same) break;
    }
    free(sig_ht); free(sigs); free(new_part);

    uint32_t dead_old = part[dead_sub];
    uint32_t *remap = (uint32_t *)malloc(n_part * sizeof(uint32_t));
    for (uint32_t i = 0; i < n_part; i++) remap[i] = UINT32_MAX;
    remap[dead_old] = 0;
    uint32_t nxt = 1;
    for (size_t s = 0; s < sub_cnt; s++) {
        uint32_t p = part[s];
        if (remap[p] == UINT32_MAX) remap[p] = nxt++;
    }
    n_min = nxt;
    min_trans = (uint32_t *)malloc((size_t)n_min * N_LET * sizeof(uint32_t));
    uint8_t *seen = (uint8_t *)calloc(n_min, 1);
    for (size_t s = 0; s < sub_cnt; s++) {
        uint32_t ms = remap[part[s]];
        if (!seen[ms]) {
            seen[ms] = 1;
            for (int a = 0; a < N_LET; a++) {
                min_trans[(size_t)ms * N_LET + a] = remap[part[sub_trans[s * N_LET + a]]];
            }
        }
    }
    start_min = remap[part[0]];
    free(seen); free(remap); free(part); free(sub_trans); free(sub_states); free(ht);

    dag_memo = (int *)malloc(n_min * sizeof(int));
    for (uint32_t i = 0; i < n_min; i++) dag_memo[i] = -1;
    int dag_depth = compute_depth(start_min);
    free(dag_memo);

    Sha256 dfa_sha;
    sha256_init(&dfa_sha);
    sha256_update(&dfa_sha, &n_min, sizeof(n_min));
    sha256_update(&dfa_sha, &start_min, sizeof(start_min));
    sha256_update(&dfa_sha, min_trans, (size_t)n_min * N_LET * sizeof(uint32_t));
    char dfa_hex[65];
    sha256_final_hex(&dfa_sha, dfa_hex);

    uint8_t pref[16];
    uint32_t empty_dels[1];
    dfs_minwords(start_min, empty_dels, 0, pref, 0);
    qsort(min_words, mw_cnt, sizeof(Word), cmp_word);

    Sha256 mw_sha;
    sha256_init(&mw_sha);
    for (size_t i = 0; i < mw_cnt; i++) {
        sha256_update(&mw_sha, &min_words[i].len, 1);
        sha256_update(&mw_sha, min_words[i].w, min_words[i].len);
    }
    char mw_hex[65];
    sha256_final_hex(&mw_sha, mw_hex);

    uint32_t words_by_n[16] = {0};
    uint32_t max_len = 0, inv_gt3 = 0, inv_le2 = 0;
    uint64_t *codes[16] = {0};
    size_t code_cnt[16] = {0}, code_cap[16] = {0};
    uint16_t c3_out[3] = {1<<1, 1<<2, 1<<0};

    for (size_t idx = 0; idx < mw_cnt; idx++) {
        int m = min_words[idx].len;
        if ((uint32_t)m > max_len) max_len = (uint32_t)m;
        int n = m + 1;
        words_by_n[n]++;

        uint16_t out[16] = {0};
        for (int i = 0; i < m; i++) {
            int xi = min_words[idx].w[i] >> 1;
            int nbi = min_words[idx].w[i] & 1;
            if (nbi) out[m] |= (uint16_t)(1u << i);
            else     out[i] |= (uint16_t)(1u << m);
            for (int j = i + 1; j < m; j++) {
                int xj = min_words[idx].w[j] >> 1;
                if (gf2_dot(xi, xj) == 0) out[i] |= (uint16_t)(1u << j);
                else                       out[j] |= (uint16_t)(1u << i);
            }
        }
        if (!find_labelling(out, n, 3)) inv_gt3++;
        uint64_t c = canonical_code(out, n);
        if (code_cnt[n] == code_cap[n]) {
            code_cap[n] = code_cap[n] ? code_cap[n] * 2 : 1024;
            codes[n] = (uint64_t *)realloc(codes[n], code_cap[n] * sizeof(uint64_t));
        }
        codes[n][code_cnt[n]++] = c;
    }

    uint32_t classes_by_n[16] = {0}, overfull_by_n[16] = {0};
    uint32_t total_classes = 0, total_overfull = 0;

    for (int n = 1; n <= 12; n++) {
        if (code_cnt[n] == 0) continue;
        qsort(codes[n], code_cnt[n], sizeof(uint64_t), cmp_u64);
        size_t u = 0;
        for (size_t i = 0; i < code_cnt[n]; i++) {
            if (i == 0 || codes[n][i] != codes[n][i - 1]) {
                uint64_t hc = codes[n][i];
                codes[n][u++] = hc;
                uint16_t out[16] = {0};
                int bit_off = 0;
                for (int sp = 0; sp < n; sp++) {
                    bit_off += sp;
                    int shift = 45 - bit_off;
                    uint64_t row = (hc >> shift) & ((1ULL << sp) - 1ULL);
                    for (int p = 0; p < sp; p++) {
                        if ((row >> p) & 1ULL) out[p] |= (uint16_t)(1u << sp);
                        else                   out[sp] |= (uint16_t)(1u << p);
                    }
                }
                if (find_labelling(out, n, 2)) inv_le2++;
                uint16_t dj[16] = {0};
                int dn = 3 + n;
                uint16_t upper_mask = (uint16_t)(((1u << n) - 1u) << 3);
                for (int a = 0; a < 3; a++) dj[a] = (uint16_t)(c3_out[a] | upper_mask);
                for (int a = 0; a < n; a++) dj[3 + a] = (uint16_t)(out[a] << 3);
                if (find_labelling(dj, dn, 3)) overfull_by_n[n]++;
            }
        }
        classes_by_n[n] = (uint32_t)u;
        total_classes += (uint32_t)u;
        total_overfull += overfull_by_n[n];
        free(codes[n]);
    }

    clock_gettime(CLOCK_MONOTONIC, &t1);
    double elapsed = (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) * 1e-9;
    fprintf(stderr, "elapsed_s %.3f\n", elapsed);

    printf("L2_DFA_CENSUS_VERSION 1\n");
    printf("subset_dfa_states %zu\n", sub_cnt);
    printf("subset_dfa_width %u\n", max_width);
    printf("minimal_dfa_states %u\n", n_min);
    printf("moore_rounds %d\n", rounds);
    printf("dag_depth %d\n", dag_depth);
    printf("min_nonwords_total %zu\n", mw_cnt);
    printf("max_min_nonword_length %u\n", max_len);
    printf("inv_gt3_violations %u\n", inv_gt3);
    printf("inv_le2_violations %u\n", inv_le2);
    printf("ic3_classes_total %u\n", total_classes);
    printf("ic3_overfull_total %u\n", total_overfull);
    printf("ic3_non_overfull_total %u\n", total_classes - total_overfull);
    for (int n = 7; n <= 11; n++) {
        printf("order_%d words=%u classes=%u overfull=%u\n",
               n, words_by_n[n], classes_by_n[n], overfull_by_n[n]);
    }
    printf("minimal_dfa_sha256 %s\n", dfa_hex);
    printf("min_nonwords_sha256 %s\n", mw_hex);

    int ok = (sub_cnt == 720067 && max_width == 530 && n_min == 18237 &&
              dag_depth == 11 && mw_cnt == 161956 && max_len == 9 &&
              inv_gt3 == 0 && inv_le2 == 0 &&
              total_classes == 1328 && total_overfull == 293 &&
              words_by_n[7] == 7700 && words_by_n[8] == 150712 &&
              words_by_n[9] == 3504 && words_by_n[10] == 40 && words_by_n[11] == 0 &&
              classes_by_n[7] == 22 && classes_by_n[8] == 1235 &&
              classes_by_n[9] == 70 && classes_by_n[10] == 1 &&
              overfull_by_n[7] == 0 && overfull_by_n[8] == 280 &&
              overfull_by_n[9] == 12 && overfull_by_n[10] == 1);
    printf("CENSUS_BOUND_2_9 %s\n", ok ? "PASS" : "FAIL");

    free(min_trans);
    free(min_words);
    return ok ? 0 : 1;
}
