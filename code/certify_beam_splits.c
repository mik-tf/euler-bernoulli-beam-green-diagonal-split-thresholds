/*
 * certify_beam_splits.c -- Zero-libm exact multiprecision C99 certifier
 * for 1D Euler-Bernoulli beam Green's diagonal load-split and design-split
 * thresholds (clamped and hinged boundary conditions).
 *
 * Verified properties:
 * 1. Exact polynomial derivation of F_in(r,y), F_out(r,y), dual curvature P(r),
 *    and J(r,y) directly from the clamped and hinged beam Green's kernels H(u,v).
 * 2. Exact Mobius positivity certificates on 0 <= y <= r and r <= y <= 1 for
 *    0 <= r <= R (R = 39/200 clamped, 61/250 hinged): all integer coefficients
 *    of the cleared (z, u) polynomials are checked >= 0.
 * 3. Primitive Sturm root isolation on P_cl and P_hi, plus 45-step exact
 *    rational bisection giving certified brackets on r_* and M_split.
 * 4. Exact rational counterexamples at M = 195, 339.5 (clamped) and
 *    M = 97, 168.5 (hinged), including global interval-Taylor upper bound
 *    proving max_{x in [0,1]} G_{mu_a}(x,x) < S_4(M delta_{1/2}) above M_split.
 * 5. Built-in --sabotage mutants for paired control/mutant verification.
 *
 * Build flags: -std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/* ---------------- Exact 960-bit signed big integer (base 2^30) ---------------- */
#define BI_LIMBS 32
#define BI_BASE_BITS 30U
#define BI_BASE (1ULL << BI_BASE_BITS)
#define BI_MASK (BI_BASE - 1ULL)

typedef struct {
    int sign; /* -1, 0, +1 */
    int n;    /* number of active limbs (0 when sign == 0) */
    uint32_t d[BI_LIMBS];
} bi_t;

static void bi_zero(bi_t *a) {
    a->sign = 0;
    a->n = 0;
    memset(a->d, 0, sizeof(a->d));
}

static void bi_norm(bi_t *a) {
    while (a->n > 0 && a->d[a->n - 1] == 0U) {
        a->n--;
    }
    if (a->n == 0) {
        a->sign = 0;
    }
}

static void bi_from_i64(bi_t *a, int64_t v) {
    bi_zero(a);
    if (v == 0) return;
    uint64_t uv;
    if (v < 0) {
        a->sign = -1;
        uv = (uint64_t)(-(v + 1)) + 1ULL;
    } else {
        a->sign = 1;
        uv = (uint64_t)v;
    }
    int i = 0;
    while (uv > 0ULL) {
        if (i >= BI_LIMBS) abort();
        a->d[i++] = (uint32_t)(uv & BI_MASK);
        uv >>= BI_BASE_BITS;
    }
    a->n = i;
}

static int bi_cmp_abs(const bi_t *a, const bi_t *b) {
    if (a->n != b->n) return (a->n < b->n) ? -1 : 1;
    for (int i = a->n - 1; i >= 0; i--) {
        if (a->d[i] != b->d[i]) return (a->d[i] < b->d[i]) ? -1 : 1;
    }
    return 0;
}

static int bi_cmp(const bi_t *a, const bi_t *b) {
    if (a->sign != b->sign) return (a->sign < b->sign) ? -1 : 1;
    if (a->sign == 0) return 0;
    int c = bi_cmp_abs(a, b);
    return (a->sign > 0) ? c : -c;
}

static void bi_neg(bi_t *a) {
    if (a->sign != 0) a->sign = -a->sign;
}

static void bi_add_abs(bi_t *out, const bi_t *a, const bi_t *b) {
    int mx = (a->n > b->n) ? a->n : b->n;
    uint64_t carry = 0ULL;
    for (int i = 0; i < mx; i++) {
        uint64_t av = (i < a->n) ? a->d[i] : 0ULL;
        uint64_t bv = (i < b->n) ? b->d[i] : 0ULL;
        uint64_t sum = av + bv + carry;
        out->d[i] = (uint32_t)(sum & BI_MASK);
        carry = sum >> BI_BASE_BITS;
    }
    int n = mx;
    if (carry > 0ULL) {
        if (n >= BI_LIMBS) abort();
        out->d[n++] = (uint32_t)carry;
    }
    for (int i = n; i < BI_LIMBS; i++) out->d[i] = 0U;
    out->n = n;
}

/* Assumes |a| >= |b| */
static void bi_sub_abs(bi_t *out, const bi_t *a, const bi_t *b) {
    int64_t borrow = 0;
    for (int i = 0; i < a->n; i++) {
        int64_t av = (int64_t)a->d[i];
        int64_t bv = (i < b->n) ? (int64_t)b->d[i] : 0;
        int64_t diff = av - bv - borrow;
        if (diff < 0) {
            diff += (int64_t)BI_BASE;
            borrow = 1;
        } else {
            borrow = 0;
        }
        out->d[i] = (uint32_t)diff;
    }
    if (borrow != 0) abort();
    for (int i = a->n; i < BI_LIMBS; i++) out->d[i] = 0U;
    out->n = a->n;
    bi_norm(out);
}

static void bi_add(bi_t *out, const bi_t *a, const bi_t *b) {
    bi_t r;
    bi_zero(&r);
    if (a->sign == 0) { *out = *b; return; }
    if (b->sign == 0) { *out = *a; return; }
    if (a->sign == b->sign) {
        bi_add_abs(&r, a, b);
        r.sign = (r.n > 0) ? a->sign : 0;
    } else {
        int c = bi_cmp_abs(a, b);
        if (c == 0) {
            bi_zero(&r);
        } else if (c > 0) {
            bi_sub_abs(&r, a, b);
            r.sign = a->sign;
        } else {
            bi_sub_abs(&r, b, a);
            r.sign = b->sign;
        }
    }
    bi_norm(&r);
    *out = r;
}

static void bi_sub(bi_t *out, const bi_t *a, const bi_t *b) {
    bi_t nb = *b;
    bi_neg(&nb);
    bi_add(out, a, &nb);
}

static void bi_mul(bi_t *out, const bi_t *a, const bi_t *b) {
    if (a->sign == 0 || b->sign == 0) {
        bi_zero(out);
        return;
    }
    if (a->n + b->n > BI_LIMBS) abort();
    uint64_t acc[BI_LIMBS];
    memset(acc, 0, sizeof(acc));
    for (int i = 0; i < a->n; i++) {
        uint64_t carry = 0ULL;
        uint64_t ai = (uint64_t)a->d[i];
        for (int j = 0; j < b->n; j++) {
            uint64_t cur = acc[i + j] + ai * (uint64_t)b->d[j] + carry;
            acc[i + j] = cur & BI_MASK;
            carry = cur >> BI_BASE_BITS;
        }
        int k = i + b->n;
        while (carry > 0ULL) {
            if (k >= BI_LIMBS) abort();
            uint64_t cur = acc[k] + carry;
            acc[k] = cur & BI_MASK;
            carry = cur >> BI_BASE_BITS;
            k++;
        }
    }
    bi_t r;
    bi_zero(&r);
    r.sign = a->sign * b->sign;
    r.n = a->n + b->n;
    if (r.n > BI_LIMBS) r.n = BI_LIMBS;
    for (int i = 0; i < r.n; i++) r.d[i] = (uint32_t)acc[i];
    bi_norm(&r);
    *out = r;
}

static int bi_bitlen(const bi_t *a) {
    if (a->n == 0) return 0;
    uint32_t top = a->d[a->n - 1];
    int b = 0;
    while (top > 0U) {
        b++;
        top >>= 1;
    }
    return (a->n - 1) * (int)BI_BASE_BITS + b;
}

static int bi_getbit(const bi_t *a, int k) {
    int limb = k / (int)BI_BASE_BITS;
    int bit = k % (int)BI_BASE_BITS;
    if (limb >= a->n) return 0;
    return (int)((a->d[limb] >> bit) & 1U);
}

static void bi_setbit(bi_t *a, int k) {
    int limb = k / (int)BI_BASE_BITS;
    int bit = k % (int)BI_BASE_BITS;
    if (limb >= BI_LIMBS) abort();
    a->d[limb] |= (1U << bit);
    if (limb + 1 > a->n) a->n = limb + 1;
    if (a->sign == 0) a->sign = 1;
}

static void bi_shl1(bi_t *a) {
    if (a->sign == 0) return;
    uint32_t carry = 0U;
    for (int i = 0; i < a->n; i++) {
        uint32_t nxt = (a->d[i] >> (BI_BASE_BITS - 1U)) & 1U;
        a->d[i] = ((a->d[i] << 1U) & (uint32_t)BI_MASK) | carry;
        carry = nxt;
    }
    if (carry) {
        if (a->n >= BI_LIMBS) abort();
        a->d[a->n++] = carry;
    }
}

static void bi_shr1(bi_t *a) {
    if (a->sign == 0) return;
    uint32_t carry = 0U;
    for (int i = a->n - 1; i >= 0; i--) {
        uint32_t nxt = a->d[i] & 1U;
        a->d[i] = (a->d[i] >> 1U) | (carry << (BI_BASE_BITS - 1U));
        carry = nxt;
    }
    bi_norm(a);
}

static void bi_shl(bi_t *a, int k) {
    for (int i = 0; i < k; i++) bi_shl1(a);
}

/* Unsigned division: a = q * b + rem (a, b >= 0, b > 0) */
static void bi_divmod_abs(bi_t *q, bi_t *rem, const bi_t *a, const bi_t *b) {
    if (b->sign == 0) abort();
    bi_t ua = *a; ua.sign = (ua.n > 0) ? 1 : 0;
    bi_t ub = *b; ub.sign = 1;
    bi_zero(q);
    bi_zero(rem);
    if (ua.sign == 0) return;
    if (bi_cmp_abs(&ua, &ub) < 0) {
        *rem = ua;
        return;
    }
    int bits = bi_bitlen(&ua);
    for (int i = bits - 1; i >= 0; i--) {
        bi_shl1(rem);
        if (bi_getbit(&ua, i)) {
            if (rem->n == 0) { rem->n = 1; rem->sign = 1; }
            rem->d[0] |= 1U;
        }
        if (bi_cmp_abs(rem, &ub) >= 0) {
            bi_sub_abs(rem, rem, &ub);
            bi_setbit(q, i);
        }
    }
    bi_norm(q);
    bi_norm(rem);
}

static void bi_div_exact(bi_t *q, const bi_t *a, const bi_t *b) {
    bi_t rem;
    bi_divmod_abs(q, &rem, a, b);
    if (rem.sign != 0) abort();
    if (q->n > 0) q->sign = a->sign * b->sign;
}

static void bi_gcd(bi_t *g, const bi_t *a_in, const bi_t *b_in) {
    bi_t a = *a_in; if (a.n > 0) a.sign = 1;
    bi_t b = *b_in; if (b.n > 0) b.sign = 1;
    if (a.sign == 0) { *g = b; return; }
    if (b.sign == 0) { *g = a; return; }
    int shift = 0;
    while (bi_getbit(&a, 0) == 0 && bi_getbit(&b, 0) == 0) {
        bi_shr1(&a);
        bi_shr1(&b);
        shift++;
    }
    while (bi_getbit(&a, 0) == 0) bi_shr1(&a);
    do {
        while (bi_getbit(&b, 0) == 0) bi_shr1(&b);
        if (bi_cmp_abs(&a, &b) > 0) {
            bi_t t = a; a = b; b = t;
        }
        bi_sub_abs(&b, &b, &a);
    } while (b.sign != 0);
    bi_shl(&a, shift);
    *g = a;
}

static void bi_print_dec(const bi_t *a) {
    if (a->sign == 0) { putchar('0'); return; }
    bi_t tmp = *a;
    if (tmp.sign < 0) { putchar('-'); tmp.sign = 1; }
    char buf[320];
    int len = 0;
    bi_t ten, q, r;
    bi_from_i64(&ten, 1000000000LL);
    while (tmp.sign != 0) {
        bi_divmod_abs(&q, &r, &tmp, &ten);
        uint32_t rem = (r.n > 0) ? r.d[0] : 0U;
        for (int k = 0; k < 9; k++) {
            buf[len++] = (char)('0' + (rem % 10U));
            rem /= 10U;
        }
        tmp = q;
    }
    while (len > 1 && buf[len - 1] == '0') len--;
    for (int i = len - 1; i >= 0; i--) putchar(buf[i]);
}

/* ---------------- Exact Rational Arithmetic ---------------- */
typedef struct {
    bi_t num;
    bi_t den; /* strictly > 0 */
} rat_t;

static void rat_norm(rat_t *r) {
    if (r->den.sign <= 0) abort();
    if (r->num.sign == 0) {
        bi_from_i64(&r->den, 1);
        return;
    }
    bi_t g;
    bi_gcd(&g, &r->num, &r->den);
    if (g.n > 1 || (g.n == 1 && g.d[0] > 1U)) {
        bi_t nq, dq;
        bi_div_exact(&nq, &r->num, &g);
        bi_div_exact(&dq, &r->den, &g);
        r->num = nq;
        r->den = dq;
    }
}

static rat_t rat_make(int64_t num, int64_t den) {
    rat_t r;
    if (den < 0) { num = -num; den = -den; }
    bi_from_i64(&r.num, num);
    bi_from_i64(&r.den, den);
    rat_norm(&r);
    return r;
}

static rat_t rat_add(rat_t a, rat_t b) {
    rat_t r;
    bi_t t1, t2;
    bi_mul(&t1, &a.num, &b.den);
    bi_mul(&t2, &b.num, &a.den);
    bi_add(&r.num, &t1, &t2);
    bi_mul(&r.den, &a.den, &b.den);
    rat_norm(&r);
    return r;
}

static rat_t rat_sub(rat_t a, rat_t b) {
    bi_neg(&b.num);
    return rat_add(a, b);
}

static rat_t rat_mul(rat_t a, rat_t b) {
    rat_t r;
    bi_mul(&r.num, &a.num, &b.num);
    bi_mul(&r.den, &a.den, &b.den);
    rat_norm(&r);
    return r;
}

static rat_t rat_div(rat_t a, rat_t b) {
    if (b.num.sign == 0) abort();
    rat_t r;
    bi_mul(&r.num, &a.num, &b.den);
    bi_mul(&r.den, &a.den, &b.num);
    if (r.den.sign < 0) { bi_neg(&r.num); bi_neg(&r.den); }
    rat_norm(&r);
    return r;
}

static int rat_cmp(rat_t a, rat_t b) {
    bi_t lhs, rhs;
    bi_mul(&lhs, &a.num, &b.den);
    bi_mul(&rhs, &b.num, &a.den);
    return bi_cmp(&lhs, &rhs);
}

static void rat_print_dec_round(rat_t r, int digits, int round_up, rat_t *out_bound) {
    if (r.num.sign < 0) abort();
    bi_t ten, scale, q, rem, ip, fp;
    bi_from_i64(&ten, 10);
    bi_from_i64(&scale, 1);
    for (int i = 0; i < digits; i++) bi_mul(&scale, &scale, &ten);

    bi_t scaled_num;
    bi_mul(&scaled_num, &r.num, &scale);
    bi_divmod_abs(&q, &rem, &scaled_num, &r.den);
    if (round_up && rem.sign != 0) {
        bi_t one;
        bi_from_i64(&one, 1);
        bi_add(&q, &q, &one);
    }
    if (out_bound) {
        out_bound->num = q;
        out_bound->den = scale;
        rat_norm(out_bound);
    }

    bi_divmod_abs(&ip, &fp, &q, &scale);
    bi_print_dec(&ip);
    putchar('.');
    char buf[64];
    if (digits >= (int)sizeof(buf)) abort();
    for (int i = digits - 1; i >= 0; i--) {
        bi_t d;
        bi_divmod_abs(&fp, &d, &fp, &ten);
        uint32_t dig = (d.n > 0) ? d.d[0] : 0U;
        buf[i] = (char)('0' + dig);
    }
    buf[digits] = '\0';
    fputs(buf, stdout);
}

/* ---------------- Bivariate Integer Polynomials c[dy][dr] ---------------- */
#define MAX_Y 10
#define MAX_R 16

typedef struct {
    bi_t c[MAX_Y][MAX_R]; /* c[iy][ir] is coeff of y^iy * r^ir */
} poly2_t;

static void p2_zero(poly2_t *p) {
    for (int iy = 0; iy < MAX_Y; iy++) {
        for (int ir = 0; ir < MAX_R; ir++) {
            bi_zero(&p->c[iy][ir]);
        }
    }
}

static void p2_add(poly2_t *out, const poly2_t *a, const poly2_t *b) {
    poly2_t r;
    for (int iy = 0; iy < MAX_Y; iy++) {
        for (int ir = 0; ir < MAX_R; ir++) {
            bi_add(&r.c[iy][ir], &a->c[iy][ir], &b->c[iy][ir]);
        }
    }
    *out = r;
}

static void p2_sub(poly2_t *out, const poly2_t *a, const poly2_t *b) {
    poly2_t r;
    for (int iy = 0; iy < MAX_Y; iy++) {
        for (int ir = 0; ir < MAX_R; ir++) {
            bi_sub(&r.c[iy][ir], &a->c[iy][ir], &b->c[iy][ir]);
        }
    }
    *out = r;
}

static void p2_mul(poly2_t *out, const poly2_t *a, const poly2_t *b) {
    poly2_t r;
    p2_zero(&r);
    for (int iy1 = 0; iy1 < MAX_Y; iy1++) {
        for (int ir1 = 0; ir1 < MAX_R; ir1++) {
            if (a->c[iy1][ir1].sign == 0) continue;
            for (int iy2 = 0; iy2 < MAX_Y; iy2++) {
                if (iy1 + iy2 >= MAX_Y) {
                    for (int ir2 = 0; ir2 < MAX_R; ir2++) {
                        if (b->c[iy2][ir2].sign != 0) abort();
                    }
                    continue;
                }
                for (int ir2 = 0; ir2 < MAX_R; ir2++) {
                    if (b->c[iy2][ir2].sign == 0) continue;
                    if (ir1 + ir2 >= MAX_R) abort();
                    bi_t prod;
                    bi_mul(&prod, &a->c[iy1][ir1], &b->c[iy2][ir2]);
                    bi_add(&r.c[iy1 + iy2][ir1 + ir2], &r.c[iy1 + iy2][ir1 + ir2], &prod);
                }
            }
        }
    }
    *out = r;
}

static void p2_scale_i64(poly2_t *out, const poly2_t *a, int64_t s) {
    bi_t bs;
    bi_from_i64(&bs, s);
    for (int iy = 0; iy < MAX_Y; iy++) {
        for (int ir = 0; ir < MAX_R; ir++) {
            bi_mul(&out->c[iy][ir], &a->c[iy][ir], &bs);
        }
    }
}

static poly2_t p2_const(int64_t v) {
    poly2_t p; p2_zero(&p);
    bi_from_i64(&p.c[0][0], v);
    return p;
}

static poly2_t p2_r(void) {
    poly2_t p; p2_zero(&p);
    bi_from_i64(&p.c[0][1], 1);
    return p;
}

static poly2_t p2_y(void) {
    poly2_t p; p2_zero(&p);
    bi_from_i64(&p.c[1][0], 1);
    return p;
}

/* Swap r <-> y */
static void p2_swap_ry(poly2_t *out, const poly2_t *a) {
    poly2_t r; p2_zero(&r);
    for (int iy = 0; iy < MAX_Y; iy++) {
        for (int ir = 0; ir < MAX_R; ir++) {
            if (a->c[iy][ir].sign == 0) continue;
            if (ir >= MAX_Y || iy >= MAX_R) abort();
            r.c[ir][iy] = a->c[iy][ir];
        }
    }
    *out = r;
}

/* Negate r -> -r */
static void p2_neg_r(poly2_t *out, const poly2_t *a) {
    poly2_t r = *a;
    for (int iy = 0; iy < MAX_Y; iy++) {
        for (int ir = 1; ir < MAX_R; ir += 2) {
            bi_neg(&r.c[iy][ir]);
        }
    }
    *out = r;
}

/* Evaluate at y = 0 (kept as poly2_t independent of y) */
static void p2_at_y0(poly2_t *out, const poly2_t *a) {
    poly2_t r; p2_zero(&r);
    for (int ir = 0; ir < MAX_R; ir++) r.c[0][ir] = a->c[0][ir];
    *out = r;
}

/*
 * Check Mobius positivity of poly2_t P(y, r):
 * mode 0: y = r*z/(1+z), cleared by (1+z)^deg_z
 * mode 1: y = (r+z)/(1+z), cleared by (1+z)^deg_z
 * Then r = R_num * u / (R_den * (1+u)), cleared by (R_den*(1+u))^deg_u.
 * Returns 1 iff all resulting coefficients of z^jz u^ju are >= 0.
 */
static int check_mobius_positivity(const poly2_t *P, int mode, int deg_z, int deg_u,
                                   int64_t R_num, int64_t R_den, const char *label) {
    /* Step 1: substitute y -> (r*z)/(1+z) or (r+z)/(1+z) and multiply by (1+z)^deg_z.
     * Each term c[iy][ir] * y^iy * r^ir becomes:
     *   mode 0: c[iy][ir] * r^(ir+iy) * z^iy * (1+z)^(deg_z - iy)
     *   mode 1: c[iy][ir] * r^ir * (r+z)^iy * (1+z)^(deg_z - iy)
     * Represent intermediate Q[jz][ir] of size [MAX_Y][MAX_R].
     */
    poly2_t Q;
    p2_zero(&Q);
    poly2_t one_plus_z = p2_const(1);
    poly2_t pz = p2_y(); /* use y-slot for z */
    p2_add(&one_plus_z, &one_plus_z, &pz);
    poly2_t r_plus_z = p2_r();
    p2_add(&r_plus_z, &r_plus_z, &pz);

    for (int iy = 0; iy < MAX_Y; iy++) {
        for (int ir = 0; ir < MAX_R; ir++) {
            if (P->c[iy][ir].sign == 0) continue;
            if (iy > deg_z) abort();
            poly2_t term; p2_zero(&term);
            term.c[0][ir] = P->c[iy][ir];
            if (mode == 0) {
                poly2_t pr = p2_r();
                for (int k = 0; k < iy; k++) {
                    p2_mul(&term, &term, &pr);
                    p2_mul(&term, &term, &pz);
                }
            } else {
                for (int k = 0; k < iy; k++) {
                    p2_mul(&term, &term, &r_plus_z);
                }
            }
            for (int k = 0; k < deg_z - iy; k++) {
                p2_mul(&term, &term, &one_plus_z);
            }
            p2_add(&Q, &Q, &term);
        }
    }

    /* Step 2: for each z-power jz, substitute r = (R_num*u)/(R_den*(1+u))
     * and multiply by (R_den*(1+u))^deg_u.
     * Each term Q[jz][ir] * r^ir becomes:
     *   Q[jz][ir] * (R_num*u)^ir * (R_den*(1+u))^(deg_u - ir)
     * Use y-slot for z, r-slot for u.
     */
    poly2_t W;
    p2_zero(&W);
    poly2_t rden_1pu = p2_const(R_den);
    poly2_t pu = p2_r();
    poly2_t rden_pu; p2_scale_i64(&rden_pu, &pu, R_den);
    p2_add(&rden_1pu, &rden_1pu, &rden_pu);

    poly2_t rnum_u; p2_scale_i64(&rnum_u, &pu, R_num);

    for (int jz = 0; jz <= deg_z; jz++) {
        for (int ir = 0; ir < MAX_R; ir++) {
            if (Q.c[jz][ir].sign == 0) continue;
            if (ir > deg_u) abort();
            poly2_t term; p2_zero(&term);
            term.c[jz][0] = Q.c[jz][ir];
            for (int k = 0; k < ir; k++) {
                p2_mul(&term, &term, &rnum_u);
            }
            for (int k = 0; k < deg_u - ir; k++) {
                p2_mul(&term, &term, &rden_1pu);
            }
            p2_add(&W, &W, &term);
        }
    }

    int neg_count = 0;
    int nz_count = 0;
    for (int jz = 0; jz <= deg_z; jz++) {
        for (int ju = 0; ju <= deg_u; ju++) {
            if (W.c[jz][ju].sign != 0) nz_count++;
            if (W.c[jz][ju].sign < 0) neg_count++;
        }
    }
    printf("[cert] %-22s R=%lld/%lld nonneg_terms=%d neg_terms=%d -> %s\n",
           label, (long long)R_num, (long long)R_den, nz_count, neg_count,
           (neg_count == 0 && nz_count > 0) ? "PASS" : "FAIL");
    return (neg_count == 0 && nz_count > 0);
}

/* ---------------- Univariate Integer Polynomials & Sturm Isolation ---------------- */
#define UP_MAX 12

typedef struct {
    int deg;
    bi_t c[UP_MAX];
} upoly_t;

static void up_norm(upoly_t *p) {
    while (p->deg > 0 && p->c[p->deg].sign == 0) p->deg--;
}

static void up_primitive(upoly_t *p) {
    up_norm(p);
    bi_t g; bi_zero(&g);
    for (int i = 0; i <= p->deg; i++) {
        if (p->c[i].sign != 0) {
            bi_gcd(&g, &g, &p->c[i]);
        }
    }
    if (g.sign > 0 && (g.n > 1 || g.d[0] > 1U)) {
        for (int i = 0; i <= p->deg; i++) {
            if (p->c[i].sign != 0) {
                bi_t q;
                bi_div_exact(&q, &p->c[i], &g);
                p->c[i] = q;
            }
        }
    }
}

static upoly_t up_deriv(const upoly_t *p) {
    upoly_t d;
    memset(&d, 0, sizeof(d));
    if (p->deg <= 0) return d;
    d.deg = p->deg - 1;
    for (int i = 1; i <= p->deg; i++) {
        bi_t bi; bi_from_i64(&bi, i);
        bi_mul(&d.c[i - 1], &p->c[i], &bi);
    }
    up_norm(&d);
    return d;
}

/* Negative pseudo-remainder of a mod b, scaled by positive leading factor so sign is preserved */
static upoly_t up_neg_prem(const upoly_t *a, const upoly_t *b) {
    upoly_t r = *a;
    up_norm(&r);
    if (b->c[b->deg].sign == 0) abort();
    bi_t lb = b->c[b->deg];
    bi_t abs_lb = lb; abs_lb.sign = 1;
    int s_lb = lb.sign;
    while (r.deg >= b->deg && r.c[r.deg].sign != 0) {
        int shift = r.deg - b->deg;
        bi_t lr = r.c[r.deg];
        /* Multiply r by |lb| (>0), subtract s_lb * lr * x^shift * b */
        for (int i = 0; i <= r.deg; i++) {
            bi_mul(&r.c[i], &r.c[i], &abs_lb);
        }
        bi_t factor = lr;
        if (s_lb < 0) bi_neg(&factor);
        for (int i = 0; i <= b->deg; i++) {
            bi_t sub;
            bi_mul(&sub, &factor, &b->c[i]);
            bi_sub(&r.c[i + shift], &r.c[i + shift], &sub);
        }
        up_norm(&r);
        if (r.deg == 0 && r.c[0].sign == 0) break;
    }
    for (int i = 0; i <= r.deg; i++) bi_neg(&r.c[i]);
    up_primitive(&r);
    return r;
}

static int up_eval_sign(const upoly_t *p, rat_t x) {
    /* Evaluate num(p(p_num/p_den)) * p_den^deg; since p_den > 0, sign matches p(x) */
    bi_t acc; bi_zero(&acc);
    bi_t den_pow; bi_from_i64(&den_pow, 1);
    for (int i = p->deg; i >= 0; i--) {
        bi_mul(&acc, &acc, &x.num);
        bi_t term;
        bi_mul(&term, &p->c[i], &den_pow);
        bi_add(&acc, &acc, &term);
        if (i > 0) bi_mul(&den_pow, &den_pow, &x.den);
    }
    return acc.sign;
}

static int sturm_variations(const upoly_t *seq, int len, rat_t x) {
    int prev = 0;
    int changes = 0;
    for (int i = 0; i < len; i++) {
        int s = up_eval_sign(&seq[i], x);
        if (s != 0) {
            if (prev != 0 && s != prev) changes++;
            prev = s;
        }
    }
    return changes;
}

static int sturm_count_roots(const upoly_t *p, rat_t lo, rat_t hi) {
    upoly_t seq[UP_MAX];
    seq[0] = *p;
    up_primitive(&seq[0]);
    seq[1] = up_deriv(&seq[0]);
    up_primitive(&seq[1]);
    int len = 2;
    while (seq[len - 1].deg > 0) {
        upoly_t rem = up_neg_prem(&seq[len - 2], &seq[len - 1]);
        if (rem.deg == 0 && rem.c[0].sign == 0) break;
        seq[len++] = rem;
        if (len >= UP_MAX) abort();
    }
    int v_lo = sturm_variations(seq, len, lo);
    int v_hi = sturm_variations(seq, len, hi);
    return v_lo - v_hi;
}

static void bisect_root(const upoly_t *p, rat_t *lo, rat_t *hi, int steps) {
    int s_lo = up_eval_sign(p, *lo);
    int s_hi = up_eval_sign(p, *hi);
    if (s_lo == 0 || s_hi == 0 || s_lo == s_hi) abort();
    rat_t two = rat_make(2, 1);
    for (int i = 0; i < steps; i++) {
        rat_t mid = rat_div(rat_add(*lo, *hi), two);
        int s_mid = up_eval_sign(p, mid);
        if (s_mid == 0) {
            *lo = mid;
            *hi = mid;
            return;
        }
        if (s_mid == s_lo) {
            *lo = mid;
        } else {
            *hi = mid;
        }
    }
}

/* ---------------- Beam Stationary, Split Threshold & 2-Spring Certs ---------------- */

static rat_t M_of_r_clamped(rat_t r) {
    /* M(r) = 192 * (1 + r)^2 / (1 - 5*r^2) */
    rat_t one = rat_make(1, 1);
    rat_t op = rat_add(one, r);
    rat_t num = rat_mul(rat_make(192, 1), rat_mul(op, op));
    rat_t den = rat_sub(one, rat_mul(rat_make(5, 1), rat_mul(r, r)));
    return rat_div(num, den);
}

static rat_t M_of_r_hinged(rat_t r) {
    /* M(r) = 48 * 8*(1 + r) / (3*r^3 - 12*r^2 - 2*r + 4) */
    rat_t one = rat_make(1, 1);
    rat_t num = rat_mul(rat_make(384, 1), rat_add(one, r));
    rat_t r2 = rat_mul(r, r);
    rat_t r3 = rat_mul(r2, r);
    rat_t den = rat_mul(rat_make(3, 1), r3);
    den = rat_sub(den, rat_mul(rat_make(12, 1), r2));
    den = rat_sub(den, rat_mul(rat_make(2, 1), r));
    den = rat_add(den, rat_make(4, 1));
    return rat_div(num, den);
}

static rat_t H_cl_rat(rat_t u, rat_t v) {
    if (rat_cmp(u, v) > 0) { rat_t t = u; u = v; v = t; }
    rat_t one = rat_make(1, 1);
    rat_t opu = rat_add(one, u);
    rat_t omv = rat_sub(one, v);
    rat_t mid = rat_add(one, rat_mul(rat_make(2, 1), v));
    mid = rat_sub(mid, rat_mul(rat_make(2, 1), u));
    mid = rat_sub(mid, rat_mul(u, v));
    return rat_mul(rat_mul(opu, opu), rat_mul(rat_mul(omv, omv), mid));
}

static rat_t H_hi_rat(rat_t u, rat_t v) {
    if (rat_cmp(u, v) > 0) { rat_t t = u; u = v; v = t; }
    rat_t one = rat_make(1, 1);
    rat_t opu = rat_add(one, u);
    rat_t omv = rat_sub(one, v);
    rat_t mid = rat_sub(rat_add(one, v), u);
    rat_t sq = rat_div(rat_add(rat_mul(u, u), rat_mul(v, v)), rat_make(2, 1));
    mid = rat_sub(mid, sq);
    return rat_mul(opu, rat_mul(omv, mid));
}

/* Build exact univariate polynomial for M(r) = M_target stationary equation */
static void make_stationary_poly(int is_clamped, rat_t M, upoly_t *out) {
    memset(out, 0, sizeof(*out));
    if (is_clamped) {
        /* 192*(1+r)^2 = M*(1 - 5*r^2) => (5*M + 192)*r^2 + 384*r + (192 - M) = 0 */
        rat_t c2 = rat_add(rat_mul(rat_make(5, 1), M), rat_make(192, 1));
        rat_t c1 = rat_make(384, 1);
        rat_t c0 = rat_sub(rat_make(192, 1), M);
        bi_t lcm = M.den;
        out->deg = 2;
        bi_t t;
        bi_mul(&t, &c0.num, &lcm); bi_div_exact(&out->c[0], &t, &c0.den);
        bi_mul(&t, &c1.num, &lcm); bi_div_exact(&out->c[1], &t, &c1.den);
        bi_mul(&t, &c2.num, &lcm); bi_div_exact(&out->c[2], &t, &c2.den);
    } else {
        /* 384*(1+r) = M*(3*r^3 - 12*r^2 - 2*r + 4) => 3*M*r^3 - 12*M*r^2 - (2*M + 384)*r + (4*M - 384) = 0 */
        rat_t c3 = rat_mul(rat_make(3, 1), M);
        rat_t c2 = rat_mul(rat_make(-12, 1), M);
        rat_t c1 = rat_sub(rat_mul(rat_make(-2, 1), M), rat_make(384, 1));
        rat_t c0 = rat_sub(rat_mul(rat_make(4, 1), M), rat_make(384, 1));
        bi_t lcm = M.den;
        out->deg = 3;
        bi_t t;
        bi_mul(&t, &c0.num, &lcm); bi_div_exact(&out->c[0], &t, &c0.den);
        bi_mul(&t, &c1.num, &lcm); bi_div_exact(&out->c[1], &t, &c1.den);
        bi_mul(&t, &c2.num, &lcm); bi_div_exact(&out->c[2], &t, &c2.den);
        bi_mul(&t, &c3.num, &lcm); bi_div_exact(&out->c[3], &t, &c3.den);
    }
    up_primitive(out);
}

/*
 * Build exact univariate rational polynomial for K_{mu_a}(x, x) on [0, a] or [a, 1],
 * returned as array of 7 rationals c[0..6] (sum c[k] * x^k).
 */
typedef struct {
    int deg;
    rat_t c[7];
} rpoly_t;

static rpoly_t rp_zero(void) {
    rpoly_t p; p.deg = 0;
    for (int i = 0; i < 7; i++) p.c[i] = rat_make(0, 1);
    return p;
}

static rpoly_t rp_add(rpoly_t a, rpoly_t b) {
    rpoly_t r = rp_zero();
    r.deg = (a.deg > b.deg) ? a.deg : b.deg;
    for (int i = 0; i <= r.deg; i++) r.c[i] = rat_add(a.c[i], b.c[i]);
    while (r.deg > 0 && r.c[r.deg].num.sign == 0) r.deg--;
    return r;
}

static rpoly_t rp_sub(rpoly_t a, rpoly_t b) {
    rpoly_t r = rp_zero();
    r.deg = (a.deg > b.deg) ? a.deg : b.deg;
    for (int i = 0; i <= r.deg; i++) r.c[i] = rat_sub(a.c[i], b.c[i]);
    while (r.deg > 0 && r.c[r.deg].num.sign == 0) r.deg--;
    return r;
}

static rpoly_t rp_mul(rpoly_t a, rpoly_t b) {
    rpoly_t r = rp_zero();
    if (a.deg + b.deg >= 7) abort();
    r.deg = a.deg + b.deg;
    for (int i = 0; i <= a.deg; i++) {
        for (int j = 0; j <= b.deg; j++) {
            r.c[i + j] = rat_add(r.c[i + j], rat_mul(a.c[i], b.c[j]));
        }
    }
    while (r.deg > 0 && r.c[r.deg].num.sign == 0) r.deg--;
    return r;
}

static rpoly_t rp_scale(rpoly_t a, rat_t s) {
    rpoly_t r = rp_zero();
    r.deg = a.deg;
    for (int i = 0; i <= a.deg; i++) r.c[i] = rat_mul(a.c[i], s);
    while (r.deg > 0 && r.c[r.deg].num.sign == 0) r.deg--;
    return r;
}

static rpoly_t rp_H_at(int is_clamped, rat_t fixed_u, int fixed_is_lower) {
    /* Return H(fixed_u, x) if fixed_is_lower else H(x, fixed_u) as rpoly in x */
    rpoly_t one = rp_zero(); one.c[0] = rat_make(1, 1);
    rpoly_t px = rp_zero(); px.deg = 1; px.c[1] = rat_make(1, 1);
    rpoly_t u_poly = rp_zero(); u_poly.c[0] = fixed_u;
    rpoly_t pu = fixed_is_lower ? u_poly : px;
    rpoly_t pv = fixed_is_lower ? px : u_poly;
    rpoly_t opu = rp_add(one, pu);
    rpoly_t omv = rp_sub(one, pv);
    if (is_clamped) {
        rpoly_t mid = rp_add(one, rp_scale(pv, rat_make(2, 1)));
        mid = rp_sub(mid, rp_scale(pu, rat_make(2, 1)));
        mid = rp_sub(mid, rp_mul(pu, pv));
        return rp_mul(rp_mul(opu, opu), rp_mul(rp_mul(omv, omv), mid));
    } else {
        rpoly_t mid = rp_sub(rp_add(one, pv), pu);
        rpoly_t sq = rp_scale(rp_add(rp_mul(pu, pu), rp_mul(pv, pv)), rat_make(1, 2));
        mid = rp_sub(mid, sq);
        return rp_mul(opu, rp_mul(omv, mid));
    }
}

static rpoly_t rp_H_diag(int is_clamped) {
    rpoly_t one = rp_zero(); one.c[0] = rat_make(1, 1);
    rpoly_t px = rp_zero(); px.deg = 1; px.c[1] = rat_make(1, 1);
    rpoly_t x2 = rp_mul(px, px);
    rpoly_t omx2 = rp_sub(one, x2);
    if (is_clamped) {
        return rp_mul(omx2, rp_mul(omx2, omx2));
    } else {
        return rp_mul(omx2, omx2);
    }
}

static rpoly_t build_K2spr_diag(int is_clamped, rat_t M, rat_t a, int regime_outer) {
    /* For x in [0, a] (regime_outer=0): -a <= x <= a
     * For x in [a, 1] (regime_outer=1): -a <= a <= x */
    rat_t b = rat_make(is_clamped ? 192 : 48, 1);
    rat_t m = rat_div(M, b);
    rat_t m2 = rat_div(m, rat_make(2, 1));
    rat_t Haa = is_clamped ? H_cl_rat(a, a) : H_hi_rat(a, a);
    rat_t ma = a; bi_neg(&ma.num);
    rat_t Ham = is_clamped ? H_cl_rat(ma, a) : H_hi_rat(ma, a);
    rat_t sp = rat_add(Haa, Ham);
    rat_t sm = rat_sub(Haa, Ham);
    rat_t one = rat_make(1, 1);
    rat_t cp = rat_div(m2, rat_add(one, rat_mul(m2, sp)));
    rat_t cm = rat_div(m2, rat_add(one, rat_mul(m2, sm)));

    rpoly_t Hxa = rp_H_at(is_clamped, a, regime_outer); /* a <= x if outer, x <= a if inner */
    rpoly_t Hxm = rp_H_at(is_clamped, ma, 1);           /* -a <= x always on [0, 1] */
    rpoly_t vp = rp_add(Hxa, Hxm);
    rpoly_t vm = rp_sub(Hxa, Hxm);
    rpoly_t corr = rp_add(rp_scale(rp_mul(vp, vp), cp), rp_scale(rp_mul(vm, vm), cm));
    corr = rp_scale(corr, rat_make(1, 2));
    return rp_sub(rp_H_diag(is_clamped), corr);
}

static rat_t rp_eval(const rpoly_t *p, rat_t x) {
    rat_t acc = rat_make(0, 1);
    for (int i = p->deg; i >= 0; i--) {
        acc = rat_add(rat_mul(acc, x), p->c[i]);
    }
    return acc;
}

static rpoly_t rp_deriv(const rpoly_t *p) {
    rpoly_t d = rp_zero();
    if (p->deg <= 0) return d;
    d.deg = p->deg - 1;
    for (int i = 1; i <= p->deg; i++) {
        d.c[i - 1] = rat_mul(p->c[i], rat_make(i, 1));
    }
    while (d.deg > 0 && d.c[d.deg].num.sign == 0) d.deg--;
    return d;
}

/* Exact rational Taylor upper bound on [lo, hi] for p(x):
 * |p(x) - p(mid)| <= sum_{k=1..deg} |p^(k)(mid)| / k! * ((hi-lo)/2)^k */
static rat_t rp_upper_bound_interval(const rpoly_t *p, rat_t lo, rat_t hi) {
    rat_t two = rat_make(2, 1);
    rat_t mid = rat_div(rat_add(lo, hi), two);
    rat_t rad = rat_div(rat_sub(hi, lo), two);
    rat_t ub = rp_eval(p, mid);
    rpoly_t d = *p;
    rat_t rad_pow = rat_make(1, 1);
    int64_t fact = 1;
    for (int k = 1; k <= p->deg; k++) {
        d = rp_deriv(&d);
        fact *= k;
        rad_pow = rat_mul(rad_pow, rad);
        rat_t val = rp_eval(&d, mid);
        if (val.num.sign < 0) bi_neg(&val.num);
        rat_t term = rat_div(rat_mul(val, rad_pow), rat_make(fact, 1));
        ub = rat_add(ub, term);
    }
    return ub;
}

static int prove_global_max_lt(const rpoly_t *p, rat_t lo, rat_t hi, rat_t limit, int depth) {
    rat_t ub = rp_upper_bound_interval(p, lo, hi);
    if (rat_cmp(ub, limit) < 0) return 1;
    if (depth >= 40) return 0;
    rat_t two = rat_make(2, 1);
    rat_t mid = rat_div(rat_add(lo, hi), two);
    return prove_global_max_lt(p, lo, mid, limit, depth + 1) &&
           prove_global_max_lt(p, mid, hi, limit, depth + 1);
}

static int prove_central_bounds(int is_clamped, rat_t M, rat_t *S0_lo, rat_t *S0_hi) {
    upoly_t stat;
    make_stationary_poly(is_clamped, M, &stat);
    rat_t lo = rat_make(0, 1);
    rat_t hi = is_clamped ? rat_make(44, 100) : rat_make(53, 100);
    if (sturm_count_roots(&stat, lo, hi) != 1) return 0;
    bisect_root(&stat, &lo, &hi, 45);
    /* D(r) is stationary at r_0 in [lo, hi]; compute upper/lower bound on D(r_0) via Taylor from D(mid) */
    rat_t b = rat_make(is_clamped ? 192 : 48, 1);
    rat_t c = rat_div(M, rat_add(b, M));
    /* Build D(r) as rpoly of degree 6 */
    rpoly_t one = rp_zero(); one.c[0] = rat_make(1, 1);
    rpoly_t px = rp_zero(); px.deg = 1; px.c[1] = rat_make(1, 1);
    rpoly_t h = is_clamped
        ? rp_mul(rp_mul(rp_sub(one, px), rp_sub(one, px)), rp_add(one, rp_scale(px, rat_make(2, 1))))
        : rp_mul(rp_sub(one, px), rp_sub(rp_add(one, px), rp_scale(rp_mul(px, px), rat_make(1, 2))));
    rpoly_t D = rp_sub(rp_H_diag(is_clamped), rp_scale(rp_mul(h, h), c));
    rat_t mid = rat_div(rat_add(lo, hi), rat_make(2, 1));
    rat_t val_mid = rp_eval(&D, mid);
    /* Conservative Taylor error on [lo, hi] */
    rat_t ub = rp_upper_bound_interval(&D, lo, hi);
    rat_t err = rat_sub(ub, val_mid);
    /* Notice D(r_0) >= max(D(lo), D(hi), D(mid)) since r_0 is local max, and D(r_0) <= ub */
    rat_t val_lo = rp_eval(&D, lo);
    rat_t val_hi = rp_eval(&D, hi);
    *S0_lo = (rat_cmp(val_lo, val_hi) > 0) ? val_lo : val_hi;
    if (rat_cmp(val_mid, *S0_lo) > 0) *S0_lo = val_mid;
    *S0_hi = rat_add(val_mid, err);
    return 1;
}

/* ---------------- Main Derivation & Verification ---------------- */

static int run_certifier(int sabotage_mode) {
    int ok = 1;

    /* 1. Derive Clamped and Hinged certificates directly from H(u,v) */
    poly2_t one = p2_const(1);
    poly2_t pr = p2_r();
    poly2_t py = p2_y();

    /* --- CLAMPED --- */
    {
        /* H_cl(r, y) = (1+r)^2 (1-y)^2 (1 + 2y - 2r - ry) */
        poly2_t opr; p2_add(&opr, &one, &pr);
        poly2_t omy; p2_sub(&omy, &one, &py);
        poly2_t mid = one;
        poly2_t t;
        p2_scale_i64(&t, &py, 2); p2_add(&mid, &mid, &t);
        p2_scale_i64(&t, &pr, 2); p2_sub(&mid, &mid, &t);
        p2_mul(&t, &pr, &py); p2_sub(&mid, &mid, &t);

        poly2_t opr2, omy2, Hry;
        p2_mul(&opr2, &opr, &opr);
        p2_mul(&omy2, &omy, &omy);
        p2_mul(&Hry, &opr2, &omy2);
        p2_mul(&Hry, &Hry, &mid);

        /* H_cl(y, r) and H_cl(-r, y) */
        poly2_t Hyr, Hnry;
        p2_swap_ry(&Hyr, &Hry);
        p2_neg_r(&Hnry, &Hry);

        /* h_cl(y) = H_cl(0, y) = H_cl(r=0, y) */
        poly2_t h_y; p2_zero(&h_y);
        for (int iy = 0; iy < MAX_Y; iy++) h_y.c[iy][0] = Hry.c[iy][0];

        /* 2 * c_cl(r) * f_cl(r) = (1+r)^2 * (1-r) */
        poly2_t omr; p2_sub(&omr, &one, &pr);
        poly2_t cf2; p2_mul(&cf2, &opr2, &omr);
        poly2_t cf2_hy; p2_mul(&cf2_hy, &cf2, &h_y);

        /* 2*K_in, 2*K_out, 2*K_neg */
        poly2_t K2_in, K2_out, K2_neg;
        p2_scale_i64(&K2_in, &Hyr, 2); p2_sub(&K2_in, &K2_in, &cf2_hy);
        p2_scale_i64(&K2_out, &Hry, 2); p2_sub(&K2_out, &K2_out, &cf2_hy);
        p2_scale_i64(&K2_neg, &Hnry, 2); p2_sub(&K2_neg, &K2_neg, &cf2_hy);

        /* 8*F_in = (2*K_in)^2 + (2*K_neg)^2; 8*F_out = (2*K_out)^2 + (2*K_neg)^2 */
        poly2_t s1, s2, F8_in, F8_out;
        p2_mul(&s1, &K2_in, &K2_in);
        p2_mul(&s2, &K2_neg, &K2_neg);
        p2_add(&F8_in, &s1, &s2);
        p2_mul(&s1, &K2_out, &K2_out);
        p2_add(&F8_out, &s1, &s2);

        /* Verify y^1 coefficient of F8_in is zero */
        for (int ir = 0; ir < MAX_R; ir++) {
            if (F8_in.c[1][ir].sign != 0) ok = 0;
        }
        poly2_t F8_0; p2_at_y0(&F8_0, &F8_in);
        poly2_t diff_in, diff_out;
        p2_sub(&diff_in, &F8_0, &F8_in);
        p2_sub(&diff_out, &F8_0, &F8_out);

        /* Verify y^2 coeff of (F8_0 - F8_in) equals -12*(1-r)^2*P_cl(r) */
        upoly_t P_cl = {4, { {0}, {0} }};
        bi_from_i64(&P_cl.c[0], -1);
        bi_from_i64(&P_cl.c[1], 4);
        bi_from_i64(&P_cl.c[2], 12);
        bi_from_i64(&P_cl.c[3], -32);
        bi_from_i64(&P_cl.c[4], 1);
        poly2_t P_cl_2d; p2_zero(&P_cl_2d);
        for (int ir = 0; ir <= 4; ir++) P_cl_2d.c[0][ir] = P_cl.c[ir];
        poly2_t omr2; p2_mul(&omr2, &omr, &omr);
        poly2_t expect_y2; p2_mul(&expect_y2, &omr2, &P_cl_2d);
        p2_scale_i64(&expect_y2, &expect_y2, -12);
        for (int ir = 0; ir < MAX_R; ir++) {
            if (bi_cmp(&diff_in.c[2][ir], &expect_y2.c[0][ir]) != 0) ok = 0;
        }

        /* Extract 8*J_cl = (F8_0 - F8_in - y^2*coeff) / y^3 (since F8_in = 8 * F_cl_in) */
        poly2_t J8; p2_zero(&J8);
        for (int iy = 3; iy < MAX_Y; iy++) {
            for (int ir = 0; ir < MAX_R; ir++) {
                J8.c[iy - 3][ir] = diff_in.c[iy][ir];
            }
        }
        int64_t R_cl_num = (sabotage_mode == 1) ? 1 : 39;
        int64_t R_cl_den = (sabotage_mode == 1) ? 4 : 200;
        if (!check_mobius_positivity(&J8, 0, 3, 9, R_cl_num, R_cl_den, "J_clamped (0<=y<=r)")) ok = 0;
        if (!check_mobius_positivity(&diff_out, 1, 6, 12, R_cl_num, R_cl_den, "F0-Bout_cl (r<=y<=1)")) ok = 0;

        /* Sturm isolation on P_cl */
        if (sabotage_mode == 2) bi_from_i64(&P_cl.c[0], 1); /* mutant: flip constant term */
        int n1 = sturm_count_roots(&P_cl, rat_make(0, 1), rat_make(39, 200));
        int n2 = sturm_count_roots(&P_cl, rat_make(39, 200), rat_make(1, 2));
        printf("[sturm] P_cl roots in (0, 39/200)=%d, in (39/200, 1/2)=%d\n", n1, n2);
        if (n1 != 1 || n2 != 0) ok = 0;

        if (n1 == 1) {
            rat_t r_lo = rat_make(0, 1), r_hi = rat_make(39, 200);
            bisect_root(&P_cl, &r_lo, &r_hi, 55);
            rat_t M_lo = M_of_r_clamped(r_lo);
            rat_t M_hi = M_of_r_clamped(r_hi);
            if (sabotage_mode == 3) M_hi = rat_make(339, 1); /* mutant: wrong threshold bracket */
            rat_t r_dec_lo, r_dec_hi, M_dec_lo, M_dec_hi;
            printf("[root] clamped r_* in ["); rat_print_dec_round(r_lo, 14, 0, &r_dec_lo); printf(", "); rat_print_dec_round(r_hi, 14, 1, &r_dec_hi); printf("]\n");
            printf("[root] clamped M_split in ["); rat_print_dec_round(M_lo, 12, 0, &M_dec_lo); printf(", "); rat_print_dec_round(M_hi, 12, 1, &M_dec_hi); printf("]\n");
            if (rat_cmp(r_dec_lo, r_lo) > 0 || rat_cmp(r_hi, r_dec_hi) > 0 ||
                rat_cmp(M_dec_lo, M_lo) > 0 || rat_cmp(M_hi, M_dec_hi) > 0) ok = 0;
            if (rat_cmp(M_lo, rat_make(338418787522LL, 1000000000LL)) <= 0 ||
                rat_cmp(M_hi, rat_make(338418787523LL, 1000000000LL)) >= 0) ok = 0;
        }
    }

    /* --- HINGED --- */
    {
        /* 2*H_hi(r, y) = (1+r)(1-y)(2 + 2y - 2r - r^2 - y^2) */
        poly2_t opr; p2_add(&opr, &one, &pr);
        poly2_t omy; p2_sub(&omy, &one, &py);
        poly2_t mid = p2_const(2);
        poly2_t t;
        p2_scale_i64(&t, &py, 2); p2_add(&mid, &mid, &t);
        p2_scale_i64(&t, &pr, 2); p2_sub(&mid, &mid, &t);
        p2_mul(&t, &pr, &pr); p2_sub(&mid, &mid, &t);
        p2_mul(&t, &py, &py); p2_sub(&mid, &mid, &t);

        poly2_t H2ry;
        p2_mul(&H2ry, &opr, &omy);
        p2_mul(&H2ry, &H2ry, &mid);

        poly2_t H2yr, H2nry;
        p2_swap_ry(&H2yr, &H2ry);
        p2_neg_r(&H2nry, &H2ry);

        /* 2*h_hi(y) */
        poly2_t h2_y; p2_zero(&h2_y);
        for (int iy = 0; iy < MAX_Y; iy++) h2_y.c[iy][0] = H2ry.c[iy][0];

        /* 6*(2-r) * K_in = 3*(2-r)*(2*H_in) - 4*(1+r)(1-r)*(2*h_y) */
        poly2_t two_mr = p2_const(2); p2_sub(&two_mr, &two_mr, &pr);
        poly2_t three_2mr; p2_scale_i64(&three_2mr, &two_mr, 3);
        poly2_t omr; p2_sub(&omr, &one, &pr);
        poly2_t cf_num; p2_mul(&cf_num, &opr, &omr);
        p2_scale_i64(&cf_num, &cf_num, 4);
        poly2_t cf_hy; p2_mul(&cf_hy, &cf_num, &h2_y);

        poly2_t K_in, K_out, K_neg;
        p2_mul(&K_in, &three_2mr, &H2yr); p2_sub(&K_in, &K_in, &cf_hy);
        p2_mul(&K_out, &three_2mr, &H2ry); p2_sub(&K_out, &K_out, &cf_hy);
        p2_mul(&K_neg, &three_2mr, &H2nry); p2_sub(&K_neg, &K_neg, &cf_hy);

        /* 72*(2-r)^2 * F = K^2 + K_neg^2 */
        poly2_t s1, s2, F_in, F_out;
        p2_mul(&s1, &K_in, &K_in);
        p2_mul(&s2, &K_neg, &K_neg);
        p2_add(&F_in, &s1, &s2);
        p2_mul(&s1, &K_out, &K_out);
        p2_add(&F_out, &s1, &s2);

        for (int ir = 0; ir < MAX_R; ir++) {
            if (F_in.c[1][ir].sign != 0) ok = 0;
        }
        poly2_t F_0; p2_at_y0(&F_0, &F_in);
        poly2_t diff_in, diff_out;
        p2_sub(&diff_in, &F_0, &F_in);
        p2_sub(&diff_out, &F_0, &F_out);

        /* Verify y^2 coeff of diff_in equals -6*(1-r)^2*P_hi(r) */
        upoly_t P_hi = {6, { {0} }};
        bi_from_i64(&P_hi.c[0], -16);
        bi_from_i64(&P_hi.c[1], 64);
        bi_from_i64(&P_hi.c[2], 68);
        bi_from_i64(&P_hi.c[3], -276);
        bi_from_i64(&P_hi.c[4], 114);
        bi_from_i64(&P_hi.c[5], -24);
        bi_from_i64(&P_hi.c[6], 3);
        poly2_t P_hi_2d; p2_zero(&P_hi_2d);
        for (int ir = 0; ir <= 6; ir++) P_hi_2d.c[0][ir] = P_hi.c[ir];
        poly2_t omr2; p2_mul(&omr2, &omr, &omr);
        poly2_t expect_y2; p2_mul(&expect_y2, &omr2, &P_hi_2d);
        p2_scale_i64(&expect_y2, &expect_y2, -6);
        for (int ir = 0; ir < MAX_R; ir++) {
            if (bi_cmp(&diff_in.c[2][ir], &expect_y2.c[0][ir]) != 0) ok = 0;
        }

        poly2_t J_hi; p2_zero(&J_hi);
        for (int iy = 3; iy < MAX_Y; iy++) {
            for (int ir = 0; ir < MAX_R; ir++) {
                J_hi.c[iy - 3][ir] = diff_in.c[iy][ir];
            }
        }
        int64_t R_hi_num = 61;
        int64_t R_hi_den = 250;
        if (!check_mobius_positivity(&J_hi, 0, 3, 7, R_hi_num, R_hi_den, "J_hinged (0<=y<=r)")) ok = 0;
        if (!check_mobius_positivity(&diff_out, 1, 6, 10, R_hi_num, R_hi_den, "F0-Bout_hi (r<=y<=1)")) ok = 0;

        int n1 = sturm_count_roots(&P_hi, rat_make(0, 1), rat_make(61, 250));
        int n2 = sturm_count_roots(&P_hi, rat_make(61, 250), rat_make(3, 5));
        printf("[sturm] P_hi roots in (0, 61/250)=%d, in (61/250, 3/5)=%d\n", n1, n2);
        if (n1 != 1 || n2 != 0) ok = 0;

        if (n1 == 1) {
            rat_t r_lo = rat_make(0, 1), r_hi = rat_make(61, 250);
            bisect_root(&P_hi, &r_lo, &r_hi, 55);
            rat_t M_lo = M_of_r_hinged(r_lo);
            rat_t M_hi = M_of_r_hinged(r_hi);
            rat_t r_dec_lo, r_dec_hi, M_dec_lo, M_dec_hi;
            printf("[root] hinged  r_* in ["); rat_print_dec_round(r_lo, 14, 0, &r_dec_lo); printf(", "); rat_print_dec_round(r_hi, 14, 1, &r_dec_hi); printf("]\n");
            printf("[root] hinged  M_split in ["); rat_print_dec_round(M_lo, 12, 0, &M_dec_lo); printf(", "); rat_print_dec_round(M_hi, 12, 1, &M_dec_hi); printf("]\n");
            if (rat_cmp(r_dec_lo, r_lo) > 0 || rat_cmp(r_hi, r_dec_hi) > 0 ||
                rat_cmp(M_dec_lo, M_lo) > 0 || rat_cmp(M_hi, M_dec_hi) > 0) ok = 0;
            if (rat_cmp(M_lo, rat_make(167726622327LL, 1000000000LL)) <= 0 ||
                rat_cmp(M_hi, rat_make(167726622328LL, 1000000000LL)) >= 0) ok = 0;
        }
    }

    /* 2. Certify M_load = 192 (clamped) and M_load = 96 (hinged) across full (0, 1) */
    {
        /* At M = M_load, D'(r) = 0 has zero roots in (0, 1), proved via exact Sturm counts
         * on make_stationary_poly over (0, 1) for M = 192 (clamped) and M = 96 (hinged). */
        upoly_t stat_192, stat_96;
        make_stationary_poly(1, rat_make(192, 1), &stat_192);
        make_stationary_poly(0, rat_make(96, 1), &stat_96);
        int roots_192 = sturm_count_roots(&stat_192, rat_make(0, 1), rat_make(1, 1));
        int roots_96 = sturm_count_roots(&stat_96, rat_make(0, 1), rat_make(1, 1));
        printf("[load] M_load=192 clamped roots in (0, 1)=%d; M_load=96 hinged roots in (0, 1)=%d\n",
               roots_192, roots_96);
        if (roots_192 != 0 || roots_96 != 0) ok = 0;
    }

    /* 3. Exact rational counterexamples at M = 195, 339.5 (clamped) and M = 97, 168.5 (hinged) */
    struct {
        int is_clamped;
        int expect_split;
        int64_t M_num, M_den;
        int64_t a_num, a_den;
        const char *tag;
    } cex[] = {
        {1, 0, 195, 1, 1, 100,  "clamped M=195 (load split, central optimal)"},
        {1, (sabotage_mode == 4) ? 0 : 1, 679, 2, 1, 1000, "clamped M=339.5 (above M_split, 2-spring wins)"},
        {0, 0, 97,  1, 1, 100,  "hinged M=97 (load split, central optimal)"},
        {0, 1, 337, 2, 1, 1000, "hinged M=168.5 (above M_split, 2-spring wins)"},
    };

    for (int i = 0; i < 4; i++) {
        rat_t M = rat_make(cex[i].M_num, cex[i].M_den);
        rat_t a = rat_make(cex[i].a_num, cex[i].a_den);
        rat_t S0_lo, S0_hi;
        if (!prove_central_bounds(cex[i].is_clamped, M, &S0_lo, &S0_hi)) { ok = 0; continue; }
        rat_t b = rat_make(cex[i].is_clamped ? 192 : 48, 1);
        rat_t S_mid = rat_div(b, rat_add(b, M)); /* b * (1/(b+M)) */
        if (rat_cmp(S0_lo, S_mid) <= 0) {
            printf("[cex] FAIL load did not split for %s\n", cex[i].tag);
            ok = 0;
        }
        rpoly_t K_in = build_K2spr_diag(cex[i].is_clamped, M, a, 0);
        rpoly_t K_out = build_K2spr_diag(cex[i].is_clamped, M, a, 1);
        if (!cex[i].expect_split) {
            /* Certify that two-spring peak exceeds S0_hi (central still beats a=1/100) */
            rat_t v0 = rp_eval(&K_in, rat_make(0, 1));
            int increased = (rat_cmp(v0, S0_hi) > 0);
            printf("[cex] %-46s D_central_lo=", cex[i].tag);
            rat_print_dec_round(S0_lo, 10, 0, NULL);
            printf(" > b/(b+M), K_2spr(0)=");
            rat_print_dec_round(v0, 10, 0, NULL);
            printf(" -> %s\n", increased ? "PASS (central wins)" : "FAIL");
            if (!increased) ok = 0;
        } else {
            /* Prove globally on [0, a] and [a, 1] that K_2spr(x, x) < S0_lo */
            int p_in = prove_global_max_lt(&K_in, rat_make(0, 1), a, S0_lo, 0);
            int p_out = prove_global_max_lt(&K_out, a, rat_make(1, 1), S0_lo, 0);
            printf("[cex] %-46s global_2spr_lt_central: [0,a]=%d [a,1]=%d -> %s\n",
                   cex[i].tag, p_in, p_out, (p_in && p_out) ? "PASS (2-spring strictly lowers S4)" : "FAIL");
            if (!p_in || !p_out) ok = 0;
        }
    }

    printf("SUMMARY: %s (sabotage=%d)\n", ok ? "ALL PASS" : "FAILED", sabotage_mode);
    return ok ? 0 : 1;
}

int main(int argc, char **argv) {
    int sabotage = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--sabotage") == 0 && i + 1 < argc) {
            sabotage = atoi(argv[++i]);
        } else if (strcmp(argv[i], "--selftest") == 0) {
            /* Run clean control and 4 failing mutants */
            if (run_certifier(0) != 0) {
                printf("SELFTEST FAIL: clean control failed\n");
                return 1;
            }
            for (int m = 1; m <= 4; m++) {
                if (run_certifier(m) == 0) {
                    printf("SELFTEST FAIL: sabotage mutant %d unexpectedly passed\n", m);
                    return 1;
                }
            }
            printf("SELFTEST PASS: control passed, all 4 sabotage mutants rejected\n");
            return 0;
        }
    }
    return run_certifier(sabotage);
}
