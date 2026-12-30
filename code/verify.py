"""Pure-Python (SymPy + mpmath, no scipy) verification of beam Green minimax split thresholds."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import mpmath as mp
import sympy as s
from common import check, finish


def H_cl_mp(u, v):
    if u > v:
        u, v = v, u
    return (1 + u) ** 2 * (1 - v) ** 2 * (1 + 2 * v - 2 * u - u * v)


def H_hi_mp(u, v):
    if u > v:
        u, v = v, u
    return (1 + u) * (1 - v) * (1 + v - u - (u ** 2 + v ** 2) / 2)


def solve_central_S4(H, b, M):
    """Return (S4, r_peak) on [-1, 1] for single central spring mu_0 = M delta_{1/2}."""
    m = mp.mpf(M) / b
    c = m / (1 + m)

    def diag(x):
        return H(x, x) - c * H(0, x) ** 2

    xs = [mp.mpf(k) / 1000 for k in range(1001)]
    idx = max(range(len(xs)), key=lambda i: diag(xs[i]))
    lo = xs[max(0, idx - 2)]
    hi = xs[min(1000, idx + 2)]
    for _ in range(90):
        m1 = lo + (hi - lo) / 3
        m2 = hi - (hi - lo) / 3
        if diag(m1) < diag(m2):
            lo = m1
        else:
            hi = m2
    r_pk = (lo + hi) / 2
    return diag(r_pk) / b, r_pk


def solve_2spring_S4(H, b, M, a):
    """Return (S4, r_peak) for symmetric two-spring (M/2)(delta_{-a} + delta_{+a}) in [-1, 1]."""
    m = mp.mpf(M) / b
    sp = H(a, a) + H(a, -a)
    sm = H(a, a) - H(a, -a)
    cp = (m / 2) / (1 + (m / 2) * sp)
    cm = (m / 2) / (1 + (m / 2) * sm)

    def diag(x):
        vp = H(x, a) + H(x, -a)
        vm = H(x, a) - H(x, -a)
        return H(x, x) - mp.mpf("0.5") * (cp * vp ** 2 + cm * vm ** 2)

    xs = [mp.mpf(k) / 1000 for k in range(1001)]
    idx = max(range(len(xs)), key=lambda i: diag(xs[i]))
    lo = xs[max(0, idx - 2)]
    hi = xs[min(1000, idx + 2)]
    for _ in range(90):
        m1 = lo + (hi - lo) / 3
        m2 = hi - (hi - lo) / 3
        if diag(m1) < diag(m2):
            lo = m1
        else:
            hi = m2
    r_pk = (lo + hi) / 2
    val = max(diag(r_pk), diag(mp.mpf(0)), diag(a))
    return val / b, r_pk


def uniform_winkler_Gxx(bc, M, x0):
    """Exact G_{V=M}(x0, x0) on [0, 1] by solving the 4th-order jump BVP u'''' + M u = delta(x - x0)."""
    if M == 0:
        u = 2 * x0 - 1
        return (H_cl_mp(u, u) / 192) if bc == "clamped" else (H_hi_mp(u, u) / 48)
    k = (mp.mpf(M) / 4) ** mp.mpf("0.25")
    # Fundamental basis of u'''' + 4 k^4 u = 0:
    # phi0(t)=cosh(kt)cos(kt), phi1(t)=cosh(kt)sin(kt), phi2(t)=sinh(kt)cos(kt), phi3(t)=sinh(kt)sin(kt)
    def basis(t):
        kt = k * t
        ch, sh = mp.cosh(kt), mp.sinh(kt)
        cs, sn = mp.cos(kt), mp.sin(kt)
        f0 = ch * cs
        f1 = ch * sn
        f2 = sh * cs
        f3 = sh * sn
        d1 = [
            k * (sh * cs - ch * sn),
            k * (sh * sn + ch * cs),
            k * (ch * cs - sh * sn),
            k * (ch * sn + sh * cs),
        ]
        d2 = [
            -2 * k ** 2 * sh * sn,
            2 * k ** 2 * sh * cs,
            -2 * k ** 2 * ch * sn,
            2 * k ** 2 * ch * cs,
        ]
        d3 = [
            -2 * k ** 3 * (ch * sn + sh * cs),
            2 * k ** 3 * (ch * cs - sh * sn),
            -2 * k ** 3 * (sh * sn + ch * cs),
            2 * k ** 3 * (sh * cs - ch * sn),
        ]
        return [f0, f1, f2, f3], d1, d2, d3

    # Left segment [0, x0] uses u_L(x) = a1 * B_L1(x) + a2 * B_L2(x) satisfying BC at 0:
    # clamped: phi2(x), phi3(x) vanish with first deriv? Wait: at t=0:
    # f = [1, 0, 0, 0], d1 = [0, k, k, 0], d2 = [0, 0, 0, 2k^2], d3 = [0, 2k^3, -2k^3, 0]
    # Clamped BC u(0)=u'(0)=0: spanned by phi1 - phi2 and phi3!
    # Hinged BC u(0)=u''(0)=0: spanned by phi1 and phi2!
    def bc_pair(t):
        f, d1, d2, d3 = basis(t)
        if bc == "clamped":
            # w1 = f1 - f2, w2 = f3
            return (
                [f[1] - f[2], f[3]],
                [d1[1] - d1[2], d1[3]],
                [d2[1] - d2[2], d2[3]],
                [d3[1] - d3[2], d3[3]],
            )
        else:
            # w1 = f1, w2 = f2
            return (
                [f[1], f[2]],
                [d1[1], d1[2]],
                [d2[1], d2[2]],
                [d3[1], d3[2]],
            )

    L0, L1, L2, L3 = bc_pair(x0)
    R0, R1, R2, R3 = bc_pair(1 - x0)
    # Right segment v(1-x) = b1*R_1(1-x) + b2*R_2(1-x): odd derivatives negate wrt x
    A = mp.matrix([
        [L0[0], L0[1], -R0[0], -R0[1]],
        [L1[0], L1[1],  R1[0],  R1[1]],
        [L2[0], L2[1], -R2[0], -R2[1]],
        [L3[0], L3[1],  R3[0],  R3[1]],
    ])
    # Jump condition: u_R'''(x0) - u_L'''(x0) = 1 => -L3 + R3_x = 1 => (-R3_t) - L3 = 1 => L3 + R3_t = -1
    rhs = mp.matrix([0, 0, 0, -1])
    sol = mp.lu_solve(A, rhs)
    return sol[0] * L0[0] + sol[1] * L0[1]


def main():
    mp.mp.dps = 55

    # 1. Exact SymPy polynomial positivity certificates
    r, y, z, u = s.symbols("r y z u")
    roots_50 = {}
    M_splits_50 = {}
    for name, scale, G, R, poly_hi in [
        ("clamped", 192, (1 + r) ** 2 * (1 - y) ** 2 * (1 + 2 * y - 2 * r - r * y),
         s.Rational(39, 200), s.Rational(1, 2)),
        ("hinged", 48, (1 + r) * (1 - y) * (1 + y - r - (y * y + r * r) / 2),
         s.Rational(61, 250), s.Rational(3, 5)),
    ]:
        h = G.subs(r, 0)
        f = h.subs(y, r)
        c = s.factor(s.diff(G.subs(y, r), r) / s.diff(f * f, r))
        L = G.subs({r: y, y: r}, simultaneous=True)
        common = L.subs(y, -y) - c * f * h
        inner = L - c * f * h
        F = s.factor((inner ** 2 + common ** 2) / 2)
        B = s.factor(((G - c * f * h) ** 2 + common ** 2) / 2)
        P = s.factor(F.diff(y, 2).subs(y, 0))
        A = s.cancel((F.subs(y, 0) - F) / y ** 2)
        J = s.cancel((A - A.subs(y, 0)) / y)
        all_nonneg = True
        for expr, arg, degree in [(J, r * z / (1 + z), 3), (F.subs(y, 0) - B, (r + z) / (1 + z), 6)]:
            N, D = s.cancel(expr.subs(y, arg) * (1 + z) ** degree).as_numer_denom()
            if not (D.subs(r, 0) > 0 and s.Poly(D, r).count_roots(0, R) == 0):
                all_nonneg = False
            for p in N.as_poly(z).all_coeffs():
                t = s.cancel(p.subs(r, R * u / (1 + u)) * (1 + u) ** s.degree(p, r))
                if min(t.as_poly(u).all_coeffs()) < 0:
                    all_nonneg = False
        check(f"{name}_sympy_positivity_cert", all_nonneg, f"R={R}")

        p_poly = s.Poly(P.as_numer_denom()[0], r)
        c1 = p_poly.count_roots(0, R)
        c2 = p_poly.count_roots(R, poly_hi)
        check(f"{name}_sturm_root_count", c1 == 1 and c2 == 0, f"c1={c1}, c2={c2}")

        root = s.nsolve(P, s.Rational(195, 1000) if name == "clamped" else s.Rational(243, 1000), prec=60)
        Ms = (scale * c / (1 - c)).subs(r, root)
        roots_50[name] = s.N(root, 50)
        M_splits_50[name] = s.N(Ms, 50)
        print(f"  {name}: r_* = {roots_50[name]}")
        print(f"  {name}: M_split = {M_splits_50[name]}")

    check("clamped_M_split_50d",
          abs(M_splits_50["clamped"] - mp.mpf("338.41878752272150312551527744937127737662308084220")) < mp.mpf("1e-45"),
          str(M_splits_50["clamped"])[:25])
    check("hinged_M_split_50d",
          abs(M_splits_50["hinged"] - mp.mpf("167.72662232766616605734844806974332071858896462370")) < mp.mpf("1e-45"),
          str(M_splits_50["hinged"])[:25])

    # 2. Boundary concentration approaching S4(0) = 1/b (asserts final x=5e-7 gap)
    for name, H, b in [("clamped", H_cl_mp, 192), ("hinged", H_hi_mp, 48)]:
        M_test = mp.mpf(500)
        vals = []
        for eps in [mp.mpf("1e-2"), mp.mpf("1e-4"), mp.mpf("1e-6")]:
            y_b = -1 + eps  # physical coordinate x = (1 + y_b)/2 = eps / 2
            m = M_test / b
            c_b = m / (1 + m * H(y_b, y_b))
            S_b = (H(0, 0) - c_b * H(0, y_b) ** 2) / b
            vals.append(S_b)
        gap = abs(mp.mpf(1) / b - vals[-1])
        check(f"{name}_boundary_supremum_limit", gap < mp.mpf("1e-10"),
              f"1/b - G(1/2,1/2) at physical x=5e-7 is {mp.nstr(gap, 4)}")

    # 3. Load-split and design-split regimes across M in [0, 600]
    for name, H, b, M_load, M_sp_approx, cex_mid, cex_hi in [
        ("clamped", H_cl_mp, 192, 192, mp.mpf("338.4187875227"), 195, mp.mpf("339.5")),
        ("hinged",  H_hi_mp, 48,  96,  mp.mpf("167.7266223277"), 97,  mp.mpf("168.5")),
    ]:
        S_sub, r_sub = solve_central_S4(H, b, M_load - 1)
        check(f"{name}_subcritical_midpoint", abs(r_sub) < 1e-6 and abs(S_sub - mp.mpf(1) / (b + M_load - 1)) < 1e-15)

        S_mid, r_mid = solve_central_S4(H, b, cex_mid)
        S_mid_2, _ = solve_2spring_S4(H, b, cex_mid, mp.mpf("0.01"))
        check(f"{name}_intermediate_M{cex_mid}", S_mid > mp.mpf(1) / (b + cex_mid) and S_mid_2 > S_mid,
              f"S0={mp.nstr(S_mid, 12)}, S2-S0={mp.nstr(S_mid_2 - S_mid, 5)}")

        S_hi, _ = solve_central_S4(H, b, cex_hi)
        S_hi_2, _ = solve_2spring_S4(H, b, cex_hi, mp.mpf("0.001"))
        check(f"{name}_supercritical_M{cex_hi}", S_hi_2 < S_hi,
              f"S2-S0={mp.nstr(S_hi_2 - S_hi, 5)}")

        # Sample comparison against uniform Winkler foundation V(x) = M at M = 300
        S_unif = uniform_winkler_Gxx(name, 300, mp.mpf("0.5"))
        S_cent_300, _ = solve_central_S4(H, b, 300)
        check(f"{name}_beats_uniform_M300", S_cent_300 < S_unif,
              f"central={mp.nstr(S_cent_300, 10)}, uniform={mp.nstr(S_unif, 10)}")

    # Check hinged uniform Winkler against Fourier series at M=300 (30 working digits)
    mp.mp.dps = 30
    S_u_bvp = uniform_winkler_Gxx("hinged", 300, mp.mpf("0.5"))
    S_u_ser = sum(2 * mp.sin(n * mp.pi / 2) ** 2 / ((n * mp.pi) ** 4 + 300) for n in range(1, 200))
    check("hinged_uniform_bvp_vs_fourier", abs(S_u_bvp - S_u_ser) < mp.mpf("1e-9"),
          f"diff={mp.nstr(abs(S_u_bvp - S_u_ser), 4)}")

    finish("verify.py")


if __name__ == "__main__":
    main()
