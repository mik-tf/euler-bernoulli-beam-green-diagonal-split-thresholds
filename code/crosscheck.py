"""Independent rational and exact-algebra crosscheck (zero scipy) for beam Green minimax."""
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction
import sympy as sp
from common import check, finish


def main():
    r = sp.Symbol("r")
    # Clamped M_load and stationary identity
    P_cl = r ** 4 - 32 * r ** 3 + 12 * r ** 2 + 4 * r - 1
    m_cl = (1 + r) ** 2 / (1 - 5 * r ** 2)
    check(
        "clamped M(r) derivative strictly positive on (0, 1/sqrt(5))",
        sp.simplify(sp.diff(m_cl, r) - 2 * (r + 1) * (5 * r + 1) / (1 - 5 * r ** 2) ** 2) == 0,
    )
    check("clamped P_cl(0) < 0 and P_cl(39/200) > 0",
          P_cl.subs(r, 0) == -1 and P_cl.subs(r, sp.Rational(39, 200)) > 0)

    # Hinged M_load and stationary identity
    P_hi = 3 * r ** 6 - 24 * r ** 5 + 114 * r ** 4 - 276 * r ** 3 + 68 * r ** 2 + 64 * r - 16
    q_hi = 3 * r ** 3 - 12 * r ** 2 - 2 * r + 4
    m_hi = 8 * (1 + r) / q_hi
    check(
        "hinged M(r) derivative numerator positive on (0, 1)",
        sp.simplify(sp.diff(m_hi, r) - (-8 * (6 * r ** 3 - 3 * r ** 2 - 24 * r - 6)) / q_hi ** 2) == 0,
    )
    check("hinged P_hi(0) < 0 and P_hi(61/250) > 0",
          P_hi.subs(r, 0) == -16 and P_hi.subs(r, sp.Rational(61, 250)) > 0)

    # Exact rational subcritical and supercritical two-spring checks
    def H_cl(a, b):
        if a > b:
            a, b = b, a
        return (1 + a) ** 2 * (1 - b) ** 2 * (1 + 2 * b - 2 * a - a * b)

    def H_hi(a, b):
        if a > b:
            a, b = b, a
        return (1 + a) * (1 - b) * (1 + b - a - Fraction(a * a + b * b, 2))

    def K_2spr_at(H, b, M, a, x):
        m = Fraction(M, b)
        s_plus = H(a, a) + H(a, -a)
        s_minus = H(a, a) - H(a, -a)
        c_plus = Fraction(m, 2) / (1 + Fraction(m, 2) * s_plus)
        c_minus = Fraction(m, 2) / (1 + Fraction(m, 2) * s_minus)
        vp = H(x, a) + H(x, -a)
        vm = H(x, a) - H(x, -a)
        return H(x, x) - Fraction(1, 2) * (c_plus * vp * vp + c_minus * vm * vm)

    # Exact rational naive-baseline bounds (K_2spr(0) > b/(b+M)) at M=195 and M=97;
    # full central-peak comparisons are certified in code/certify_beam_splits.c
    K0_cl_195 = K_2spr_at(H_cl, 192, 195, Fraction(1, 100), Fraction(0))
    check("clamped M=195, a=1/100: K_2spr(0) > b/(b+M) baseline", K0_cl_195 > Fraction(192, 387))
    K0_hi_97 = K_2spr_at(H_hi, 48, 97, Fraction(1, 100), Fraction(0))
    check("hinged M=97, a=1/100: K_2spr(0) > b/(b+M) baseline", K0_hi_97 > Fraction(48, 145))

    # Boundary concentration M delta_eps -> 1/b at eps = 1/2000
    eps = Fraction(1, 2000)
    u_eps = -1 + 2 * eps
    c_cl = Fraction(192, 192)
    g0_half_eps_cl = H_cl(u_eps, Fraction(0))
    g0_eps_cl = H_cl(u_eps, u_eps)
    val_cl = Fraction(1) - c_cl * g0_half_eps_cl ** 2 / (1 + c_cl * g0_eps_cl)
    check("clamped boundary concentration M=192, eps=1/2000 within 1e-11 of 1",
          Fraction(1) - val_cl < Fraction(1, 10 ** 11))
    finish("crosscheck.py")


if __name__ == "__main__":
    main()
