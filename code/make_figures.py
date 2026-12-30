"""Draw the three publication figures (no scipy dependency) into ../figures as PDF and PNG."""
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import mpmath as mp
import numpy as np

OUT = Path(__file__).resolve().parent.parent / "figures"
BLUE, ORANGE, GREEN, GREY = "#0072B2", "#D55E00", "#009E73", "#555555"
PURPLE = "#CC79A7"
plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.2,
    "axes.spines.top": False,
    "axes.spines.right": False,
    "legend.frameon": False,
    "pdf.fonttype": 42,
})


def save(fig, name):
    for ext in ("pdf", "png"):
        meta = {"CreationDate": None} if ext == "pdf" else None
        fig.savefig(OUT / f"{name}.{ext}", dpi=220, bbox_inches="tight", metadata=meta)
    plt.close(fig)


def H_cl(u, v):
    u, v = np.minimum(u, v), np.maximum(u, v)
    return (1.0 + u) ** 2 * (1.0 - v) ** 2 * (1.0 + 2.0 * v - 2.0 * u - u * v)


def H_hi(u, v):
    u, v = np.minimum(u, v), np.maximum(u, v)
    return (1.0 + u) * (1.0 - v) * (1.0 + v - u - 0.5 * (u ** 2 + v ** 2))


def central_diag(H, b, M, xs_u):
    m = M / b
    c = m / (1.0 + m)
    return (H(xs_u, xs_u) - c * H(0.0, xs_u) ** 2) / b


def two_spring_diag(H, b, M, a, xs_u):
    m = M / b
    sp = H(a, a) + H(a, -a)
    sm = H(a, a) - H(a, -a)
    cp = (0.5 * m) / (1.0 + 0.5 * m * sp)
    cm = (0.5 * m) / (1.0 + 0.5 * m * sm)
    vp = H(xs_u, a) + H(xs_u, -a)
    vm = H(xs_u, a) - H(xs_u, -a)
    return (H(xs_u, xs_u) - 0.5 * (cp * vp ** 2 + cm * vm ** 2)) / b


def dual_F(H, b, M, xs_y):
    """Normalized dual sensitivity F(y) / F(0) for central spring mu_0 after load split."""
    xs_u = np.linspace(0.0, 0.99, 2000)
    d = central_diag(H, b, M, xs_u)
    r = xs_u[int(np.argmax(d))]
    m = M / b
    c = m / (1.0 + m)
    f = H(0.0, r)
    hy = H(0.0, np.abs(xs_y))
    Kp = H(r, xs_y) - c * f * hy
    Km = H(-r, xs_y) - c * f * hy
    F = 0.5 * (Kp ** 2 + Km ** 2)
    return F / F[len(xs_y) // 2]


def uniform_winkler_max(bc, M):
    mp.mp.dps = 25
    if M == 0:
        return (1.0 / 192.0) if bc == "clamped" else (1.0 / 48.0)
    k = (mp.mpf(M) / 4) ** mp.mpf("0.25")
    x0 = mp.mpf("0.5")

    def bc_pair(t):
        kt = k * t
        ch, sh = mp.cosh(kt), mp.sinh(kt)
        cs, sn = mp.cos(kt), mp.sin(kt)
        f = [ch * cs, ch * sn, sh * cs, sh * sn]
        d1 = [k * (sh * cs - ch * sn), k * (sh * sn + ch * cs), k * (ch * cs - sh * sn), k * (ch * sn + sh * cs)]
        d2 = [-2 * k ** 2 * sh * sn, 2 * k ** 2 * sh * cs, -2 * k ** 2 * ch * sn, 2 * k ** 2 * ch * cs]
        d3 = [-2 * k ** 3 * (ch * sn + sh * cs), 2 * k ** 3 * (ch * cs - sh * sn),
              -2 * k ** 3 * (sh * sn + ch * cs), 2 * k ** 3 * (sh * cs - ch * sn)]
        if bc == "clamped":
            return ([f[1] - f[2], f[3]], [d1[1] - d1[2], d1[3]], [d2[1] - d2[2], d2[3]], [d3[1] - d3[2], d3[3]])
        return ([f[1], f[2]], [d1[1], d1[2]], [d2[1], d2[2]], [d3[1], d3[2]])

    L0, L1, L2, L3 = bc_pair(x0)
    R0, R1, R2, R3 = bc_pair(1 - x0)
    A = mp.matrix([
        [L0[0], L0[1], -R0[0], -R0[1]],
        [L1[0], L1[1],  R1[0],  R1[1]],
        [L2[0], L2[1], -R2[0], -R2[1]],
        [L3[0], L3[1],  R3[0],  R3[1]],
    ])
    sol = mp.lu_solve(A, mp.matrix([0, 0, 0, -1]))
    return float(sol[0] * L0[0] + sol[1] * L0[1])


def fig1_envelopes():
    """Deflection diagonal b * G_{mu_0}(x, x) across subcritical, intermediate, and supercritical regimes."""
    fig, axes = plt.subplots(1, 2, figsize=(7.0, 3.05), sharey=True)
    xs = np.linspace(0.0, 1.0, 801)
    u = 2.0 * xs - 1.0
    specs = [
        (axes[0], "Clamped ($b=192$)", H_cl, 192.0, [(140.0, r"$M < M_{\mathrm{load}}$", BLUE, "-"),
                                                      (260.0, r"$M_{\mathrm{load}} < M < M_{\mathrm{split}}$", ORANGE, "-"),
                                                      (700.0, r"$M > M_{\mathrm{split}}$ (central)", GREEN, "--")], 0.14, 700.0),
        (axes[1], "Hinged ($b=48$)",   H_hi, 48.0,  [(70.0,  r"$M < M_{\mathrm{load}}$", BLUE, "-"),
                                                      (130.0, r"$M_{\mathrm{load}} < M < M_{\mathrm{split}}$", ORANGE, "-"),
                                                      (360.0, r"$M > M_{\mathrm{split}}$ (central)", GREEN, "--")], 0.16, 360.0),
    ]
    handles, labels = [], []
    for idx_ax, (ax, title, H, b, curves, a_opt, m_sup) in enumerate(specs):
        for idx, (M, lbl, col, ls) in enumerate(curves):
            y = b * central_diag(H, b, M, u)
            ln, = ax.plot(xs, y, color=col, ls=ls, lw=1.4, label=lbl)
            if idx_ax == 0:
                handles.append(ln)
                labels.append(lbl)
        y2 = b * two_spring_diag(H, b, m_sup, a_opt, u)
        ln2, = ax.plot(xs, y2, color=PURPLE, ls="-", lw=1.35, label=r"$M > M_{\mathrm{split}}$ (2-spring)")
        if idx_ax == 0:
            handles.append(ln2)
            labels.append(r"$M > M_{\mathrm{split}}$ (2-spring)")
        ax.axvline(0.5, color=GREY, lw=0.75, ls=":")
        ax.set_xlim(0.0, 1.0)
        ax.set_ylim(0.0, 0.64)
        ax.set_xlabel(r"beam coordinate $x$")
        ax.set_title(title, fontsize=9.8, pad=6)
    axes[0].text(0.50, 0.592, r"$M=140$", ha="center", fontsize=8, color=BLUE)
    axes[0].text(0.50, 0.442, r"$M=260$", ha="center", fontsize=8, color=ORANGE)
    axes[0].text(0.50, 0.292, r"$M=700$", ha="center", fontsize=8, color=GREEN)
    axes[1].text(0.50, 0.422, r"$M=70$", ha="center", fontsize=8, color=BLUE)
    axes[1].text(0.50, 0.287, r"$M=130$", ha="center", fontsize=8, color=ORANGE)
    axes[1].text(0.50, 0.172, r"$M=360$", ha="center", fontsize=8, color=GREEN)
    axes[0].set_ylabel(r"normalized diagonal $b\,G_\mu(x,x)$")
    fig.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.5, 1.03), ncol=4, fontsize=8.0)
    fig.tight_layout(rect=(0, 0, 1, 0.92), w_pad=1.8)
    save(fig, "fig1_compliance_envelope")


def fig2_dual_sensitivity():
    """Normalized dual sensitivity F(y)/F(0) showing curvature transition at M_split."""
    fig, axes = plt.subplots(1, 2, figsize=(7.0, 3.05), sharey=True)
    ys_c = np.linspace(-1.0, 1.0, 1001)
    xs = 0.5 * (1.0 + ys_c)
    specs = [
        (axes[0], "Clamped ($M_{\\mathrm{split}} \\approx 338.42$)", H_cl, 192.0,
         [(250.0, r"$M < M_{\mathrm{split}}$ (central max)", BLUE, "-"),
          (338.4188, r"$M = M_{\mathrm{split}}$ (flat)", GREY, ":"),
          (460.0, r"$M > M_{\mathrm{split}}$ (central min)", ORANGE, "--")]),
        (axes[1], "Hinged ($M_{\\mathrm{split}} \\approx 167.73$)", H_hi, 48.0,
         [(125.0, r"$M < M_{\mathrm{split}}$ (central max)", BLUE, "-"),
          (167.7266, r"$M = M_{\mathrm{split}}$ (flat)", GREY, ":"),
          (230.0, r"$M > M_{\mathrm{split}}$ (central min)", ORANGE, "--")]),
    ]
    handles, labels = [], []
    for idx_ax, (ax, title, H, b, curves) in enumerate(specs):
        for M, lbl, col, ls in curves:
            Fy = dual_F(H, b, M, ys_c)
            ln, = ax.plot(xs, Fy, color=col, ls=ls, lw=1.45, label=lbl)
            if idx_ax == 0:
                handles.append(ln)
                labels.append(lbl)
        ax.axhline(1.0, color="#999999", lw=0.7, ls="-.")
        ax.set_xlim(0.2, 0.8)
        ax.set_ylim(0.84, 1.10)
        ax.set_xlabel(r"spring coordinate $y$")
        ax.set_title(title, fontsize=9.8, pad=6)
    axes[0].text(0.50, 0.90, r"$M=250$", ha="center", fontsize=8, color=BLUE)
    axes[0].text(0.40, 1.066, r"$M=460$", ha="center", fontsize=8, color=ORANGE)
    axes[1].text(0.50, 0.90, r"$M=125$", ha="center", fontsize=8, color=BLUE)
    axes[1].text(0.38, 1.053, r"$M=230$", ha="center", fontsize=8, color=ORANGE)
    axes[0].set_ylabel(r"normalized dual functional $F(y)/F(1/2)$")
    fig.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.5, 1.03), ncol=3, fontsize=8.0)
    fig.tight_layout(rect=(0, 0, 1, 0.92), w_pad=1.8)
    save(fig, "fig2_dual_sensitivity")


def fig3_phase_diagram():
    """Normalized minimax compliance b * S4(mu) vs budget M/b across regimes."""
    fig, axes = plt.subplots(1, 2, figsize=(7.0, 3.1), sharey=True)
    xs_u = np.linspace(0.0, 0.99, 1500)
    a_grid = np.linspace(0.0, 0.35, 140)

    specs = [
        (axes[0], "Clamped ($b=192$)", "clamped", H_cl, 192.0, 1.0, 338.4188 / 192.0, 0.82, 0.62),
        (axes[1], "Hinged ($b=48$)",   "hinged",  H_hi, 48.0,  2.0, 167.7266 / 48.0,  0.60, 0.45),
    ]
    handles, labels = [], []
    for idx_ax, (ax, title, bc, H, b, m_load, m_split, y_ml, y_ms) in enumerate(specs):
        ms = np.linspace(0.0, 7.0, 110)
        s_naive = 1.0 / (1.0 + ms)
        s_cent = np.array([b * np.max(central_diag(H, b, m * b, xs_u)) for m in ms])
        s_2spr = np.array([
            b * min(np.max(two_spring_diag(H, b, m * b, a, xs_u)) for a in a_grid)
            for m in ms
        ])
        ms_unif = np.linspace(0.0, 7.0, 29)
        s_unif = np.array([b * uniform_winkler_max(bc, m * b) for m in ms_unif])

        l1, = ax.plot(ms_unif, s_unif, color=GREY, ls="-.", lw=1.25, label=r"uniform $V \equiv M$")
        l2, = ax.plot(ms, s_naive, color=BLUE, ls=":", lw=1.3, label=r"$(1 + M/b)^{-1}$")
        l3, = ax.plot(ms, s_cent, color=ORANGE, ls="-", lw=1.45, label=r"central $M\delta_{1/2}$")
        l4, = ax.plot(ms, s_2spr, color=GREEN, ls="--", lw=1.45, label=r"best 2-spring")
        if idx_ax == 0:
            handles = [l1, l2, l3, l4]
            labels = [l.get_label() for l in handles]
        ax.axvline(m_load, color=BLUE, lw=0.85, ls="--", alpha=0.65)
        ax.axvline(m_split, color=ORANGE, lw=0.85, ls="--", alpha=0.65)

        ax.annotate(r"$M_{\mathrm{load}}$", (m_load, y_ml), (m_load + 0.30, y_ml + 0.05),
                    fontsize=8.2, color=BLUE, arrowprops={"arrowstyle": "-", "color": BLUE, "lw": 0.7})
        ax.annotate(r"$M_{\mathrm{split}}$", (m_split, y_ms), (m_split + 0.35, y_ms + 0.06),
                    fontsize=8.2, color=ORANGE, arrowprops={"arrowstyle": "-", "color": ORANGE, "lw": 0.7})

        ax.set_xlim(0.0, 7.0)
        ax.set_ylim(0.10, 1.02)
        ax.set_xlabel(r"normalized budget $M/b$")
        ax.set_title(title, fontsize=9.8, pad=6)
    axes[0].set_ylabel(r"normalized compliance $b\,S_4(\mu)$")
    fig.legend(handles, labels, loc="upper center", bbox_to_anchor=(0.5, 1.03), ncol=4, fontsize=8.0)
    fig.tight_layout(rect=(0, 0, 1, 0.92), w_pad=1.8)
    save(fig, "fig3_phase_diagram")


if __name__ == "__main__":
    fig1_envelopes()
    fig2_dual_sensitivity()
    fig3_phase_diagram()
    print("wrote", ", ".join(sorted(p.name for p in OUT.glob("fig*"))))
