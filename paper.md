---
title: "Exact Load-Split and Optimal Design-Split Thresholds for the 1D Euler-Bernoulli Beam Green's Diagonal Minimax"
description: "For the 1D clamped and hinged Euler-Bernoulli beam on the unit interval with Winkler measure mu of total stiffness M, we determine the minimax pointwise compliance S_4(mu) = max_x G_mu(x,x). While the worst load splits off the midpoint at M_load = 192 (clamped) and 96 (hinged), the single central spring remains uniquely optimal up to M_split = 338.4188 and 167.7266."
author: "Michaël Perreault"
date: "2026-12-31"
format: "article"
mainfont: "Latin Modern Roman"
mainfontoptions: "SmallCapsFont=Latin Modern Roman Caps"
sansfont: "Latin Modern Sans"
monofont: "Latin Modern Mono"
greekfont: "cmunrm.otf"
greekfontoptions: "BoldFont=cmunbx.otf,ItalicFont=cmunti.otf,BoldItalicFont=cmunbi.otf"
toc: false
header_footer_policy: "all"
footer: "© 2026 Michaël Perreault · CC BY 4.0"
pageof: true
date_footer: "YYYY-MM-DD"
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
header_title: "Euler-Bernoulli beam Green's diagonal minimax"
---

Michaël Perreault, ORCID 0009-0003-0017-7658, Independent researcher.

**Abstract.** Let $G_\mu$ be the Green's function of the fourth-order Euler-Bernoulli beam operator $u^{(4)} + \mu u = \delta$ on $[0,1]$ under either clamped ($u(0)=u'(0)=u(1)=u'(1)=0$, $b=192$) or hinged ($u(0)=u''(0)=u(1)=u''(1)=0$, $b=48$) boundary conditions, where $\mu$ is any nonnegative finite Borel measure of total stiffness $\mu([0,1]) = M > 0$. We study the worst-case pointwise static compliance $S_4(\mu) = \max_{x\in[0,1]} G_\mu(x,x)$, equivalently the squared sharp fourth-order $H^2 \to L^\infty$ Sobolev embedding constant $\|u\|_\infty^2 / Q_\mu(u)$. We prove that the supremum over interior-supported measures equals $S_4(0) = 1/b$ and is unattained, while the infimum is uniquely attained by a symmetric measure $\mu_*$ characterized by an exact dual sensitivity condition on $F(y) = \int_0^1 G_{\mu_*}(x,y)^2\,d\nu(x)$. For the single central spring $\mu_0 = M\delta_{1/2}$, the worst load point stays at $x=1/2$ if and only if $M \le M_{\mathrm{load}}$ ($192$ clamped, $96$ hinged), splitting symmetrically into $(1\pm r)/2$ above $M_{\mathrm{load}}$. Nevertheless, $\mu_0$ remains the unique global minimizer of $S_4$ well past $M_{\mathrm{load}}$, breaking optimality if and only if $M > M_{\mathrm{split}}$, where $M_{\mathrm{split}} \approx 338.41878752$ (clamped) and $167.72662233$ (hinged) are determined by explicit algebraic equations of degrees $4$ and $6$. The global dual positivity certificates are formalized in Lean 4 and verified by a zero-libm multiprecision C99 program.

**Keywords.** Euler-Bernoulli beam, Green's function, Winkler foundation, minimax compliance, bifurcation threshold, Sobolev constant.

**MSC 2020.** 49R05 (primary); 34B27, 74K10, 74P05, 49J35 (secondary).

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822584](https://doi.org/10.5281/zenodo.25822584). Research paper. The text is licensed under CC BY 4.0; the accompanying code is MIT-licensed.*

```{=latex}
\newtheorem{proposition}[theorem]{Proposition}
\theoremstyle{remark}
\newtheorem{remark}[theorem]{Remark}
```

# Introduction and main results {#sec.intro}

## Formulation of the minimax problem {#sec.formulation}

Let $\mathcal H$ denote the energy space for the unit Euler-Bernoulli beam $[0,1]$ under one of two classical boundary conditions:
$$\mathcal H_{\mathrm{cl}} = H^2_0(0,1) = \{u \in H^2(0,1) : u(0)=u'(0)=u(1)=u'(1)=0\}$$
for the **clamped** beam, and
$$\mathcal H_{\mathrm{hi}} = H^2(0,1) \cap H^1_0(0,1) = \{u \in H^2(0,1) : u(0)=u(1)=0\}$$
for the **hinged** (simply supported) beam, with natural moment conditions $u''(0)=u''(1)=0$ in the weak formulation. Set the normalization constant to $b = 192$ in the clamped case and $b = 48$ in the hinged case.

Let $\mathcal M_+([0,1])$ be the cone of finite nonnegative Borel measures on $[0,1]$, and for a given total stiffness budget $M > 0$, define the admissible design set
$$\mathcal A_M = \{\mu \in \mathcal M_+([0,1]) : \mu([0,1]) = M\}.$$
Because $\mathcal H \hookrightarrow C^1([0,1])$ compactly, point evaluation is bounded and continuous on $\mathcal H$, and every $\mu \in \mathcal M_+([0,1])$ defines a coercive continuous symmetric bilinear form
$$a_\mu(u,v) = \int_0^1 u''(x)v''(x)\,dx + \int_0^1 u(x)v(x)\,d\mu(x), \qquad Q_\mu(u) = a_\mu(u,u). \tag{1}$$
By the Riesz representation theorem, for each $x \in [0,1]$ there is a unique Green's function column $G_\mu(x,\cdot) \in \mathcal H$ satisfying $a_\mu(G_\mu(x,\cdot), v) = v(x)$ for all $v \in \mathcal H$, solving $u^{(4)} + \mu u = \delta_x$ in the weak sense. Evaluating at $v = G_\mu(x,\cdot)$ yields the variational identity
$$G_\mu(x,x) = Q_\mu(G_\mu(x,\cdot)) = \sup_{u \in \mathcal H \setminus \{0\}} \frac{u(x)^2}{Q_\mu(u)} = \sup_{u \in \mathcal H} \big(2u(x) - Q_\mu(u)\big). \tag{2}$$
We investigate the worst-case pointwise static compliance under an arbitrary unit point load, equivalently the squared sharp fourth-order $H^2 \to L^\infty$ Sobolev embedding constant (with respect to the energy norm $Q_\mu(u)^{1/2}$):
$$S_4(\mu) := \max_{x \in [0,1]} G_\mu(x,x) = \sup_{u \in \mathcal H \setminus \{0\}} \frac{\|u\|_\infty^2}{\int_0^1 u''(x)^2\,dx + \int_0^1 u(x)^2\,d\mu(x)}. \tag{3}$$

When $\mu = 0$, the free Green's diagonal attains its unique maximum at the midpoint $x = 1/2$, with $S_4(0) = G_0(1/2,1/2) = 1/b$ ($1/192$ clamped, $1/48$ hinged). Classical structural optimization treats buckling eigenvalues under an integral stiffness constraint, as in Olhoff and Rasmussen [OR77], Cox and Overton [CO92], and the support-bifurcation study of Rayneau-Kirkhope, Farr, Ding, and Mao [RKFDM10]. Here we resolve the static pointwise compliance minimax $\inf_{\mu \in \mathcal A_M} S_4(\mu)$ and uncover a sharp separation between two distinct bifurcations: the budget $M_{\mathrm{load}}$ at which the worst load leaves the midpoint for a single central spring $\mu_0 = M\delta_{1/2}$, and the strictly larger budget $M_{\mathrm{split}}$ at which $\mu_0$ ceases to be the globally optimal foundation.

## Main theorems {#sec.theorems}

Our first theorem establishes the extremal structure of $S_4$ over $\mathcal A_M$, smooth-density relaxation, uniqueness of the minimizer, and the exact dual optimality criterion.

```{=latex}
\begin{theorem}[Supremum, relaxation, uniqueness, and dual optimality]\label{thm:foundation}
```

Fix $M > 0$ and either clamped ($b=192$) or hinged ($b=48$) boundary conditions.

1. **Supremum and boundary concentration.** Over measures with interior mass, $\sup\{\,S_4(\mu) : \mu \in \mathcal A_M,\ \mu((0,1)) > 0\,\} = S_4(0) = 1/b$ is strictly unattained, yet $\lim_{\varepsilon \to 0^+} S_4(M\delta_\varepsilon) = 1/b$. Moreover, smooth nonnegative densities achieve the same infimum as Borel measures:
   $$\inf_{V \in C^\infty_+([0,1]),\ \int_0^1 V = M} S_4(V) = \min_{\mu \in \mathcal A_M} S_4(\mu).$$
2. **Uniqueness and dual characterization.** The functional $S_4$ admits a unique global minimizer $\mu_* \in \mathcal A_M$, which is symmetric about $x = 1/2$. A candidate $\mu \in \mathcal A_M$ equals $\mu_*$ if and only if there exists a probability measure $\nu$ supported on $\arg\max_{x \in [0,1]} G_\mu(x,x)$ such that
   $$\mathrm{supp}(\mu) \subseteq \arg\max_{y \in [0,1]} F(y), \qquad F(y) := \int_0^1 G_\mu(x,y)^2\,d\nu(x). \tag{4}$$

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.foundation
label: PROVED
-->

We next analyze the single central spring $\mu_0 = M\delta_{1/2} \in \mathcal A_M$ and determine the exact threshold at which the worst load point departs from the midpoint.

```{=latex}
\begin{theorem}[Worst-load split threshold]\label{thm:loadsplit}
```

For the single central spring $\mu_0 = M\delta_{1/2}$, the midpoint remains a worst load point, with $S_4(\mu_0) = G_{\mu_0}(1/2,1/2) = 1/(b + M)$, if and only if $M \le M_{\mathrm{load}}$, where
$$M_{\mathrm{load}}^{\mathrm{cl}} = 192 \quad (\text{clamped}), \qquad M_{\mathrm{load}}^{\mathrm{hi}} = 96 \quad (\text{hinged}).$$
For every $M > M_{\mathrm{load}}$, $S_4(\mu_0) > 1/(b+M)$ and $G_{\mu_0}(x,x)$ attains its global maximum at a unique symmetric pair $x_\pm = (1 \pm r)/2$ with $r \in (0, r_{\max})$ determined by the strictly increasing stationary curves
$$\frac{M}{192} = \frac{(1+r)^2}{1 - 5r^2},\qquad r \in \Big(0, \frac{1}{\sqrt{5}}\Big) \qquad (\text{clamped}), \tag{5}$$
$$\frac{M}{48} = \frac{8(1+r)}{3r^3 - 12r^2 - 2r + 4},\qquad r \in (0, r_{\max}^{\mathrm{hi}}) \qquad (\text{hinged}), \tag{6}$$
where $r_{\max}^{\mathrm{hi}} = 0.5312974872\dots$ is the unique positive root of $3r^3 - 12r^2 - 2r + 4 = 0$ in $(0,1)$.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.loadsplit
label: PROVED
-->

Our main structural finding is that the single central spring remains optimal well into the split-load regime $M > M_{\mathrm{load}}$ and breaks optimality at a second, algebraically characterized threshold $M_{\mathrm{split}}$.

```{=latex}
\begin{theorem}[Optimal design-split threshold]\label{thm:designsplit}
```

The single central spring $\mu_0 = M\delta_{1/2}$ is the unique global minimizer of $S_4$ over $\mathcal A_M$ if and only if $M \le M_{\mathrm{split}}$, where $M_{\mathrm{split}}$ is obtained by substituting into (5) and (6) the first positive root $r_*$ of
$$P_{\mathrm{cl}}(r) := r^4 - 32r^3 + 12r^2 + 4r - 1 = 0 \qquad (\text{clamped}), \tag{7}$$
$$P_{\mathrm{hi}}(r) := 3r^6 - 24r^5 + 114r^4 - 276r^3 + 68r^2 + 64r - 16 = 0 \qquad (\text{hinged}), \tag{8}$$
yielding
$$r_*^{\mathrm{cl}} \approx 0.19490713173322143259, \qquad M_{\mathrm{split}}^{\mathrm{cl}} \approx 338.41878752272150313 \quad \Big(\frac{M_{\mathrm{split}}^{\mathrm{cl}}}{M_{\mathrm{load}}^{\mathrm{cl}}} \approx 1.7626\Big),$$
$$r_*^{\mathrm{hi}} \approx 0.24327990780333474120, \qquad M_{\mathrm{split}}^{\mathrm{hi}} \approx 167.72662232766616606 \quad \Big(\frac{M_{\mathrm{split}}^{\mathrm{hi}}}{M_{\mathrm{load}}^{\mathrm{hi}}} \approx 1.7472\Big).$$
Specifically, setting $x_\pm = 1/2$ for $M \le M_{\mathrm{load}}$ and $x_\pm = (1\pm r)/2$ for $M > M_{\mathrm{load}}$, for every $M \in (0, M_{\mathrm{split}}]$ the dual sensitivity $F(y) = \frac{1}{2}\big(G_{\mu_0}(x_+,y)^2 + G_{\mu_0}(x_-,y)^2\big)$ satisfies $F(y) \le F(1/2)$ globally on $[0,1]$. For every $M > M_{\mathrm{split}}$, $1/2$ is a strict local minimum of $F$ with $F''(1/2) > 0$, and splitting $\mu_0$ into the symmetric two-spring measure $\mu_a = \frac{M}{2}\big(\delta_{(1-a)/2} + \delta_{(1+a)/2}\big)$ strictly reduces $S_4(\mu_a) < S_4(\mu_0)$ for all sufficiently small $a > 0$; within this symmetric two-spring family, the optimal displacement $a_*(M)$ is positive above $M_{\mathrm{split}}$ and scales linearly as $O(M - M_{\mathrm{split}})$ near onset.

```{=latex}
\end{theorem}
```

<!-- statement
id: thm.designsplit
label: PROVED
-->

Figure \ref{fig:envelopes} illustrates the three distinct budget regimes for the deflection diagonal $G_{\mu_0}(x,x)$ under both clamped and hinged boundary conditions.

![Normalized deflection diagonal $b\,G_\mu(x,x)$ across the three stiffness regimes for clamped ($b=192$, left) and hinged ($b=48$, right) beams. For $M < M_{\mathrm{load}}$, the worst load stays at $x = 1/2$. Between $M_{\mathrm{load}}$ and $M_{\mathrm{split}}$, twin off-center peaks emerge while the central spring remains optimal. Above $M_{\mathrm{split}}$, a symmetric two-spring pair lowers the peak compliance.\label{fig:envelopes}](figures/fig1_compliance_envelope.png){width=85%}

<!-- audio-description
Figure 1 shows two side-by-side plots of normalized diagonal b G_mu(x, x) versus beam coordinate x in [0, 1] for clamped (left, b = 192) and hinged (right, b = 48) boundary conditions. In both panels, the blue curve (M < M_load) has a single central maximum at x = 0.5, the orange curve (M_load < M < M_split) develops two symmetric off-center peaks, and above M_split the purple solid two-spring curve has a strictly lower maximum than the green dashed central-spring curve.
-->

The separation between $M_{\mathrm{load}}$ and $M_{\mathrm{split}}$ exceeds $74\%$ in both boundary regimes because a central spring continues to provide bending-coupled support to symmetric nearby peaks until the curvature of $F$ at the midpoint reverses sign.

# Variational foundation and dual optimality {#sec.foundation}

## Compactness, smooth relaxation, and supremum {#sec.supremum}

Because $\mathcal H \hookrightarrow C^1([0,1])$ is compact and $Q_0(u) = \int_0^1 (u'')^2\,dx$ is coercive on $\mathcal H$, there exists $C_0 > 0$ such that $\|u\|_\infty^2 \le C_0 Q_0(u)$ (in fact $C_0 = 1/b$) and $\|u\|_{C^1}^2 \le C_1 Q_0(u)$ for all $u \in \mathcal H$.

```{=latex}
\begin{lemma}[Weak-* continuity of the Green diagonal]\label{lem:weakstar}
```

If $\mu_n \rightharpoonup^* \mu$ weakly-* in $\mathcal M_+([0,1])$, then $G_{\mu_n}(x,y) \to G_\mu(x,y)$ uniformly on $[0,1]^2$, and $S_4(\mu_n) \to S_4(\mu)$.

```{=latex}
\end{lemma}
```

<!-- statement
id: lem.weakstar
label: PROVED
-->

*Proof of Lemma \ref{lem:weakstar}.* For any $x_n \to x$ in $[0,1]$, set $w_n = G_{\mu_n}(x_n, \cdot) \in \mathcal H$. By (2) and $Q_{\mu_n} \ge Q_0$,
$$Q_0(w_n) \le Q_{\mu_n}(w_n) = w_n(x_n) \le b^{-1/2} Q_0(w_n)^{1/2},$$
so $\{w_n\}$ is bounded in $\mathcal H$. Along any subsequence of $\{w_n\}$, compactness yields a further subsequence satisfying $w_{n_k} \rightharpoonup w$ weakly in $H^2(0,1)$ and strongly in $C^1([0,1])$. For any fixed $v \in \mathcal H$, $\mu_{n_k} \rightharpoonup^* \mu$ (hence $\sup_k \mu_{n_k}([0,1]) < \infty$ by testing against $1$) and uniform convergence $w_{n_k} v \to w v$ in $C([0,1])$ imply $\int w_{n_k} v\,d\mu_{n_k} \to \int w v\,d\mu$, while $\int w_{n_k}'' v'' \to \int w'' v''$. Passing to the limit in $a_{\mu_{n_k}}(w_{n_k}, v) = v(x_{n_k})$ yields $a_\mu(w, v) = v(x)$, so $w = G_\mu(x, \cdot)$ by uniqueness, and hence the full sequence satisfies $w_n \to w$ uniformly. In particular, $G_{\mu_n}(x_n, y_n) \to G_\mu(x,y)$ for any $x_n \to x$, $y_n \to y$, establishing uniform convergence on $[0,1]^2$ and $S_4(\mu_n) \to S_4(\mu)$. $\square$

*Proof of Theorem \ref{thm:foundation}, Part 1.* By (1) and (3), $Q_\mu(u) \ge Q_0(u)$ for every $\mu \in \mathcal M_+([0,1])$, so $S_4(\mu) \le S_4(0) = 1/b$. Now suppose $\mu \in \mathcal A_M$ has $\mu((0,1)) > 0$. Let $u_0 = G_0(1/2, \cdot) \in \mathcal H$. Explicit evaluation of the free Green's function gives $u_0(x) > 0$ for all $x \in (0,1)$, so $\int_0^1 u_0^2\,d\mu > 0$. For any $x \in [0,1]$, if $x \neq 1/2$ then $G_\mu(x,x) \le G_0(x,x) < 1/b$ by strict uniqueness of the midpoint maximum of $G_0(x,x)$; at $x = 1/2$, testing $v = G_\mu(1/2,\cdot)$ in (2) gives
$$G_\mu(1/2,1/2) = 2v(1/2) - Q_0(v) - \int_0^1 v^2\,d\mu \le G_0(1/2,1/2)$$
with equality only if $v = u_0$ (by strict concavity of $v \mapsto 2v(1/2) - Q_0(v)$) and $\int_0^1 v^2\,d\mu = 0$, contradicting $\int_0^1 u_0^2\,d\mu > 0$. Hence $S_4(\mu) < 1/b$ strictly whenever $\mu((0,1)) > 0$.

Conversely, for $\mu_\varepsilon = M\delta_\varepsilon$ ($\varepsilon \in (0, 1/2)$), the Sherman-Morrison formula for a rank-one point perturbation gives
$$G_{\mu_\varepsilon}(1/2, 1/2) = G_0(1/2, 1/2) - \frac{M\,G_0(1/2, \varepsilon)^2}{1 + M\,G_0(\varepsilon, \varepsilon)}.$$
Since $G_0(1/2, \varepsilon) \to 0$ as $\varepsilon \to 0^+$ (specifically $O(\varepsilon^2)$ clamped and $O(\varepsilon)$ hinged), $S_4(\mu_\varepsilon) \ge G_{\mu_\varepsilon}(1/2,1/2) \to 1/b$. Finally, $\mathcal A_M$ is weak-* compact by Banach-Alaoglu, so $S_4$ attains its minimum over $\mathcal A_M$ by Lemma \ref{lem:weakstar}. To approximate any $\mu \in \mathcal A_M$ by smooth strictly positive densities of exact mass $M$, first push $\mu$ forward under $x \mapsto \delta + (1-2\delta)x$ ($\delta \in (0,1/4)$), convolve with a smooth compactly supported probability bump of radius $\delta/2$ inside $(0,1)$, and take $(1-\delta)\rho_\delta + \delta M$; this produces $V_\delta \in C^\infty_+([0,1])$ with $\int_0^1 V_\delta = M$ and $V_\delta\,dx \rightharpoonup^* \mu$ as $\delta \to 0^+$. Lemma \ref{lem:weakstar} gives $S_4(V_\delta) \to S_4(\mu)$, so $\inf_{V \in C^\infty_+, \int V = M} S_4(V) = \min_{\mu \in \mathcal A_M} S_4(\mu)$. $\square$

## Dual characterization and uniqueness {#sec.duality}

By (2), each functional $\mu \mapsto G_\mu(x,x)$ is convex, and by Lemma \ref{lem:weakstar} it is weak-* continuous on $\mathcal A_M$. Consequently, $S_4(\mu) = \max_{x \in [0,1]} G_\mu(x,x)$ is convex and weak-* continuous on $\mathcal A_M$.

*Proof of Theorem \ref{thm:foundation}, Part 2.* Let $\mu \in \mathcal A_M$ and set $K_\mu := \arg\max_{x \in [0,1]} G_\mu(x,x)$, which is nonempty and compact. Write $\mathcal P(K_\mu)$ for the weak-* compact convex set of Borel probability measures on $K_\mu$. For any $\tilde\mu \in \mathcal A_M$, write $u_x := G_\mu(x, \cdot)$ for the unique maximizer in (2) at $x$.

*(Sufficiency.)* Suppose $\nu \in \mathcal P(K_\mu)$ satisfies (4), with $F_{\max} = \max_{y \in [0,1]} F(y)$ so that $F(y) = F_{\max}$ on $\mathrm{supp}(\mu)$ and $F(y) \le F_{\max}$ on $[0,1]$. For every $x \in [0,1]$ and every $\tilde\mu \in \mathcal A_M$, inserting $u_x$ into (2) for $\tilde\mu$ gives
$$G_{\tilde\mu}(x,x) \ge 2u_x(x) - Q_0(u_x) - \int_0^1 u_x(y)^2\,d\tilde\mu(y) = G_\mu(x,x) + \int_0^1 u_x(y)^2\,d(\mu - \tilde\mu)(y). \tag{9}$$
Integrating (9) against $\nu(dx)$ and applying Fubini's theorem (valid since $(x,y) \mapsto G_\mu(x,y)^2$ is continuous on $[0,1]^2$) yields
$$S_4(\tilde\mu) \ge \int_{K_\mu} G_{\tilde\mu}(x,x)\,d\nu(x) \ge S_4(\mu) + \int_0^1 F(y)\,d(\mu - \tilde\mu)(y) = S_4(\mu) + \int_0^1 (F_{\max} - F(y))\,d\tilde\mu(y) \ge S_4(\mu).$$
Thus $\mu$ globally minimizes $S_4$ over $\mathcal A_M$.

*(Necessity.)* Suppose $\mu$ minimizes $S_4$ over $\mathcal A_M$. Fix $\tilde\mu \in \mathcal A_M$, set $\eta := \tilde\mu - \mu$ and $\mu_t := \mu + t\eta$ ($t \in (0,1)$), and write $w_{t,x} := G_{\mu_t}(x,\cdot)$. Testing $w_{0,x}$ in (2) for $\mu_t$ gives $G_{\mu_t}(x,x) \ge G_\mu(x,x) - t\int_0^1 w_{0,x}(y)^2\,d\eta(y)$, while testing $w_{t,x}$ in (2) for $\mu$ gives $G_\mu(x,x) \ge G_{\mu_t}(x,x) + t\int_0^1 w_{t,x}(y)^2\,d\eta(y)$, yielding the two-sided squeeze
$$-\int_0^1 w_{0,x}(y)^2\,d\eta(y) \le \frac{G_{\mu_t}(x,x) - G_\mu(x,x)}{t} \le -\int_0^1 w_{t,x}(y)^2\,d\eta(y).$$
By Lemma \ref{lem:weakstar}, $w_{t,x} \to w_{0,x}$ uniformly on $[0,1]^2$ as $t \to 0^+$, so the directional derivative of $G_{\mu_t}(x,x)$ at $t=0^+$ exists uniformly in $x \in [0,1]$ and equals $-\int_0^1 G_\mu(x,y)^2\,d\eta(y)$. Therefore, optimality of $\mu$ implies
$$0 \le \lim_{t \to 0^+} \frac{S_4(\mu + t(\tilde\mu - \mu)) - S_4(\mu)}{t} = \max_{x \in K_\mu} \int_0^1 G_\mu(x,y)^2\,d(\mu - \tilde\mu)(y) = \max_{\nu \in \mathcal P(K_\mu)} \int_0^1 F_\nu(y)\,d(\mu - \tilde\mu)(y)$$
for every $\tilde\mu \in \mathcal A_M$, where $F_\nu(y) = \int G_\mu(x,y)^2\,d\nu(x)$. Because the pairing $(\nu, \tilde\mu) \mapsto \int_0^1 F_\nu(y)\,d(\mu - \tilde\mu)(y)$ is separately affine and weak-* continuous on the product of compact convex sets $\mathcal P(K_\mu) \times \mathcal A_M$, Sion's minimax theorem [Sio58] yields $\nu \in \mathcal P(K_\mu)$ such that
$$\min_{\tilde\mu \in \mathcal A_M} \int_0^1 F_\nu(y)\,d(\mu - \tilde\mu)(y) \ge 0,$$
meaning $\int_0^1 F_\nu(y)\,d\mu(y) \ge M F_\nu(y_0)$ for every $y_0 \in [0,1]$ (taking $\tilde\mu = M\delta_{y_0}$). Since $\mu([0,1]) = M$, this forces $F_\nu(y) = \max_{[0,1]} F_\nu$ for $\mu$-almost every $y$, hence everywhere on $\mathrm{supp}(\mu)$ by continuity of $F_\nu$.

*(Symmetry and uniqueness.)* By reflection invariance $G_{\mu^\#}(x,y) = G_\mu(1-x,1-y)$ where $\mu^\#(E) = \mu(1-E)$, averaging any two minimizers $\mu_1, \mu_2 \in \mathcal A_M$ gives a minimizer $\bar\mu = (\mu_1 + \mu_2)/2$ by convexity, and setting $\mu_2 = \mu_1^\#$ shows a symmetric minimizer exists. If $\mu_1, \mu_2 \in \mathcal A_M$ are two global minimizers with $S_4(\mu_1) = S_4(\mu_2) = S_*$, let $\nu \in \mathcal P(K_{\mu_1})$ satisfy (4) for $\mu_1$. Then in (9) with $\mu = \mu_1$ and $\tilde\mu = \mu_2$, we have $S_* \ge \int G_{\mu_2}(x,x)\,d\nu(x) \ge S_*$, forcing equality throughout: for $\nu$-almost every $x \in K_{\mu_1}$, $u_x := G_{\mu_1}(x,\cdot)$ must also achieve equality in (2) for $\mu_2$, so by uniqueness of the maximizer in (2), $G_{\mu_2}(x,\cdot) = G_{\mu_1}(x,\cdot)$ for all $x \in \mathrm{supp}(\nu)$. Subtracting the weak equations $a_{\mu_1}(u_x, v) = v(x) = a_{\mu_2}(u_x, v)$ gives
$$\int_0^1 u_x(y)\,v(y)\,d(\mu_1 - \mu_2)(y) = 0 \qquad \forall v \in \mathcal H,\ \forall x \in \mathrm{supp}(\nu).$$
Picking any $x_0 \in \mathrm{supp}(\nu)$, continuity of $x \mapsto G_{\mu_1}(x, x_0)^2$ together with $G_{\mu_1}(x_0, x_0)^2 = S_*^2 > 0$ gives
$$F_{\max} \ge F_\nu(x_0) = \int_{K_{\mu_1}} G_{\mu_1}(x, x_0)^2\,d\nu(x) > 0.$$
Because $u_x(0) = u_x(1) = 0$ for all $u_x \in \mathcal H$, we have $F_\nu(0) = F_\nu(1) = 0 < F_{\max}$. Together with $\mathrm{supp}(\mu_1) \subseteq \arg\max F_\nu$ by (4) and $\mathrm{supp}(\mu_2) \subseteq \arg\max F_\nu$ from equality in $\int_0^1 (F_{\max} - F_\nu)\,d\mu_2 = 0$, this forces $\mu_1(\{0,1\}) = \mu_2(\{0,1\}) = 0$. Since $\mathcal H$ is dense in $C_0(0,1)$ (containing $C_c^\infty(0,1)$), the identity $\int_0^1 u_x v\,d(\mu_1 - \mu_2) = 0$ for all $v \in \mathcal H$ implies $u_x\,d(\mu_1 - \mu_2) = 0$ as a signed Borel measure on $(0,1)$ for every $x \in \mathrm{supp}(\nu)$. Multiplying by $u_x$ and integrating against $\nu(dx)$ via Fubini's theorem yields $F_\nu(y)\,d(\mu_1 - \mu_2)(y) = 0$ on $(0,1)$. Since $F_\nu(y) = F_{\max} > 0$ everywhere on $\mathrm{supp}(\mu_1) \cup \mathrm{supp}(\mu_2) \subset (0,1)$, we conclude $\mu_1 = \mu_2$. $\square$

# Single central spring and worst-load bifurcation {#sec.loadsplit}

To analyze $\mu_0 = M\delta_{1/2}$ cleanly, introduce the centered coordinate $u = 2x - 1 \in [-1,1]$ (so $x = (1+u)/2$, midpoint $u=0$, endpoints $u = \pm 1$) and define the normalized free Green's kernel $H(u,v) := b\,G_0\big(\frac{1+u}{2}, \frac{1+v}{2}\big)$. For $-1 \le u \le v \le 1$, direct integration of the fourth-order boundary-value problem yields the explicit symmetric polynomials
$$H_{\mathrm{cl}}(u,v) = (1+u)^2(1-v)^2(1 + 2v - 2u - uv) \qquad (b = 192), \tag{10}$$
$$H_{\mathrm{hi}}(u,v) = (1+u)(1-v)\Big(1 + v - u - \frac{u^2 + v^2}{2}\Big) \qquad (b = 48), \tag{11}$$
extended to $u > v$ by $H(u,v) = H(v,u)$, and obeying reflection symmetry $H(-u,-v) = H(u,v)$. In particular, the midpoint column $h(y) := H(0,y)$ satisfies $h(0) = 1$ and, for $y \in [0,1]$,
$$h_{\mathrm{cl}}(y) = (1-y)^2(1+2y), \qquad h_{\mathrm{hi}}(y) = (1-y)\Big(1 + y - \frac{y^2}{2}\Big).$$

Setting $m := M/b$ and $c := \frac{m}{1+m} = \frac{M}{b+M} \in (0,1)$, the Sherman-Morrison formula for the rank-one perturbation $\mu_0 = M\delta_{1/2}$ gives the normalized Green's kernel $K(u,v) := b\,G_{\mu_0}\big(\frac{1+u}{2}, \frac{1+v}{2}\big)$:
$$K(u,v) = H(u,v) - c\,h(u)\,h(v). \tag{12}$$
Its normalized diagonal for $r \in [0,1]$ is $D(r) := K(r,r) = H(r,r) - c\,h(r)^2$, which is even in $r$ and smooth on $[0,1]$.

*Proof of Theorem \ref{thm:loadsplit}.* Direct algebraic expansion of $H(r,r) - c\,h(r)^2$ from (10) and (11) gives, for $r \in [0,1]$,
$$D_{\mathrm{cl}}'(r) = -6r(1-r)^2\big((4r^2 - 2r - 2)c + (1+r)^2\big), \tag{13}$$
$$D_{\mathrm{hi}}'(r) = -\frac{1}{2}r(r-1)\big(3(r-2)(r^2-2r-2)c - 8(1+r)\big). \tag{14}$$
At $r = 0$, the bracketed factor in (13) equals $1 - 2c = \frac{192 - M}{192 + M}$, and in (14) equals $12c - 8 = \frac{4(M - 96)}{48 + M}$.

- **Subcritical and critical regime ($M \le M_{\mathrm{load}}$):** Here $c \le 1/2$ (clamped) or $c \le 2/3$ (hinged). For $r \in (0,1)$, $(1+r)^2 + (4r^2 - 2r - 2)c \ge (1+r)^2 + 2r^2 - r - 1 = 3r^2 + r > 0$ in the clamped case, while in the hinged case $3(r-2)(r^2-2r-2) > 0$ on $[0,1]$ (both $r-2 < 0$ and $r^2 - 2r - 2 < 0$) gives $3(r-2)(r^2-2r-2)c - 8(1+r) \le 2(r-2)(r^2-2r-2) - 8(1+r) = 2r^3 - 8r^2 - 4r < 0$ for $r \in (0,1)$. Because $-r(r-1)/2 = r(1-r)/2 > 0$ on $(0,1)$, we have $D'(r) < 0$ for all $r \in (0,1)$, so $D$ achieves its unique global maximum on $[-1,1]$ at $r = 0$, giving $S_4(\mu_0) = D(0)/b = (1-c)/b = 1/(b+M)$.

- **Supercritical regime ($M > M_{\mathrm{load}}$):** Here $c > 1/2$ (clamped) or $c > 2/3$ (hinged), so $D'(r) > 0$ for small $r > 0$. Setting the bracketed factors in (13) and (14) to zero yields
  $$c_{\mathrm{cl}}(r) = -\frac{(r+1)^2}{2(r-1)(2r+1)}, \qquad c_{\mathrm{hi}}(r) = \frac{8(r+1)}{3(r-2)(r^2-2r-2)}. \tag{15}$$
  Converting via $m = M/b = c/(1-c)$ produces (5) and (6) directly. In the clamped case, $\frac{d}{dr}\big[\frac{(1+r)^2}{1-5r^2}\big] = \frac{2(1+r)(1+5r)}{(1-5r^2)^2} > 0$ on $(0, 1/\sqrt{5})$. In the hinged case, the denominator $q(r) = 3r^3 - 12r^2 - 2r + 4$ has $q(0) = 4 > 0$, $q'(r) = 9r^2 - 24r - 2 < 0$ on $[0,1]$, and $q(1) = -7 < 0$, so it has a unique root $r_{\max}^{\mathrm{hi}} \approx 0.531297$ in $(0,1)$, and $\frac{d}{dr}\big[\frac{8(1+r)}{q(r)}\big] = \frac{-8(6r^3 - 3r^2 - 24r - 6)}{q(r)^2} > 0$ on $(0, r_{\max}^{\mathrm{hi}})$. Thus for every $M > M_{\mathrm{load}}$ there is a unique positive stationary root $r \in (0, r_{\max})$, with $D' > 0$ on $(0, r)$ and $D' < 0$ on $(r, 1)$, proving $x_\pm = (1 \pm r)/2$ are the unique global maximizers of $G_{\mu_0}(x,x)$ and $S_4(\mu_0) = D(r)/b > D(0)/b = 1/(b+M)$. $\square$

With the worst-load bifurcation curve in hand, we record an elementary energy-testing proof that the central spring remains optimal throughout the entire subcritical range.

```{=latex}
\begin{remark}[Subcritical optimality]\label{rem:subcritical}
```

Whenever $M \le M_{\mathrm{load}}$, $\mu_0 = M\delta_{1/2}$ is immediately optimal: the normalized midpoint column $\tilde h(x) = h(2x-1) \in \mathcal H$ satisfies $\|\tilde h\|_\infty = \tilde h(1/2) = 1$ and $Q_0(\tilde h) = b$, so testing $\tilde h$ in (3) yields $S_4(\mu) \ge 1/(b + \int_0^1 \tilde h^2\,d\mu) \ge 1/(b + M) = S_4(\mu_0)$ for every $\mu \in \mathcal A_M$.

```{=latex}
\end{remark}
```

# Optimal design-split threshold and positivity certificates {#sec.designsplit}

We now determine when $\mu_0 = M\delta_{1/2}$ satisfies Theorem \ref{thm:foundation}'s dual optimality test (4) for $M > M_{\mathrm{load}}$, and when it ceases to be optimal.

## Dual sensitivity and root isolation {#sec.dualtest}

By Theorem \ref{thm:loadsplit}, for $M > M_{\mathrm{load}}$ the argmax set of $G_{\mu_0}(x,x)$ consists of the two symmetric points $x_\pm = (1 \pm r)/2$, where $r \in (0, r_{\max})$ corresponds to $M$ via (5) or (6). Any probability measure $\nu$ supported on $\{x_-, x_+\}$ has the form $\alpha \delta_{x_-} + (1-\alpha)\delta_{x_+}$ with $\alpha \in [0, 1]$. By reflection symmetry $K(-r, y) = K(r, -y)$, we have $K(-r, 0) = K(r, 0) = (1 - c(r))h(r) > 0$, while $h'(0) = 0$ and direct differentiation of (10)-(11) yield $\partial_y K(r, 0) = 3r(1-r)^2 > 0$ (clamped) or $\partial_y K(r, 0) = r(1-r)(1 - r/2) > 0$ (hinged), with $\partial_y K(-r, 0) = -\partial_y K(r, 0)$. Hence $F_\nu'(0) = 2(1 - 2\alpha)K(r,0)\,\partial_y K(r,0)$, so the necessary condition $F_\nu'(0) = 0$ for a global maximum at $y = 0$ uniquely forces $\alpha = 1/2$. Thus the unique candidate dual measure in (4) is $\nu = \frac{1}{2}(\delta_{x_-} + \delta_{x_+})$, giving the rescaled dual sensitivity (up to the constant factor $b^2$)
$$F(y) = \frac{1}{2}\big(K(r,y)^2 + K(-r,y)^2\big), \qquad y \in [-1, 1], \tag{16}$$
which is even in $y$. On $y \in [0, 1]$, we evaluate $F$ piecewise using $K(r,y) = K_{\mathrm{in}}(r,y) := H(y,r) - c(r)h(r)h(y)$ for $0 \le y \le r$ and $K(r,y) = K_{\mathrm{out}}(r,y) := H(r,y) - c(r)h(r)h(y)$ for $r \le y \le 1$, while $K(-r,y) = H(-r,y) - c(r)h(r)h(y)$ holds across all $y \in [0,1]$.

*Proof of Theorem \ref{thm:designsplit}, local curvature and root isolation.* Expanding $F_{\mathrm{in}}(r, y)$ in powers of $y \in [0, r]$ using (10), (11), and (15) shows that the linear term in $y$ vanishes identically and yields the exact remainder decomposition
$$F(0) - F_{\mathrm{in}}(r,y) = -\frac{1}{2}F_{\mathrm{in},yy}(r,0)\,y^2 + y^3 J(r,y), \tag{17}$$
where $F_{\mathrm{in},yy}(r,0)$ factors cleanly as
$$F_{\mathrm{in},yy}^{\mathrm{cl}}(r,0) = 3(1-r)^2 P_{\mathrm{cl}}(r), \qquad F_{\mathrm{in},yy}^{\mathrm{hi}}(r,0) = \frac{(1-r)^2}{6(r-2)^2} P_{\mathrm{hi}}(r), \tag{18}$$
with $P_{\mathrm{cl}}$ and $P_{\mathrm{hi}}$ given by (7) and (8), and $J(r,y)$ is a polynomial in $(r,y)$ (or rational in $r$ with denominator $36(r-2)^2$ in the hinged case). Note $P_{\mathrm{cl}}(0) = -1 < 0$ and $P_{\mathrm{hi}}(0) = -16 < 0$. Applying an exact primitive Sturm sequence to $P_{\mathrm{cl}}$ on $[0, R_{\mathrm{cl}}]$ and $[R_{\mathrm{cl}}, 1/2]$ with $R_{\mathrm{cl}} = 39/200 = 0.195$ (note $1/\sqrt{5} < 1/2$), and to $P_{\mathrm{hi}}$ on $[0, R_{\mathrm{hi}}]$ and $[R_{\mathrm{hi}}, 3/5]$ with $R_{\mathrm{hi}} = 61/250 = 0.244$ (note $r_{\max}^{\mathrm{hi}} < 3/5$), shows that $P_{\mathrm{cl}}$ has **exactly one** root $r_*^{\mathrm{cl}} \in (0, 39/200)$ and zero roots in $[39/200, 1/2]$, while $P_{\mathrm{hi}}$ has **exactly one** root $r_*^{\mathrm{hi}} \in (0, 61/250)$ and zero roots in $[61/250, 3/5]$. Consequently, $F_{\mathrm{in},yy}(r,0) \le 0$ on $[0, r_*]$ and $F_{\mathrm{in},yy}(r,0) > 0$ on $(r_*, r_{\max})$. Rational bisection of $r_*$ and monotone evaluation of (5) and (6) yield the stated values $M_{\mathrm{split}}^{\mathrm{cl}}$ and $M_{\mathrm{split}}^{\mathrm{hi}}$. $\square$

Figure \ref{fig:dual} displays the dual curvature reversal of $F(y)$ at $M = M_{\mathrm{split}}$.

![Normalized dual sensitivity $F(y)/F(1/2)$ near the midpoint for clamped (left) and hinged (right) beams. Below $M_{\mathrm{split}}$, $y = 1/2$ is the strict global maximum ($F''(1/2) < 0$); at $M_{\mathrm{split}}$, the curvature vanishes; above $M_{\mathrm{split}}$, $y = 1/2$ becomes a local minimum ($F''(1/2) > 0$) and symmetric global maxima emerge off center in the illustrated regimes.\label{fig:dual}](figures/fig2_dual_sensitivity.png){width=85%}

<!-- audio-description
Figure 2 shows two side-by-side line plots of normalized dual functional F(y)/F(1/2) versus spring coordinate y in [0.2, 0.8] for clamped (left, M_split approx 338.42) and hinged (right, M_split approx 167.73) beams. In both panels, the blue solid curve (M < M_split) peaks strictly at y = 0.5, the gray dotted curve (M = M_split) touches 1.0 flatly at y = 0.5, and the orange dashed curve (M > M_split) has a local minimum of 1.0 at y = 0.5 with two symmetric maxima rising above 1.04 on either side.
-->

To confirm that this change in sign at the midpoint forces optimality throughout $(M_{\mathrm{load}}, M_{\mathrm{split}}]$ without hidden off-center maxima of $F$, we clear denominators via two exact Möbius transformations.

## Global positivity certificates below $M_{\mathrm{split}}$ {#sec.positivity}

For $M \in (M_{\mathrm{load}}, M_{\mathrm{split}}]$ (equivalently $r \in (0, r_*]$), we must prove $F(y) \le F(0)$ globally on $[0, 1]$ (which extends to $[-1, 1]$ by evenness of $F$). This reduces to algebraic positivity on two subintervals via exact Möbius reparametrizations:

1. **Inner subinterval $0 \le y \le r$:** Since $P(r) \le 0$ for $r \in [0, r_*]$, the quadratic term $-\frac{1}{2}F_{\mathrm{in},yy}(r,0)y^2$ in (17) is nonnegative. It therefore suffices to prove $J(r,y) \ge 0$ for all $0 \le y \le r < R$, where $R = 39/200$ (clamped) or $61/250$ (hinged). For $0 \le y < r$, set
   $$z = \frac{y}{r - y} \ge 0, \qquad u = \frac{r}{R - r} \ge 0,$$
   so that $y = \frac{rz}{1+z}$ and $r = \frac{Ru}{1+u}$. Clearing the positive denominator $D_J(r)(1+z)^3(1+u)^{d_u}$ (with $D_J = 4, d_u = 9$ clamped and $D_J = 36(r-2)^2, d_u = 7$ hinged) expresses $J(r,y)$ as a polynomial $W_J(z,u)$ with **40 strictly positive** rational coefficients in the clamped case and **32 strictly positive** rational coefficients in the hinged case.
2. **Outer subinterval $r \le y \le 1$:** For $y = 1$, $K_{\mathrm{out}}(r,1) = K_{\mathrm{neg}}(r,1) = 0$, so $F(1) = 0 \le F(0)$. For $r \le y < 1$, set
   $$z = \frac{y - r}{1 - y} \ge 0, \qquad u = \frac{r}{R - r} \ge 0,$$
   so that $y = \frac{r+z}{1+z}$ and $r = \frac{Ru}{1+u}$. Clearing $D_B(r)(1+z)^6(1+u)^{d'_u}$ (with $D_B = 4, d'_u = 12$ clamped and $D_B = 36(r-2)^2, d'_u = 10$ hinged) writes $F(0) - F_{\mathrm{out}}(r,y)$ as a polynomial $W_B(z,u)$ with **88 nonnegative** coefficients in the clamped case and **74 nonnegative** coefficients in the hinged case (zero negative coefficients in all four certificates).

Consequently, $F(y) \le F(0)$ holds globally on $[-1, 1]$ for all $M \in (M_{\mathrm{load}}, M_{\mathrm{split}}]$. By Theorem \ref{thm:foundation}, $\mu_0 = M\delta_{1/2}$ is the unique global minimizer of $S_4$ across $(0, M_{\mathrm{split}}]$.

## Instability and two-spring improvement above $M_{\mathrm{split}}$ {#sec.supercritical}

Now let $M > M_{\mathrm{split}}$, so $r \in (r_*, r_{\max})$ and $F''(0) = F_{\mathrm{in},yy}(r,0) > 0$ by (18) and the Sturm root isolation above. To prove that $\mu_0$ is not optimal and that a symmetric two-spring split $\mu_a = \frac{M}{2}(\delta_{(1-a)/2} + \delta_{(1+a)/2})$ strictly reduces $S_4$ for all sufficiently small $a > 0$, consider the normalized diagonal $K_a(x,x) := b\,G_{\mu_a}\big(\frac{1+x}{2}, \frac{1+x}{2}\big)$. Separating into even and odd combinations $s_\pm(a) := H(a,a) \pm H(a,-a)$ and $c_\pm(a) := \frac{m/2}{1 + (m/2)s_\pm(a)}$ gives
$$K_a(x,x) = H(x,x) - \frac{1}{2}\Big(c_+(a)\big(H(x,a)+H(x,-a)\big)^2 + c_-(a)\big(H(x,a)-H(x,-a)\big)^2\Big). \tag{19}$$
Expanding (19) at the central peak $x = r$ in powers of $a > 0$ using (10), (11), and (15) yields, in the clamped and hinged cases respectively,
$$K_a(r,r) - K_0(r,r) = -\frac{3(1-r)^2(1+r)^2 P_{\mathrm{cl}}(r)}{2(1-5r^2)}\,a^2 + 2(1-r)^2(1+r)^4\,a^3 + O(a^4), \tag{20}$$
$$\begin{aligned}
K_a(r,r) - K_0(r,r) &= -\frac{2(1-r)^2(1+r) P_{\mathrm{hi}}(r)}{3(2-r)^2(3r^3-12r^2-2r+4)}\,a^2 \\
&\quad + \frac{32(1-r)^2(1+r)^2}{9(2-r)^2}\,a^3 + O(a^4).
\end{aligned} \tag{21}$$
Notice that the $O(a^3)$ term is strictly positive and arises from the $|x - y|^3$ third-derivative jump of the beam Green's kernel in $H(a, -a)$. Because $P(r) > 0$ and the denominators in (20) and (21) are strictly positive on $(r_*, r_{\max})$, the $a^2$ coefficient is strictly negative.

Furthermore, away from $[-a_0, a_0]$ (for fixed $0 < a_0 < r/2$), the symmetric first variation $\partial_a K_a(x,x)|_{a=0^+} = 0$ vanishes identically: $s_+(a) = 2 + O(a^2)$, $s_-(a) = O(a^2)$, and $H(x,a)+H(x,-a) = 2h(x) + O(a^2)$, so $K_a(x,x) - K_0(x,x) = \frac{1}{2} \partial_{aa} K_a(x,x)|_{a=0}\,a^2 + O(a^3)$ uniformly in $C^2([a_0, 1])$. Since $K_0(x,x)$ attains a strict nondegenerate maximum at $x = r$ ($K_0''(r) < 0$), the implicit function theorem guarantees a unique local maximizer $x(a) = r + O(a^2)$ on $[a_0, 1]$ with $K_a(x(a), x(a)) = K_a(r,r) + O(a^4) < K_0(r,r)$ for small $a > 0$. Meanwhile, on $[0, a_0]$, $K_0(x,x) \le K_0(r,r) - \delta_0$ with $\delta_0 > 0$, and $K_a \to K_0$ uniformly on $[0, 1]$, so $\max_{x \in [0, a_0]} K_a(x,x) < K_0(r,r)$ as well. Combining both regions with reflection symmetry yields $S_4(\mu_a) < S_4(\mu_0)$ for all sufficiently small $a > 0$.

To establish the linear onset scaling within the symmetric two-spring family $\{\mu_a : a \in [0,1]\}$, observe that $a \mapsto S_4(\mu_a)$ is continuous on the compact interval $[0,1]$ and jointly continuous in $(M,a)$. Since $a = 0$ is the unique global minimizer at $M = M_{\mathrm{split}}$, any optimal displacement $a_*(M) \in \arg\min_{a \in [0,1]} S_4(\mu_a)$ satisfies $a_*(M) \to 0^+$ as $M \to M_{\mathrm{split}}^+$. Near $(M_{\mathrm{split}}, 0)$, the outer ordered polynomial formula for $K_a(x,x)$ on $x \ge a$ admits a joint $C^2$ (indeed analytic) extension in $(M,a)$ across $a = 0$, so the unique nondegenerate peak $x(M,a) = r(M) + O(a^2)$ satisfies $S_4(\mu_a) - S_4(\mu_0) = A(M)a^2 + B(M)a^3 + O(a^4)$ jointly smoothly in $(M,a)$, where (20)-(21) give $A(M_{\mathrm{split}}) = 0$, $B(M_{\mathrm{split}}) > 0$, and $A'(M_{\mathrm{split}}) < 0$ (since $P(r)$ crosses zero with $P'(r_*) > 0$ and $M'(r) > 0$). Applying the implicit function theorem to $\partial_a (S_4(\mu_a) - S_4(\mu_0)) / a = 2A(M) + 3B(M)a + O(a^2) = 0$ yields $a_*(M) = \frac{-2A'(M_{\mathrm{split}})}{3B(M_{\mathrm{split}})}(M - M_{\mathrm{split}}) + O((M - M_{\mathrm{split}})^2)$ as $M \to M_{\mathrm{split}}^+$. This completes the proof of Theorem \ref{thm:designsplit}. $\square$

Figure \ref{fig:phase} compares the minimax compliance $S_4$ of the central spring, a numerically sampled symmetric two-spring branch ($a \in [0, 0.35]$), the naive $(1+M/b)^{-1}$ curve, and the midpoint compliance of a uniform Winkler foundation $V(x) \equiv M$ across $M/b \in [0, 7]$ (where all four designs coincide at $M = 0$).

![Normalized minimax compliance $b\,S_4(\mu)$ versus normalized budget $M/b$ for clamped (left) and hinged (right) beams. A uniform Winkler foundation $V \equiv M$ (gray, sampled at $x=1/2$) sits above the concentrated layouts across tested $M > 0$. The central spring $M\delta_{1/2}$ (orange) tracks $(1 + M/b)^{-1}$ up to $M_{\mathrm{load}}$, remains uniquely optimal past $M_{\mathrm{load}}$, and is strictly improved by the numerically sampled two-spring branch (green, minimized over $a \in [0, 0.35]$) beyond $M_{\mathrm{split}}$.\label{fig:phase}](figures/fig3_phase_diagram.png){width=85%}

<!-- audio-description
Figure 3 shows two side-by-side line plots of normalized compliance b S_4(mu) versus normalized budget M/b in [0, 7] for clamped (left) and hinged (right) beams. The gray dash-dotted curve for uniform Winkler foundation V = M sits well above the concentrated designs for M > 0, with all curves meeting at 1.0 when M = 0. The orange solid central-spring curve agrees with the blue dotted (1 + M/b)^(-1) curve up to the vertical dashed line M_load, stays uniquely optimal past M_load, and separates above the green dashed two-spring curve after the vertical dashed line M_split.
-->

The separation between the two vertical markers in Figure \ref{fig:phase} highlights the central phenomenon: over the entire range $(M_{\mathrm{load}}, M_{\mathrm{split}}]$, the worst-case compliance exceeds $(b+M)^{-1}$, yet splitting the central spring strictly worsens the peak deflection.

# Formal verification, C99 certification, and numerical checks {#sec.checks}

## Lean 4 formalization {#sec.lean}

The directory `lean/` contains a Lean 4 formalization on Mathlib v4.36.0 (`lean/BeamMinimax.lean`, the built proof library under `lean/BeamMinimax/`, and the separate statement-audit file `lean/Challenge.lean`, which uses `sorry` placeholders checked for signature parity against the built library via `lean-challenge-check`). The library `BeamMinimax` builds with zero `sorry` and passes `AxiomsCheck.lean` and `ulimit -s 65536 && lake env leanchecker BeamMinimax` using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Table \ref{tab:lean} summarizes the five formalized theorems and their exact scope.

| Theorem in `Challenge.lean` | Mathematical content formalized |
|:---|:---|
| `clamped_stationary_and_split_poly` | Clamped stationary identity (5) and $y$-remainder factorization (17)-(18) for $P_{\mathrm{cl}}$ |
| `hinged_stationary_and_split_poly` | Hinged stationary identity (6) and $y$-remainder factorization (17)-(18) for $P_{\mathrm{hi}}$ |
| `beam_global_positivity_clamped` | Global positivity $F_{\mathrm{cl}}(y) \le F_{\mathrm{cl}}(0)$ on $[0,1]$ for $0 \le r \le 39/200$ with $P_{\mathrm{cl}}(r) \le 0$ |
| `beam_global_positivity_hinged` | Global positivity $F_{\mathrm{hi}}(y) \le F_{\mathrm{hi}}(0)$ on $[0,1]$ for $0 \le r \le 61/250$ with $P_{\mathrm{hi}}(r) \le 0$ |
| `dual_minimax_sufficient` | Abstract implication assuming linear functionals on $X \to \mathbb R$, attainment, active equality, variational bound, interchange, sensitivity bound, and support saturation |

: Formalized theorem statements in `lean/Challenge.lean` matched against the zero-sorry proof library `BeamMinimax`, verified by `lake build`, `leanchecker`, and `lean-challenge-check`.\label{tab:lean}

Because the functionals `pair_mu`, `pair_tmu`, and `nu` in `dual_minimax_sufficient` take arbitrary functions $X \to \mathbb R$ (whereas diffuse measure integration cannot extend monotonically to all unbounded functions on $[0,1]$) and take the interchange and support identities as hypotheses, the concrete measure-theoretic sufficiency proof and Fubini step remain analytic in Section \ref{sec.duality}. Likewise, the Sobolev compactness $H^2(0,1) \hookrightarrow C^1([0,1])$, Danskin envelope differentiation, Sion minimax existence, measure-density arguments, Green's kernel jump and rank-one/rank-two eigenchannel derivation of (19) (whose denominators are positive by positive semidefiniteness of the spring Gram matrix), analytic identification of the derivative polynomials (13)-(14) and curvature (18) from the coefficient identities, dual-weight forcing $\alpha = 1/2$, Sturm root isolation of $P_{\mathrm{cl}}, P_{\mathrm{hi}}$ (showing $r_* < R$), nondegenerate peak continuation, and the two-spring expansion (20)-(21) with its symmetric onset scaling are proved analytically in Sections \ref{sec.foundation}-\ref{sec.designsplit}.

## Zero-libm C99 and Python verification {#sec.c99}

To verify specified polynomial identities, Möbius positivity certificates, Sturm counts, and four sample budget comparisons without floating-point arithmetic, `code/certify_beam_splits.c` implements a standalone 960-bit exact integer and rational certifier with zero `<math.h>` calls, compiled under both GCC 15.2.0 and GCC 13.3.0 with `-std=c99 -Wall -Wextra -Werror -ffp-contract=off -mno-fma -fno-builtin`. It re-derives the bivariate certificates directly from (10)-(11), runs primitive Sturm isolation on $P_{\mathrm{cl}}$ and $P_{\mathrm{hi}}$ as well as on the $M_{\mathrm{load}}$ stationary polynomials across $(0,1)$, bisects $r_*$ to 55 binary steps with verified outward decimal rounding, and proves exact rational bounds at $M = 195, 339.5$ (clamped) and $M = 97, 168.5$ (hinged). Execution across `-O0`, `-O2`, and `-fsanitize=undefined,address` produces byte-identical SHA-256 outputs with zero FMA instructions, and `--selftest` confirms all four wrong-threshold sabotage mutants are rejected.

The pure-Python scripts provide an independent cross-check: `code/crosscheck.py` verifies exact rational derivative identities, Sturm sign checks, naive-baseline two-spring bounds at $M=195$ and $M=97$, and boundary concentration at $\varepsilon = 1/2000$, while the mixed symbolic/numerical suite `code/verify.py` (SymPy plus 55-digit `mpmath`, no SciPy) replays the Möbius positivity certificates, evaluates both $r_*$ and $M_{\mathrm{split}}$ to 50 significant digits and checks each budget against a reference with absolute error below $10^{-45}$, tests boundary concentration at physical coordinates $x = 5\times 10^{-3}, 5\times 10^{-5}, 5\times 10^{-7}$ (asserting the final gap), and checks sample regimes including comparison against a uniform Winkler foundation at $M = 300$ (with a 30-digit Fourier series check). Key certified brackets and sample checks appear in Table \ref{tab:checks}.

| Check | Method | Result |
|:--------------|:--------------|:----------------------------------|
| Clamped $M_{\mathrm{split}}^{\mathrm{cl}}$ | C99 55-step bisection | $[338.418787522721, 338.418787522722]$ |
| Hinged $M_{\mathrm{split}}^{\mathrm{hi}}$ | C99 55-step bisection | $[167.726622327666, 167.726622327667]$ |
| Clamped $M = 195$, $a = 10^{-2}$ | C99 exact rational | $S_4(\mu_a) > S_4(\mu_0) > 1/387$ |
| Clamped $M = 339.5$, $a = 10^{-3}$ | C99 global interval Taylor | $\max_{x\in[0,1]} G_{\mu_a}(x,x) < S_4(\mu_0)$ |
| Hinged $M = 97$, $a = 10^{-2}$ | C99 exact rational | $S_4(\mu_a) > S_4(\mu_0) > 1/145$ |
| Hinged $M = 168.5$, $a = 10^{-3}$ | C99 global interval Taylor | $\max_{x\in[0,1]} G_{\mu_a}(x,x) < S_4(\mu_0)$ |
| Exact rational crosschecks | `code/crosscheck.py` | 7/7 checks passed |
| Mixed SymPy / 55-digit mpmath | `code/verify.py` | 17/17 checks confirmed |

: Certified C99 outward-rounded brackets, global two-spring counterexamples, and Python checks.\label{tab:checks}

All formal, C99, and Python artifacts agree across the certified ranges and provide independent confirmation of the analytic thresholds.

# Concluding remarks {#sec.concluding}

We have established the complete structure of the fourth-order Euler-Bernoulli beam Green's diagonal minimax over nonnegative Winkler measures of budget $M > 0$ and proved that the worst-load bifurcation $M_{\mathrm{load}}$ and the optimal support-splitting bifurcation $M_{\mathrm{split}}$ are strictly separated by explicit algebraic thresholds ($338.418788$ versus $192$ clamped; $167.726622$ versus $96$ hinged). The results are scoped to one-dimensional clamped and hinged beams over $[0,1]$ and characterize the optimal design across the entire central-spring regime $(0, M_{\mathrm{split}}]$ together with the linear onset scaling $O(M - M_{\mathrm{split}})$ within the symmetric two-spring branch $\mu_a$. Multi-spring support configurations at larger budgets $M \gg M_{\mathrm{split}}$ and Robin or free-end boundary conditions lie outside the scope of the present theorems.

# Code and data {#sec.code}

This archive contains the Lean 4 project in `lean/`, the C99 certifier and Python scripts in `code/`, the verification logs and checksums in `results/`, the figures in `figures/`, and a plain-language introduction in `intro/`. The Python scripts require Python 3 with NumPy, SymPy, mpmath, and Matplotlib (no SciPy). `make check` runs `code/verify.py`, `make c99` runs `code/run_c99.sh`, `make figures` redraws the figures, and `make lean` builds and checks the Lean 4 library. The code and data are archived at https://github.com/mik-tf/euler-bernoulli-beam-green-diagonal-split-thresholds (DOI: 10.5281/zenodo.25822584).

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Daniel Rayneau-Kirkhope, Robert Farr, K. Ding, and Yong Mao, whose analysis of support bifurcations in *Bifurcations in the optimal elastic foundation for a buckling column*, Physics Letters A 375 [RKFDM10], is the starting point of our study of separated load and design bifurcations in static beam compliance.

# Use of AI {#sec.ai .unnumbered}

ChatGPT (OpenAI) and Gemini (Google) were used in December 2026, under the author's direction, for exploratory computation, derivations, code, checks, literature search and drafting.

# References {#sec.refs .unnumbered}

- **[CO92]** S. J. Cox, M. L. Overton, *On the optimal design of columns against buckling*, SIAM J. Math. Anal. **23** (1992), no. 2, 287-325, doi:10.1137/0523015.
- **[OR77]** N. Olhoff, S. H. Rasmussen, *On single and bimodal optimum buckling loads of clamped columns*, Internat. J. Solids Structures **13** (1977), no. 7, 605-614, doi:10.1016/0020-7683(77)90043-9.
- **[RKFDM10]** D. Rayneau-Kirkhope, R. Farr, K. Ding, Y. Mao, *Bifurcations in the optimal elastic foundation for a buckling column*, Phys. Lett. A **375** (2010), 67-72, doi:10.1016/j.physleta.2010.10.054, arXiv:1010.5360.
- **[Sio58]** M. Sion, *On general minimax theorems*, Pacific J. Math. **8** (1958), no. 1, 171-176, doi:10.2140/pjm.1958.8.171.
