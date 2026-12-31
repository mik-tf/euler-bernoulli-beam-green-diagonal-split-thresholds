---
title: "When should you split a beam support? An introduction to load and design thresholds"
description: "A plain-language introduction to the paper: supporting a beam with one central spring stays optimal long after the worst load splits into two off-center peaks, breaking only at a higher stiffness threshold."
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
header_title: "When should you split a beam support?"
---

**Abstract.** Picture a flexible bridge span held at both ends and resting on elastic springs whose total stiffness is fixed. Where should you place the springs so that no single heavy load, placed anywhere along the span, bends the beam too far? Intuitively, you put one spring at the middle until the worst load moves away from the center, and then split the spring to chase the load. The mathematics says otherwise: the single central spring stays uniquely optimal well past the moment the worst load splits into two off-center peaks, and splitting becomes worthwhile only at a much larger exact threshold.

**Keywords.** Euler-Bernoulli beam; elastic foundation; minimax design; Green's function; bifurcation threshold.

*Version 1.0.1, 2026-12-31. DOI: [10.5281/zenodo.25822584](https://doi.org/10.5281/zenodo.25822584). This text is licensed under CC BY 4.0.*

Press down on a flexible ruler held flat at both ends, and it bends most when you push right at the middle. Now suppose you place a single spring beneath the midpoint to brace it. As you make that central spring stiffer, pushing at the middle becomes harder, until eventually the ruler bends more when you push slightly to the left or right of center. A natural guess is that as soon as the worst spot to push leaves the middle, you ought to split your single spring into two smaller springs to guard both new weak spots. That guess turns out to be wrong. It accompanies the research paper *Exact Load-Split and Optimal Design-Split Thresholds for the 1D Euler-Bernoulli Beam Green's Diagonal Minimax*, which contains the complete proofs, the Lean 4 formalization, and the exact verification programs.

# One spring against an unknown load {#sec.game}

Think of a straight beam of length one, either clamped flat at both ends (like a fixed bridge deck) or hinged at both ends (free to tilt at the supports). You are given a fixed budget $M$ of spring stiffness to distribute along the beam. A uniform elastic bed spreads that budget thinly everywhere; a concentrated spring puts all of $M$ at one point, or divides it among several points.

Once you choose your spring layout, an adversary inspects the whole beam and places a unit point load at whatever position $x$ produces the largest downward deflection under the load itself. In the notation of the companion paper, that worst-case deflection is $S_4(\mu)$, the maximum of the Green's diagonal $G_\mu(x,x)$ across $x \in [0, 1]$. Your task is to choose the spring distribution $\mu$ of total stiffness $M$ that makes $S_4(\mu)$ as small as possible.

Two facts make this game rigid. First, putting stiffness right at the clamped or hinged ends achieves nothing, because the beam cannot move there anyway; pushing all your spring budget toward an end sends the worst deflection back to the unsupported value $1/b$, where $b = 192$ for clamped ends and $b = 48$ for hinged ends. Second, for every positive budget $M$, there is a single best symmetric spring layout.

# First the load splits {#sec.load}

When $M$ is small, common sense holds: you put the entire budget $M$ into one spring at the midpoint $x = 1/2$. The midpoint remains the most vulnerable spot, and the worst deflection is simply $1/(b + M)$.

As $M$ grows, the middle becomes stiff enough that the deflection profile develops a dimple at the center and bulges symmetrically on either side. For a clamped beam, this happens at $M_{\mathrm{load}} = 192$; for a hinged beam, at $M_{\mathrm{load}} = 96$. Beyond $M_{\mathrm{load}}$, the adversary no longer pushes at $1/2$, choosing instead one of two symmetric off-center peaks $(1 \pm r)/2$ that drift outward as $M$ increases.

![Normalized deflection diagonal $b\,G_\mu(x,x)$ along the beam. Below $M_{\mathrm{load}}$ the peak stays at the midpoint; between $M_{\mathrm{load}}$ and $M_{\mathrm{split}}$ two off-center peaks appear while the single central spring remains optimal; above $M_{\mathrm{split}}$ splitting into two symmetric springs lowers the maximum.](../figures/fig1_compliance_envelope.png){width=96%}

<!-- audio-description
Figure 1 shows two side-by-side line plots for clamped (left, b = 192) and hinged (right, b = 48) beams of normalized diagonal b G_mu(x, x) versus x from 0 to 1. In both panels, the blue solid curve (M < M_load) has a single peak at x = 0.5, the orange solid curve (M_load < M < M_split) has two symmetric peaks around x = 0.5, and the green dashed curve (M > M_split central spring) has deeper central dips and higher side peaks than the purple solid two-spring curve, showing that two springs reduce the maximum above M_split.
-->

This crossover in the deflection profile raises the central design question: does the spring have to split as soon as the worst load does?

# Then, much later, the spring splits {#sec.design}

At $M = 195$ for a clamped beam (just above $M_{\mathrm{load}} = 192$), the worst load has already moved off center. Yet if you split a fraction of the central spring into a symmetric pair near $1/2$, the worst-case deflection actually *goes up*, not down. Why? Because shifting stiffness away from the center weakens the middle faster than it reinforces the twin side peaks, and the center is still close enough to support both peaks through the beam's bending stiffness.

To decide exactly when a candidate layout $\mu$ is optimal, the paper establishes a dual test: average the squared deflection profile of the worst loads, giving a sensitivity curve $F(y)$ across possible spring locations $y$. The layout $\mu$ is globally optimal if and only if all of its springs sit at global maxima of $F(y)$.

For the single central spring, $1/2$ remains the strict global maximum of $F(y)$ all the way up to a second, much larger threshold $M_{\mathrm{split}}$:

| Boundary condition | Load split $M_{\mathrm{load}}$ | Design split $M_{\mathrm{split}}$ | Ratio $M_{\mathrm{split}} / M_{\mathrm{load}}$ |
|:---|:---:|:---:|:---:|
| Clamped ($b = 192$) | $192$ | $338.4188$ | $1.7626$ |
| Hinged ($b = 48$) | $96$ | $167.7266$ | $1.7472$ |

: Exact load-split and design-split stiffness thresholds for the two classical beam end conditions.

At $M_{\mathrm{split}}$, the curvature of $F(y)$ at the midpoint changes sign. Below $M_{\mathrm{split}}$, moving mass off center hurts; above $M_{\mathrm{split}}$, the midpoint turns into a local minimum of $F(y)$ and a symmetric two-spring pair strictly lowers the worst deflection. Figure 2 compares the central spring with the midpoint compliance of a uniform Winkler bed $V \equiv M$ and a numerically sampled symmetric two-spring branch (minimized over $140$ displacements $a \in [0, 0.35]$ with sampled loads), where all curves coincide at $M = 0$.

![Normalized minimax compliance $b\,S_4(\mu)$ as a function of normalized stiffness budget $M/b$, comparing the uniform bed (sampled at $x=1/2$), the naive formula $(1 + M/b)^{-1}$, the central spring, and the numerically sampled two-spring branch ($a \in [0, 0.35]$) across $M_{\mathrm{load}}$ and $M_{\mathrm{split}}$.](../figures/fig3_phase_diagram.png){width=96%}

<!-- audio-description
Figure 2 shows two side-by-side line plots for clamped (left) and hinged (right) beams of normalized compliance b S_4(mu) versus normalized budget M/b from 0 to 7. At M = 0 all curves coincide at 1. Across the plotted positive budgets (0, 7], the gray dash-dotted curve for a uniform Winkler foundation (sampled at the midpoint x = 1/2) sits above all concentrated spring designs. The orange solid central-spring curve coincides with the blue dotted (1 + M/b)^(-1) curve up to M_load, stays optimal past M_load, and separates above the green dashed numerically sampled two-spring branch (minimized over 140 displacements a in [0, 0.35] with sampled loads) after the vertical dashed line at M_split.
-->

Across all positive budgets plotted, concentrating stiffness beats spreading it uniformly, while the gap between the two dashed thresholds shows how long the single central spring holds out.

# How the threshold is certified {#sec.cert}

Because $M_{\mathrm{split}}$ is defined by the first positive root of an explicit polynomial of degree $4$ (clamped) or $6$ (hinged), the proof does not stop at numerical plots. A Möbius change of variables turns the global inequality $F(y) \le F(1/2)$ into polynomials with manifestly nonnegative rational coefficients, checked mechanically in Lean 4 and re-derived in exact integer arithmetic by a standalone C99 program.

# Scope {#sec.scope}

The companion paper establishes the exact first load-split and design-split thresholds and proves the global minimax optimality of the single central spring across the entire range $M \le M_{\mathrm{split}}$. What happens when $M$ grows further past $M_{\mathrm{split}}$, including whether or where additional support transitions occur, lies outside the scope of the theorem.

# Concluding remarks {#sec.conclusion}

The gap between $M_{\mathrm{load}}$ and $M_{\mathrm{split}}$ shows that in fourth-order structural minimax problems, worst-case load bifurcation and optimal support bifurcation are distinct phenomena. A single central brace continues to control two symmetric off-center peaks over more than a 74 percent margin of extra stiffness before splitting becomes beneficial.

# Acknowledgements {#sec.ack .unnumbered}

We are grateful to Daniel Rayneau-Kirkhope, Robert Farr, K. Ding, and Yong Mao, whose analysis of support bifurcations in *Bifurcations in the optimal elastic foundation for a buckling column*, Physics Letters A 375 [RKFDM10], is the starting point of our study of separated load and design bifurcations in static beam compliance.

# Use of AI {#sec.ai .unnumbered}

ChatGPT (OpenAI) and Gemini (Google) were used in December 2026, under the author's direction, for drafting, figures and checks.

# Read the research paper {#sec.read .unnumbered}

*Exact Load-Split and Optimal Design-Split Thresholds for the 1D Euler-Bernoulli Beam Green's Diagonal Minimax*, Michaël Perreault. Research paper, version 1.0, 2026-12-30 (in the same archive as this text). It contains the full proofs, the Lean 4 formalization, the C99 certifier, and the verification scripts.

# References {#sec.refs .unnumbered}

- **[RKFDM10]** D. Rayneau-Kirkhope, R. Farr, K. Ding, Y. Mao, *Bifurcations in the optimal elastic foundation for a buckling column*, Phys. Lett. A **375** (2010), 67-72, doi:10.1016/j.physleta.2010.10.054, arXiv:1010.5360.
- **[Sio58]** M. Sion, *On general minimax theorems*, Pacific J. Math. **8** (1958), no. 1, 171-176, doi:10.2140/pjm.1958.8.171.
