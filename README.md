# Exact Load-Split and Optimal Design-Split Thresholds for the 1D Euler-Bernoulli Beam Green's Diagonal Minimax

Michaël Perreault, ORCID [0009-0003-0017-7658](https://orcid.org/0009-0003-0017-7658), Independent researcher.

Version 1.0.1, 2026-12-31. (DOI: [10.5281/zenodo.25822584](https://doi.org/10.5281/zenodo.25822584))

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25822584.svg)](https://doi.org/10.5281/zenodo.25822584)

Given a unit Euler-Bernoulli beam with clamped or hinged ends resting on a nonnegative Winkler elastic foundation measure $\mu$ of total stiffness $\mu([0,1]) = M > 0$, we determine the minimax worst-case static compliance $S_4(\mu) = \max_{x\in[0,1]} G_\mu(x,x)$ and prove that the worst-load bifurcation $M_{\mathrm{load}}$ and the optimal design-splitting bifurcation $M_{\mathrm{split}}$ are strictly separated.

## Main results

- **Supremum and dual characterization.** Over interior-supported measures of budget $M > 0$, $\sup S_4(\mu) = S_4(0) = 1/b$ ($b = 192$ clamped, $b = 48$ hinged) is unattained and approached by boundary concentration, while $\inf S_4$ admits a unique symmetric minimizer characterized by $\mathrm{supp}(\mu_*) \subseteq \arg\max_y \int G_{\mu_*}(x,y)^2\,d\nu(x)$ for a probability measure $\nu$ supported on $\arg\max_x G_{\mu_*}(x,x)$.
- **Worst-load split threshold.** For the single central spring $\mu_0 = M\delta_{1/2}$, $S_4(\mu_0) = 1/(b + M)$ holds if and only if $M \le M_{\mathrm{load}}$, with $M_{\mathrm{load}} = 192$ (clamped) and $M_{\mathrm{load}} = 96$ (hinged), above which the worst load splits symmetrically to $(1 \pm r)/2$.
- **Optimal design-split threshold.** The single central spring $\mu_0$ remains the unique global minimizer of $S_4$ well past $M_{\mathrm{load}}$, breaking optimality if and only if $M > M_{\mathrm{split}}$, where $M_{\mathrm{split}} = 338.41878752\dots$ (clamped) and $M_{\mathrm{split}} = 167.72662233\dots$ (hinged) are given by the first positive roots of explicit degree-$4$ and degree-$6$ polynomials.

Multi-spring cascades at asymptotically large budgets $M \gg M_{\mathrm{split}}$ and Robin or free-end boundary conditions lie outside the scope of this work.

## Contents

| Path | What it is |
|:--|:--|
| `paper.md`, `euler-bernoulli-beam-green-diagonal-split-thresholds.pdf` | the research paper |
| `intro/intro.md`, `intro/intro.pdf` | an introduction for non-specialists |
| `lean/` | Lean 4 formalization on Mathlib v4.36.0 with compact `Challenge.lean` |
| `code/` | zero-libm C99 certifier, pure-Python SymPy/mpmath checks, and figure script |
| `figures/` | the three figures, as PDF and PNG |
| `results/` | outputs of the checks, C99 parity log, boundary scan, and checksums |
| `PROVENANCE.md` | how the paper was made, lemma inventory, and priority audit |

## Verification

```
pip install -r code/requirements.txt
make check      # pure-Python SymPy and 55-digit mpmath verification
make c99        # zero-libm C99 certifier (-O0 == -O2 == UBSan+ASan, FMA=0, --selftest)
make figures    # redraws the three figures
make pdf        # needs pandoc and xelatex
make lean       # needs elan; verifies 0 sorry and standard axioms via leanchecker
```

The Lean 4 project builds with zero `sorry` and only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It formalizes the rational stationary curves, the dual-curvature polynomial factorizations, the global Möbius positivity certificates on $[0, 1]$, and the abstract dual minimax sufficiency theorem.

## Cite as

Michaël Perreault, *Exact Load-Split and Optimal Design-Split Thresholds for the 1D Euler-Bernoulli Beam Green's Diagonal Minimax*, research paper, version 1.0.1, 2026. See `CITATION.cff`.

## Licenses

The text and figures are licensed under CC BY 4.0 (`LICENSE-paper.md`). The code and the Lean project are licensed under the MIT License (`LICENSE`).
