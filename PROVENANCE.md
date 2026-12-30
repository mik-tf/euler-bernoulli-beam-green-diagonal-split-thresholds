# Provenance

Author model family: Gemini (Google)
Referee model family: ChatGPT (OpenAI)
Priority auditor model family: ChatGPT (OpenAI)

## Commit log

| Date (UTC) | Commit | Milestone |
|---|---|---|
| 2026-12-30 | 8f59348 | Initial proof, Lean 4 formalization, C99 certifier, Python checks, and figures |
| 2026-12-30 | efdfa98 | Round 1 referee fixes: hinged sign proof, outward-rounded C99 brackets, symmetric two-spring onset proof, 16-page layout |
| 2026-12-30 | cfe4bc8 | Round 2 referee fixes: Theorem 1 variational squeeze and separately affine pairing, Lean Challenge/Stationary domain scoping, proof inventory completion, and C99/Python verification scoping |

## Authorship

- Idea and mathematical direction: Michaël Perreault.
- AI assistance: disclosed in the paper's `Use of AI` section using canonical product-family names (`ChatGPT (OpenAI)`, `Gemini (Google)`), verified by an independent cross-family referee (`MT-431`).

## Unformalized-Prose Lemma Inventory

| Lemma / Result | Status (new or cited) | Why not in Lean/C99 | Checked by independent referee family |
|---|---|---|---|
| Lemma 1 (Weak-* continuity of the Green diagonal) | new | Sobolev compactness `H^2(0,1) -> C^1([0,1])`, boundedness of weak-* convergent masses, and subsequence extraction | ChatGPT (OpenAI) |
| Theorem 1, Part 1 (Supremum `1/b` and smooth-density relaxation) | new | Endpoint-safe measure mollification, rank-one boundary-concentration asymptotics, and strict concavity | ChatGPT (OpenAI) |
| Theorem 1, Part 2 (Necessity via Danskin + Sion minimax + uniqueness of `mu_*`) | new | Two-sided squeeze envelope, Sion's minimax theorem `[Sio58]`, endpoint exclusion via `F_nu(0)=F_nu(1)=0`, `C_0(0,1)` density, and concrete measure-theoretic sufficiency + Fubini step (`paper.md` Section 2.2); `BeamMinimax.dual_minimax_sufficient` (`lean/BeamMinimax/Stationary.lean`, stubbed in `lean/Challenge.lean`) quantifies functionals over arbitrary functions `X -> R` and assumes attainment, active equality, variational bound, interchange, sensitivity bound, and support saturation | ChatGPT (OpenAI) |
| Theorem 2 kernel, derivative sign, and Remark 4 | new | Green's kernel jump and rank-one update, analytic identification of derivative polynomials `(13)`-`(14)` from coefficient identities, sign of `D'(r)` on `(0,1)`, and monotonicity of `M(r)` on `(0, r_max)`; stationary identities `(5)`-`(6)` are in `BeamMinimax.Stationary` and Sturm counts on `(0,1)` at `M_load` are in C99 | ChatGPT (OpenAI) |
| Theorem 3 dual-weight forcing, local curvature, and two-spring onset | new | Dual-weight forcing `alpha = 1/2`, analytic identification of curvature `(18)` from coefficient identities, rank-two eigenchannel derivation of `(19)` (positive denominators by Gram positive semidefiniteness), nondegenerate peak continuation, small-`a` expansion `(20)`-`(21)`, and symmetric two-spring onset scaling; bivariate factorizations `(17)`-`(18)` and positivity on `[0, R]` with `P(r) <= 0` are in `BeamMinimax`, while Sturm isolation (`r_* < R`) and four sample two-spring comparisons (`M = 195, 339.5` and `97, 168.5`) are in C99 | ChatGPT (OpenAI) |

## Cross-Family Adversarial Priority Audit

- Auditor model family: ChatGPT (OpenAI)
- Adjacent works audited (proof bodies and intermediate estimates checked where accessible): `[CO92]` (doi:10.1137/0523015) and `[RKFDM10]` (doi:10.1016/j.physleta.2010.10.054, arXiv:1010.5360) and `[Sio58]` (doi:10.2140/pjm.1958.8.171) had full proof bodies and intermediate estimates inspected; `[OR77]` (doi:10.1016/0020-7683(77)90043-9, paywalled) was verified bibliographically and via `[CO92]`'s detailed discussion; plus six-source database searches across arXiv, OpenAlex, Crossref, Zenodo, GitHub, and Hexagon on 2026-12-30.
- Scope note: Inspected proof bodies and intermediate estimates of the accessible cited literature (`[RKFDM10]`, `[CO92]`, `[Sio58]`), not merely title/abstract keyword searches. Specifically verified that `[RKFDM10]`, `[CO92]`, and `[OR77]` (as reviewed in `[CO92]`) analyze buckling eigenvalue optimization, whereas no prior proof of the separated load-split (`M_load = 192, 96`) and optimal design-split (`M_split = 338.41878752..., 167.72662233...`) thresholds for the 4th-order Green's diagonal minimax `S_4(mu)` surfaced within the searched databases or accessible proof bodies.
- Verdict: CLEAR
