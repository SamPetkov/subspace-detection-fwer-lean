# Lean 4 formalization and scripts for finite-sample error-rate control under the discrete linear subspace model

[Hexagon 2612.01056v1](https://hexagonmath.org/2612.01056v1) · [Single-column PDF](reading-edition/main.pdf) · [LaTeX source](reading-edition/main.tex)

Companion repository for the preprint *Finite-Sample Error-Rate Control, Exact Support Recovery,
and Sharpness Obstructions under the Linear Subspace Model* (Samuil Petkov).

<!-- mathematical-illustration -->
## How can a detector miss both pulses in a four-sample signal?

Two identical pulses occupy samples 1–2 and 3–4. A detector scores each adjacent pair by its squared sum divided by two. With four equal readings, all three pairs tie. Raise the middle readings slightly and the middle pair wins. The detector removes every overlapping pair, losing both true starts.

For a discrete, one-dimensional version of Mor Waknin and coauthors’ greedy detector in white Gaussian noise, the paper bounds false detections and the chance of finding every true start. The guarantees require a limit on how well a shifted window can match **two** pulses together. Here that condition fails. As signal strength grows, the lower bound on the chance of selecting only the middle pair approaches one quarter.

![Four readings rise and fall in pairs. When the middle pair has the largest score, the detector selects start 2 and erases starts 1 and 3.](docs/intuition/motion.gif)

The animation computes the scores and choices for one way of perturbing the pulses in Theorem 1.3(d), while the probability bound concerns random Gaussian noise. [Reproduce the animation](docs/intuition/make_motion.py)
<!-- /mathematical-illustration -->

## Contents

| File | What it is |
|---|---|
| `Proof.lean` | Self-contained Lean 4 formalization (14,213 lines). SHA-256 `e676ba008810ea7076468c826775b8820ed0cafc903725ea2270b6b7a33ff8fb`, as cited in the paper. |
| `CheckAxioms.lean` | Prints the axioms used by the two main theorems. |
| `scripts/verify_ce.py`, `scripts/scout.py`, `scripts/explore.py`, `scripts/hunt_ce.py`, `scripts/hunt_ce_deep.py` | Python scripts for the numerical checks in Section 7 of the paper (not formally verified). |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Lean 4.27.0 with Mathlib `v4.27.0` (commit `a3a10db0e9d66acbebf76c5e6a135066525ac900`). |

## Main theorems

`SolveAll.LinearSubspaceFiniteSampleFWERPower` states Theorems 1.1 and 1.2 of the paper. For every
model `M : LinearSubspaceModel n d r K` (discrete 1D signal of length `n`, objects of length `d` in a
known `r`-dimensional subspace with orthonormal basis `U`, separation `s_min ≥ d`, white Gaussian
noise `N(0, σ² I_n)` with known `σ`, and the shift-incoherence hypothesis `γ(U, s_min) < 1`) and for
both null calibration modes (score block-max and coordinate block-max), it proves:
Bonferroni FWER `≤ α + δ_n^FWER`; FWER `≤ α` when `K = 0` or `γ_1(U) = 0`; Bonferroni exact
support-recovery power `≥ 1 − β_n^Bon`; and, for `K ≥ 1` and every `ε > 0`, BH power
`≥ 1 − β_n^BH`, `FDR ≤ FDR^ub(ε)` and `mFDR ≤ mFDR^ub(ε)`, with the explicit bounds of the paper.

`SolveAll.LinearSubspaceSharpnessObstructions` states Theorem 1.3 of the paper: (a) an explicit
model with `α = 1/20` and Bonferroni FWER `> 1/20` in both modes; (b) the identity
`mFDR_BH = (α + α²)/(1 + α²) > α` at `d = r = 1`, `K = 0`, `n = 2`; (c) `γ_1(U) = 1` for every
orthonormal `U` with `2r ≥ d + 2`; (d) a two-object bridge example with `γ_1(U) = 1/2`,
`γ(U, 2) = 1`, where greedy extraction returns only the false index 2 with probability at least
`1/4 − 4 exp(−μ²/(16σ²))`.

Greedy peak extraction breaks ties by smallest index. The file builds its own probability
foundations (real exponential and logarithm, Borel σ-algebras, probability measures, a dyadic
expectation and non-negative integral, product measures, a uniform law on [0, 1], Lebesgue and
Gaussian integrals, Givens-rotation invariance of the standard Gaussian vector) on top of Mathlib's
real numbers, linear algebra, topology, outer measures and measurable spaces, instead of Mathlib's
measure-theory and probability libraries. No lemma identifying these objects with Mathlib's
Gaussian product measure is included; Section 8 of the paper describes them. Corollary 1.4 and
Section 7 of the paper, and the Python scripts, are not formalized.

## Checking

```
lake exe cache get
lake build
lake env lean CheckAxioms.lean
```

Expected axiom output for both declarations: `[propext, Classical.choice, Quot.sound]`. The file
contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by` or `extern`.

This repository is not registered on the Palomar registry: its statement depends on the custom
foundations above, which exceed Palomar's Challenge-file limits.

## AI use

The formalization, scripts and paper were produced by Google Gemini 4 Neon (via Google Antigravity
agents) under the author's direction; Anthropic Claude (Claude Opus 5.5) was used for read-only
audits and for applying the resulting corrections. See the AI-use statement in the paper.
