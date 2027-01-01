# Exponential Anticoncentration of the Permanent of a Random Sign Matrix

## Overview & Original Problem
For an $n \times n$ matrix $M_n$ with independent uniformly random $\pm 1$ entries, Hunter, Kwan, and Sauermann (2025) proved that its permanent exhibits exponential anticoncentration: there exists an absolute constant $c > 0$ such that for every $n \ge 1$ and every $x \in \mathbb{Z}$,
$$\mathbb{P}(\operatorname{perm}(M_n) = x) \le e^{-c n}.$$
In particular, $\mathbb{P}(\operatorname{perm}(M_n) = 0) \le e^{-c n}$, establishing exponential decay toward Vu's conjecture (Conjecture 6.12 in *Recent progress in combinatorial random matrix theory*, `arXiv:2005.02797`).

This repository provides a complete, self-contained Lean 4 formalization of `Arxiv.«2005.02797».vu_permanent.variants.exponential` (together with the canonical-identifier alias `Arxiv.vu_permanent.variants.exponential` required by Palomar comparator target validation) using only the three standard axioms `[propext, Classical.choice, Quot.sound]`.

## Formalized Statement(s)
Target declaration adapted verbatim from [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/374e25f372e307c1ba4b994f8cceec6167619b39/FormalConjectures/Arxiv/2005.02797/ZeroPermanent.lean) (commit `374e25f372e307c1ba4b994f8cceec6167619b39`):
- `Arxiv.«2005.02797».vu_permanent.variants.exponential` — **EXACT** match with upstream statement.
- `Arxiv.vu_permanent.variants.exponential` — **EXACT** canonical-identifier alias (Palomar comparator disallows guillemet-escaped path components in `theorem_names`).

- **Scope**: Full proof of the exponential anticoncentration bound `vu_permanent.variants.exponential` (0 `sorry` in `Solution.lean`; `Challenge.lean` intentionally retains the `sorry` placeholder for comparator statement verification). Other theorems in the upstream file (such as `vu_permanent.variants.zero_probability_iff`) are outside the scope of this repository.
- **Conditionality**: Unconditional (depends only on `[propext, Classical.choice, Quot.sound]`).

## Mathematical Sources & Existing Formalizations
- **Original Proof**: Zach Hunter, Matthew Kwan, and Lisa Sauermann, *Exponential anticoncentration of the permanent*, `arXiv:2509.22577` (2025), Theorem 1.1 / Theorem 1.2.
- **Conjecture Source**: Van H. Vu, *Recent progress in combinatorial random matrix theory*, `arXiv:2005.02797` (2020), Conjecture 6.12.
- **Upstream Statement**: `google-deepmind/formal-conjectures`, `FormalConjectures/Arxiv/2005.02797/ZeroPermanent.lean` (commit `374e25f372e307c1ba4b994f8cceec6167619b39`).
- **Existing Lean Formalizations**: None known for `Arxiv.«2005.02797».vu_permanent.variants.exponential` at upstream commit `374e25f372e307c1ba4b994f8cceec6167619b39`.

## Proof Strategy
`Solution.lean` implements the full Hunter–Kwan–Sauermann (2025) proof in three self-contained stages:
1. **Stage 1 — Relative Kesten–Rogozin–Halász Anticoncentration**: Develops finite-distribution convolution and concentration functions `Q`, Fourier inversion at zero over `ZMod`, iterated Cauchy–Davenport lower bounds (`cauchy_davenport_iter`), i.i.d. modular anticoncentration (`kesten_iid_zmod`), symmetrized concentration (`kesten_symm`), and the full relative anticoncentration chain (`corollary_3_3`, `theorem_3_1`, `corollary_3_6_half`) for Rademacher sums.
2. **Stage 2 — Permanent Recursion Framework & Laplace Expansion**: Defines the extended $(n+T) \times (n+T)$ matrix model with $T$ fixed nonzero-permanent bottom rows and $n$ random $\pm 1$ top rows (`FixedRows`, `RandRows`, `combineMat`, `permProb`, `permMaxProb`), proves the Laplace expansion identity (Fact 4.2), defines the column-deletion anticoncentration event `eventE`, and establishes `lemma_4_3`, `prob_step_eventE`, `prop_2_3` ($q_n \le (1/2 + o(1)) q_{n-1}$ base step), `lemma_4_4`, and `lemma_4_6`.
3. **Stage 3 — Parental/Non-Parental Thinning, Event Decomposition & Exponential Induction**: Proves the parental/non-parental row-modification anticoncentration bound (`not_parental_prob_le`, `modified_row_perm_prob_le`), the key thinned-event bound (`lemma_4_5` for $p = 1/2$), the upper-tail and $t = 16$ bounds (`eq_4_9`, `eq_4_10`), the descending threshold sequence `alphaSeq` ($t = 16, \alpha_{16} = 1/600$), the event decomposition (`permProb_event_decomp`), the main recursive inequality (`theorem_2_2`), and the strong induction yielding `permMaxProb_exp_bound`, `signPermanent_prob_exp_bound`, and the target declarations `Arxiv.«2005.02797».vu_permanent.variants.exponential` and `Arxiv.vu_permanent.variants.exponential`.

## Reproduction
- **Lean toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib revision**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

```bash
lake build Challenge Solution
```

## Attribution & AI Disclosure
Hong Haomiao directed the project, established the research selection criteria, coordinated the AI-assisted workflow, and maintains the repository. Gemini Neon generated and refined the Lean formalization and assisted with verification under human direction.

## License
Apache-2.0 (see `LICENSE`).
