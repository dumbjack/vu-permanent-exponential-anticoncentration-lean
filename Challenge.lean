/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib

/-!
# Exponential anticoncentration of the permanent of a random sign matrix

Challenge statement for `Arxiv.«2005.02797».vu_permanent.variants.exponential` from
`FormalConjectures/Arxiv/2005.02797/ZeroPermanent.lean`
(pinned at `google-deepmind/formal-conjectures` commit `374e25f372e307c1ba4b994f8cceec6167619b39`).

*References:*
- V. H. Vu, *Recent progress in combinatorial random matrix theory*,
  [Conjecture 6.12](https://arxiv.org/pdf/2005.02797#page=11).
- Z. Hunter, M. Kwan and L. Sauermann, *Exponential anticoncentration of the permanent*,
  [Theorem 1.1](https://arxiv.org/abs/2509.22577).
-/

@[expose] public section

namespace Arxiv.«2005.02797»

open Filter
open scoped Topology NNRat

/-- The integer permanent of a square sign matrix, with true representing $+1$. -/
def signPermanent {n : ℕ} (a : Fin n → Fin n → Bool) : ℤ :=
  (Matrix.of fun i j ↦ if a i j then (1 : ℤ) else -1).permanent

/-- The exact probability of permanent $x$ under independent uniform signs in every entry. -/
def permanentProbability (n : ℕ) (x : ℤ) : ℚ≥0 :=
  (Finset.univ.filter fun a : Fin n → Fin n → Bool ↦ signPermanent a = x).dens

/-- Hunter, Kwan and Sauermann's exponential bound holds with one absolute rate for every
matrix order and every possible value of the permanent. -/
theorem vu_permanent.variants.exponential : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ x : ℤ,
    (permanentProbability n x : ℝ) ≤ Real.exp (-c * n) := by
  sorry

end Arxiv.«2005.02797»

namespace Arxiv

open Filter
open scoped Topology NNRat

/-- Canonical-identifier alias for `Arxiv.«2005.02797».signPermanent` required by
Palomar comparator target validation (which disallows guillemet-escaped components). -/
def signPermanent {n : ℕ} (a : Fin n → Fin n → Bool) : ℤ :=
  (Matrix.of fun i j ↦ if a i j then (1 : ℤ) else -1).permanent

/-- Canonical-identifier alias for `Arxiv.«2005.02797».permanentProbability` required by
Palomar comparator target validation (which disallows guillemet-escaped components). -/
def permanentProbability (n : ℕ) (x : ℤ) : ℚ≥0 :=
  (Finset.univ.filter fun a : Fin n → Fin n → Bool ↦ signPermanent a = x).dens

/-- Canonical-identifier alias for `Arxiv.«2005.02797».vu_permanent.variants.exponential`
required by Palomar comparator target validation (which disallows guillemet-escaped components). -/
theorem vu_permanent.variants.exponential : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ x : ℤ,
    (permanentProbability n x : ℝ) ≤ Real.exp (-c * n) := by
  sorry

end Arxiv
