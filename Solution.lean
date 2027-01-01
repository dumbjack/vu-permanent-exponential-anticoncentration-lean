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

Self-contained Lean 4 formalization of Hunter, Kwan, and Sauermann's theorem
(`arXiv:2509.22577`, Theorem 1.1): there exists an absolute constant $c > 0$ such that for
every $n \ge 1$ and every $x \in \mathbb{Z}$, a uniformly random $n \times n$ matrix with
$\pm 1$ entries satisfies $\mathbb{P}[\operatorname{per}(A_n) = x] \le e^{-cn}$.
-/

@[expose] public section

namespace VuPermanentProof

open Finset BigOperators
open scoped Pointwise

/-! ## Part 1: Finitely Supported Distributions on `ℤ` and Relative Anticoncentration -/

/-- A finitely supported probability distribution on `ℤ`. -/
structure FinDist where
  supp : Finset ℤ
  w : ℤ → ℝ
  w_nonneg : ∀ z, 0 ≤ w z
  w_zero_outside : ∀ z, z ∉ supp → w z = 0
  sum_w : ∑ z ∈ supp, w z = 1

namespace FinDist

lemma supp_nonempty (μ : FinDist) : μ.supp.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have := μ.sum_w
  rw [h, Finset.sum_empty] at this
  norm_num at this

lemma w_le_one (μ : FinDist) (z : ℤ) : μ.w z ≤ 1 := by
  by_cases hz : z ∈ μ.supp
  · calc μ.w z ≤ ∑ x ∈ μ.supp, μ.w x :=
          Finset.single_le_sum (fun x _ => μ.w_nonneg x) hz
      _ = 1 := μ.sum_w
  · rw [μ.w_zero_outside z hz]; norm_num

lemma sum_subset_eq (μ : FinDist) {s : Finset ℤ} (hs : μ.supp ⊆ s) :
    ∑ z ∈ s, μ.w z = 1 := by
  rw [← Finset.sum_subset hs (fun z _ hz => μ.w_zero_outside z hz), μ.sum_w]

lemma sum_mul_subset_eq {α : Type*} [AddCommMonoid α] [Module ℝ α]
    (μ : FinDist) {s : Finset ℤ} (hs : μ.supp ⊆ s) (f : ℤ → α) :
    ∑ z ∈ s, μ.w z • f z = ∑ z ∈ μ.supp, μ.w z • f z := by
  symm
  exact Finset.sum_subset hs (fun z _ hz => by simp [μ.w_zero_outside z hz])

/-- Maximum point probability $Q[\mu] = \max_z \mu(z)$. -/
noncomputable def Q (μ : FinDist) : ℝ :=
  μ.supp.sup' μ.supp_nonempty μ.w

lemma w_le_Q (μ : FinDist) (z : ℤ) : μ.w z ≤ μ.Q := by
  by_cases hz : z ∈ μ.supp
  · exact Finset.le_sup' μ.w hz
  · rw [μ.w_zero_outside z hz]
    obtain ⟨x, hx⟩ := μ.supp_nonempty
    exact le_trans (μ.w_nonneg x) (Finset.le_sup' μ.w hx)

lemma Q_le_iff (μ : FinDist) {r : ℝ} : μ.Q ≤ r ↔ ∀ z : ℤ, μ.w z ≤ r := by
  constructor
  · intro h z; exact le_trans (μ.w_le_Q z) h
  · intro h; exact Finset.sup'_le _ _ (fun z _ => h z)

lemma Q_nonneg (μ : FinDist) : 0 ≤ μ.Q := by
  obtain ⟨x, hx⟩ := μ.supp_nonempty
  exact le_trans (μ.w_nonneg x) (μ.w_le_Q x)

lemma Q_le_one (μ : FinDist) : μ.Q ≤ 1 :=
  μ.Q_le_iff.mpr μ.w_le_one

/-- Point mass at `a : ℤ`. -/
def delta (a : ℤ) : FinDist where
  supp := {a}
  w := fun z => if z = a then 1 else 0
  w_nonneg := fun z => by split_ifs <;> norm_num
  w_zero_outside := fun z hz => by
    simp only [Finset.mem_singleton] at hz
    simp [hz]
  sum_w := by simp

/-- Negation of a distribution: `-X`. -/
def neg (μ : FinDist) : FinDist where
  supp := μ.supp.image Neg.neg
  w := fun z => μ.w (-z)
  w_nonneg := fun z => μ.w_nonneg (-z)
  w_zero_outside := fun z hz => by
    apply μ.w_zero_outside
    intro h
    apply hz
    exact Finset.mem_image.mpr ⟨-z, h, neg_neg z⟩
  sum_w := by
    rw [Finset.sum_image (fun x _ y _ h => neg_inj.mp h)]
    simp [μ.sum_w]

/-- Convolution of two independent distributions: `X + Y`. -/
def conv (μ ν : FinDist) : FinDist where
  supp := μ.supp + ν.supp
  w := fun z => ∑ x ∈ μ.supp, μ.w x * ν.w (z - x)
  w_nonneg := fun z => Finset.sum_nonneg (fun x _ => mul_nonneg (μ.w_nonneg x) (ν.w_nonneg _))
  w_zero_outside := fun z hz => by
    apply Finset.sum_eq_zero
    intro x hx
    have hzx : z - x ∉ ν.supp := by
      intro hmem
      apply hz
      exact Finset.mem_add.mpr ⟨x, hx, z - x, hmem, add_sub_cancel x z⟩
    rw [ν.w_zero_outside _ hzx, mul_zero]
  sum_w := by
    rw [Finset.sum_comm]
    have hinner : ∀ x ∈ μ.supp, ∑ z ∈ μ.supp + ν.supp, μ.w x * ν.w (z - x) = μ.w x := by
      intro x hx
      rw [← Finset.mul_sum]
      have hsub : ν.supp ⊆ (μ.supp + ν.supp).image (fun z => z - x) := by
        intro y hy
        exact Finset.mem_image.mpr ⟨x + y, Finset.add_mem_add hx hy, by ring⟩
      have hsum : ∑ z ∈ μ.supp + ν.supp, ν.w (z - x) = 1 := by
        have h1 : ∑ z ∈ μ.supp + ν.supp, ν.w (z - x) =
            ∑ y ∈ (μ.supp + ν.supp).image (fun z => z - x), ν.w y := by
          symm
          exact Finset.sum_image (fun a _ b _ h => sub_left_inj.mp h)
        rw [h1, ν.sum_subset_eq hsub]
      rw [hsum, mul_one]
    rw [Finset.sum_congr rfl hinner, μ.sum_w]

/-- Symmetrization `X - X'`. -/
def symm (μ : FinDist) : FinDist := conv μ (neg μ)

lemma symm_w_zero (μ : FinDist) : (symm μ).w 0 = ∑ x ∈ μ.supp, (μ.w x) ^ 2 := by
  simp [symm, conv, neg, sq]

lemma symm_w_zero_pos (μ : FinDist) : 0 < (symm μ).w 0 := by
  rw [symm_w_zero]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq μ.supp (fun _ => (1 : ℝ)) μ.w
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, μ.sum_w] at hcs
  have hcard : (0 : ℝ) < μ.supp.card := Nat.cast_pos.mpr μ.supp_nonempty.card_pos
  nlinarith

lemma symm_w_zero_le_Q (μ : FinDist) : (symm μ).w 0 ≤ μ.Q := by
  rw [symm_w_zero]
  calc ∑ x ∈ μ.supp, (μ.w x) ^ 2
      = ∑ x ∈ μ.supp, μ.w x * μ.w x := by simp [sq]
    _ ≤ ∑ x ∈ μ.supp, μ.w x * μ.Q := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_left (μ.w_le_Q x) (μ.w_nonneg x)
    _ = (∑ x ∈ μ.supp, μ.w x) * μ.Q := (Finset.sum_mul ..).symm
    _ = μ.Q := by rw [μ.sum_w, one_mul]

/-- Fact 3.4: `Q[X + Y] ≤ Q[X]`. -/
lemma Q_conv_le_left (μ ν : FinDist) : (conv μ ν).Q ≤ μ.Q := by
  rw [Q_le_iff]
  intro z
  change ∑ x ∈ μ.supp, μ.w x * ν.w (z - x) ≤ μ.Q
  calc ∑ x ∈ μ.supp, μ.w x * ν.w (z - x)
      ≤ ∑ x ∈ μ.supp, μ.Q * ν.w (z - x) := by
        apply Finset.sum_le_sum
        intro x _
        exact mul_le_mul_of_nonneg_right (μ.w_le_Q x) (ν.w_nonneg _)
    _ = μ.Q * ∑ x ∈ μ.supp, ν.w (z - x) := (Finset.mul_sum ..).symm
    _ ≤ μ.Q * 1 := by
        apply mul_le_mul_of_nonneg_left _ μ.Q_nonneg
        have h1 : ∑ x ∈ μ.supp, ν.w (z - x) = ∑ y ∈ μ.supp.image (fun x => z - x), ν.w y := by
          symm
          exact Finset.sum_image (fun a _ b _ h => by omega)
        rw [h1]
        calc ∑ y ∈ μ.supp.image (fun x => z - x), ν.w y
            ≤ ∑ y ∈ (μ.supp.image (fun x => z - x)) ∪ ν.supp, ν.w y :=
              Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
                (fun y _ _ => ν.w_nonneg y)
          _ = 1 := ν.sum_subset_eq Finset.subset_union_right
    _ = μ.Q := mul_one _

lemma conv_w_comm (μ ν : FinDist) (z : ℤ) : (conv μ ν).w z = (conv ν μ).w z := by
  change ∑ x ∈ μ.supp, μ.w x * ν.w (z - x) = ∑ y ∈ ν.supp, ν.w y * μ.w (z - y)
  let S := μ.supp ∪ ν.supp.image (fun y => z - y)
  have hL : ∑ x ∈ μ.supp, μ.w x * ν.w (z - x) = ∑ x ∈ S, μ.w x * ν.w (z - x) := by
    apply Finset.sum_subset Finset.subset_union_left
    intro x _ hx
    rw [μ.w_zero_outside x hx, zero_mul]
  have hR : ∑ y ∈ ν.supp, ν.w y * μ.w (z - y) = ∑ x ∈ S, μ.w x * ν.w (z - x) := by
    have hsub : ν.supp.image (fun y => z - y) ⊆ S := Finset.subset_union_right
    rw [← Finset.sum_subset hsub]
    · rw [Finset.sum_image (fun a _ b _ h => by omega)]
      apply Finset.sum_congr rfl
      intro y _
      rw [sub_sub_cancel, mul_comm]
    · intro x _ hx
      have hzx : z - x ∉ ν.supp := by
        intro hmem
        apply hx
        exact Finset.mem_image.mpr ⟨z - x, hmem, sub_sub_cancel z x⟩
      rw [ν.w_zero_outside _ hzx, mul_zero]
  rw [hL, hR]

lemma Q_conv_comm (μ ν : FinDist) : (conv μ ν).Q = (conv ν μ).Q := by
  apply le_antisymm
  · rw [Q_le_iff]; intro z; rw [conv_w_comm]; exact (conv ν μ).w_le_Q z
  · rw [Q_le_iff]; intro z; rw [conv_w_comm]; exact (conv μ ν).w_le_Q z

lemma Q_conv_le_right (μ ν : FinDist) : (conv μ ν).Q ≤ ν.Q := by
  rw [Q_conv_comm]; exact Q_conv_le_left ν μ

/-- Lemma 3.5: `Q[X + Y] ≤ √P[X = X'] * √P[Y = Y']`. -/
lemma Q_conv_le_sqrt_symm (μ ν : FinDist) :
    (conv μ ν).Q ≤ Real.sqrt ((symm μ).w 0) * Real.sqrt ((symm ν).w 0) := by
  rw [Q_le_iff]
  intro z
  change ∑ x ∈ μ.supp, μ.w x * ν.w (z - x) ≤
      Real.sqrt ((symm μ).w 0) * Real.sqrt ((symm ν).w 0)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq μ.supp μ.w (fun x => ν.w (z - x))
  have h1 : ∑ x ∈ μ.supp, (μ.w x) ^ 2 = (symm μ).w 0 := (symm_w_zero μ).symm
  have h2 : ∑ x ∈ μ.supp, (ν.w (z - x)) ^ 2 ≤ (symm ν).w 0 := by
    rw [symm_w_zero]
    have himg : ∑ x ∈ μ.supp, (ν.w (z - x)) ^ 2 =
        ∑ y ∈ μ.supp.image (fun x => z - x), (ν.w y) ^ 2 := by
      symm; exact Finset.sum_image (fun a _ b _ h => by omega)
    rw [himg]
    calc ∑ y ∈ μ.supp.image (fun x => z - x), (ν.w y) ^ 2
        ≤ ∑ y ∈ (μ.supp.image (fun x => z - x)) ∪ ν.supp, (ν.w y) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun _ _ _ => sq_nonneg _)
      _ = ∑ y ∈ ν.supp, (ν.w y) ^ 2 := by
          symm
          apply Finset.sum_subset Finset.subset_union_right
          intro y _ hy; simp [ν.w_zero_outside y hy]
  have hnonneg : 0 ≤ ∑ x ∈ μ.supp, μ.w x * ν.w (z - x) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (μ.w_nonneg x) (ν.w_nonneg _))
  have hsq : (∑ x ∈ μ.supp, μ.w x * ν.w (z - x)) ^ 2 ≤ (symm μ).w 0 * (symm ν).w 0 := by
    calc (∑ x ∈ μ.supp, μ.w x * ν.w (z - x)) ^ 2
        ≤ (∑ x ∈ μ.supp, (μ.w x) ^ 2) * (∑ x ∈ μ.supp, (ν.w (z - x)) ^ 2) := hcs
      _ ≤ (symm μ).w 0 * (symm ν).w 0 := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left h2 ((symm μ).w_nonneg 0)
  rw [← Real.sqrt_mul ((symm μ).w_nonneg 0)]
  exact Real.le_sqrt_of_sq_le hsq

lemma symm_neg_w_zero (μ : FinDist) : (symm (neg μ)).w 0 = (symm μ).w 0 := by
  rw [symm_w_zero, symm_w_zero]
  simp only [neg]
  rw [Finset.sum_image (fun a _ b _ h => neg_inj.mp h)]
  simp

lemma Q_symm_le (μ : FinDist) : (symm μ).Q ≤ (symm μ).w 0 := by
  have h := Q_conv_le_sqrt_symm μ (neg μ)
  rw [symm_neg_w_zero, Real.mul_self_sqrt ((symm μ).w_nonneg 0)] at h
  exact h

/-- Iterated convolution of a list of distributions. -/
def listConv : List FinDist → FinDist
  | [] => delta 0
  | μ :: l => conv μ (listConv l)

/-- Uniform `±c` distribution (representing `c * ξ` where `ξ ∈ {-1, 1}` uniformly). -/
noncomputable def uniformSign (c : ℤ) : FinDist where
  supp := {c, -c}
  w := fun z =>
    if c = 0 then (if z = 0 then 1 else 0)
    else (if z = c ∨ z = -c then (1 / 2 : ℝ) else 0)
  w_nonneg := fun z => by split_ifs <;> norm_num
  w_zero_outside := fun z hz => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
    by_cases hc : c = 0
    · simp only [hc, ite_true]
      have hz0 : z ≠ 0 := by intro h; exact hz.1 (by omega)
      simp [hz0]
    · simp only [hc, ite_false]
      have hne : ¬ (z = c ∨ z = -c) := by rintro (rfl | rfl); exact hz.1 rfl; exact hz.2 rfl
      simp [hne]
  sum_w := by
    by_cases hc : c = 0
    · subst hc; simp
    · have hne : c ≠ -c := by omega
      rw [Finset.sum_pair hne]
      simp [hc]
      norm_num

lemma Q_uniformSign_of_ne_zero {c : ℤ} (hc : c ≠ 0) : (uniformSign c).Q = 1 / 2 := by
  apply le_antisymm
  · rw [Q_le_iff]; intro z; simp [uniformSign, hc]; split_ifs <;> norm_num
  · have h := (uniformSign c).w_le_Q c
    have hw : (uniformSign c).w c = 1 / 2 := by simp [uniformSign, hc]
    linarith

/-! ### Discrete Fourier Analysis on `ZMod P` and Kesten's Theorem 3.2 -/

/-- Complex characteristic function on `ZMod P`. -/
noncomputable def charFun (P : ℕ) (μ : FinDist) (a : ZMod P) : ℂ :=
  ∑ z ∈ μ.supp, (μ.w z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * z : ℤ) : ℂ) / (P : ℂ))

lemma norm_charFun_le_one (P : ℕ) (μ : FinDist) (a : ZMod P) : ‖charFun P μ a‖ ≤ 1 := by
  unfold charFun
  calc ‖∑ z ∈ μ.supp, (μ.w z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * z : ℤ) : ℂ) / (P : ℂ))‖
      ≤ ∑ z ∈ μ.supp, ‖(μ.w z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * z : ℤ) : ℂ) / (P : ℂ))‖ :=
        norm_sum_le _ _
    _ = ∑ z ∈ μ.supp, μ.w z := by
        apply Finset.sum_congr rfl
        intro z _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (μ.w_nonneg z)]
        have harg : (2 * Real.pi * Complex.I * (((a.val : ℤ) * z : ℤ) : ℂ) / (P : ℂ)) =
            (((2 * Real.pi * (((a.val : ℤ) * z : ℤ) : ℝ) / (P : ℝ)) : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, mul_one]
    _ = 1 := μ.sum_w

lemma charFun_eq_sum_superset (P : ℕ) (μ : FinDist) {s : Finset ℤ} (hs : μ.supp ⊆ s) (a : ZMod P) :
    charFun P μ a = ∑ z ∈ s, (μ.w z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * z : ℤ) : ℂ) / (P : ℂ)) := by
  unfold charFun
  exact Finset.sum_subset hs (fun z _ hz => by simp [μ.w_zero_outside z hz])

lemma charFun_conv (P : ℕ) (μ ν : FinDist) (a : ZMod P) :
    charFun P (conv μ ν) a = charFun P μ a * charFun P ν a := by
  unfold charFun
  rw [Finset.sum_mul]
  have h1 : ∀ x ∈ μ.supp,
      (μ.w x : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * x : ℤ) : ℂ) / (P : ℂ)) *
        (∑ y ∈ ν.supp, (ν.w y : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * y : ℤ) : ℂ) / (P : ℂ))) =
      ∑ y ∈ ν.supp, ((μ.w x * ν.w y : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * (x + y) : ℤ) : ℂ) / (P : ℂ)) := by
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    push_cast
    have hexp : Complex.exp (2 * ↑Real.pi * Complex.I * (↑a.val * ↑x) / ↑P) *
        Complex.exp (2 * ↑Real.pi * Complex.I * (↑a.val * ↑y) / ↑P) =
        Complex.exp (2 * ↑Real.pi * Complex.I * (↑a.val * (↑x + ↑y)) / ↑P) := by
      rw [← Complex.exp_add]; congr 1; ring
    calc (μ.w x : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * (↑a.val * ↑x) / ↑P) *
          ((ν.w y : ℂ) * Complex.exp (2 * ↑Real.pi * Complex.I * (↑a.val * ↑y) / ↑P))
        = (μ.w x : ℂ) * (ν.w y : ℂ) *
            (Complex.exp (2 * ↑Real.pi * Complex.I * (↑a.val * ↑x) / ↑P) *
             Complex.exp (2 * ↑Real.pi * Complex.I * (↑a.val * ↑y) / ↑P)) := by ring
      _ = (μ.w x : ℂ) * (ν.w y : ℂ) *
            Complex.exp (2 * ↑Real.pi * Complex.I * (↑a.val * (↑x + ↑y)) / ↑P) := by rw [hexp]
  rw [Finset.sum_congr rfl h1]
  -- Now match LHS
  change ∑ z ∈ μ.supp + ν.supp, ((∑ x ∈ μ.supp, μ.w x * ν.w (z - x) : ℝ) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * z : ℤ) : ℂ) / (P : ℂ)) = _
  simp_rw [Complex.ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  have hsub : ν.supp ⊆ (μ.supp + ν.supp).image (fun z => z - x) := by
    intro y hy
    exact Finset.mem_image.mpr ⟨x + y, Finset.add_mem_add hx hy, by ring⟩
  have hre : ∑ z ∈ μ.supp + ν.supp, ((μ.w x * ν.w (z - x) : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * z : ℤ) : ℂ) / (P : ℂ)) =
      ∑ y ∈ (μ.supp + ν.supp).image (fun z => z - x), ((μ.w x * ν.w y : ℝ) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * (x + y) : ℤ) : ℂ) / (P : ℂ)) := by
    symm
    rw [Finset.sum_image (fun u _ v _ h => sub_left_inj.mp h)]
    apply Finset.sum_congr rfl
    intro z _
    rw [add_sub_cancel]
  rw [hre]
  symm
  exact Finset.sum_subset hsub (fun y _ hy => by simp [ν.w_zero_outside y hy])

lemma charFun_neg (P : ℕ) (μ : FinDist) (a : ZMod P) :
    charFun P (neg μ) a = starRingEnd ℂ (charFun P μ a) := by
  unfold charFun
  simp only [neg, map_sum, map_mul, Complex.conj_ofReal]
  rw [Finset.sum_image (fun x _ y _ h => neg_inj.mp h)]
  apply Finset.sum_congr rfl
  intro z _
  rw [neg_neg]
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast, map_natCast]
  push_cast; ring

lemma charFun_symm (P : ℕ) (μ : FinDist) (a : ZMod P) :
    charFun P (symm μ) a = (‖charFun P μ a‖ ^ 2 : ℝ) := by
  unfold symm
  rw [charFun_conv, charFun_neg, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma charFun_listConv (P : ℕ) (l : List FinDist) (a : ZMod P) :
    charFun P (listConv l) a = (l.map fun μ => charFun P μ a).prod := by
  induction l with
  | nil => simp [listConv, charFun, delta]
  | cons μ t ih => simp [listConv, charFun_conv, ih]

/-- Real nonnegative characteristic function `φ(a) = ‖charFun P μ a‖² = Re(charFun P (symm μ) a)`. -/
noncomputable def phi (P : ℕ) (μ : FinDist) (a : ZMod P) : ℝ :=
  ‖charFun P μ a‖ ^ 2

lemma phi_nonneg (P : ℕ) (μ : FinDist) (a : ZMod P) : 0 ≤ phi P μ a := sq_nonneg _

lemma phi_le_one (P : ℕ) (μ : FinDist) (a : ZMod P) : phi P μ a ≤ 1 := by
  have h := norm_charFun_le_one P μ a
  unfold phi
  nlinarith [norm_nonneg (charFun P μ a)]

lemma phi_eq_sum_cos (P : ℕ) (μ : FinDist) (a : ZMod P) :
    phi P μ a = ∑ y ∈ (symm μ).supp, (symm μ).w y * Real.cos (2 * Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ)) := by
  have h1 : (phi P μ a : ℂ) = charFun P (symm μ) a := (charFun_symm P μ a).symm
  have h2 := congrArg Complex.re h1
  simp only [Complex.ofReal_re] at h2
  rw [h2]
  unfold charFun
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro y _
  let θ : ℝ := 2 * Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ)
  have harg : 2 * Real.pi * Complex.I * (((a.val : ℤ) * y : ℤ) : ℂ) / (P : ℂ) =
      (θ : ℂ) * Complex.I := by
    dsimp only [θ]; push_cast; ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, add_zero, mul_one]
  rfl

/-- Orthogonality of characters on `ZMod P`: `∑_{a : ZMod P} e^{2π i a z / P} = P` if `P ∣ z` else `0`. -/
lemma sum_exp_zmod {P : ℕ} [NeZero P] (z : ℤ) :
    ∑ a : ZMod P, Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * z : ℤ) : ℂ) / (P : ℂ)) =
      if (P : ℤ) ∣ z then (P : ℂ) else 0 := by
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr (NeZero.pos P)
  have hPne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (z : ℂ) / (P : ℂ))
  have hpow : ∀ a : ZMod P,
      Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * z : ℤ) : ℂ) / (P : ℂ)) = ω ^ a.val := by
    intro a
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  simp_rw [hpow]
  have hsum_range : ∑ a : ZMod P, ω ^ a.val = ∑ k ∈ Finset.range P, ω ^ k := by
    refine Finset.sum_bij (fun a _ => a.val) (fun a _ => Finset.mem_range.mpr a.val_lt) ?_ ?_ (fun _ _ => rfl)
    · intro a _ b _ h; exact ZMod.val_injective P h
    · intro k hk
      refine ⟨(k : ZMod P), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)
  rw [hsum_range]
  by_cases hdiv : (P : ℤ) ∣ z
  · simp only [hdiv, ite_true]
    obtain ⟨m, rfl⟩ := hdiv
    have hω : ω = 1 := by
      dsimp only [ω]
      have harg : 2 * Real.pi * Complex.I * (((P : ℤ) * m : ℤ) : ℂ) / (P : ℂ) =
          (m : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hPne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    simp [hω]
  · simp only [hdiv, ite_false]
    have hωne : ω ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have h2 : (z : ℂ) = (m : ℂ) * (P : ℂ) := by
        have h3 : 2 * Real.pi * Complex.I * (z : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) * (P : ℂ) := by
          have := congrArg (· * (P : ℂ)) hm
          simpa [div_mul_cancel₀ _ hPne] using this
        have h4 : (2 * Real.pi * Complex.I) * (z : ℂ) = (2 * Real.pi * Complex.I) * ((m : ℂ) * (P : ℂ)) := by
          rw [h3]; ring
        exact mul_left_cancel₀ hpi h4
      have h3 : z = m * (P : ℤ) := by
        have := congrArg Complex.re h2
        simp only [Complex.intCast_re, Complex.mul_re, Complex.natCast_re, Complex.intCast_im,
          Complex.natCast_im, mul_zero, sub_zero] at this
        exact_mod_cast this
      exact hdiv ⟨m, by linarith⟩
    have hωP : ω ^ P = 1 := by
      dsimp only [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (P : ℂ) * (2 * Real.pi * Complex.I * (z : ℂ) / (P : ℂ)) =
          (z : ℤ) * (2 * Real.pi * Complex.I) := by
        field_simp [hPne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have hgeom := geom_sum_mul ω P
    rw [hωP, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hωne)

/-- Exact discrete Fourier inversion at `0` for distributions with support inside `(-P, P)`. -/
lemma fourier_inversion_zero {P : ℕ} [NeZero P] (μ : FinDist)
    (hsupp : ∀ z ∈ μ.supp, |z| < (P : ℤ)) :
    (1 / (P : ℝ)) * ∑ a : ZMod P, (charFun P μ a).re = μ.w 0 := by
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  have hC : ∑ a : ZMod P, charFun P μ a = (P : ℂ) * (μ.w 0 : ℂ) := by
    unfold charFun
    rw [Finset.sum_comm]
    have hinner : ∀ z ∈ μ.supp,
        ∑ a : ZMod P, (μ.w z : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (((a.val : ℤ) * z : ℤ) : ℂ) / (P : ℂ)) =
          if z = 0 then (P : ℂ) * (μ.w 0 : ℂ) else 0 := by
      intro z hz
      rw [← Finset.mul_sum, sum_exp_zmod]
      have hdiv_iff : (P : ℤ) ∣ z ↔ z = 0 := by
        constructor
        · intro ⟨k, hk⟩
          have hlt := hsupp z hz
          rw [hk, abs_mul, abs_of_pos (Nat.cast_pos.mpr (NeZero.pos P))] at hlt
          have hP1 : (0 : ℤ) < P := Nat.cast_pos.mpr (NeZero.pos P)
          have hk0 : |k| = 0 := by
            by_contra hne
            have h1 : 1 ≤ |k| := by have := abs_nonneg k; omega
            nlinarith
          have hk0' : k = 0 := abs_eq_zero.mp hk0
          rw [hk, hk0', mul_zero]
        · rintro rfl; exact dvd_zero _
      by_cases hz0 : z = 0
      · subst hz0; simp [mul_comm]
      · have hnd : ¬ ((P : ℤ) ∣ z) := fun h => hz0 (hdiv_iff.mp h)
        simp [hz0, hnd]
    rw [Finset.sum_congr rfl hinner]
    by_cases h0 : (0 : ℤ) ∈ μ.supp
    · simp [h0]
    · simp [μ.w_zero_outside 0 h0]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum] at hre
  simp only [Complex.mul_re, Complex.natCast_re, Complex.ofReal_re, Complex.natCast_im,
    Complex.ofReal_im, mul_zero, sub_zero] at hre
  rw [hre]
  field_simp [hPne]

/-- Discrete Hölder via AM-GM for `m ≥ 1` nonnegative functions on a nonempty finite type. -/
lemma avg_prod_le_prod_pow_avg {ι : Type*} [Fintype ι] [Nonempty ι]
    {m : ℕ} (hm : 0 < m) (f : Fin m → ι → ℝ) (hf : ∀ j a, 0 ≤ f j a) :
    (∑ a : ι, ∏ j : Fin m, f j a) / (Fintype.card ι : ℝ) ≤
      ∏ j : Fin m, ((∑ a : ι, (f j a) ^ m) / (Fintype.card ι : ℝ)) ^ ((1 : ℝ) / m) := by
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let A : Fin m → ℝ := fun j => ((∑ a : ι, (f j a) ^ m) / (Fintype.card ι : ℝ)) ^ ((1 : ℝ) / m)
  have hA_nonneg : ∀ j, 0 ≤ A j := fun j =>
    Real.rpow_nonneg (div_nonneg (Finset.sum_nonneg (fun a _ => pow_nonneg (hf j a) m)) hcard.le) _
  by_cases hzero : ∃ j : Fin m, A j = 0
  · obtain ⟨j0, hj0⟩ := hzero
    have hprod0 : ∏ j : Fin m, A j = 0 := Finset.prod_eq_zero (Finset.mem_univ j0) hj0
    rw [hprod0]
    have hsum0 : (∑ a : ι, (f j0 a) ^ m) / (Fintype.card ι : ℝ) = 0 := by
      have hnonneg : 0 ≤ (∑ a : ι, (f j0 a) ^ m) / (Fintype.card ι : ℝ) :=
        div_nonneg (Finset.sum_nonneg (fun a _ => pow_nonneg (hf j0 a) m)) hcard.le
      by_contra hne
      have hpos : 0 < (∑ a : ι, (f j0 a) ^ m) / (Fintype.card ι : ℝ) :=
        lt_of_le_of_ne hnonneg (Ne.symm hne)
      exact ne_of_gt (Real.rpow_pos_of_pos hpos _) hj0
    have hsum0' : ∑ a : ι, (f j0 a) ^ m = 0 := (div_eq_zero_iff.mp hsum0).resolve_right hcard.ne'
    have hfj0 : ∀ a : ι, f j0 a = 0 := by
      intro a
      have hpow0 : (f j0 a) ^ m = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => pow_nonneg (hf j0 b) m)).mp hsum0' a (Finset.mem_univ a)
      exact (pow_eq_zero_iff hm.ne').mp hpow0
    have hLHS : ∑ a : ι, ∏ j : Fin m, f j a = 0 :=
      Finset.sum_eq_zero (fun a _ => Finset.prod_eq_zero (Finset.mem_univ j0) (hfj0 a))
    rw [hLHS, zero_div]
  · push Not at hzero
    have hA_pos : ∀ j, 0 < A j := fun j => lt_of_le_of_ne (hA_nonneg j) (Ne.symm (hzero j))
    have hP_pos : 0 < ∏ j : Fin m, A j := Finset.prod_pos (fun j _ => hA_pos j)
    suffices h1 : (∑ a : ι, ∏ j : Fin m, (f j a / A j)) / (Fintype.card ι : ℝ) ≤ 1 by
      have hrewrite : (∑ a : ι, ∏ j : Fin m, (f j a / A j)) =
          (∑ a : ι, ∏ j : Fin m, f j a) / (∏ j : Fin m, A j) := by
        simp_rw [Finset.prod_div_distrib, ← Finset.sum_div]
      rw [hrewrite, div_right_comm] at h1
      exact (div_le_one hP_pos).mp h1
    have hpoint : ∀ a : ι, ∏ j : Fin m, (f j a / A j) ≤ ∑ j : Fin m, (1 / (m : ℝ)) * (f j a / A j) ^ m := by
      intro a
      have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin m))
        (fun _ => (1 / (m : ℝ))) (fun j => (f j a / A j) ^ m)
        (fun _ _ => by positivity)
        (by simp [hmpos.ne'])
        (fun j _ => pow_nonneg (div_nonneg (hf j a) (hA_pos j).le) m)
      have hprod_eq : ∏ j : Fin m, ((f j a / A j) ^ m) ^ (1 / (m : ℝ)) = ∏ j : Fin m, (f j a / A j) := by
        apply Finset.prod_congr rfl
        intro j _
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (hf j a) (hA_pos j).le)]
        simp [hmpos.ne']
      rwa [hprod_eq] at hgm
    calc (∑ a : ι, ∏ j : Fin m, (f j a / A j)) / (Fintype.card ι : ℝ)
        ≤ (∑ a : ι, ∑ j : Fin m, (1 / (m : ℝ)) * (f j a / A j) ^ m) / (Fintype.card ι : ℝ) := by
          apply div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => hpoint a)) hcard.le
      _ = ∑ j : Fin m, (1 / (m : ℝ)) * ((∑ a : ι, (f j a) ^ m) / (Fintype.card ι : ℝ)) / (A j) ^ m := by
          rw [Finset.sum_comm, Finset.sum_div]
          apply Finset.sum_congr rfl
          intro j _
          simp_rw [div_pow, ← Finset.mul_sum, ← Finset.sum_div]
          ring
      _ = ∑ j : Fin m, (1 / (m : ℝ)) := by
          apply Finset.sum_congr rfl
          intro j _
          have hAm : (A j) ^ m = (∑ a : ι, (f j a) ^ m) / (Fintype.card ι : ℝ) := by
            dsimp only [A]
            rw [← Real.rpow_natCast, ← Real.rpow_mul
              (div_nonneg (Finset.sum_nonneg (fun a _ => pow_nonneg (hf j a) m)) hcard.le)]
            simp [hmpos.ne']
          have hAm_pos : 0 < (A j) ^ m := pow_pos (hA_pos j) m
          rw [← hAm]
          field_simp [hAm_pos.ne']
      _ = 1 := by simp [hmpos.ne']

/-- Pseudometric `d(a) = √(1 - φ(a))` on `ZMod P`. -/
noncomputable def distPhi (P : ℕ) (μ : FinDist) (a : ZMod P) : ℝ :=
  Real.sqrt (1 - phi P μ a)

lemma distPhi_nonneg (P : ℕ) (μ : FinDist) (a : ZMod P) : 0 ≤ distPhi P μ a :=
  Real.sqrt_nonneg _

lemma distPhi_zero (P : ℕ) [NeZero P] (μ : FinDist) : distPhi P μ 0 = 0 := by
  unfold distPhi
  have h1 : phi P μ 0 = 1 := by
    rw [phi_eq_sum_cos]
    simp [(symm μ).sum_w]
  rw [h1, sub_self, Real.sqrt_zero]

lemma one_sub_phi_eq_sin_sq (P : ℕ) (μ : FinDist) (a : ZMod P) :
    1 - phi P μ a = 2 * ∑ y ∈ (symm μ).supp,
      (symm μ).w y * (Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2 := by
  rw [phi_eq_sum_cos]
  have h1 : (1 : ℝ) = ∑ y ∈ (symm μ).supp, (symm μ).w y := (symm μ).sum_w.symm
  rw [h1, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  have hcos : 1 - Real.cos (2 * Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ)) =
      2 * (Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2 := by
    have h2 : 2 * Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ) =
        2 * (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ)) := by ring
    rw [h2, Real.cos_two_mul']
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))
    linarith
  have hw : (symm μ).w y - (symm μ).w y * Real.cos (2 * Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ)) =
      (symm μ).w y * (1 - Real.cos (2 * Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) := by ring
  rw [hw, hcos]; ring

lemma abs_sin_zmod_add_le {P : ℕ} [NeZero P] (a b : ZMod P) (y : ℤ) :
    |Real.sin (Real.pi * ((((a + b).val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))| ≤
      |Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))| +
      |Real.sin (Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))| := by
  have hPne : (P : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne P)
  -- (a + b).val = a.val + b.val - k * P for some k ∈ {0, 1}
  have hval : ((a + b).val : ℤ) = (a.val : ℤ) + (b.val : ℤ) - (((a.val + b.val) / P : ℕ) : ℤ) * P := by
    have h1 := ZMod.val_add a b
    have h2 : P * ((a.val + b.val) / P) + (a.val + b.val) % P = a.val + b.val :=
      Nat.div_add_mod (a.val + b.val) P
    have h3 : (((a.val + b.val) / P : ℕ) : ℤ) * (P : ℤ) + (((a.val + b.val) % P : ℕ) : ℤ) =
        (a.val : ℤ) + (b.val : ℤ) := by
      have : ((P * ((a.val + b.val) / P) + (a.val + b.val) % P : ℕ) : ℤ) = ((a.val + b.val : ℕ) : ℤ) :=
        congrArg Nat.cast h2
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add] at this
      linarith
    rw [h1]; linarith
  set k : ℤ := (((a.val + b.val) / P : ℕ) : ℤ) * y
  have harg : Real.pi * ((((a + b).val : ℤ) * y : ℤ) : ℝ) / (P : ℝ) =
      (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ) +
       Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ)) - (k : ℝ) * Real.pi := by
    rw [hval]
    dsimp only [k]
    push_cast
    field_simp [hPne]
  rw [harg]
  have hshift : |Real.sin ((Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ) +
      Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ)) - (k : ℝ) * Real.pi)| =
      |Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ) +
      Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))| := by
    rw [sub_eq_add_neg, ← neg_mul, ← Int.cast_neg]
    have h := Real.sin_add_int_mul_pi (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ) +
      Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ)) (-k)
    rw [h, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hshift, Real.sin_add]
  calc |Real.sin _ * Real.cos _ + Real.cos _ * Real.sin _|
      ≤ |Real.sin _ * Real.cos _| + |Real.cos _ * Real.sin _| := abs_add_le _ _
    _ = |Real.sin _| * |Real.cos _| + |Real.cos _| * |Real.sin _| := by rw [abs_mul, abs_mul]
    _ ≤ |Real.sin _| * 1 + 1 * |Real.sin _| := by
        gcongr
        · exact Real.abs_cos_le_one _
        · exact Real.abs_cos_le_one _
    _ = |Real.sin _| + |Real.sin _| := by ring

/-- Triangle inequality (subadditivity) for `distPhi` on `ZMod P`. -/
lemma distPhi_add_le {P : ℕ} [NeZero P] (μ : FinDist) (a b : ZMod P) :
    distPhi P μ (a + b) ≤ distPhi P μ a + distPhi P μ b := by
  unfold distPhi
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  apply Real.sqrt_le_sqrt
  have hA : 0 ≤ 1 - phi P μ a := sub_nonneg.mpr (phi_le_one P μ a)
  have hB : 0 ≤ 1 - phi P μ b := sub_nonneg.mpr (phi_le_one P μ b)
  rw [add_sq, Real.sq_sqrt hA, Real.sq_sqrt hB]
  rw [one_sub_phi_eq_sin_sq P μ (a + b), one_sub_phi_eq_sin_sq P μ a, one_sub_phi_eq_sin_sq P μ b]
  let w : ℤ → ℝ := (symm μ).w
  let sa : ℤ → ℝ := fun y => |Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))|
  let sb : ℤ → ℝ := fun y => |Real.sin (Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))|
  have h1 : ∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * ((((a + b).val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2 ≤
      ∑ y ∈ (symm μ).supp, w y * (sa y + sb y) ^ 2 := by
    apply Finset.sum_le_sum
    intro y _
    apply mul_le_mul_of_nonneg_left _ ((symm μ).w_nonneg y)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sin_zmod_add_le a b y) 2
  have h2 : ∑ y ∈ (symm μ).supp, w y * (sa y + sb y) ^ 2 =
      (∑ y ∈ (symm μ).supp, w y * (sa y) ^ 2) +
      2 * (∑ y ∈ (symm μ).supp, w y * sa y * sb y) +
      (∑ y ∈ (symm μ).supp, w y * (sb y) ^ 2) := by
    simp_rw [add_sq, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; congr 1
    apply Finset.sum_congr rfl; intro y _; ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (symm μ).supp
    (fun y => Real.sqrt (w y) * sa y) (fun y => Real.sqrt (w y) * sb y)
  have hcs1 : ∑ y ∈ (symm μ).supp, (Real.sqrt (w y) * sa y) * (Real.sqrt (w y) * sb y) =
      ∑ y ∈ (symm μ).supp, w y * sa y * sb y := by
    apply Finset.sum_congr rfl; intro y _
    have hwy : 0 ≤ w y := (symm μ).w_nonneg y
    calc (Real.sqrt (w y) * sa y) * (Real.sqrt (w y) * sb y)
        = (Real.sqrt (w y) * Real.sqrt (w y)) * sa y * sb y := by ring
      _ = w y * sa y * sb y := by rw [Real.mul_self_sqrt hwy]
  have hcs2 : ∑ y ∈ (symm μ).supp, (Real.sqrt (w y) * sa y) ^ 2 =
      ∑ y ∈ (symm μ).supp, w y * (sa y) ^ 2 := by
    apply Finset.sum_congr rfl; intro y _
    rw [mul_pow, Real.sq_sqrt ((symm μ).w_nonneg y)]
  have hcs3 : ∑ y ∈ (symm μ).supp, (Real.sqrt (w y) * sb y) ^ 2 =
      ∑ y ∈ (symm μ).supp, w y * (sb y) ^ 2 := by
    apply Finset.sum_congr rfl; intro y _
    rw [mul_pow, Real.sq_sqrt ((symm μ).w_nonneg y)]
  rw [hcs1, hcs2, hcs3] at hcs
  have hprod : ∑ y ∈ (symm μ).supp, w y * sa y * sb y ≤
      Real.sqrt ((∑ y ∈ (symm μ).supp, w y * (sa y) ^ 2) * (∑ y ∈ (symm μ).supp, w y * (sb y) ^ 2)) :=
    Real.le_sqrt_of_sq_le hcs
  have hsqa : ∀ y, (sa y) ^ 2 = (Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2 :=
    fun y => sq_abs _
  have hsqb : ∀ y, (sb y) ^ 2 = (Real.sin (Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2 :=
    fun y => sq_abs _
  simp_rw [hsqa, hsqb] at h2 hprod
  have hSa : 0 ≤ ∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg ((symm μ).w_nonneg y) (sq_nonneg _))
  have hSb : 0 ≤ ∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2 :=
    Finset.sum_nonneg (fun y _ => mul_nonneg ((symm μ).w_nonneg y) (sq_nonneg _))
  have hsqrt_eq : 2 * Real.sqrt (2 * ∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2) *
      Real.sqrt (2 * ∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2) =
      4 * Real.sqrt ((∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2) *
        (∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2)) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.sqrt_mul hSa]
    have h2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc 2 * (Real.sqrt 2 * Real.sqrt (∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2)) *
          (Real.sqrt 2 * Real.sqrt (∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2))
        = 2 * (Real.sqrt 2 * Real.sqrt 2) *
          (Real.sqrt (∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2) *
           Real.sqrt (∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2)) := by ring
      _ = 4 * (Real.sqrt (∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((a.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2) *
           Real.sqrt (∑ y ∈ (symm μ).supp, w y * (Real.sin (Real.pi * (((b.val : ℤ) * y : ℤ) : ℝ) / (P : ℝ))) ^ 2)) := by
          rw [h2sq]; ring
  linarith

/-- Level set `E_r = {a : ZMod P | distPhi P μ a ≤ r}`. -/
noncomputable def levelSet (P : ℕ) [NeZero P] (μ : FinDist) (r : ℝ) : Finset (ZMod P) :=
  Finset.univ.filter fun a => distPhi P μ a ≤ r

lemma zero_mem_levelSet {P : ℕ} [NeZero P] (μ : FinDist) {r : ℝ} (hr : 0 ≤ r) :
    (0 : ZMod P) ∈ levelSet P μ r := by
  simp [levelSet, distPhi_zero, hr]

/-- Iterated Minkowski sum `k`-fold of a finset in `ZMod P`. -/
def iterAdd {P : ℕ} (s : Finset (ZMod P)) : ℕ → Finset (ZMod P)
  | 0 => {0}
  | k + 1 => iterAdd s k + s

lemma iterAdd_nonempty {P : ℕ} {s : Finset (ZMod P)} (hs : s.Nonempty) :
    ∀ k : ℕ, (iterAdd s k).Nonempty
  | 0 => Finset.singleton_nonempty 0
  | k + 1 => (iterAdd_nonempty hs k).add hs

lemma iterAdd_levelSet_subset {P : ℕ} [NeZero P] (μ : FinDist) {r : ℝ} (hr : 0 ≤ r) :
    ∀ k : ℕ, iterAdd (levelSet P μ r) k ⊆ levelSet P μ ((k : ℝ) * r)
  | 0 => by
    intro a ha
    simp only [iterAdd, Finset.mem_singleton] at ha
    subst ha
    simpa using zero_mem_levelSet μ (r := 0) le_rfl
  | k + 1 => by
    intro c hc
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hc
    have ha' := (Finset.mem_filter.mp (iterAdd_levelSet_subset μ hr k ha)).2
    have hb' := (Finset.mem_filter.mp hb).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hadd := distPhi_add_le μ a b
    push_cast
    linarith

lemma cauchy_davenport_iter {P : ℕ} (hP : P.Prime) {s : Finset (ZMod P)} (hs : s.Nonempty) :
    ∀ k : ℕ, 1 ≤ k → min P (k * s.card - (k - 1)) ≤ (iterAdd s k).card
  | 0, hk => by omega
  | 1, _ => by
    have h1 : iterAdd s 1 = s := by
      simp [iterAdd, Finset.singleton_add]
    rw [h1]; omega
  | k + 2, _ => by
    have ih := cauchy_davenport_iter hP hs (k + 1) (by omega)
    have hcd := ZMod.cauchy_davenport hP (iterAdd_nonempty hs (k + 1)) hs
    change min P ((iterAdd s (k + 1)).card + s.card - 1) ≤ (iterAdd s (k + 2)).card at hcd
    have hs1 : 1 ≤ s.card := hs.card_pos
    have hle : min P ((k + 2) * s.card - (k + 1)) ≤ min P ((iterAdd s (k + 1)).card + s.card - 1) := by
      apply le_min (min_le_left _ _)
      by_cases hcap : P ≤ (iterAdd s (k + 1)).card
      · exact le_trans (min_le_left _ _) (by omega)
      · have hih' : (k + 1) * s.card - k ≤ (iterAdd s (k + 1)).card := by omega
        exact le_trans (min_le_right _ _) (by
          have : (k + 2) * s.card = (k + 1) * s.card + s.card := by ring
          omega)
    exact le_trans hle hcd

/-- Level-set density bound from Cauchy-Davenport: if `|E_{r*}| < P` and `0 < r ≤ r*`, then
`|E_r| / P ≤ (2 * r / r*) * (|E_{r*}| / P) + 1 / P`. -/
lemma levelSet_card_le {P : ℕ} [NeZero P] (hP : P.Prime) (μ : FinDist) {r rstar : ℝ}
    (hr : 0 < r) (hrr : r ≤ rstar) (hlt : (levelSet P μ rstar).card < P) :
    ((levelSet P μ r).card : ℝ) / (P : ℝ) ≤
      (2 * r / rstar) * (((levelSet P μ rstar).card : ℝ) / (P : ℝ)) + 1 / (P : ℝ) := by
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP.pos
  have hrstar : 0 < rstar := lt_of_lt_of_le hr hrr
  let k : ℕ := Nat.floor (rstar / r)
  have hk_ge1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have hlt1 : rstar / r < 1 := (Nat.floor_eq_zero.mp h0)
    have : rstar < r := (div_lt_one hr).mp hlt1
    linarith)
  have hkr : (k : ℝ) * r ≤ rstar := by
    have hfl := Nat.floor_le (div_nonneg hrstar.le hr.le)
    exact (le_div_iff₀ hr).mp hfl
  have hk_lower : rstar / (2 * r) ≤ (k : ℝ) := by
    have hlt_fl := Nat.lt_floor_add_one (rstar / r)
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk_ge1
    have h2 : (rstar / r) < 2 * (k : ℝ) := by linarith
    have h3 : rstar < 2 * (k : ℝ) * r := (div_lt_iff₀ hr).mp h2
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hs_ne : (levelSet P μ r).Nonempty := ⟨0, zero_mem_levelSet μ hr.le⟩
  have hsub : iterAdd (levelSet P μ r) k ⊆ levelSet P μ rstar := by
    intro a ha
    have h1 := (Finset.mem_filter.mp (iterAdd_levelSet_subset μ hr.le k ha)).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans h1 hkr⟩
  have hcd := cauchy_davenport_iter hP hs_ne k hk_ge1
  have hcard_le : (iterAdd (levelSet P μ r) k).card ≤ (levelSet P μ rstar).card :=
    Finset.card_le_card hsub
  have hmin_lt : min P (k * (levelSet P μ r).card - (k - 1)) < P :=
    lt_of_le_of_lt (le_trans hcd hcard_le) hlt
  have hnat : k * (levelSet P μ r).card - (k - 1) ≤ (levelSet P μ rstar).card := by
    have h1 : k * (levelSet P μ r).card - (k - 1) < P := by omega
    rw [min_eq_right h1.le] at hcd
    exact le_trans hcd hcard_le
  have hcard_ge1 : 1 ≤ (levelSet P μ r).card := hs_ne.card_pos
  have hreal : (k : ℝ) * (((levelSet P μ r).card : ℝ) - 1) ≤ ((levelSet P μ rstar).card : ℝ) := by
    have hnat' : k * ((levelSet P μ r).card - 1) + 1 ≤ (levelSet P μ rstar).card := by
      have : k * (levelSet P μ r).card - (k - 1) = k * ((levelSet P μ r).card - 1) + 1 := by
        have hmul : k * (levelSet P μ r).card = k * ((levelSet P μ r).card - 1) + k := by
          conv_lhs => rw [← Nat.sub_add_cancel hcard_ge1, mul_add, mul_one]
        omega
      omega
    have hcast : ((k * ((levelSet P μ r).card - 1) : ℕ) : ℝ) ≤ ((levelSet P μ rstar).card : ℝ) := by
      exact_mod_cast (by omega : k * ((levelSet P μ r).card - 1) ≤ (levelSet P μ rstar).card)
    rw [Nat.cast_mul, Nat.cast_sub hcard_ge1, Nat.cast_one] at hcast
    exact hcast
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hdiv : ((levelSet P μ r).card : ℝ) - 1 ≤ ((levelSet P μ rstar).card : ℝ) / (k : ℝ) :=
    (le_div_iff₀' hk_pos).mpr hreal
  have hinv : 1 / (k : ℝ) ≤ 2 * r / rstar := by
    rw [div_le_div_iff₀ hk_pos hrstar]
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r)).mp hk_lower
    linarith
  have hstep : ((levelSet P μ r).card : ℝ) ≤ (2 * r / rstar) * ((levelSet P μ rstar).card : ℝ) + 1 := by
    have hnonneg : (0 : ℝ) ≤ ((levelSet P μ rstar).card : ℝ) := Nat.cast_nonneg _
    have h2 : ((levelSet P μ rstar).card : ℝ) / (k : ℝ) ≤ (2 * r / rstar) * ((levelSet P μ rstar).card : ℝ) := by
      rw [div_eq_mul_one_div, mul_comm _ (1 / (k : ℝ))]
      exact mul_le_mul_of_nonneg_right hinv hnonneg
    linarith
  calc ((levelSet P μ r).card : ℝ) / (P : ℝ)
      ≤ ((2 * r / rstar) * ((levelSet P μ rstar).card : ℝ) + 1) / (P : ℝ) :=
        div_le_div_of_nonneg_right hstep hPpos.le
    _ = (2 * r / rstar) * (((levelSet P μ rstar).card : ℝ) / (P : ℝ)) + 1 / (P : ℝ) := by ring

/-- Elementary bound `∑_{j=0}^{N} (j + 1) * exp(-j^2) ≤ 4`. -/
lemma sum_shell_exp_le (N : ℕ) :
    ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * Real.exp (-((j : ℝ) ^ 2)) ≤ 4 := by
  have hterm : ∀ j : ℕ, ((j : ℝ) + 1) * Real.exp (-((j : ℝ) ^ 2)) ≤ 2 * (1 / 2 : ℝ) ^ j := by
    intro j
    rcases j with _ | _ | j
    · simp
    · have hexp : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        have h1 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.add_one_le_exp (1 : ℝ); linarith
        rw [Real.exp_neg]
        have h2 : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ :=
          (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr h1
        norm_num at h2 ⊢
        exact h2
      simp; linarith
    · -- For j+2 ≥ 2: (j+3) * exp(-(j+2)^2) ≤ 2 * (1/2)^(j+2)
      -- Use exp(x) ≥ 1 + x + x^2/2, or simpler: exp(-(j+2)^2) = (exp(-(j+2)))^(j+2) ≤ (1/(j+3))^(j+2)
      have hn : (2 : ℝ) ≤ (j + 2 : ℕ) := by exact_mod_cast (by omega : 2 ≤ j + 2)
      have hexp1 : ((j + 2 : ℕ) : ℝ) + 1 ≤ Real.exp ((j + 2 : ℕ) : ℝ) := by
        linarith [Real.add_one_le_exp ((j + 2 : ℕ) : ℝ)]
      have hpos1 : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) + 1 := by positivity
      have hinv : Real.exp (-(((j + 2 : ℕ) : ℝ))) ≤ 1 / (((j + 2 : ℕ) : ℝ) + 1) := by
        rw [Real.exp_neg, one_div]
        exact (inv_le_inv₀ (Real.exp_pos _) hpos1).mpr hexp1
      have hpow : Real.exp (-(((j + 2 : ℕ) : ℝ) ^ 2)) = (Real.exp (-(((j + 2 : ℕ) : ℝ)))) ^ (j + 2) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow]
      have hle1 : (Real.exp (-(((j + 2 : ℕ) : ℝ)))) ^ (j + 2) ≤ (1 / (((j + 2 : ℕ) : ℝ) + 1)) ^ (j + 2) :=
        pow_le_pow_left₀ (Real.exp_pos _).le hinv (j + 2)
      have hge2 : (1 / (((j + 2 : ℕ) : ℝ) + 1)) ≤ 1 / 2 := by
        rw [one_div_le_one_div hpos1 (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hsplit : (1 / (((j + 2 : ℕ) : ℝ) + 1)) ^ (j + 2) =
          (1 / (((j + 2 : ℕ) : ℝ) + 1)) * (1 / (((j + 2 : ℕ) : ℝ) + 1)) ^ (j + 1) := by
        rw [pow_succ']
      have hpow2 : (1 / (((j + 2 : ℕ) : ℝ) + 1)) ^ (j + 1) ≤ (1 / 2 : ℝ) ^ (j + 1) :=
        pow_le_pow_left₀ (by positivity) hge2 (j + 1)
      have hcast : ((j + 2 : ℕ) : ℝ) + 1 = ((j : ℝ) + 1 + 1) + 1 := by push_cast; ring
      calc (((j + 2 : ℕ) : ℝ) + 1) * (Real.exp (-(((j + 2 : ℕ) : ℝ)))) ^ (j + 2)
          ≤ (((j + 2 : ℕ) : ℝ) + 1) * ((1 / (((j + 2 : ℕ) : ℝ) + 1)) * (1 / (((j + 2 : ℕ) : ℝ) + 1)) ^ (j + 1)) := by
            rw [← hsplit]; exact mul_le_mul_of_nonneg_left hle1 hpos1.le
        _ = (1 / (((j + 2 : ℕ) : ℝ) + 1)) ^ (j + 1) := by field_simp [hpos1.ne']
        _ ≤ (1 / 2 : ℝ) ^ (j + 1) := hpow2
        _ = 2 * (1 / 2 : ℝ) ^ (j + 2) := by rw [pow_succ']; ring
  calc ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * Real.exp (-((j : ℝ) ^ 2))
      ≤ ∑ j ∈ Finset.range N, 2 * (1 / 2 : ℝ) ^ j := Finset.sum_le_sum (fun j _ => hterm j)
    _ = 2 * ∑ j ∈ Finset.range N, (1 / 2 : ℝ) ^ j := (Finset.mul_sum ..).symm
    _ ≤ 2 * 2 := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N := by positivity
        have hden : ((1 / 2 : ℝ) ^ N - 1) / (1 / 2 - 1) = 2 * (1 - (1 / 2 : ℝ) ^ N) := by ring
        rw [hden]
        linarith
    _ = 4 := by norm_num

/-- Elementary bound `∑_{j=0}^{N} exp(-j^2) ≤ 4`. -/
lemma sum_exp_sq_le (N : ℕ) :
    ∑ j ∈ Finset.range N, Real.exp (-((j : ℝ) ^ 2)) ≤ 4 := by
  calc ∑ j ∈ Finset.range N, Real.exp (-((j : ℝ) ^ 2))
      ≤ ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * Real.exp (-((j : ℝ) ^ 2)) := by
        apply Finset.sum_le_sum; intro j _
        exact le_mul_of_one_le_left (Real.exp_pos _).le (by linarith [Nat.cast_nonneg (α := ℝ) j])
    _ ≤ 4 := sum_shell_exp_le N

/-- Single-distribution i.i.d. Kesten bound on `ZMod P`:
`P⁻¹ ∑_{a : ZMod P} φ(a)^m ≤ 52 * p / √((1 - p) * m) + 4 / P`. -/
lemma kesten_iid_zmod {P : ℕ} [NeZero P] (hP : P.Prime) (μ : FinDist) {m : ℕ} (hm : 2 ≤ m)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (havg : (1 / (P : ℝ)) * ∑ a : ZMod P, phi P μ a ≤ p) :
    (1 / (P : ℝ)) * ∑ a : ZMod P, (phi P μ a) ^ m ≤
      52 * p / Real.sqrt ((1 - p) * (m : ℝ)) + 4 / (P : ℝ) := by
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP.pos
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  set p0 : ℝ := (1 / (P : ℝ)) * ∑ a : ZMod P, phi P μ a
  have hp0_nonneg : 0 ≤ p0 := mul_nonneg (by positivity) (Finset.sum_nonneg (fun a _ => phi_nonneg P μ a))
  have hp0_le_p : p0 ≤ p := havg
  have h1mp0 : 1 - p ≤ 1 - p0 := by linarith
  have h1mp0_pos : 0 < 1 - p0 := lt_of_lt_of_le h1mp h1mp0
  -- Choose rstar depending on whether p0 ≤ 1/4 or p0 > 1/4
  let rstar : ℝ := if p0 ≤ 1 / 4 then 1 / Real.sqrt 2 else Real.sqrt ((1 - p0) / 2)
  have hrstar_pos : 0 < rstar := by
    dsimp only [rstar]; split_ifs
    · positivity
    · exact Real.sqrt_pos.mpr (by linarith)
  have hrstar_sq : rstar ^ 2 = if p0 ≤ 1 / 4 then 1 / 2 else (1 - p0) / 2 := by
    dsimp only [rstar]; split_ifs
    · rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    · rw [Real.sq_sqrt (by linarith)]
  -- Show |E_{rstar}| < P and bound |E_{rstar}| / (P * rstar)
  have hE_lt : (levelSet P μ rstar).card < P := by
    by_contra hge
    have hall : levelSet P μ rstar = Finset.univ := by
      apply Finset.eq_univ_of_card
      have h1 : (levelSet P μ rstar).card ≤ Fintype.card (ZMod P) := Finset.card_le_univ _
      rw [ZMod.card] at h1 ⊢
      omega
    have hphi_ge : ∀ a : ZMod P, 1 - rstar ^ 2 ≤ phi P μ a := by
      intro a
      have ha : a ∈ levelSet P μ rstar := hall ▸ Finset.mem_univ a
      have hd : distPhi P μ a ≤ rstar := (Finset.mem_filter.mp ha).2
      have hsq : 1 - phi P μ a ≤ rstar ^ 2 := by
        have h1 := pow_le_pow_left₀ (distPhi_nonneg P μ a) hd 2
        rwa [distPhi, Real.sq_sqrt (sub_nonneg.mpr (phi_le_one P μ a))] at h1
      linarith
    have hsum_ge : 1 - rstar ^ 2 ≤ p0 := by
      calc 1 - rstar ^ 2
          = (1 / (P : ℝ)) * ∑ _a : ZMod P, (1 - rstar ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            field_simp [hPpos.ne']
        _ ≤ (1 / (P : ℝ)) * ∑ a : ZMod P, phi P μ a :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => hphi_ge a)) (by positivity)
        _ = p0 := rfl
    rw [hrstar_sq] at hsum_ge
    split_ifs at hsum_ge with hle
    · linarith
    · linarith
  -- Bound on density / rstar: (|E_{rstar}| / P) / rstar ≤ 4 * √2 * p / √(1 - p)
  have hdens_ratio : (((levelSet P μ rstar).card : ℝ) / (P : ℝ)) / rstar ≤
      4 * Real.sqrt 2 * p / Real.sqrt (1 - p) := by
    by_cases hle : p0 ≤ 1 / 4
    · have hrst : rstar = 1 / Real.sqrt 2 := by simp only [rstar, hle, ite_true]
      -- Markov on phi: (1/2) * |E_{rstar}| ≤ ∑ phi = P * p0
      have hmarkov : (1 / 2 : ℝ) * ((levelSet P μ rstar).card : ℝ) ≤ ∑ a : ZMod P, phi P μ a := by
        calc (1 / 2 : ℝ) * ((levelSet P μ rstar).card : ℝ)
            = ∑ _a ∈ levelSet P μ rstar, (1 / 2 : ℝ) := by simp [mul_comm]
          _ ≤ ∑ a ∈ levelSet P μ rstar, phi P μ a := by
              apply Finset.sum_le_sum; intro a ha
              have hd : distPhi P μ a ≤ rstar := (Finset.mem_filter.mp ha).2
              have hsq := pow_le_pow_left₀ (distPhi_nonneg P μ a) hd 2
              rw [distPhi, Real.sq_sqrt (sub_nonneg.mpr (phi_le_one P μ a)), hrstar_sq] at hsq
              simp only [hle, ite_true] at hsq
              linarith
          _ ≤ ∑ a : ZMod P, phi P μ a :=
              Finset.sum_le_univ_sum_of_nonneg (fun a => phi_nonneg P μ a)
      have hdens : ((levelSet P μ rstar).card : ℝ) / (P : ℝ) ≤ 2 * p0 := by
        rw [div_le_iff₀ hPpos]
        have : ∑ a : ZMod P, phi P μ a = p0 * (P : ℝ) := by
          dsimp only [p0]; field_simp [hPpos.ne']
        linarith
      have hdiv_sqrt : (((levelSet P μ rstar).card : ℝ) / (P : ℝ)) / rstar =
          (((levelSet P μ rstar).card : ℝ) / (P : ℝ)) * Real.sqrt 2 := by
        rw [hrst, div_div_eq_mul_div, div_one]
      rw [hdiv_sqrt]
      have hsqrt_le : Real.sqrt (1 - p) ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
      have h1 : 2 * p0 * Real.sqrt 2 ≤ 4 * Real.sqrt 2 * p := by
        have : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        nlinarith
      have h2 : 4 * Real.sqrt 2 * p ≤ 4 * Real.sqrt 2 * p / Real.sqrt (1 - p) :=
        (le_div_iff₀ (Real.sqrt_pos.mpr h1mp)).mpr
          (mul_le_of_le_one_right (by positivity) hsqrt_le)
      exact le_trans (mul_le_mul_of_nonneg_right hdens (Real.sqrt_nonneg 2)) (le_trans h1 h2)
    · have hrst : rstar = Real.sqrt ((1 - p0) / 2) := by simp only [rstar, hle, ite_false]
      have hcard_le : ((levelSet P μ rstar).card : ℝ) / (P : ℝ) ≤ 1 := by
        rw [div_le_one hPpos]
        exact_mod_cast hE_lt.le
      have hp_gt : 1 / 4 < p := lt_of_lt_of_le (not_le.mp hle) hp0_le_p
      calc (((levelSet P μ rstar).card : ℝ) / (P : ℝ)) / rstar
          ≤ 1 / rstar := div_le_div_of_nonneg_right hcard_le hrstar_pos.le
        _ = Real.sqrt 2 / Real.sqrt (1 - p0) := by
            rw [hrst, Real.sqrt_div h1mp0_pos.le, one_div_div]
        _ ≤ Real.sqrt 2 / Real.sqrt (1 - p) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg 2) (Real.sqrt_pos.mpr h1mp)
              (Real.sqrt_le_sqrt h1mp0)
        _ ≤ 4 * Real.sqrt 2 * p / Real.sqrt (1 - p) := by
            apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
            nlinarith [Real.sqrt_nonneg 2]
  -- Split ∑_{a : ZMod P} phi(a)^m into tail (a ∉ E_{rstar}) and bulk (a ∈ E_{rstar})
  have hsplit : ∑ a : ZMod P, (phi P μ a) ^ m =
      (∑ a ∈ Finset.univ \ levelSet P μ rstar, (phi P μ a) ^ m) +
      (∑ a ∈ levelSet P μ rstar, (phi P μ a) ^ m) := by
    rw [Finset.sum_sdiff (Finset.subset_univ _)]
  -- Bound tail: (1/P) ∑_{a ∉ E_{rstar}} phi(a)^m ≤ 4 * p / √((1 - p) * m)
  have htail : (1 / (P : ℝ)) * ∑ a ∈ Finset.univ \ levelSet P μ rstar, (phi P μ a) ^ m ≤
      4 * p / Real.sqrt ((1 - p) * (m : ℝ)) := by
    have hphi_lt : ∀ a ∈ Finset.univ \ levelSet P μ rstar, phi P μ a ≤ 1 - rstar ^ 2 := by
      intro a ha
      have hnot : a ∉ levelSet P μ rstar := (Finset.mem_sdiff.mp ha).2
      have hgt : rstar < distPhi P μ a := by
        simp only [levelSet, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      have hsq := pow_le_pow_left₀ hrstar_pos.le hgt.le 2
      rw [distPhi, Real.sq_sqrt (sub_nonneg.mpr (phi_le_one P μ a))] at hsq
      linarith
    by_cases hle : p0 ≤ 1 / 4
    · have hrst2 : rstar ^ 2 = 1 / 2 := by rw [hrstar_sq]; simp only [hle, ite_true]
      have hpow_le : ∀ a ∈ Finset.univ \ levelSet P μ rstar,
          (phi P μ a) ^ m ≤ (1 / 2 : ℝ) ^ (m - 1) * phi P μ a := by
        intro a ha
        have h1 := hphi_lt a ha
        rw [hrst2] at h1
        have hm1 : m = (m - 1) + 1 := by omega
        conv_lhs => rw [hm1, pow_succ]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (phi_nonneg P μ a) (by linarith) (m - 1)) (phi_nonneg P μ a)
      have hsum_le : (1 / (P : ℝ)) * ∑ a ∈ Finset.univ \ levelSet P μ rstar, (phi P μ a) ^ m ≤
          (1 / 2 : ℝ) ^ (m - 1) * p0 := by
        calc (1 / (P : ℝ)) * ∑ a ∈ Finset.univ \ levelSet P μ rstar, (phi P μ a) ^ m
            ≤ (1 / (P : ℝ)) * ∑ a ∈ Finset.univ \ levelSet P μ rstar, (1 / 2 : ℝ) ^ (m - 1) * phi P μ a :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpow_le) (by positivity)
          _ = (1 / 2 : ℝ) ^ (m - 1) * ((1 / (P : ℝ)) * ∑ a ∈ Finset.univ \ levelSet P μ rstar, phi P μ a) := by
              rw [← Finset.mul_sum]; ring
          _ ≤ (1 / 2 : ℝ) ^ (m - 1) * p0 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_univ_sum_of_nonneg (fun a => phi_nonneg P μ a)) (by positivity)
      -- (1/2)^(m-1) ≤ 2 / m ≤ 2 / √m ≤ 4 / √((1-p)*m)
      have h2m : (m : ℝ) ≤ 2 * (2 : ℝ) ^ (m - 1) := by
        have hnat : m ≤ 2 * 2 ^ (m - 1) := by
          have : m - 1 < 2 ^ (m - 1) := Nat.lt_two_pow_self
          omega
        exact_mod_cast hnat
      have hhalf : (1 / 2 : ℝ) ^ (m - 1) ≤ 2 / Real.sqrt (m : ℝ) := by
        have h1 : (1 / 2 : ℝ) ^ (m - 1) ≤ 2 / (m : ℝ) := by
          rw [one_div, inv_pow, le_div_iff₀ hmpos, inv_mul_le_iff₀ (by positivity)]
          linarith
        have h2 : Real.sqrt (m : ℝ) ≤ (m : ℝ) := by
          have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
          exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
        exact le_trans h1 (div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hmpos) h2)
      have hsqrt_le : Real.sqrt ((1 - p) * (m : ℝ)) ≤ Real.sqrt (m : ℝ) :=
        Real.sqrt_le_sqrt (by nlinarith)
      calc (1 / (P : ℝ)) * ∑ a ∈ Finset.univ \ levelSet P μ rstar, (phi P μ a) ^ m
          ≤ (1 / 2 : ℝ) ^ (m - 1) * p0 := hsum_le
        _ ≤ (2 / Real.sqrt (m : ℝ)) * p := by
            exact mul_le_mul hhalf hp0_le_p hp0_nonneg (by positivity)
        _ ≤ (4 / Real.sqrt ((1 - p) * (m : ℝ))) * p := by
            apply mul_le_mul_of_nonneg_right _ hp0.le
            calc 2 / Real.sqrt (m : ℝ)
                ≤ 4 / Real.sqrt (m : ℝ) := by gcongr; norm_num
              _ ≤ 4 / Real.sqrt ((1 - p) * (m : ℝ)) :=
                  div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr (mul_pos h1mp hmpos)) hsqrt_le
        _ = 4 * p / Real.sqrt ((1 - p) * (m : ℝ)) := by ring
    · have hrst2 : rstar ^ 2 = (1 - p0) / 2 := by rw [hrstar_sq]; simp only [hle, ite_false]
      have hp_gt : 1 / 4 < p := lt_of_lt_of_le (not_le.mp hle) hp0_le_p
      have h1 : ∀ a ∈ Finset.univ \ levelSet P μ rstar,
          (phi P μ a) ^ m ≤ Real.exp (-((1 - p) * (m : ℝ) / 2)) := by
        intro a ha
        have hlt1 := hphi_lt a ha
        rw [hrst2] at hlt1
        have hle_exp : phi P μ a ≤ Real.exp (-((1 - p) / 2)) := by
          calc phi P μ a ≤ 1 - (1 - p0) / 2 := hlt1
            _ ≤ 1 - (1 - p) / 2 := by linarith
            _ ≤ Real.exp (-((1 - p) / 2)) := by linarith [Real.add_one_le_exp (-((1 - p) / 2))]
        calc (phi P μ a) ^ m
            ≤ (Real.exp (-((1 - p) / 2))) ^ m := pow_le_pow_left₀ (phi_nonneg P μ a) hle_exp m
          _ = Real.exp (-((1 - p) * (m : ℝ) / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have hsum_le : (1 / (P : ℝ)) * ∑ a ∈ Finset.univ \ levelSet P μ rstar, (phi P μ a) ^ m ≤
          Real.exp (-((1 - p) * (m : ℝ) / 2)) := by
        calc (1 / (P : ℝ)) * ∑ a ∈ Finset.univ \ levelSet P μ rstar, (phi P μ a) ^ m
            ≤ (1 / (P : ℝ)) * ∑ _a ∈ Finset.univ \ levelSet P μ rstar, Real.exp (-((1 - p) * (m : ℝ) / 2)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum h1) (by positivity)
          _ ≤ (1 / (P : ℝ)) * ((P : ℝ) * Real.exp (-((1 - p) * (m : ℝ) / 2))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [Finset.sum_const, nsmul_eq_mul]
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              have hc : (Finset.univ \ levelSet P μ rstar).card ≤ P := by
                simpa [ZMod.card] using Finset.card_le_univ (Finset.univ \ levelSet P μ rstar)
              exact_mod_cast hc
          _ = Real.exp (-((1 - p) * (m : ℝ) / 2)) := by field_simp [hPpos.ne']
      -- exp(-x/2) ≤ 1 / √x for all x > 0 (since e^(x/2) ≥ 1 + x/2 ≥ √x)
      have hexp_sqrt : Real.exp (-((1 - p) * (m : ℝ) / 2)) ≤ 1 / Real.sqrt ((1 - p) * (m : ℝ)) := by
        set x : ℝ := (1 - p) * (m : ℝ)
        have hx : 0 < x := mul_pos h1mp hmpos
        rw [Real.exp_neg, one_div]
        apply (inv_le_inv₀ (Real.exp_pos _) (Real.sqrt_pos.mpr hx)).mpr
        have h1 : Real.sqrt x ≤ 1 + x / 2 := by
          have : (Real.sqrt x - 1) ^ 2 ≥ 0 := sq_nonneg _
          nlinarith [Real.sq_sqrt hx.le]
        exact le_trans h1 (by linarith [Real.add_one_le_exp (x / 2)])
      calc (1 / (P : ℝ)) * ∑ a ∈ Finset.univ \ levelSet P μ rstar, (phi P μ a) ^ m
          ≤ 1 / Real.sqrt ((1 - p) * (m : ℝ)) := le_trans hsum_le hexp_sqrt
        _ ≤ 4 * p / Real.sqrt ((1 - p) * (m : ℝ)) := by
            apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
            linarith
  -- Bound bulk: partition levelSet P μ rstar into shells j/√m ≤ distPhi < (j+1)/√m
  set N : ℕ := Nat.floor (rstar * Real.sqrt (m : ℝ)) + 1
  set D : ℝ := (((levelSet P μ rstar).card : ℝ) / (P : ℝ))
  have hbulk : (1 / (P : ℝ)) * ∑ a ∈ levelSet P μ rstar, (phi P μ a) ^ m ≤
      48 * p / Real.sqrt ((1 - p) * (m : ℝ)) + 4 / (P : ℝ) := by
    let shell : ℕ → Finset (ZMod P) := fun j =>
      (levelSet P μ rstar).filter fun a =>
        (j : ℝ) / Real.sqrt (m : ℝ) ≤ distPhi P μ a ∧ distPhi P μ a < ((j : ℝ) + 1) / Real.sqrt (m : ℝ)
    have hcover : levelSet P μ rstar ⊆ (Finset.range N).biUnion shell := by
      intro a ha
      have hd_nonneg : 0 ≤ distPhi P μ a := distPhi_nonneg P μ a
      have hd_le : distPhi P μ a ≤ rstar := (Finset.mem_filter.mp ha).2
      let j : ℕ := Nat.floor (distPhi P μ a * Real.sqrt (m : ℝ))
      refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr ?_, Finset.mem_filter.mpr ⟨ha, ?_, ?_⟩⟩
      · have h1 : distPhi P μ a * Real.sqrt (m : ℝ) ≤ rstar * Real.sqrt (m : ℝ) :=
          mul_le_mul_of_nonneg_right hd_le (Real.sqrt_nonneg _)
        have h2 : j ≤ Nat.floor (rstar * Real.sqrt (m : ℝ)) := Nat.floor_mono h1
        omega
      · rw [div_le_iff₀ (Real.sqrt_pos.mpr hmpos)]
        exact Nat.floor_le (mul_nonneg hd_nonneg (Real.sqrt_nonneg _))
      · rw [lt_div_iff₀ (Real.sqrt_pos.mpr hmpos)]
        exact Nat.lt_floor_add_one _
    have hdisj : (Finset.range N : Set ℕ).PairwiseDisjoint shell := by
      intro i _ j _ hij
      change Disjoint (shell i) (shell j)
      rw [Finset.disjoint_left]
      intro a hai haj
      have hi1 := (Finset.mem_filter.mp hai).2.1
      have hi2 := (Finset.mem_filter.mp hai).2.2
      have hj1 := (Finset.mem_filter.mp haj).2.1
      have hj2 := (Finset.mem_filter.mp haj).2.2
      have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmpos
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · have h1 : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ j)
        have h2 : ((i : ℝ) + 1) / Real.sqrt (m : ℝ) ≤ (j : ℝ) / Real.sqrt (m : ℝ) :=
          div_le_div_of_nonneg_right h1 hsm.le
        linarith
      · have h1 : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast (by omega : j + 1 ≤ i)
        have h2 : ((j : ℝ) + 1) / Real.sqrt (m : ℝ) ≤ (i : ℝ) / Real.sqrt (m : ℝ) :=
          div_le_div_of_nonneg_right h1 hsm.le
        linarith
    have hsum_le : ∑ a ∈ levelSet P μ rstar, (phi P μ a) ^ m ≤
        ∑ j ∈ Finset.range N, ∑ a ∈ shell j, (phi P μ a) ^ m := by
      calc ∑ a ∈ levelSet P μ rstar, (phi P μ a) ^ m
          ≤ ∑ a ∈ (Finset.range N).biUnion shell, (phi P μ a) ^ m :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun a _ _ => pow_nonneg (phi_nonneg P μ a) m)
        _ = ∑ j ∈ Finset.range N, ∑ a ∈ shell j, (phi P μ a) ^ m :=
            Finset.sum_biUnion hdisj
    have hshell_bound : ∀ j ∈ Finset.range N,
        (1 / (P : ℝ)) * ∑ a ∈ shell j, (phi P μ a) ^ m ≤
          (2 / Real.sqrt (m : ℝ)) * (D / rstar) * (((j : ℝ) + 1) * Real.exp (-((j : ℝ) ^ 2))) +
          (1 / (P : ℝ)) * Real.exp (-((j : ℝ) ^ 2)) := by
      intro j _
      have hphi_shell : ∀ a ∈ shell j, (phi P μ a) ^ m ≤ Real.exp (-((j : ℝ) ^ 2)) := by
        intro a ha
        have hge : (j : ℝ) / Real.sqrt (m : ℝ) ≤ distPhi P μ a := (Finset.mem_filter.mp ha).2.1
        have hsq := pow_le_pow_left₀ (by positivity) hge 2
        rw [distPhi, Real.sq_sqrt (sub_nonneg.mpr (phi_le_one P μ a)),
          div_pow, Real.sq_sqrt hmpos.le] at hsq
        have hle1 : phi P μ a ≤ 1 - (j : ℝ) ^ 2 / (m : ℝ) := by linarith
        have hle_exp : phi P μ a ≤ Real.exp (-((j : ℝ) ^ 2 / (m : ℝ))) :=
          le_trans hle1 (by linarith [Real.add_one_le_exp (-((j : ℝ) ^ 2 / (m : ℝ)))])
        calc (phi P μ a) ^ m
            ≤ (Real.exp (-((j : ℝ) ^ 2 / (m : ℝ)))) ^ m := pow_le_pow_left₀ (phi_nonneg P μ a) hle_exp m
          _ = Real.exp (-((j : ℝ) ^ 2)) := by
              rw [← Real.exp_nat_mul]; congr 1; field_simp [hmpos.ne']
      let rj : ℝ := min rstar (((j : ℝ) + 1) / Real.sqrt (m : ℝ))
      have hrj_pos : 0 < rj := lt_min hrstar_pos (by positivity)
      have hshell_sub : shell j ⊆ levelSet P μ rj := by
        intro a ha
        have ha1 := (Finset.mem_filter.mp ha).1
        have ha2 := (Finset.mem_filter.mp ha).2.2
        have ha_le : distPhi P μ a ≤ rstar := (Finset.mem_filter.mp ha1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_min ha_le ha2.le⟩
      have hcard_rj : ((shell j).card : ℝ) / (P : ℝ) ≤
          (2 * (((j : ℝ) + 1) / Real.sqrt (m : ℝ)) / rstar) * D + 1 / (P : ℝ) := by
        have h1 : ((shell j).card : ℝ) / (P : ℝ) ≤ ((levelSet P μ rj).card : ℝ) / (P : ℝ) :=
          div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card hshell_sub)) hPpos.le
        have h2 : ((levelSet P μ rj).card : ℝ) / (P : ℝ) ≤ (2 * rj / rstar) * D + 1 / (P : ℝ) :=
          levelSet_card_le hP μ hrj_pos (min_le_left _ _) hE_lt
        have h3 : (2 * rj / rstar) * D ≤ (2 * (((j : ℝ) + 1) / Real.sqrt (m : ℝ)) / rstar) * D := by
          have hD0 : 0 ≤ D := div_nonneg (Nat.cast_nonneg _) hPpos.le
          have hrj_le : rj ≤ ((j : ℝ) + 1) / Real.sqrt (m : ℝ) := min_le_right _ _
          have h4 : 2 * rj / rstar ≤ 2 * (((j : ℝ) + 1) / Real.sqrt (m : ℝ)) / rstar :=
            div_le_div_of_nonneg_right (by linarith) hrstar_pos.le
          exact mul_le_mul_of_nonneg_right h4 hD0
        exact le_trans h1 (le_trans h2 (add_le_add h3 le_rfl))
      have hstep1 : (1 / (P : ℝ)) * ∑ a ∈ shell j, (phi P μ a) ^ m ≤
          Real.exp (-((j : ℝ) ^ 2)) * (((shell j).card : ℝ) / (P : ℝ)) := by
        calc (1 / (P : ℝ)) * ∑ a ∈ shell j, (phi P μ a) ^ m
            ≤ (1 / (P : ℝ)) * ∑ _a ∈ shell j, Real.exp (-((j : ℝ) ^ 2)) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum hphi_shell) (by positivity)
          _ = Real.exp (-((j : ℝ) ^ 2)) * (((shell j).card : ℝ) / (P : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
      have hstep2 : Real.exp (-((j : ℝ) ^ 2)) * (((shell j).card : ℝ) / (P : ℝ)) ≤
          Real.exp (-((j : ℝ) ^ 2)) *
            ((2 * (((j : ℝ) + 1) / Real.sqrt (m : ℝ)) / rstar) * D + 1 / (P : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard_rj (Real.exp_pos _).le
      have hstep3 : Real.exp (-((j : ℝ) ^ 2)) *
            ((2 * (((j : ℝ) + 1) / Real.sqrt (m : ℝ)) / rstar) * D + 1 / (P : ℝ)) =
          (2 / Real.sqrt (m : ℝ)) * (D / rstar) * (((j : ℝ) + 1) * Real.exp (-((j : ℝ) ^ 2))) +
          (1 / (P : ℝ)) * Real.exp (-((j : ℝ) ^ 2)) := by ring
      exact le_trans hstep1 (hstep3 ▸ hstep2)
    have hsum_total : (1 / (P : ℝ)) * ∑ a ∈ levelSet P μ rstar, (phi P μ a) ^ m ≤
        (2 / Real.sqrt (m : ℝ)) * (D / rstar) *
          (∑ j ∈ Finset.range N, ((j : ℝ) + 1) * Real.exp (-((j : ℝ) ^ 2))) +
        (1 / (P : ℝ)) * (∑ j ∈ Finset.range N, Real.exp (-((j : ℝ) ^ 2))) := by
      calc (1 / (P : ℝ)) * ∑ a ∈ levelSet P μ rstar, (phi P μ a) ^ m
          ≤ (1 / (P : ℝ)) * ∑ j ∈ Finset.range N, ∑ a ∈ shell j, (phi P μ a) ^ m :=
            mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ∑ j ∈ Finset.range N, (1 / (P : ℝ)) * ∑ a ∈ shell j, (phi P μ a) ^ m :=
            Finset.mul_sum ..
        _ ≤ ∑ j ∈ Finset.range N,
              ((2 / Real.sqrt (m : ℝ)) * (D / rstar) * (((j : ℝ) + 1) * Real.exp (-((j : ℝ) ^ 2))) +
               (1 / (P : ℝ)) * Real.exp (-((j : ℝ) ^ 2))) :=
            Finset.sum_le_sum hshell_bound
        _ = (2 / Real.sqrt (m : ℝ)) * (D / rstar) *
              (∑ j ∈ Finset.range N, ((j : ℝ) + 1) * Real.exp (-((j : ℝ) ^ 2))) +
            (1 / (P : ℝ)) * (∑ j ∈ Finset.range N, Real.exp (-((j : ℝ) ^ 2))) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hbound1 : (2 / Real.sqrt (m : ℝ)) * (D / rstar) *
          (∑ j ∈ Finset.range N, ((j : ℝ) + 1) * Real.exp (-((j : ℝ) ^ 2))) ≤
        (2 / Real.sqrt (m : ℝ)) * (4 * Real.sqrt 2 * p / Real.sqrt (1 - p)) * 4 := by
      have h1 : (2 / Real.sqrt (m : ℝ)) * (D / rstar) ≤
          (2 / Real.sqrt (m : ℝ)) * (4 * Real.sqrt 2 * p / Real.sqrt (1 - p)) :=
        mul_le_mul_of_nonneg_left hdens_ratio (by positivity)
      have h2 := sum_shell_exp_le N
      have hnonneg1 : 0 ≤ ∑ j ∈ Finset.range N, ((j : ℝ) + 1) * Real.exp (-((j : ℝ) ^ 2)) :=
        Finset.sum_nonneg (fun j _ => mul_nonneg (by positivity) (Real.exp_pos _).le)
      have hnonneg2 : 0 ≤ (2 / Real.sqrt (m : ℝ)) * (4 * Real.sqrt 2 * p / Real.sqrt (1 - p)) := by
        positivity
      exact mul_le_mul h1 h2 hnonneg1 hnonneg2
    have hbound2 : (1 / (P : ℝ)) * (∑ j ∈ Finset.range N, Real.exp (-((j : ℝ) ^ 2))) ≤ 4 / (P : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left (sum_exp_sq_le N) (by positivity : (0 : ℝ) ≤ 1 / (P : ℝ))
      have h2 : (1 / (P : ℝ)) * 4 = 4 / (P : ℝ) := by ring
      linarith
    have hbound3 : (2 / Real.sqrt (m : ℝ)) * (4 * Real.sqrt 2 * p / Real.sqrt (1 - p)) * 4 ≤
        48 * p / Real.sqrt ((1 - p) * (m : ℝ)) := by
      have hsqrt_mul : Real.sqrt ((1 - p) * (m : ℝ)) = Real.sqrt (1 - p) * Real.sqrt (m : ℝ) :=
        Real.sqrt_mul h1mp.le (m : ℝ)
      rw [hsqrt_mul]
      have hsqrt2 : Real.sqrt 2 ≤ 3 / 2 := by
        have : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2 := by norm_num
        exact Real.sqrt_le_iff.mpr ⟨by norm_num, this⟩
      have hden : 0 < Real.sqrt (1 - p) * Real.sqrt (m : ℝ) :=
        mul_pos (Real.sqrt_pos.mpr h1mp) (Real.sqrt_pos.mpr hmpos)
      have hLHS : (2 / Real.sqrt (m : ℝ)) * (4 * Real.sqrt 2 * p / Real.sqrt (1 - p)) * 4 =
          (32 * Real.sqrt 2 * p) / (Real.sqrt (1 - p) * Real.sqrt (m : ℝ)) := by ring
      rw [hLHS]
      have hnum : 32 * Real.sqrt 2 * p ≤ 48 * p := by nlinarith
      exact div_le_div_of_nonneg_right hnum hden.le
    linarith
  rw [hsplit, mul_add]
  have hadd := add_le_add htail hbulk
  have hrhs : 4 * p / Real.sqrt ((1 - p) * (m : ℝ)) +
      (48 * p / Real.sqrt ((1 - p) * (m : ℝ)) + 4 / (P : ℝ)) =
      52 * p / Real.sqrt ((1 - p) * (m : ℝ)) + 4 / (P : ℝ) := by ring
  linarith

/-! ### Kesten's Theorem (Symmetric Form), Corollary 3.3, Theorem 3.1, and Corollary 3.6 -/

/-- Convolution over a Finset of indexed distributions (independent of order by commutativity). -/
noncomputable def finsetConv {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → FinDist) : FinDist :=
  listConv (s.toList.map μ)

lemma charFun_finsetConv {ι : Type*} [DecidableEq ι] (P : ℕ) (s : Finset ι) (μ : ι → FinDist)
    (a : ZMod P) :
    charFun P (finsetConv s μ) a = ∏ i ∈ s, charFun P (μ i) a := by
  unfold finsetConv
  rw [charFun_listConv, List.map_map]
  have hnodup : s.toList.Nodup := Finset.nodup_toList s
  have h1 : (List.map ((fun x => charFun P x a) ∘ μ) s.toList).prod =
      ∏ i ∈ s.toList.toFinset, charFun P (μ i) a := by
    rw [List.prod_toFinset _ hnodup]
    rfl
  simp [h1]

lemma finsetConv_singleton_w {ι : Type*} [DecidableEq ι] (a : ι) (μ : ι → FinDist) (z : ℤ) :
    (finsetConv {a} μ).w z = (μ a).w z := by
  unfold finsetConv
  simp only [Finset.toList_singleton, List.map_cons, List.map_nil, listConv]
  change ∑ x ∈ (μ a).supp, (μ a).w x * (delta 0).w (z - x) = (μ a).w z
  simp only [delta, sub_eq_zero, mul_ite, mul_one, mul_zero]
  have h : (∑ x ∈ (μ a).supp, if z = x then (μ a).w x else 0) =
      ∑ x ∈ (μ a).supp, if x = z then (μ a).w x else 0 := by
    apply Finset.sum_congr rfl; intro x _; by_cases hx : x = z
    · subst hx; simp
    · simp [hx, Ne.symm hx]
  rw [h, Finset.sum_ite_eq']
  split_ifs with hz
  · rfl
  · exact ((μ a).w_zero_outside z hz).symm

lemma finsetConv_w_eq_of_equiv {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (μ₁ : ι₁ → FinDist) (μ₂ : ι₂ → FinDist)
    (e : {x // x ∈ s₁} ≃ {y // y ∈ s₂})
    (hμ : ∀ x : {x // x ∈ s₁}, ∀ z, (μ₁ x.1).w z = (μ₂ (e x).1).w z) :
    ∀ z, (finsetConv s₁ μ₁).w z = (finsetConv s₂ μ₂).w z := by
  -- Prove via Fourier inversion for a sufficiently large prime P
  intro z
  -- Actually shift by delta (-z) so we only need equality at 0
  let A := conv (finsetConv s₁ μ₁) (delta (-z))
  let B := conv (finsetConv s₂ μ₂) (delta (-z))
  have hA0 : A.w 0 = (finsetConv s₁ μ₁).w z := by
    change ∑ x ∈ (finsetConv s₁ μ₁).supp, (finsetConv s₁ μ₁).w x * (delta (-z)).w (0 - x) = _
    simp only [delta, zero_sub, neg_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs with hz
    · rfl
    · exact ((finsetConv s₁ μ₁).w_zero_outside z hz).symm
  have hB0 : B.w 0 = (finsetConv s₂ μ₂).w z := by
    change ∑ x ∈ (finsetConv s₂ μ₂).supp, (finsetConv s₂ μ₂).w x * (delta (-z)).w (0 - x) = _
    simp only [delta, zero_sub, neg_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs with hz
    · rfl
    · exact ((finsetConv s₂ μ₂).w_zero_outside z hz).symm
  rw [← hA0, ← hB0]
  -- Pick a prime P larger than max |supp| of A and B
  let M : ℕ := ((A.supp ∪ B.supp).image Int.natAbs).sup id + 1
  obtain ⟨P, hPM, hP⟩ := Nat.exists_infinite_primes M
  have : NeZero P := ⟨hP.ne_zero⟩
  have hsuppA : ∀ w ∈ A.supp, |w| < (P : ℤ) := by
    intro w hw
    have h1 : w.natAbs ≤ ((A.supp ∪ B.supp).image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, Finset.mem_union_left _ hw, rfl⟩)
    have h2 : w.natAbs < P := by omega
    have h3 : (w.natAbs : ℤ) < (P : ℤ) := by exact_mod_cast h2
    rwa [Int.natCast_natAbs] at h3
  have hsuppB : ∀ w ∈ B.supp, |w| < (P : ℤ) := by
    intro w hw
    have h1 : w.natAbs ≤ ((A.supp ∪ B.supp).image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, Finset.mem_union_right _ hw, rfl⟩)
    have h2 : w.natAbs < P := by omega
    have h3 : (w.natAbs : ℤ) < (P : ℤ) := by exact_mod_cast h2
    rwa [Int.natCast_natAbs] at h3
  rw [← fourier_inversion_zero A hsuppA, ← fourier_inversion_zero B hsuppB]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  dsimp only [A, B]
  rw [charFun_conv, charFun_conv]
  congr 1
  rw [charFun_finsetConv, charFun_finsetConv]
  rw [← Finset.prod_attach s₁, ← Finset.prod_attach s₂]
  refine Fintype.prod_equiv e _ _ ?_
  intro x
  -- charFun P (μ₁ x) a = charFun P (μ₂ (e x)) a since their weights agree everywhere
  let U := (μ₁ x.1).supp ∪ (μ₂ (e x).1).supp
  rw [charFun_eq_sum_superset P (μ₁ x.1) Finset.subset_union_left a,
      charFun_eq_sum_superset P (μ₂ (e x).1) Finset.subset_union_right a]
  apply Finset.sum_congr rfl
  intro w _
  rw [hμ x w]

lemma finsetConv_union_w {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hdisj : Disjoint s t)
    (μ : ι → FinDist) (z : ℤ) :
    (finsetConv (s ∪ t) μ).w z = (conv (finsetConv s μ) (finsetConv t μ)).w z := by
  let A := conv (finsetConv (s ∪ t) μ) (delta (-z))
  let B := conv (conv (finsetConv s μ) (finsetConv t μ)) (delta (-z))
  have hA0 : A.w 0 = (finsetConv (s ∪ t) μ).w z := by
    change ∑ x ∈ (finsetConv (s ∪ t) μ).supp, (finsetConv (s ∪ t) μ).w x * (delta (-z)).w (0 - x) = _
    simp only [delta, zero_sub, neg_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs with hz
    · rfl
    · exact ((finsetConv (s ∪ t) μ).w_zero_outside z hz).symm
  have hB0 : B.w 0 = (conv (finsetConv s μ) (finsetConv t μ)).w z := by
    change ∑ x ∈ (conv (finsetConv s μ) (finsetConv t μ)).supp,
      (conv (finsetConv s μ) (finsetConv t μ)).w x * (delta (-z)).w (0 - x) = _
    simp only [delta, zero_sub, neg_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
    split_ifs with hz
    · rfl
    · exact ((conv (finsetConv s μ) (finsetConv t μ)).w_zero_outside z hz).symm
  rw [← hA0, ← hB0]
  let M : ℕ := ((A.supp ∪ B.supp).image Int.natAbs).sup id + 1
  obtain ⟨P, hPM, hP⟩ := Nat.exists_infinite_primes M
  have : NeZero P := ⟨hP.ne_zero⟩
  have hsuppA : ∀ w ∈ A.supp, |w| < (P : ℤ) := by
    intro w hw
    have h1 : w.natAbs ≤ ((A.supp ∪ B.supp).image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, Finset.mem_union_left _ hw, rfl⟩)
    have h2 : (w.natAbs : ℤ) < (P : ℤ) := by exact_mod_cast (by omega : w.natAbs < P)
    rwa [Int.natCast_natAbs] at h2
  have hsuppB : ∀ w ∈ B.supp, |w| < (P : ℤ) := by
    intro w hw
    have h1 : w.natAbs ≤ ((A.supp ∪ B.supp).image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, Finset.mem_union_right _ hw, rfl⟩)
    have h2 : (w.natAbs : ℤ) < (P : ℤ) := by exact_mod_cast (by omega : w.natAbs < P)
    rwa [Int.natCast_natAbs] at h2
  rw [← fourier_inversion_zero A hsuppA, ← fourier_inversion_zero B hsuppB]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  dsimp only [A, B]
  rw [charFun_conv, charFun_conv, charFun_conv, charFun_finsetConv, charFun_finsetConv,
    charFun_finsetConv, Finset.prod_union hdisj]

lemma Q_finsetConv_mono {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    (μ : ι → FinDist) : (finsetConv t μ).Q ≤ (finsetConv s μ).Q := by
  have ht : t = s ∪ (t \ s) := (Finset.union_sdiff_of_subset hst).symm
  rw [Q_le_iff]
  intro z
  rw [ht, finsetConv_union_w Finset.disjoint_sdiff]
  exact le_trans ((conv (finsetConv s μ) (finsetConv (t \ s) μ)).w_le_Q z)
    (Q_conv_le_left _ _)

lemma symm_finsetConv_w_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → FinDist) :
    (symm (finsetConv s μ)).w 0 = (finsetConv s (fun i => symm (μ i))).w 0 := by
  let A := symm (finsetConv s μ)
  let B := finsetConv s (fun i => symm (μ i))
  let M : ℕ := ((A.supp ∪ B.supp).image Int.natAbs).sup id + 1
  obtain ⟨P, hPM, hP⟩ := Nat.exists_infinite_primes M
  have : NeZero P := ⟨hP.ne_zero⟩
  have hsuppA : ∀ w ∈ A.supp, |w| < (P : ℤ) := by
    intro w hw
    have h1 : w.natAbs ≤ ((A.supp ∪ B.supp).image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, Finset.mem_union_left _ hw, rfl⟩)
    have h2 : (w.natAbs : ℤ) < (P : ℤ) := by exact_mod_cast (by omega : w.natAbs < P)
    rwa [Int.natCast_natAbs] at h2
  have hsuppB : ∀ w ∈ B.supp, |w| < (P : ℤ) := by
    intro w hw
    have h1 : w.natAbs ≤ ((A.supp ∪ B.supp).image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, Finset.mem_union_right _ hw, rfl⟩)
    have h2 : (w.natAbs : ℤ) < (P : ℤ) := by exact_mod_cast (by omega : w.natAbs < P)
    rwa [Int.natCast_natAbs] at h2
  rw [← fourier_inversion_zero A hsuppA, ← fourier_inversion_zero B hsuppB]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  dsimp only [A, B]
  rw [charFun_symm, charFun_finsetConv, charFun_finsetConv]
  simp_rw [charFun_symm]
  rw [norm_prod, ← Finset.prod_pow, Complex.ofReal_prod]

/-- Symmetric Kesten Theorem (Theorem 3.2 for symmetrized distributions):
if `m ≥ 2` and `∀ i ∈ s, (symm (μ i)).w 0 ≤ p` with `|s| = m`, then
`(finsetConv s (fun i => symm (μ i))).w 0 ≤ 53 * p / √((1 - p) * m)`. -/
theorem kesten_symm {ι : Type*} [DecidableEq ι] (s : Finset ι) (μ : ι → FinDist)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : 2 ≤ s.card)
    (hμ : ∀ i ∈ s, (symm (μ i)).w 0 ≤ p) :
    (finsetConv s (fun i => symm (μ i))).w 0 ≤
      53 * p / Real.sqrt ((1 - p) * (s.card : ℝ)) := by
  let m : ℕ := s.card
  have hmpos : 0 < m := by omega
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  let B := finsetConv s (fun i => symm (μ i))
  let Ssupp : Finset ℤ := B.supp ∪ s.biUnion (fun i => (symm (μ i)).supp)
  let M1 : ℕ := (Ssupp.image Int.natAbs).sup id + 1
  let M2 : ℕ := Nat.ceil (4 * Real.sqrt ((1 - p) * (m : ℝ)) / p) + 1
  obtain ⟨P, hPM, hP⟩ := Nat.exists_infinite_primes (max M1 M2)
  have : NeZero P := ⟨hP.ne_zero⟩
  have hPpos : (0 : ℝ) < P := Nat.cast_pos.mpr hP.pos
  have hPM1 : M1 ≤ P := le_trans (le_max_left _ _) hPM
  have hPM2 : M2 ≤ P := le_trans (le_max_right _ _) hPM
  have hsuppB : ∀ w ∈ B.supp, |w| < (P : ℤ) := by
    intro w hw
    have h1 : w.natAbs ≤ (Ssupp.image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, Finset.mem_union_left _ hw, rfl⟩)
    have h2 : (w.natAbs : ℤ) < (P : ℤ) := by exact_mod_cast (by omega : w.natAbs < P)
    rwa [Int.natCast_natAbs] at h2
  have hsupp_i : ∀ i ∈ s, ∀ w ∈ (symm (μ i)).supp, |w| < (P : ℤ) := by
    intro i hi w hw
    have hmem : w ∈ Ssupp := Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hw⟩)
    have h1 : w.natAbs ≤ (Ssupp.image Int.natAbs).sup id :=
      Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, hmem, rfl⟩)
    have h2 : (w.natAbs : ℤ) < (P : ℤ) := by exact_mod_cast (by omega : w.natAbs < P)
    rwa [Int.natCast_natAbs] at h2
  have havg_i : ∀ i ∈ s, (1 / (P : ℝ)) * ∑ a : ZMod P, phi P (μ i) a ≤ p := by
    intro i hi
    have hinv := fourier_inversion_zero (symm (μ i)) (hsupp_i i hi)
    have hre : ∀ a : ZMod P, (charFun P (symm (μ i)) a).re = phi P (μ i) a := by
      intro a; rw [charFun_symm]; exact Complex.ofReal_re _
    simp_rw [hre] at hinv
    rw [hinv]
    exact hμ i hi
  -- Fourier inversion on B
  have hB_eq : B.w 0 = (∑ a : ZMod P, ∏ i ∈ s, phi P (μ i) a) / (P : ℝ) := by
    rw [← fourier_inversion_zero B hsuppB, one_div_mul_eq_div]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    dsimp only [B]
    rw [charFun_finsetConv]
    have hprod : ∏ i ∈ s, charFun P (symm (μ i)) a = ((∏ i ∈ s, phi P (μ i) a : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      apply Finset.prod_congr rfl
      intro i _
      exact charFun_symm P (μ i) a
    rw [hprod, Complex.ofReal_re]
  -- Apply discrete Hölder over s (via equiv Fin m ≃ s)
  let e : Fin m ≃ {i // i ∈ s} := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  have hprod_eq : ∀ a : ZMod P, ∏ i ∈ s, phi P (μ i) a = ∏ j : Fin m, phi P (μ (e j).1) a := by
    intro a
    rw [← Finset.prod_attach s]
    exact (Fintype.prod_equiv e _ _ (fun _ => rfl)).symm
  have hholder := avg_prod_le_prod_pow_avg (ι := ZMod P) hmpos
    (fun j a => phi P (μ (e j).1) a) (fun j a => phi_nonneg P (μ (e j).1) a)
  simp only [ZMod.card] at hholder
  -- Bound each factor by 52 * p / √((1-p)*m) + 4/P ≤ 53 * p / √((1-p)*m)
  have h4P : 4 / (P : ℝ) ≤ p / Real.sqrt ((1 - p) * (m : ℝ)) := by
    have hsqpos : 0 < Real.sqrt ((1 - p) * (m : ℝ)) := Real.sqrt_pos.mpr (mul_pos h1mp (Nat.cast_pos.mpr hmpos))
    have hPge : 4 * Real.sqrt ((1 - p) * (m : ℝ)) / p ≤ (P : ℝ) := by
      have h1 : 4 * Real.sqrt ((1 - p) * (m : ℝ)) / p ≤ (Nat.ceil (4 * Real.sqrt ((1 - p) * (m : ℝ)) / p) : ℝ) :=
        Nat.le_ceil _
      have h2 : (Nat.ceil (4 * Real.sqrt ((1 - p) * (m : ℝ)) / p) : ℝ) ≤ (P : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (4 * Real.sqrt ((1 - p) * (m : ℝ)) / p) ≤ P)
      linarith
    rw [div_le_div_iff₀ hPpos hsqpos]
    have := (div_le_iff₀ hp0).mp hPge
    linarith
  have hfac : ∀ j : Fin m,
      ((∑ a : ZMod P, (phi P (μ (e j).1) a) ^ m) / (P : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤
        (53 * p / Real.sqrt ((1 - p) * (m : ℝ))) ^ ((1 : ℝ) / (m : ℝ)) := by
    intro j
    apply Real.rpow_le_rpow
    · exact div_nonneg (Finset.sum_nonneg (fun a _ => pow_nonneg (phi_nonneg _ _ _) m)) hPpos.le
    · have hk := kesten_iid_zmod hP (μ (e j).1) hm hp0 hp1 (havg_i (e j).1 (e j).2)
      rw [one_div_mul_eq_div] at hk
      have h53 : 52 * p / Real.sqrt ((1 - p) * (m : ℝ)) + p / Real.sqrt ((1 - p) * (m : ℝ)) =
          53 * p / Real.sqrt ((1 - p) * (m : ℝ)) := by ring
      linarith
    · positivity
  have hprod_le : ∏ j : Fin m, ((∑ a : ZMod P, (phi P (μ (e j).1) a) ^ m) / (P : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤
      53 * p / Real.sqrt ((1 - p) * (m : ℝ)) := by
    calc ∏ j : Fin m, ((∑ a : ZMod P, (phi P (μ (e j).1) a) ^ m) / (P : ℝ)) ^ ((1 : ℝ) / (m : ℝ))
        ≤ ∏ _j : Fin m, (53 * p / Real.sqrt ((1 - p) * (m : ℝ))) ^ ((1 : ℝ) / (m : ℝ)) := by
          have hgen : ∀ t : Finset (Fin m),
              ∏ j ∈ t, ((∑ a : ZMod P, (phi P (μ (e j).1) a) ^ m) / (P : ℝ)) ^ ((1 : ℝ) / (m : ℝ)) ≤
              ∏ _j ∈ t, (53 * p / Real.sqrt ((1 - p) * (m : ℝ))) ^ ((1 : ℝ) / (m : ℝ)) := by
            intro t
            induction t using Finset.induction_on with
            | empty => simp
            | @insert j t hjt ih =>
              rw [Finset.prod_insert hjt, Finset.prod_insert hjt]
              exact mul_le_mul (hfac j) ih
                (Finset.prod_nonneg fun i _ => Real.rpow_nonneg
                  (div_nonneg (Finset.sum_nonneg (fun a _ => pow_nonneg (phi_nonneg _ _ _) m)) hPpos.le) _)
                (Real.rpow_nonneg (by positivity) _)
          exact hgen Finset.univ
      _ = ((53 * p / Real.sqrt ((1 - p) * (m : ℝ))) ^ ((1 : ℝ) / (m : ℝ))) ^ m := by
          simp
      _ = 53 * p / Real.sqrt ((1 - p) * (m : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          simp [(Nat.cast_pos.mpr hmpos).ne']
  rw [hB_eq]
  simp_rw [hprod_eq]
  exact le_trans hholder hprod_le

/-- Corollary 3.3: If `s ⊆ t` has `|s| ≥ 2` and `∀ i ∈ s, (symm (μ i)).w 0 ≤ p`, then
`(finsetConv t μ).Q ≤ 120 * p / √((1 - p) * |s|)`. -/
theorem corollary_3_3 {ι : Type*} [DecidableEq ι] {s t : Finset ι} (hst : s ⊆ t)
    (μ : ι → FinDist) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hm : 2 ≤ s.card)
    (hμ : ∀ i ∈ s, (symm (μ i)).w 0 ≤ p) :
    (finsetConv t μ).Q ≤ 120 * p / Real.sqrt ((1 - p) * (s.card : ℝ)) := by
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hmpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (by omega)
  -- Reduce to s via Fact 3.4
  refine le_trans (Q_finsetConv_mono hst μ) ?_
  by_cases h4 : s.card < 4
  · -- For m = 2 or 3, split off 2 elements and use Lemma 3.5: Q ≤ p ≤ 120 * p / √((1-p)*m)
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hcard_erase : 0 < (s.erase a).card := by
      rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hcard_erase
    have hne : a ≠ b := (Finset.mem_erase.mp hb).1.symm
    have hsub2 : ({a, b} : Finset ι) ⊆ s := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact (Finset.mem_erase.mp hb).2
    have hQ2 : (finsetConv s μ).Q ≤ (finsetConv ({a, b} : Finset ι) μ).Q :=
      Q_finsetConv_mono hsub2 μ
    have hpair : (finsetConv ({a, b} : Finset ι) μ).Q ≤ p := by
      have hdisj : Disjoint ({a} : Finset ι) {b} := Finset.disjoint_singleton.mpr hne
      have hunion : ({a, b} : Finset ι) = {a} ∪ {b} := by ext x; simp
      have hQeq : (finsetConv ({a, b} : Finset ι) μ).Q =
          (conv (finsetConv {a} μ) (finsetConv {b} μ)).Q := by
        apply le_antisymm
        · rw [Q_le_iff]; intro z; rw [hunion, finsetConv_union_w hdisj]; exact (conv _ _).w_le_Q z
        · rw [Q_le_iff]; intro z; rw [← finsetConv_union_w hdisj, ← hunion]; exact (finsetConv _ _).w_le_Q z
      rw [hQeq]
      have h1 : (symm (finsetConv {a} μ)).w 0 ≤ p := by
        rw [symm_finsetConv_w_zero, finsetConv_singleton_w]
        exact hμ a ha
      have h2 : (symm (finsetConv {b} μ)).w 0 ≤ p := by
        rw [symm_finsetConv_w_zero, finsetConv_singleton_w]
        exact hμ b (Finset.mem_erase.mp hb).2
      calc (conv (finsetConv {a} μ) (finsetConv {b} μ)).Q
          ≤ Real.sqrt ((symm (finsetConv {a} μ)).w 0) * Real.sqrt ((symm (finsetConv {b} μ)).w 0) :=
            Q_conv_le_sqrt_symm _ _
        _ ≤ Real.sqrt p * Real.sqrt p :=
            mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = p := Real.mul_self_sqrt hp0.le
    have hsqrt_le : Real.sqrt ((1 - p) * (s.card : ℝ)) ≤ 2 := by
      have hle4 : (1 - p) * (s.card : ℝ) ≤ 4 := by
        have hsc : (s.card : ℝ) ≤ 3 := by exact_mod_cast (by omega : s.card ≤ 3)
        nlinarith
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
    have hden_pos : 0 < Real.sqrt ((1 - p) * (s.card : ℝ)) := Real.sqrt_pos.mpr (mul_pos h1mp hmpos)
    calc (finsetConv s μ).Q ≤ p := le_trans hQ2 hpair
      _ ≤ 120 * p / Real.sqrt ((1 - p) * (s.card : ℝ)) := by
          rw [le_div_iff₀ hden_pos]
          nlinarith
  · -- For m ≥ 4: split s into two disjoint subsets s1, s2 of size k = m / 2 ≥ 2
    push Not at h4
    let k : ℕ := s.card / 2
    have hk2 : 2 ≤ k := by omega
    obtain ⟨s1, hs1_sub, hs1_card⟩ := Finset.exists_subset_card_eq (by omega : k ≤ s.card)
    have hs2_avail : k ≤ (s \ s1).card := by
      rw [Finset.card_sdiff_of_subset hs1_sub]; omega
    obtain ⟨s2, hs2_sub, hs2_card⟩ := Finset.exists_subset_card_eq hs2_avail
    have hdisj : Disjoint s1 s2 :=
      Finset.disjoint_of_subset_right hs2_sub Finset.disjoint_sdiff
    have hunion_sub : s1 ∪ s2 ⊆ s :=
      Finset.union_subset hs1_sub (le_trans hs2_sub Finset.sdiff_subset)
    have hQ_sub : (finsetConv s μ).Q ≤ (conv (finsetConv s1 μ) (finsetConv s2 μ)).Q := by
      refine le_trans (Q_finsetConv_mono hunion_sub μ) ?_
      rw [Q_le_iff]; intro z
      rw [finsetConv_union_w hdisj]
      exact (conv _ _).w_le_Q z
    have hK1 : (symm (finsetConv s1 μ)).w 0 ≤ 53 * p / Real.sqrt ((1 - p) * (k : ℝ)) := by
      rw [symm_finsetConv_w_zero, ← hs1_card]
      exact kesten_symm s1 μ hp0 hp1 (by omega) (fun i hi => hμ i (hs1_sub hi))
    have hK2 : (symm (finsetConv s2 μ)).w 0 ≤ 53 * p / Real.sqrt ((1 - p) * (k : ℝ)) := by
      rw [symm_finsetConv_w_zero, ← hs2_card]
      exact kesten_symm s2 μ hp0 hp1 (by omega) (fun i hi => hμ i (Finset.sdiff_subset (hs2_sub hi)))
    have hKpos : 0 ≤ 53 * p / Real.sqrt ((1 - p) * (k : ℝ)) := by positivity
    have hbound : (conv (finsetConv s1 μ) (finsetConv s2 μ)).Q ≤
        53 * p / Real.sqrt ((1 - p) * (k : ℝ)) := by
      calc (conv (finsetConv s1 μ) (finsetConv s2 μ)).Q
          ≤ Real.sqrt ((symm (finsetConv s1 μ)).w 0) * Real.sqrt ((symm (finsetConv s2 μ)).w 0) :=
            Q_conv_le_sqrt_symm _ _
        _ ≤ Real.sqrt (53 * p / Real.sqrt ((1 - p) * (k : ℝ))) *
              Real.sqrt (53 * p / Real.sqrt ((1 - p) * (k : ℝ))) :=
            mul_le_mul (Real.sqrt_le_sqrt hK1) (Real.sqrt_le_sqrt hK2)
              (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = 53 * p / Real.sqrt ((1 - p) * (k : ℝ)) := Real.mul_self_sqrt hKpos
    -- Since s.card ≤ 3 * k (in fact 2 * k + 1 ≤ 3 * k since k ≥ 2), 53 / √k ≤ 120 / √m
    have hmk : (s.card : ℝ) ≤ 3 * (k : ℝ) := by
      have : s.card ≤ 3 * k := by omega
      exact_mod_cast this
    have hsqrt_cmp : Real.sqrt ((1 - p) * (s.card : ℝ)) ≤ 2 * Real.sqrt ((1 - p) * (k : ℝ)) := by
      have h1 : (1 - p) * (s.card : ℝ) ≤ 4 * ((1 - p) * (k : ℝ)) := by nlinarith
      calc Real.sqrt ((1 - p) * (s.card : ℝ))
          ≤ Real.sqrt (4 * ((1 - p) * (k : ℝ))) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt 4 * Real.sqrt ((1 - p) * (k : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * Real.sqrt ((1 - p) * (k : ℝ)) := by
            have : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [this]
    have hdenk : 0 < Real.sqrt ((1 - p) * (k : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos h1mp (Nat.cast_pos.mpr (by omega)))
    have hdenm : 0 < Real.sqrt ((1 - p) * (s.card : ℝ)) := Real.sqrt_pos.mpr (mul_pos h1mp hmpos)
    calc (finsetConv s μ).Q
        ≤ 53 * p / Real.sqrt ((1 - p) * (k : ℝ)) := le_trans hQ_sub hbound
      _ ≤ 120 * p / Real.sqrt ((1 - p) * (s.card : ℝ)) := by
          rw [div_le_div_iff₀ hdenk hdenm]
          nlinarith

/-- Uniform average of `(symm (finsetConv K μ)).w 0` over all `k`-element subsets `K ⊆ Fin n`. -/
noncomputable def avgThinnedZero {n : ℕ} (k : ℕ) (μ : Fin n → FinDist) : ℝ :=
  (∑ K ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
    (symm (finsetConv K μ)).w 0) / (Nat.choose n k : ℝ)

/-- Theorem 3.1 (Relative anticoncentration inequality):
for `1 ≤ k`, `4 * k < n`, if `avgThinnedZero k μ < 1 - 4 * k / n`, then
`(finsetConv Finset.univ μ).Q ≤ 1000 * √(k / n) * avgThinnedZero k μ / (1 - avgThinnedZero k μ)`. -/
theorem theorem_3_1 {n k : ℕ} (hk1 : 1 ≤ k) (hkn : 4 * k < n) (μ : Fin n → FinDist)
    (havg_lt : avgThinnedZero k μ < 1 - 4 * (k : ℝ) / (n : ℝ)) :
    (finsetConv Finset.univ μ).Q ≤
      1000 * Real.sqrt ((k : ℝ) / (n : ℝ)) *
        (avgThinnedZero k μ / (1 - avgThinnedZero k μ)) := by
  let h : ℕ := n / k
  have hh4 : 4 ≤ h := Nat.le_div_iff_mul_le (by omega) |>.mpr (by omega)
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr (by omega)
  -- For each σ : Perm (Fin n) and j : Fin h, define block I_j(σ) = {σ(j*k + r) | r < k}
  let block (σ : Equiv.Perm (Fin n)) (j : Fin h) : Finset (Fin n) :=
    (Finset.univ : Finset (Fin k)).image fun r =>
      σ ⟨j.1 * k + r.1, by
        have hj : j.1 + 1 ≤ h := j.2
        have hmul : h * k ≤ n := Nat.div_mul_le_self n k
        have h1 : j.1 * k + r.1 < (j.1 + 1) * k := by nlinarith [r.2]
        have h2 : (j.1 + 1) * k ≤ h * k := Nat.mul_le_mul_right k hj
        omega⟩
  have hblock_card : ∀ σ j, (block σ j).card = k := by
    intro σ j
    rw [Finset.card_image_of_injective]
    · simp
    · intro r1 r2 heq
      have h1 := σ.injective heq
      have h2 : j.1 * k + r1.1 = j.1 * k + r2.1 := congrArg Fin.val h1
      exact Fin.ext (by omega)
  have hblock_disj : ∀ σ (j1 j2 : Fin h), j1 ≠ j2 → Disjoint (block σ j1) (block σ j2) := by
    intro σ j1 j2 hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    obtain ⟨r1, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨r2, _, heq⟩ := Finset.mem_image.mp hx2
    have h1 := σ.injective heq
    have h2 : j2.1 * k + r2.1 = j1.1 * k + r1.1 := congrArg Fin.val h1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : (j1.1 + 1) * k ≤ j2.1 * k := Nat.mul_le_mul_right k hlt
      nlinarith [r1.2, r2.2]
    · have : (j2.1 + 1) * k ≤ j1.1 * k := Nat.mul_le_mul_right k hgt
      nlinarith [r1.2, r2.2]
  -- Symmetry: for each fixed j, as σ ranges over Perm (Fin n), block σ j hits every k-subset equally often!
  let fK (K : Finset (Fin n)) : ℝ := (symm (finsetConv K μ)).w 0
  have hperm_avg : ∀ j : Fin h,
      ∑ σ : Equiv.Perm (Fin n), fK (block σ j) =
        ((Nat.factorial n : ℝ) / (Nat.choose n k : ℝ)) *
          ∑ K ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), fK K := by
    intro j
    -- Group sum over σ by K = block σ j ∈ powersetCard k univ
    have hfiber : ∀ K ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => block σ j = K).card =
          Nat.factorial k * Nat.factorial (n - k) := by
      intro K hK
      have hKcard : K.card = k := (Finset.mem_powersetCard.mp hK).2
      let B0 : Finset (Fin n) := block 1 j
      have hB0_card : B0.card = k := hblock_card 1 j
      -- Pick a fixed τ : Perm (Fin n) mapping B0 to K
      have hcompl : Fintype.card {x : Fin n // x ∉ B0} = Fintype.card {x : Fin n // x ∉ K} := by
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_coe,
          hB0_card, hKcard]
      let e1 : {x // x ∈ B0} ≃ {x // x ∈ K} := Fintype.equivOfCardEq (by simp [hB0_card, hKcard])
      let e2 : {x : Fin n // x ∉ B0} ≃ {x : Fin n // x ∉ K} := Fintype.equivOfCardEq hcompl
      let τ : Equiv.Perm (Fin n) :=
        (Equiv.sumCompl (· ∈ B0)).symm.trans ((Equiv.sumCongr e1 e2).trans (Equiv.sumCompl (· ∈ K)))
      have hτ_map : ∀ x, τ x ∈ K ↔ x ∈ B0 := by
        intro x
        by_cases hx : x ∈ B0
        · have : τ x = (e1 ⟨x, hx⟩).1 := by simp [τ, hx]
          rw [this]; exact ⟨fun _ => hx, fun _ => (e1 ⟨x, hx⟩).2⟩
        · have : τ x = (e2 ⟨x, hx⟩).1 := by simp [τ, hx]
          rw [this]
          have hnotK : (e2 ⟨x, hx⟩).1 ∉ K := (e2 ⟨x, hx⟩).2
          exact ⟨fun h => (hnotK h).elim, fun h => (hx h).elim⟩
      -- σ maps B0 to K iff τ⁻¹ * σ fixes B0 setwise
      have hblock_eq_img : ∀ σ : Equiv.Perm (Fin n), block σ j = B0.image σ := by
        intro σ; ext x; simp [block, B0]
      have hiff : ∀ σ : Equiv.Perm (Fin n), block σ j = K ↔ ∀ x ∈ B0, (τ⁻¹ * σ) x ∈ B0 := by
        intro σ
        rw [hblock_eq_img]
        constructor
        · intro heq x hx
          have hσx : σ x ∈ K := heq ▸ Finset.mem_image_of_mem σ hx
          have : τ ((τ⁻¹ * σ) x) = σ x := by simp
          exact (hτ_map _).mp (this ▸ hσx)
        · intro hfix
          apply Finset.eq_of_subset_of_card_le
          · intro y hy
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
            have h1 : (τ⁻¹ * σ) x ∈ B0 := hfix x hx
            have h2 := (hτ_map _).mpr h1
            simpa using h2
          · rw [Finset.card_image_of_injective _ σ.injective, hB0_card, hKcard]
      -- Bijection between {σ | ∀ x ∈ B0, (τ⁻¹ * σ) x ∈ B0} and Perm {x // x ∈ B0} × Perm {x // x ∉ B0}
      have hcard_bij : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => block σ j = K).card =
          Fintype.card (Equiv.Perm {x // x ∈ B0} × Equiv.Perm {x : Fin n // x ∉ B0}) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr ?_
        -- First shift by τ⁻¹
        let eShift : {σ : Equiv.Perm (Fin n) // σ ∈ Finset.univ.filter fun σ => block σ j = K} ≃
            {ρ : Equiv.Perm (Fin n) // ∀ x, ρ x ∈ B0 ↔ x ∈ B0} :=
          { toFun := fun ⟨σ, hσ⟩ =>
              ⟨τ⁻¹ * σ, fun x => by
                have hfwd : ∀ y ∈ B0, (τ⁻¹ * σ) y ∈ B0 := (hiff σ).mp (Finset.mem_filter.mp hσ).2
                constructor
                · intro hmem
                  -- Since (τ⁻¹ * σ) maps B0 injectively into B0, B0.image (τ⁻¹ * σ) = B0
                  have himg : B0.image (τ⁻¹ * σ) = B0 :=
                    Finset.eq_of_subset_of_card_le
                      (fun y hy => by obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy; exact hfwd z hz)
                      (by rw [Finset.card_image_of_injective _ (τ⁻¹ * σ).injective])
                  rw [← himg] at hmem
                  obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hmem
                  rwa [← (τ⁻¹ * σ).injective heq]
                · exact hfwd x⟩
            invFun := fun ⟨ρ, hρ⟩ =>
              ⟨τ * ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff (τ * ρ)).mpr (fun x hx => by
                simpa using (hρ x).mpr hx)⟩⟩
            left_inv := fun ⟨σ, _⟩ => by ext x; simp
            right_inv := fun ⟨ρ, _⟩ => by ext x; simp }
        let eProd : {ρ : Equiv.Perm (Fin n) // ∀ x, ρ x ∈ B0 ↔ x ∈ B0} ≃
            Equiv.Perm {x // x ∈ B0} × Equiv.Perm {x : Fin n // x ∉ B0} :=
          { toFun := fun ⟨ρ, hρ⟩ =>
              (⟨fun x => ⟨ρ x.1, (hρ x.1).mpr x.2⟩,
                fun x => ⟨ρ.symm x.1, (hρ (ρ.symm x.1)).mp (by simp [x.2])⟩,
                fun x => by ext; simp, fun x => by ext; simp⟩,
               ⟨fun x => ⟨ρ x.1, mt (hρ x.1).mp x.2⟩,
                fun x => ⟨ρ.symm x.1, fun h => x.2 (by have h' := (hρ (ρ.symm x.1)).mpr h; simpa using h')⟩,
                fun x => by ext; simp, fun x => by ext; simp⟩)
            invFun := fun ⟨ρ1, ρ2⟩ =>
              ⟨(Equiv.sumCompl (· ∈ B0)).symm.trans ((Equiv.sumCongr ρ1 ρ2).trans (Equiv.sumCompl (· ∈ B0))),
               fun x => by
                 by_cases hx : x ∈ B0
                 · simp [hx]
                 · have hnot : (ρ2 ⟨x, hx⟩).1 ∉ B0 := (ρ2 ⟨x, hx⟩).2
                   simp [hx, hnot]⟩
            left_inv := fun ⟨ρ, hρ⟩ => by
              ext x; by_cases hx : x ∈ B0 <;> simp [hx]
            right_inv := fun ⟨ρ1, ρ2⟩ => by
              ext ⟨x, hx⟩
              · simp
              · simp }
        exact eShift.trans eProd
      rw [hcard_bij, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
        Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_coe, Fintype.card_fin, hB0_card]
    have hsum_fib : ∑ σ : Equiv.Perm (Fin n), fK (block σ j) =
        ∑ K ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => block σ j = K).card : ℝ) * fK K := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun σ : Equiv.Perm (Fin n) => block σ j)
        (t := Finset.powersetCard k (Finset.univ : Finset (Fin n)))
        (fun σ _ => Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hblock_card σ j⟩)]
      apply Finset.sum_congr rfl
      intro K _
      rw [Finset.sum_congr rfl (fun σ hσ => by rw [(Finset.mem_filter.mp hσ).2])]
      simp [nsmul_eq_mul]
    rw [hsum_fib]
    have hchoose_mul : (Nat.choose n k : ℝ) * ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℝ) =
        (Nat.factorial n : ℝ) := by
      have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : k ≤ n)
      exact_mod_cast (by linarith : Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k)) = Nat.factorial n)
    have hch_ne : (Nat.choose n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    have hcoeff : ((Nat.factorial k * Nat.factorial (n - k) : ℕ) : ℝ) =
        (Nat.factorial n : ℝ) / (Nat.choose n k : ℝ) := by
      field_simp [hch_ne]; linarith
    rw [Finset.sum_congr rfl (fun K hK => by rw [hfiber K hK, hcoeff]), ← Finset.mul_sum]
  -- Total sum over σ and j equals n! * h * avgThinnedZero k μ
  have htotal : ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin h, fK (block σ j) =
      (Nat.factorial n : ℝ) * (h : ℝ) * avgThinnedZero k μ := by
    rw [Finset.sum_comm]
    simp_rw [hperm_avg]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    unfold avgThinnedZero
    ring
  -- Therefore there exists σ₀ with ∑ j, fK (block σ₀ j) ≤ h * avgThinnedZero k μ
  have hex : ∃ σ0 : Equiv.Perm (Fin n),
      ∑ j : Fin h, fK (block σ0 j) ≤ (h : ℝ) * avgThinnedZero k μ := by
    by_contra hall
    push Not at hall
    have hgt : ∑ σ : Equiv.Perm (Fin n), (h : ℝ) * avgThinnedZero k μ <
        ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin h, fK (block σ j) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun σ _ => hall σ)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul] at hgt
    linarith
  obtain ⟨σ0, hσ0⟩ := hex
  set lam : ℝ := 1 - avgThinnedZero k μ
  have hlam_gt : 4 * (k : ℝ) / (n : ℝ) < lam := by dsimp only [lam]; linarith
  have hlam_pos : 0 < lam := lt_trans (by positivity) hlam_gt
  have havg_nonneg : 0 ≤ avgThinnedZero k μ :=
    div_nonneg (Finset.sum_nonneg (fun K _ => (symm (finsetConv K μ)).w_nonneg 0)) (Nat.cast_nonneg _)
  have hlam_le1 : lam ≤ 1 := by dsimp only [lam]; linarith
  have hlam_gt_2h : 2 / (h : ℝ) < lam := by
    -- h = ⌊n/k⌋ > n/k - 1 ≥ (3/4)*(n/k) > (1/2)*(n/k), so 2/h < 4*k/n < lam
    have hhk : (n : ℝ) / 2 < (h : ℝ) * (k : ℝ) := by
      have h1 : n < (h + 1) * k := by
        have := Nat.lt_div_mul_add (a := n) (b := k) (by omega)
        change n < h * k + k at this; linarith
      have h2 : (n : ℝ) < ((h : ℝ) + 1) * (k : ℝ) := by exact_mod_cast h1
      have h3 : 4 * (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
      linarith
    have h2h : 2 / (h : ℝ) < 4 * (k : ℝ) / (n : ℝ) := by
      rw [div_lt_div_iff₀ hhpos hnpos]
      linarith
    exact lt_trans h2h hlam_gt
  -- Define p_eff = (1 - lam) / (1 - lam / 2)
  set peff : ℝ := (1 - lam) / (1 - lam / 2)
  have hden_pos : 0 < 1 - lam / 2 := by linarith
  have hpeff_nonneg : 0 ≤ peff := div_nonneg (by dsimp only [lam]; linarith) hden_pos.le
  have hpeff_lt1 : peff < 1 := by
    dsimp only [peff]; rw [div_lt_one hden_pos]; linarith
  -- Count bad indices j with fK (block σ0 j) ≥ peff
  have hpeff_pos : 0 < peff := by
    have havg_pos : 0 < avgThinnedZero k μ := by
      unfold avgThinnedZero
      apply div_pos _ (Nat.cast_pos.mpr (Nat.choose_pos (by omega)))
      apply Finset.sum_pos (fun K _ => symm_w_zero_pos _)
      exact Finset.powersetCard_nonempty.mpr (by simp; omega)
    dsimp only [peff, lam]
    exact div_pos (by linarith) hden_pos
  let good : Finset (Fin h) := Finset.univ.filter fun j => fK (block σ0 j) < peff
  let bad : Finset (Fin h) := Finset.univ.filter fun j => peff ≤ fK (block σ0 j)
  have hgood_card : (lam / 2) * (h : ℝ) ≤ (good.card : ℝ) := by
    have hbad_le : (bad.card : ℝ) * peff ≤ (h : ℝ) * (1 - lam) := by
      calc (bad.card : ℝ) * peff
          = ∑ _j ∈ bad, peff := by simp [mul_comm]
        _ ≤ ∑ j ∈ bad, fK (block σ0 j) := Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
        _ ≤ ∑ j : Fin h, fK (block σ0 j) :=
            Finset.sum_le_univ_sum_of_nonneg (fun j => (symm (finsetConv (block σ0 j) μ)).w_nonneg 0)
        _ ≤ (h : ℝ) * (1 - lam) := by dsimp only [lam]; linarith
    have hpart : good.card + bad.card = h := by
      have h1 : good.card + bad.card = (Finset.univ : Finset (Fin h)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext j; simp only [good, bad, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and]; simp [lt_or_ge]
        · rw [Finset.disjoint_left]; intro j hj1 hj2
          have h1 := (Finset.mem_filter.mp hj1).2
          have h2 := (Finset.mem_filter.mp hj2).2
          linarith
      simpa using h1
    have hbad_lt : (bad.card : ℝ) ≤ (1 - lam / 2) * (h : ℝ) := by
      have h1 : (bad.card : ℝ) ≤ (h : ℝ) * (1 - lam) / peff := (le_div_iff₀ hpeff_pos).mpr hbad_le
      have h2 : (h : ℝ) * (1 - lam) / peff = (1 - lam / 2) * (h : ℝ) := by
        dsimp only [peff]
        have h1mlam : 0 < 1 - lam := by
          have := hpeff_pos; dsimp only [peff] at this
          exact (div_pos_iff_of_pos_right hden_pos).mp this
        field_simp [hden_pos.ne', h1mlam.ne']
      linarith
    have hpartR : (good.card : ℝ) + (bad.card : ℝ) = (h : ℝ) := by exact_mod_cast hpart
    linarith
  have hgood_ge2 : 2 ≤ good.card := by
    have hgt1 : (1 : ℝ) < (lam / 2) * (h : ℝ) := by
      have := (div_lt_iff₀ hhpos).mp hlam_gt_2h
      linarith
    have hgt1' : (1 : ℝ) < (good.card : ℝ) := lt_of_lt_of_le hgt1 hgood_card
    have hnat : 1 < good.card := by exact_mod_cast hgt1'
    omega
  -- Apply Corollary 3.3 to the disjoint blocks {block σ0 j | j ∈ good}
  let blockDist : Fin h → FinDist := fun j => finsetConv (block σ0 j) μ
  have hU_sub : (good.biUnion (block σ0)) ⊆ Finset.univ := Finset.subset_univ _
  have hQ_red : (finsetConv Finset.univ μ).Q ≤ (finsetConv good blockDist).Q := by
    refine le_trans (Q_finsetConv_mono hU_sub μ) ?_
    -- Show finsetConv (good.biUnion (block σ0)) μ has the same weights as finsetConv good blockDist
    suffices hw : ∀ z, (finsetConv (good.biUnion (block σ0)) μ).w z = (finsetConv good blockDist).w z by
      rw [Q_le_iff]; intro z; rw [hw z]; exact (finsetConv good blockDist).w_le_Q z
    intro z
    let A := conv (finsetConv (good.biUnion (block σ0)) μ) (delta (-z))
    let B := conv (finsetConv good blockDist) (delta (-z))
    have hA0 : A.w 0 = (finsetConv (good.biUnion (block σ0)) μ).w z := by
      change ∑ x ∈ (finsetConv (good.biUnion (block σ0)) μ).supp,
        (finsetConv (good.biUnion (block σ0)) μ).w x * (delta (-z)).w (0 - x) = _
      simp only [delta, zero_sub, neg_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      split_ifs with hz
      · rfl
      · exact ((finsetConv (good.biUnion (block σ0)) μ).w_zero_outside z hz).symm
    have hB0 : B.w 0 = (finsetConv good blockDist).w z := by
      change ∑ x ∈ (finsetConv good blockDist).supp,
        (finsetConv good blockDist).w x * (delta (-z)).w (0 - x) = _
      simp only [delta, zero_sub, neg_inj, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
      split_ifs with hz
      · rfl
      · exact ((finsetConv good blockDist).w_zero_outside z hz).symm
    rw [← hA0, ← hB0]
    let M : ℕ := ((A.supp ∪ B.supp).image Int.natAbs).sup id + 1
    obtain ⟨P, hPM, hP⟩ := Nat.exists_infinite_primes M
    have : NeZero P := ⟨hP.ne_zero⟩
    have hsuppA : ∀ w ∈ A.supp, |w| < (P : ℤ) := by
      intro w hw
      have h1 : w.natAbs ≤ ((A.supp ∪ B.supp).image Int.natAbs).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, Finset.mem_union_left _ hw, rfl⟩)
      have h2 : (w.natAbs : ℤ) < (P : ℤ) := by exact_mod_cast (by omega : w.natAbs < P)
      rwa [Int.natCast_natAbs] at h2
    have hsuppB : ∀ w ∈ B.supp, |w| < (P : ℤ) := by
      intro w hw
      have h1 : w.natAbs ≤ ((A.supp ∪ B.supp).image Int.natAbs).sup id :=
        Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨w, Finset.mem_union_right _ hw, rfl⟩)
      have h2 : (w.natAbs : ℤ) < (P : ℤ) := by exact_mod_cast (by omega : w.natAbs < P)
      rwa [Int.natCast_natAbs] at h2
    rw [← fourier_inversion_zero A hsuppA, ← fourier_inversion_zero B hsuppB]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    dsimp only [A, B]
    rw [charFun_conv, charFun_conv]
    congr 1
    rw [charFun_finsetConv, charFun_finsetConv]
    have hpw : (good : Set (Fin h)).PairwiseDisjoint (block σ0) :=
      fun j1 _ j2 _ hne => hblock_disj σ0 j1 j2 hne
    rw [Finset.prod_biUnion hpw]
    apply Finset.prod_congr rfl
    intro j _
    exact (charFun_finsetConv P (block σ0 j) μ a).symm
  have hcor := corollary_3_3 (Finset.Subset.refl good) blockDist hpeff_pos hpeff_lt1 hgood_ge2
    (fun j hj => (Finset.mem_filter.mp hj).2.le)
  -- Simplify 120 * peff / √((1 - peff) * good.card) ≤ 1000 * √(k / n) * ((1 - lam) / lam)
  have h1mpeff : 1 - peff = (lam / 2) / (1 - lam / 2) := by
    dsimp only [peff]
    have h2m : 2 - lam ≠ 0 := by linarith
    field_simp [hden_pos.ne', h2m]; ring
  have h1mpeff_ge : lam / 2 ≤ 1 - peff := by
    rw [h1mpeff, le_div_iff₀ hden_pos]
    nlinarith
  have hrad_ge : (lam / 2) ^ 2 * (h : ℝ) ≤ (1 - peff) * (good.card : ℝ) := by
    calc (lam / 2) ^ 2 * (h : ℝ)
        = (lam / 2) * ((lam / 2) * (h : ℝ)) := by ring
      _ ≤ (1 - peff) * (good.card : ℝ) :=
          mul_le_mul h1mpeff_ge hgood_card (by positivity) (sub_pos.mpr hpeff_lt1).le
  have hsqrt_ge : (lam / 2) * Real.sqrt (h : ℝ) ≤ Real.sqrt ((1 - peff) * (good.card : ℝ)) := by
    calc (lam / 2) * Real.sqrt (h : ℝ)
        = Real.sqrt ((lam / 2) ^ 2) * Real.sqrt (h : ℝ) := by
          rw [Real.sqrt_sq (by positivity)]
      _ = Real.sqrt ((lam / 2) ^ 2 * (h : ℝ)) := (Real.sqrt_mul (sq_nonneg _) _).symm
      _ ≤ Real.sqrt ((1 - peff) * (good.card : ℝ)) := Real.sqrt_le_sqrt hrad_ge
  have hpeff_le : peff ≤ 2 * (1 - lam) := by
    dsimp only [peff]
    rw [div_le_iff₀ hden_pos]
    have hhalf : 1 / 2 ≤ 1 - lam / 2 := by linarith
    nlinarith
  have hh_ge : (n : ℝ) / (2 * (k : ℝ)) ≤ (h : ℝ) := by
    have h1 : n < (h + 1) * k := by
        have := Nat.lt_div_mul_add (a := n) (b := k) (by omega)
        change n < h * k + k at this; linarith
    have h2 : (n : ℝ) < ((h : ℝ) + 1) * (k : ℝ) := by exact_mod_cast h1
    have h3 : 4 * (k : ℝ) < (n : ℝ) := by exact_mod_cast hkn
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsqrt_h : Real.sqrt ((n : ℝ) / (k : ℝ)) / Real.sqrt 2 ≤ Real.sqrt (h : ℝ) := by
    have h1 : Real.sqrt ((n : ℝ) / (2 * (k : ℝ))) = Real.sqrt ((n : ℝ) / (k : ℝ)) / Real.sqrt 2 := by
      have : (n : ℝ) / (2 * (k : ℝ)) = ((n : ℝ) / (k : ℝ)) / 2 := by ring
      rw [this, Real.sqrt_div (by positivity)]
    rw [← h1]
    exact Real.sqrt_le_sqrt hh_ge
  have hfinal : 120 * peff / Real.sqrt ((1 - peff) * (good.card : ℝ)) ≤
      1000 * Real.sqrt ((k : ℝ) / (n : ℝ)) * (avgThinnedZero k μ / (1 - avgThinnedZero k μ)) := by
    have hden1 : 0 < (lam / 2) * Real.sqrt (h : ℝ) := mul_pos (by positivity) (Real.sqrt_pos.mpr hhpos)
    have hden2 : 0 < Real.sqrt ((1 - peff) * (good.card : ℝ)) :=
      Real.sqrt_pos.mpr (mul_pos (sub_pos.mpr hpeff_lt1) (Nat.cast_pos.mpr (by omega)))
    have hstep1 : 120 * peff / Real.sqrt ((1 - peff) * (good.card : ℝ)) ≤
        120 * (2 * (1 - lam)) / ((lam / 2) * Real.sqrt (h : ℝ)) := by
      calc 120 * peff / Real.sqrt ((1 - peff) * (good.card : ℝ))
          ≤ 120 * (2 * (1 - lam)) / Real.sqrt ((1 - peff) * (good.card : ℝ)) :=
            div_le_div_of_nonneg_right (by linarith) hden2.le
        _ ≤ 120 * (2 * (1 - lam)) / ((lam / 2) * Real.sqrt (h : ℝ)) :=
            div_le_div_of_nonneg_left (by dsimp only [lam]; linarith) hden1 hsqrt_ge
    have hinv_sqrt : 1 / Real.sqrt (h : ℝ) ≤ Real.sqrt 2 * Real.sqrt ((k : ℝ) / (n : ℝ)) := by
      have hnk : Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) / (k : ℝ)) = 1 := by
        rw [← Real.sqrt_mul (by positivity)]
        have : ((k : ℝ) / (n : ℝ)) * ((n : ℝ) / (k : ℝ)) = 1 := by field_simp [hkpos.ne', hnpos.ne']
        rw [this, Real.sqrt_one]
      have h1 : 1 / Real.sqrt (h : ℝ) ≤ Real.sqrt 2 / Real.sqrt ((n : ℝ) / (k : ℝ)) := by
        rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hhpos) (Real.sqrt_pos.mpr (by positivity))]
        have h2 := (div_le_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mp hsqrt_h
        linarith
      have h2 : Real.sqrt 2 / Real.sqrt ((n : ℝ) / (k : ℝ)) =
          Real.sqrt 2 * Real.sqrt ((k : ℝ) / (n : ℝ)) := by
        rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne']
        calc Real.sqrt 2 = Real.sqrt 2 * 1 := (mul_one _).symm
          _ = Real.sqrt 2 * (Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) / (k : ℝ))) := by rw [hnk]
          _ = Real.sqrt 2 * Real.sqrt ((k : ℝ) / (n : ℝ)) * Real.sqrt ((n : ℝ) / (k : ℝ)) := by ring
      linarith
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hstep2 : 120 * (2 * (1 - lam)) / ((lam / 2) * Real.sqrt (h : ℝ)) =
        480 * (1 / Real.sqrt (h : ℝ)) * ((1 - lam) / lam) := by
      field_simp [hlam_pos.ne', (Real.sqrt_pos.mpr hhpos).ne']
      ring
    have h1mlam_eq : (1 - lam) / lam = avgThinnedZero k μ / (1 - avgThinnedZero k μ) := by
      dsimp only [lam]; ring
    rw [hstep2, h1mlam_eq] at hstep1
    have hratio_nonneg : 0 ≤ avgThinnedZero k μ / (1 - avgThinnedZero k μ) :=
      div_nonneg havg_nonneg hlam_pos.le
    have h480 : 480 * (1 / Real.sqrt (h : ℝ)) ≤ 1000 * Real.sqrt ((k : ℝ) / (n : ℝ)) := by
      calc 480 * (1 / Real.sqrt (h : ℝ))
          ≤ 480 * (Real.sqrt 2 * Real.sqrt ((k : ℝ) / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_sqrt (by norm_num)
        _ = (480 * Real.sqrt 2) * Real.sqrt ((k : ℝ) / (n : ℝ)) := by ring
        _ ≤ 1000 * Real.sqrt ((k : ℝ) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
    exact le_trans hstep1 (mul_le_mul_of_nonneg_right h480 hratio_nonneg)
  exact le_trans hQ_red (le_trans hcor hfinal)

/-- Corollary 3.6 (for `p = 1/2`):
If `γ > 0`, `1 ≤ k`, `1 / γ ≤ k`, `16 * k < n`, and at least `γ * n` indices `i : Fin n`
satisfy `(μ i).Q ≤ 1 / 2`, then
`(finsetConv Finset.univ μ).Q ≤ 4000 * √(k / n) * avgThinnedZero k μ`. -/
theorem corollary_3_6_half {n k : ℕ} {γ : ℝ} (hγ : 0 < γ)
    (hk1 : 1 ≤ k) (hk_low : 1 / γ ≤ (k : ℝ)) (hk_high : 16 * k < n)
    (μ : Fin n → FinDist)
    (hgood : ∃ I : Finset (Fin n), γ * (n : ℝ) ≤ (I.card : ℝ) ∧ ∀ i ∈ I, (μ i).Q ≤ 1 / 2) :
    (finsetConv Finset.univ μ).Q ≤
      4000 * Real.sqrt ((k : ℝ) / (n : ℝ)) * avgThinnedZero k μ := by
  obtain ⟨I, hI_card, hI_Q⟩ := hgood
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hchoose_pos : (0 : ℝ) < Nat.choose n k := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Bound the fraction of k-subsets K disjoint from I by (1 - γ)^k ≤ exp(-γ*k) ≤ 1/2
  let allK := Finset.powersetCard k (Finset.univ : Finset (Fin n))
  let disjK := allK.filter fun K => Disjoint K I
  let hitK := allK.filter fun K => ¬ Disjoint K I
  have hdisj_card : (disjK.card : ℝ) / (Nat.choose n k : ℝ) ≤ 1 / 2 := by
    have hdisj_eq : disjK = Finset.powersetCard k Iᶜ := by
      ext K
      simp only [disjK, allK, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.subset_compl_iff_disjoint_right]
      exact and_comm
    rw [hdisj_eq, Finset.card_powersetCard, Finset.card_compl, Fintype.card_fin]
    -- Show C(n - |I|, k) / C(n, k) ≤ (1 - |I|/n)^k ≤ exp(-γ*k) ≤ 1/2
    set r : ℕ := I.card
    by_cases hkr : n - r < k
    · rw [Nat.choose_eq_zero_of_lt hkr]; simp
    · push Not at hkr
      -- C(n - r, k) / C(n, k) = ∏_{j < k} (n - r - j) / (n - j) ≤ (1 - r/n)^k
      have hdesc : (Nat.choose (n - r) k : ℝ) / (Nat.choose n k : ℝ) =
          (Nat.descFactorial (n - r) k : ℝ) / (Nat.descFactorial n k : ℝ) := by
        have hkfac : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have h1 : (Nat.choose (n - r) k : ℝ) * (Nat.factorial k : ℝ) = (Nat.descFactorial (n - r) k : ℝ) := by
          have := (Nat.descFactorial_eq_factorial_mul_choose (n - r) k).symm
          rw [mul_comm] at this
          exact_mod_cast this
        have h2 : (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) = (Nat.descFactorial n k : ℝ) := by
          have := (Nat.descFactorial_eq_factorial_mul_choose n k).symm
          rw [mul_comm] at this
          exact_mod_cast this
        rw [← h1, ← h2]
        field_simp [hkfac]
      rw [hdesc]
      have hdesc_le : ∀ j : ℕ, j ≤ k →
          (Nat.descFactorial (n - r) j : ℝ) / (Nat.descFactorial n j : ℝ) ≤ (1 - (r : ℝ) / (n : ℝ)) ^ j := by
        intro j hj
        induction j with
        | zero => simp
        | succ j ih =>
          rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul,
            mul_div_mul_comm, pow_succ']
          have hsub : ((n - r - j : ℕ) : ℝ) / ((n - j : ℕ) : ℝ) ≤ 1 - (r : ℝ) / (n : ℝ) := by
            have hnj : 0 < n - j := by omega
            have hnj_pos : (0 : ℝ) < (n - j : ℕ) := Nat.cast_pos.mpr hnj
            have h1 : ((n - r - j : ℕ) : ℝ) = (n : ℝ) - (r : ℝ) - (j : ℝ) := by
              have : r + j ≤ n := by omega
              rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
            have h2 : ((n - j : ℕ) : ℝ) = (n : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
            rw [h1, h2, div_le_iff₀ (by linarith : (0 : ℝ) < (n : ℝ) - (j : ℝ))]
            have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
            have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
            have hrj : (r : ℝ) * (j : ℝ) / (n : ℝ) ≥ 0 := by positivity
            have hmul : (1 - (r : ℝ) / (n : ℝ)) * ((n : ℝ) - (j : ℝ)) =
                (n : ℝ) - (r : ℝ) - (j : ℝ) + (r : ℝ) * (j : ℝ) / (n : ℝ) := by
              field_simp [hnpos.ne']; ring
            linarith
          have hnonneg1 : 0 ≤ (Nat.descFactorial (n - r) j : ℝ) / (Nat.descFactorial n j : ℝ) := by positivity
          have hnonneg2 : 0 ≤ 1 - (r : ℝ) / (n : ℝ) := by
            have hrn : r ≤ n := by omega
            have hrn' : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast hrn
            rw [sub_nonneg, div_le_one hnpos]; exact hrn'
          exact mul_le_mul hsub (ih (by omega)) hnonneg1 hnonneg2
      have h1 := hdesc_le k le_rfl
      have h2 : 1 - (r : ℝ) / (n : ℝ) ≤ Real.exp (-γ) := by
        have hγr : γ ≤ (r : ℝ) / (n : ℝ) := (le_div_iff₀ hnpos).mpr hI_card
        calc 1 - (r : ℝ) / (n : ℝ) ≤ 1 - γ := by linarith
          _ ≤ Real.exp (-γ) := by linarith [Real.add_one_le_exp (-γ)]
      have hnonneg_base : 0 ≤ 1 - (r : ℝ) / (n : ℝ) := by
        have hrn : (r : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : r ≤ n)
        rw [sub_nonneg, div_le_one hnpos]; exact hrn
      have h3 : (1 - (r : ℝ) / (n : ℝ)) ^ k ≤ Real.exp (-1) := by
        calc (1 - (r : ℝ) / (n : ℝ)) ^ k
            ≤ (Real.exp (-γ)) ^ k := pow_le_pow_left₀ hnonneg_base h2 k
          _ = Real.exp (-(γ * (k : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp (-1) := by
              apply Real.exp_le_exp.mpr
              have := (div_le_iff₀ hγ).mp hk_low
              linarith
      have h4 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        rw [Real.exp_neg]
        have hinv : (Real.exp 1)⁻¹ ≤ (2 : ℝ)⁻¹ := (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr he
        norm_num at hinv ⊢; exact hinv
      linarith
  -- For every K ∈ hitK, (symm (finsetConv K μ)).w 0 ≤ 1/2
  have hhit_le : ∀ K ∈ hitK, (symm (finsetConv K μ)).w 0 ≤ 1 / 2 := by
    intro K hK
    have hnotdisj : ¬ Disjoint K I := (Finset.mem_filter.mp hK).2
    rw [Finset.not_disjoint_iff] at hnotdisj
    obtain ⟨i0, hi0K, hi0I⟩ := hnotdisj
    have hsub : ({i0} : Finset (Fin n)) ⊆ K := Finset.singleton_subset_iff.mpr hi0K
    calc (symm (finsetConv K μ)).w 0
        ≤ (finsetConv K μ).Q := symm_w_zero_le_Q _
      _ ≤ (finsetConv {i0} μ).Q := Q_finsetConv_mono hsub μ
      _ = (μ i0).Q := by
          apply le_antisymm
          · rw [Q_le_iff]; intro z
            rw [finsetConv_singleton_w]; exact (μ i0).w_le_Q z
          · rw [Q_le_iff]; intro z
            rw [← finsetConv_singleton_w i0 μ z]; exact (finsetConv {i0} μ).w_le_Q z
      _ ≤ 1 / 2 := hI_Q i0 hi0I
  -- Therefore avgThinnedZero k μ ≤ 3/4
  have havg_le : avgThinnedZero k μ ≤ 3 / 4 := by
    unfold avgThinnedZero
    have hpart_sum : ∑ K ∈ allK, (symm (finsetConv K μ)).w 0 =
        (∑ K ∈ disjK, (symm (finsetConv K μ)).w 0) + (∑ K ∈ hitK, (symm (finsetConv K μ)).w 0) := by
      rw [← Finset.sum_union]
      · congr 1; ext K; simp only [disjK, hitK, Finset.mem_union, Finset.mem_filter]
        by_cases h : Disjoint K I <;> simp [h]
      · rw [Finset.disjoint_left]; intro K h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have h1 : ∑ K ∈ disjK, (symm (finsetConv K μ)).w 0 ≤ (disjK.card : ℝ) := by
      calc ∑ K ∈ disjK, (symm (finsetConv K μ)).w 0
          ≤ ∑ _K ∈ disjK, (1 : ℝ) := Finset.sum_le_sum (fun K _ => (symm _).w_le_one 0)
        _ = (disjK.card : ℝ) := by simp
    have h2 : ∑ K ∈ hitK, (symm (finsetConv K μ)).w 0 ≤ (1 / 2 : ℝ) * (hitK.card : ℝ) := by
      calc ∑ K ∈ hitK, (symm (finsetConv K μ)).w 0
          ≤ ∑ _K ∈ hitK, (1 / 2 : ℝ) := Finset.sum_le_sum hhit_le
        _ = (1 / 2 : ℝ) * (hitK.card : ℝ) := by simp [mul_comm]
    have hcard_sum : disjK.card + hitK.card = Nat.choose n k := by
      have hcard_all : allK.card = Nat.choose n k := by simp [allK]
      rw [← hcard_all, ← Finset.card_union_of_disjoint]
      · congr 1; ext K; simp only [disjK, hitK, Finset.mem_union, Finset.mem_filter]
        by_cases h : Disjoint K I <;> simp [h]
      · rw [Finset.disjoint_left]; intro K h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hcard_sumR : (disjK.card : ℝ) + (hitK.card : ℝ) = (Nat.choose n k : ℝ) := by
      exact_mod_cast hcard_sum
    have hdisj_le : (disjK.card : ℝ) ≤ (1 / 2 : ℝ) * (Nat.choose n k : ℝ) :=
      (div_le_iff₀ hchoose_pos).mp hdisj_card
    rw [hpart_sum, div_le_iff₀ hchoose_pos]
    linarith
  have havg_lt : avgThinnedZero k μ < 1 - 4 * (k : ℝ) / (n : ℝ) := by
    have h4kn : 4 * (k : ℝ) / (n : ℝ) < 1 / 4 := by
      rw [div_lt_iff₀ hnpos]
      have : (16 * k : ℝ) < (n : ℝ) := by exact_mod_cast hk_high
      linarith
    linarith
  have h31 := theorem_3_1 hk1 (by omega) μ havg_lt
  have h1m_ge : 1 / 4 ≤ 1 - avgThinnedZero k μ := by linarith
  have havg_nonneg : 0 ≤ avgThinnedZero k μ :=
    div_nonneg (Finset.sum_nonneg (fun K _ => (symm (finsetConv K μ)).w_nonneg 0)) (Nat.cast_nonneg _)
  have hdiv_le : avgThinnedZero k μ / (1 - avgThinnedZero k μ) ≤ 4 * avgThinnedZero k μ := by
    rw [div_le_iff₀ (by linarith : 0 < 1 - avgThinnedZero k μ)]
    nlinarith
  calc (finsetConv Finset.univ μ).Q
      ≤ 1000 * Real.sqrt ((k : ℝ) / (n : ℝ)) * (avgThinnedZero k μ / (1 - avgThinnedZero k μ)) := h31
    _ ≤ 1000 * Real.sqrt ((k : ℝ) / (n : ℝ)) * (4 * avgThinnedZero k μ) :=
        mul_le_mul_of_nonneg_left hdiv_le (by positivity)
    _ = 4000 * Real.sqrt ((k : ℝ) / (n : ℝ)) * avgThinnedZero k μ := by ring

end FinDist

end VuPermanentProof


/-! ## Stage 2: Permanent Algebra, Recursive Setup, Lemma 4.3, Proposition 2.3, Lemma 4.4, Lemma 4.6 -/

section PermanentRecursion

open scoped BigOperators

lemma permanent_eq_sum_row {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ) :
    M.permanent = ∑ σ : Equiv.Perm ι, ∏ i, M i (σ i) := by
  rw [← Matrix.permanent_transpose, Matrix.permanent]
  rfl

/-- Explicit inverse of `j.succAbove` on elements `y ≠ j`. -/
def succAboveInv {m : ℕ} (j : Fin (m + 1)) (y : Fin (m + 1)) (hy : y ≠ j) : Fin m :=
  if h : y.val < j.val then ⟨y.val, by omega⟩ else ⟨y.val - 1, by
    have hne : y.val ≠ j.val := fun heq => hy (Fin.ext heq)
    omega⟩

lemma succAboveInv_succAbove {m : ℕ} (j : Fin (m + 1)) (k : Fin m) :
    succAboveInv j (j.succAbove k) (Fin.succAbove_ne j k) = k := by
  unfold succAboveInv Fin.succAbove
  split_ifs with h1 h2 h3
  · ext; rfl
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc] at h1 h2; omega
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at h1 h3; omega
  · ext; simp

lemma succAbove_succAboveInv {m : ℕ} (j : Fin (m + 1)) (y : Fin (m + 1)) (hy : y ≠ j) :
    j.succAbove (succAboveInv j y hy) = y := by
  unfold succAboveInv Fin.succAbove
  have hne : y.val ≠ j.val := fun heq => hy (Fin.ext heq)
  split_ifs with h1 h2 h3
  · ext; rfl
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc] at h1 h2; omega
  · exfalso; simp only [Fin.lt_def, Fin.val_castSucc] at h1 h3; omega
  · ext; simp; omega

/-- Bijection between `Perm (Fin m)` and permutations of `Fin (m + 1)` sending `Fin.last m` to `j`. -/
def permLastEquiv {m : ℕ} (j : Fin (m + 1)) :
    Equiv.Perm (Fin m) ≃ {σ : Equiv.Perm (Fin (m + 1)) // σ (Fin.last m) = j} where
  toFun τ :=
    ⟨{ toFun := Fin.lastCases j (fun k => j.succAbove (τ k))
       invFun := fun y =>
         if h : y = j then Fin.last m
         else (τ.symm (succAboveInv j y h)).castSucc
       left_inv := fun i => by
         refine Fin.lastCases ?_ ?_ i
         · simp
         · intro k
           simp only [Fin.lastCases_castSucc]
           have hne : j.succAbove (τ k) ≠ j := Fin.succAbove_ne j (τ k)
           simp only [hne, ↓reduceDIte, succAboveInv_succAbove, Equiv.symm_apply_apply]
       right_inv := fun y => by
         by_cases hy : y = j
         · subst hy; simp
         · simp only [hy, ↓reduceDIte, Fin.lastCases_castSucc, Equiv.apply_symm_apply,
             succAbove_succAboveInv] },
     by simp⟩
  invFun σ :=
    { toFun := fun k =>
        succAboveInv j (σ.1 k.castSucc) (fun h =>
          Fin.castSucc_ne_last k (σ.1.injective (h.trans σ.2.symm)))
      invFun := fun k =>
        Fin.castPred (σ.1.symm (j.succAbove k)) (fun h => by
          have := congrArg σ.1 h
          simp only [Equiv.apply_symm_apply, σ.2] at this
          exact Fin.succAbove_ne j k this)
      left_inv := fun k => by
        have hne : σ.1 k.castSucc ≠ j := fun h =>
          Fin.castSucc_ne_last k (σ.1.injective (h.trans σ.2.symm))
        apply Fin.ext
        simp only [Fin.coe_castPred, succAbove_succAboveInv, Equiv.symm_apply_apply, Fin.val_castSucc]
      right_inv := fun k => by
        have hne : σ.1.symm (j.succAbove k) ≠ Fin.last m := fun h => by
          have := congrArg σ.1 h
          simp only [Equiv.apply_symm_apply, σ.2] at this
          exact Fin.succAbove_ne j k this
        have hcast : (Fin.castPred (σ.1.symm (j.succAbove k)) hne).castSucc =
            σ.1.symm (j.succAbove k) := Fin.castSucc_castPred _ hne
        simp only [hcast, Equiv.apply_symm_apply, succAboveInv_succAbove] }
  left_inv τ := by
    ext k
    dsimp only [Equiv.coe_fn_mk]
    simp only [Fin.lastCases_castSucc, succAboveInv_succAbove]
  right_inv σ := by
    apply Subtype.ext
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [σ.2]
    · intro k
      dsimp only [Equiv.coe_fn_mk]
      simp only [Fin.lastCases_castSucc, succAbove_succAboveInv]

/-- Laplace expansion of the permanent along the last row `Fin.last m`. -/
lemma permanent_expand_last {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ) :
    M.permanent = ∑ j : Fin (m + 1),
      M (Fin.last m) j * (M.submatrix Fin.castSucc j.succAbove).permanent := by
  rw [permanent_eq_sum_row]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm (Fin (m + 1)) => σ (Fin.last m))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro j _
  rw [permanent_eq_sum_row, Finset.mul_sum]
  refine (Finset.sum_bij (fun (τ : Equiv.Perm (Fin m)) _ => (permLastEquiv j τ).1)
    (fun τ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (permLastEquiv j τ).2⟩)
    (fun τ1 _ τ2 _ h => (permLastEquiv j).injective (Subtype.ext h))
    (fun σ hσ => ⟨(permLastEquiv j).symm ⟨σ, (Finset.mem_filter.mp hσ).2⟩, Finset.mem_univ _,
      congrArg Subtype.val ((permLastEquiv j).apply_symm_apply _)⟩)
    (fun τ _ => by
      rw [Fin.prod_univ_castSucc]
      have hlast : (permLastEquiv j τ).1 (Fin.last m) = j := (permLastEquiv j τ).2
      rw [hlast, mul_comm]
      congr 1
      apply Finset.prod_congr rfl
      intro k _
      simp [permLastEquiv])).symm

/-- Sign value `±1` encoded by a `Bool`. -/
def signVal (b : Bool) : ℤ := if b then 1 else -1

/-- Fixed `T × (n + T)` integer rows. -/
abbrev FixedRows (n T : ℕ) := Fin T → Fin (n + T) → ℤ

/-- Random `n × (n + T)` sign rows. -/
abbrev RandRows (n T : ℕ) := Fin n → Fin (n + T) → Bool

/-- Concatenate `T` fixed rows on top and `n` random `±1` rows on the bottom. -/
def combineMat {n T : ℕ} (F : FixedRows n T) (R : RandRows n T) :
    Matrix (Fin (n + T)) (Fin (n + T)) ℤ :=
  Matrix.of fun i j =>
    if h : i.val < T then F ⟨i.val, h⟩ j
    else signVal (R ⟨i.val - T, by omega⟩ j)

/-- The last `T × T` submatrix of `F` has nonzero permanent. -/
def LastTNonzero (n T : ℕ) (F : FixedRows n T) : Prop :=
  (Matrix.of fun (i j : Fin T) => F i ⟨n + j.val, by omega⟩).permanent ≠ 0

lemma lastTNonzero_zero (n : ℕ) (F : FixedRows n 0) : LastTNonzero n 0 F := by
  unfold LastTNonzero
  rw [Matrix.permanent_isEmpty]
  exact one_ne_zero

/-- Exact probability that `per(combineMat F R) = z` under uniform random `R`. -/
noncomputable def permProb (n T : ℕ) (F : FixedRows n T) (z : ℤ) : ℝ :=
  ((Finset.univ.filter fun R : RandRows n T => (combineMat F R).permanent = z).card : ℝ) /
    (Fintype.card (RandRows n T) : ℝ)

lemma permProb_nonneg (n T : ℕ) (F : FixedRows n T) (z : ℤ) : 0 ≤ permProb n T F z := by
  unfold permProb; positivity

lemma permProb_le_one (n T : ℕ) (F : FixedRows n T) (z : ℤ) : permProb n T F z ≤ 1 := by
  unfold permProb
  rw [div_le_one (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

/-- `f_{1/2}(n)` from Definition 2.1: supremum of `permProb n T F z` over all valid `(T, F, z)`. -/
noncomputable def permMaxProb (n : ℕ) : ℝ :=
  sSup { r : ℝ | ∃ (T : ℕ) (F : FixedRows n T) (z : ℤ), LastTNonzero n T F ∧ r = permProb n T F z }

lemma permMaxProb_bddAbove (n : ℕ) :
    BddAbove { r : ℝ | ∃ (T : ℕ) (F : FixedRows n T) (z : ℤ), LastTNonzero n T F ∧ r = permProb n T F z } := by
  refine ⟨1, ?_⟩
  rintro r ⟨T, F, z, _, rfl⟩
  exact permProb_le_one n T F z

lemma permMaxProb_nonempty (n : ℕ) :
    { r : ℝ | ∃ (T : ℕ) (F : FixedRows n T) (z : ℤ), LastTNonzero n T F ∧ r = permProb n T F z }.Nonempty :=
  ⟨permProb n 0 Fin.elim0 0, 0, Fin.elim0, 0, lastTNonzero_zero n Fin.elim0, rfl⟩

lemma permProb_le_permMaxProb {n T : ℕ} {F : FixedRows n T} (hF : LastTNonzero n T F) (z : ℤ) :
    permProb n T F z ≤ permMaxProb n :=
  le_csSup (permMaxProb_bddAbove n) ⟨T, F, z, hF, rfl⟩

lemma permMaxProb_le_of {n : ℕ} {B : ℝ}
    (hB : ∀ (T : ℕ) (F : FixedRows n T) (z : ℤ), LastTNonzero n T F → permProb n T F z ≤ B) :
    permMaxProb n ≤ B :=
  csSup_le (permMaxProb_nonempty n) (by rintro r ⟨T, F, z, hF, rfl⟩; exact hB T F z hF)

lemma permMaxProb_nonneg (n : ℕ) : 0 ≤ permMaxProb n :=
  le_trans (permProb_nonneg n 0 Fin.elim0 0) (permProb_le_permMaxProb (lastTNonzero_zero n Fin.elim0) 0)

lemma permMaxProb_le_one (n : ℕ) : permMaxProb n ≤ 1 :=
  permMaxProb_le_of (fun T F z _ => permProb_le_one n T F z)

/-- The set of the first `n` column indices in `Fin (n + T)`. -/
def firstNCols (n T : ℕ) : Finset (Fin (n + T)) :=
  Finset.univ.image (Fin.castAdd T)

lemma card_firstNCols (n T : ℕ) : (firstNCols n T).card = n := by
  unfold firstNCols
  rw [Finset.card_image_of_injective _ (Fin.castAdd_injective n T), Finset.card_univ, Fintype.card_fin]

lemma mem_firstNCols {n T : ℕ} (j : Fin (n + T)) : j ∈ firstNCols n T ↔ j.val < n := by
  unfold firstNCols
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩; exact i.isLt
  · intro hj; exact ⟨⟨j.val, hj⟩, Fin.ext rfl⟩

/-- Submatrix `A[-I]` consisting of the first `n + T - s` rows and the columns in `Iᶜ`
(ordered by `orderEmbOfFin`). -/
def subMat {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℤ) (s : ℕ) (hs : s ≤ n)
    (I : Finset (Fin (n + T))) (hI : I.card = s) :
    Matrix (Fin (n + T - s)) (Fin (n + T - s)) ℤ :=
  let emb := Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]; omega)
  Matrix.of fun i k => A ⟨i.val, by omega⟩ (emb k)

/-- The permanent of `subMat A s hs I hI` equals the permanent using any bijection `Fin (n+T-s) ≃ {j // j ∉ I}`. -/
lemma subMat_permanent_eq_of_equiv {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℤ)
    (s : ℕ) (hs : s ≤ n) (I : Finset (Fin (n + T))) (hI : I.card = s)
    (e : Fin (n + T - s) ≃ {j : Fin (n + T) // j ∉ I}) :
    (subMat A s hs I hI).permanent =
      (Matrix.of fun i k => A ⟨i.val, by omega⟩ (e k).1).permanent := by
  have hcompl : Iᶜ.card = n + T - s := by rw [Finset.card_compl, Fintype.card_fin, hI]
  let emb := Iᶜ.orderEmbOfFin hcompl
  let eEmb : Fin (n + T - s) ≃ {j : Fin (n + T) // j ∉ I} :=
    Equiv.ofBijective (fun k => ⟨emb k, Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Iᶜ hcompl k)⟩)
      ⟨fun k1 k2 h => emb.injective (Subtype.mk.inj h),
       fun ⟨y, hy⟩ => by
         have hy' : y ∈ Iᶜ := Finset.mem_compl.mpr hy
         have hr : y ∈ Set.range emb := by
           rw [Finset.range_orderEmbOfFin]; exact hy'
         obtain ⟨k, hk⟩ := hr
         exact ⟨k, Subtype.ext hk⟩⟩
  let σ : Equiv.Perm (Fin (n + T - s)) := eEmb.trans e.symm
  have hmat : subMat A s hs I hI =
      (Matrix.of fun i k => A ⟨i.val, by omega⟩ (e k).1).submatrix id σ := by
    ext i k
    simp only [subMat, Matrix.submatrix_apply, Matrix.of_apply, id_eq]
    congr 1
    have h1 : (e (σ k)).1 = (eEmb k).1 := by simp [σ]
    exact h1.symm
  rw [hmat]
  exact Matrix.permanent_permute_rows σ _

lemma subMat_permanent_congr_s {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℤ)
    {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n) (hs : s₁ = s₂)
    {I₁ I₂ : Finset (Fin (n + T))} (hI₁ : I₁.card = s₁) (hI₂ : I₂.card = s₂) (hI : I₁ = I₂) :
    (subMat A s₁ hs₁ I₁ hI₁).permanent = (subMat A s₂ hs₂ I₂ hI₂).permanent := by
  subst hs; subst hI; rfl

lemma subMat_zero_permanent {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℤ) :
    (subMat A 0 (Nat.zero_le n) ∅ rfl).permanent = A.permanent := by
  let e : Fin (n + T - 0) ≃ {j : Fin (n + T) // j ∉ (∅ : Finset (Fin (n + T)))} :=
    { toFun := fun k => ⟨⟨k.val, by omega⟩, by simp⟩
      invFun := fun y => ⟨y.1.val, by omega⟩
      left_inv := fun k => by ext; rfl
      right_inv := fun y => by ext; rfl }
  rw [subMat_permanent_eq_of_equiv A 0 (Nat.zero_le n) ∅ rfl e]
  let eCast : Fin (n + T - 0) ≃ Fin (n + T) := finCongr (Nat.sub_zero (n + T))
  have hmat : (Matrix.of fun i k => A ⟨i.val, by omega⟩ (e k).1) = A.submatrix eCast eCast := by
    ext i k; simp [e, eCast]
  rw [hmat, permanent_eq_sum_row, permanent_eq_sum_row]
  refine Fintype.sum_equiv (Equiv.permCongr eCast) _ _ ?_
  intro σ
  refine Fintype.prod_equiv eCast _ _ ?_
  intro i
  simp [Matrix.submatrix_apply]

/-- Fact 4.2: Laplace expansion of `per(A[-J])` along its last row `n + T - s - 1`. -/
lemma subMat_permanent_expand {n T : ℕ} (A : Matrix (Fin (n + T)) (Fin (n + T)) ℤ)
    {s : ℕ} (hs : s < n) (J : Finset (Fin (n + T))) (hJ : J.card = s) :
    (subMat A s (Nat.le_of_lt hs) J hJ).permanent =
      ∑ i ∈ Jᶜ.attach, A ⟨n + T - s - 1, by omega⟩ i.1 *
        (subMat A (s + 1) hs (insert i.1 J)
          (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp i.2), hJ])).permanent := by
  set m : ℕ := n + T - (s + 1)
  have hm1 : n + T - s = m + 1 := by omega
  have hcompl : Jᶜ.card = n + T - s := by rw [Finset.card_compl, Fintype.card_fin, hJ]
  let emb := Jᶜ.orderEmbOfFin hcompl
  let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
    Matrix.of fun i k => A ⟨i.val, by omega⟩ (emb ⟨k.val, by omega⟩)
  have hM_perm : (subMat A s (Nat.le_of_lt hs) J hJ).permanent = M.permanent := by
    let eCast : Fin (n + T - s) ≃ Fin (m + 1) := finCongr hm1
    have h1 : subMat A s (Nat.le_of_lt hs) J hJ = M.submatrix eCast eCast := by
      ext i k
      simp only [subMat, M, Matrix.submatrix_apply, Matrix.of_apply, eCast, finCongr_apply, Fin.val_cast]
      rfl
    rw [h1, permanent_eq_sum_row, permanent_eq_sum_row]
    refine Fintype.sum_equiv (Equiv.permCongr eCast) _ _ ?_
    intro σ
    refine Fintype.prod_equiv eCast _ _ ?_
    intro i
    simp [Matrix.submatrix_apply]
  rw [hM_perm, permanent_expand_last M]
  let eCol : Fin (m + 1) ≃ {i : Fin (n + T) // i ∈ Jᶜ} :=
    Equiv.ofBijective (fun k => ⟨emb ⟨k.val, by omega⟩, Finset.orderEmbOfFin_mem Jᶜ hcompl _⟩)
      ⟨fun k1 k2 h => Fin.ext (by
          have h1 : (⟨k1.val, by omega⟩ : Fin (n + T - s)) = ⟨k2.val, by omega⟩ :=
            emb.injective (show emb ⟨k1.val, by omega⟩ = emb ⟨k2.val, by omega⟩ from congrArg Subtype.val h)
          exact Fin.mk.inj h1),
       fun ⟨y, hy⟩ => by
         have hr : y ∈ Set.range emb := by rw [Finset.range_orderEmbOfFin]; exact hy
         obtain ⟨k, hk⟩ := hr
         exact ⟨⟨k.val, by omega⟩, Subtype.ext hk⟩⟩
  refine Fintype.sum_equiv eCol _ _ ?_
  intro k
  simp only [M, Matrix.of_apply, Fin.val_last]
  have hrow : (⟨m, by omega⟩ : Fin (n + T)) = ⟨n + T - s - 1, by omega⟩ := by
    ext; dsimp only [m]; omega
  rw [hrow]
  congr 1
  let i0 : Fin (n + T) := (eCol k).1
  have hi0_not : i0 ∉ J := Finset.mem_compl.mp (eCol k).2
  let eSub : Fin m ≃ {y : Fin (n + T) // y ∉ insert i0 J} :=
    Equiv.ofBijective
      (fun r =>
        ⟨emb ⟨(k.succAbove r).val, by omega⟩, by
          intro hmem
          rw [Finset.mem_insert] at hmem
          rcases hmem with heq | hJmem
          · have h1 : (⟨(k.succAbove r).val, by omega⟩ : Fin (n + T - s)) = ⟨k.val, by omega⟩ :=
              emb.injective heq
            exact Fin.succAbove_ne k r (Fin.ext (Fin.mk.inj h1))
          · exact Finset.mem_compl.mp (Finset.orderEmbOfFin_mem Jᶜ hcompl ⟨(k.succAbove r).val, by omega⟩) hJmem⟩)
      ⟨fun r1 r2 h => by
         have h1 : (⟨(k.succAbove r1).val, by omega⟩ : Fin (n + T - s)) =
             ⟨(k.succAbove r2).val, by omega⟩ := emb.injective (Subtype.mk.inj h)
         exact Fin.succAbove_right_injective (Fin.ext (Fin.mk.inj h1)),
       fun ⟨y, hy⟩ => by
         have hyJ : y ∈ Jᶜ := Finset.mem_compl.mpr (fun h => hy (Finset.mem_insert_of_mem h))
         obtain ⟨r0, hr0⟩ := eCol.surjective ⟨y, hyJ⟩
         have hr0_ne : r0 ≠ k := fun h => by
           subst h; exact hy (Finset.mem_insert_self i0 J |> fun h' => by
             have : y = i0 := (congrArg Subtype.val hr0).symm
             rwa [this])
         obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hr0_ne
         refine ⟨r, Subtype.ext ?_⟩
         have := congrArg Subtype.val hr0
         change emb ⟨r0.val, _⟩ = y at this; dsimp only; exact (congrArg emb (Fin.ext (congrArg (Fin.val : Fin (m + 1) → ℕ) hr))).trans this⟩
  exact (subMat_permanent_eq_of_equiv A (s + 1) hs (insert i0 J)
    (by rw [Finset.card_insert_of_notMem hi0_not, hJ]) eSub).symm

/-- `subMat (combineMat F R) s hs I hI` depends only on the first `n - s` rows of `R`. -/
lemma subMat_combineMat_eq_of_top_eq {n T : ℕ} (F : FixedRows n T) {s : ℕ} (hs : s ≤ n)
    (I : Finset (Fin (n + T))) (hI : I.card = s) (R1 R2 : RandRows n T)
    (htop : ∀ i : Fin (n - s), R1 ⟨i.val, by omega⟩ = R2 ⟨i.val, by omega⟩) :
    subMat (combineMat F R1) s hs I hI = subMat (combineMat F R2) s hs I hI := by
  ext i k
  simp only [subMat, combineMat, Matrix.of_apply]
  split_ifs with h
  · rfl
  · have hlt : i.val - T < n - s := by omega
    have hrow := congrFun (htop ⟨i.val - T, hlt⟩)
      ((Iᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin]; omega)) k)
    exact congrArg signVal hrow

/-- Helper: `subMat (combineMat F R) s hs I hI` evaluated on a top-prefix `Rtop : Fin (n - s) → Fin (n + T) → Bool`. -/
def topToFull {n T : ℕ} (s : ℕ) (hs : s ≤ n)
    (Rtop : Fin (n - s) → Fin (n + T) → Bool) (Rbot : Fin s → Fin (n + T) → Bool) :
    RandRows n T :=
  fun i => if h : i.val < n - s then Rtop ⟨i.val, h⟩ else Rbot ⟨i.val - (n - s), by omega⟩

def randRowsSplitEquiv {n T : ℕ} (s : ℕ) (hs : s ≤ n) :
    RandRows n T ≃ (Fin (n - s) → Fin (n + T) → Bool) × (Fin s → Fin (n + T) → Bool) where
  toFun R := (fun i => R ⟨i.val, by omega⟩, fun i => R ⟨n - s + i.val, by omega⟩)
  invFun p := topToFull s hs p.1 p.2
  left_inv R := by
    ext i j; unfold topToFull
    by_cases h : i.val < n - s
    · simp [h]
    · simp only [h, ↓reduceDIte]
      exact congrArg (fun k => R k j) (Fin.ext (by dsimp; omega))
  right_inv p := by
    refine Prod.ext ?_ ?_
    · ext i j; simp [topToFull, i.isLt]
    · ext i j
      have hnot : ¬ (n - s + i.val < n - s) := by omega
      simp only [topToFull, hnot, ↓reduceDIte]
      exact congrArg (fun k => p.2 k j) (Fin.ext (by dsimp; omega))

/-- For any `I ⊆ firstNCols n T` of size `s ≤ n`, the fraction of `R : RandRows n T` with
`(subMat (combineMat F R) s hs I hI).permanent = z` is at most `permMaxProb (n - s)`. -/
lemma subMat_permProb_le {n T : ℕ} (F : FixedRows n T) (hF : LastTNonzero n T F)
    {s : ℕ} (hs : s ≤ n) (I : Finset (Fin (n + T))) (hI_sub : I ⊆ firstNCols n T)
    (hI_card : I.card = s) (z : ℤ) :
    ((Finset.univ.filter fun R : RandRows n T =>
        (subMat (combineMat F R) s hs I hI_card).permanent = z).card : ℝ) /
      (Fintype.card (RandRows n T) : ℝ) ≤ permMaxProb (n - s) := by
  have hcast : n + T - s = (n - s) + T := by omega
  have hlast_mem : ∀ j : Fin T, (⟨n + j.val, by omega⟩ : Fin (n + T)) ∈ Iᶜ := by
    intro j
    rw [Finset.mem_compl]
    intro hmem
    have hlt : (⟨n + j.val, by omega⟩ : Fin (n + T)).val < n := (mem_firstNCols _).mp (hI_sub hmem)
    dsimp at hlt; omega
  let firstRem : Finset (Fin (n + T)) := firstNCols n T \ I
  have hfirstRem_card : firstRem.card = n - s := by
    rw [Finset.card_sdiff_of_subset hI_sub, card_firstNCols, hI_card]
  let embFirst := firstRem.orderEmbOfFin hfirstRem_card
  let eCol : Fin ((n - s) + T) ≃ {y : Fin (n + T) // y ∉ I} :=
    Equiv.ofBijective
      (fun k =>
        if hk : k.val < n - s then
          ⟨embFirst ⟨k.val, hk⟩,
            (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem firstRem hfirstRem_card ⟨k.val, hk⟩)).2⟩
        else
          ⟨⟨n + (k.val - (n - s)), by omega⟩,
            Finset.mem_compl.mp (hlast_mem ⟨k.val - (n - s), by omega⟩)⟩)
      ⟨fun k1 k2 h => by
         have hv := congrArg Subtype.val h
         by_cases h1 : k1.val < n - s <;> by_cases h2 : k2.val < n - s
         · simp only [h1, h2, ↓reduceDIte] at hv
           have hinj : (⟨k1.val, h1⟩ : Fin (n - s)) = ⟨k2.val, h2⟩ := embFirst.injective hv
           exact Fin.ext (Fin.mk.inj hinj)
         · simp only [h1, h2, ↓reduceDIte] at hv
           have hlt : (embFirst ⟨k1.val, h1⟩).val < n := (mem_firstNCols _).mp
             (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem firstRem hfirstRem_card ⟨k1.val, h1⟩)).1
           have hv' := congrArg Fin.val hv
           dsimp at hv'; omega
         · simp only [h1, h2, ↓reduceDIte] at hv
           have hlt : (embFirst ⟨k2.val, h2⟩).val < n := (mem_firstNCols _).mp
             (Finset.mem_sdiff.mp (Finset.orderEmbOfFin_mem firstRem hfirstRem_card ⟨k2.val, h2⟩)).1
           have hv' := congrArg Fin.val hv
           dsimp at hv'; omega
         · simp only [h1, h2, ↓reduceDIte] at hv
           have hv' := congrArg Fin.val hv
           dsimp at hv'; exact Fin.ext (by omega),
       fun ⟨y, hy⟩ => by
         by_cases hlt : y.val < n
         · have hyF : y ∈ firstRem := Finset.mem_sdiff.mpr ⟨(mem_firstNCols y).mpr hlt, hy⟩
           have hr : y ∈ Set.range embFirst := by
             rw [Finset.range_orderEmbOfFin]; exact hyF
           obtain ⟨k, hk⟩ := hr
           refine ⟨⟨k.val, by omega⟩, Subtype.ext ?_⟩
           simp [k.isLt, hk]
         · refine ⟨⟨(n - s) + (y.val - n), by omega⟩, Subtype.ext ?_⟩
           have hnot : ¬ ((n - s) + (y.val - n) < n - s) := by omega
           simp only [hnot, ↓reduceDIte]
           ext; dsimp; omega⟩
  let F' : FixedRows (n - s) T := fun i k => F i (eCol k).1
  have hF' : LastTNonzero (n - s) T F' := by
    unfold LastTNonzero at hF ⊢
    have hmat : (Matrix.of fun (i j : Fin T) => F' i ⟨(n - s) + j.val, by omega⟩) =
        (Matrix.of fun (i j : Fin T) => F i ⟨n + j.val, by omega⟩) := by
      ext i j
      have hnot : ¬ ((n - s) + j.val < n - s) := by omega
      have heval : (eCol ⟨(n - s) + j.val, by omega⟩).1 = ⟨n + j.val, by omega⟩ := by
        have h1 : eCol ⟨(n - s) + j.val, by omega⟩ =
            ⟨⟨n + (((n - s) + j.val) - (n - s)), by omega⟩,
              Finset.mem_compl.mp (hlast_mem ⟨((n - s) + j.val) - (n - s), by omega⟩)⟩ := by
          change (if hk : (n - s) + j.val < n - s then _ else _) = _
          simp only [hnot, ↓reduceDIte]
        rw [h1]; ext; dsimp; omega
      simp only [F', Matrix.of_apply, heval]
    rw [hmat]; exact hF
  have hperm_eq : ∀ R : RandRows n T,
      (subMat (combineMat F R) s hs I hI_card).permanent =
        (combineMat F' (fun (i : Fin (n - s)) (k : Fin ((n - s) + T)) =>
          R ⟨i.val, by omega⟩ (eCol k).1)).permanent := by
    intro R
    let eCast : Fin (n + T - s) ≃ Fin ((n - s) + T) := finCongr hcast
    rw [subMat_permanent_eq_of_equiv (combineMat F R) s hs I hI_card (eCast.trans eCol)]
    have h1 : (Matrix.of fun i k => combineMat F R ⟨i.val, by omega⟩ ((eCast.trans eCol) k).1) =
        (combineMat F' (fun (i : Fin (n - s)) (k : Fin ((n - s) + T)) =>
          R ⟨i.val, by omega⟩ (eCol k).1)).submatrix eCast eCast := by
      ext i k
      simp only [Matrix.submatrix_apply, Matrix.of_apply, combineMat, F', eCast, Equiv.trans_apply,
        finCongr_apply, Fin.val_cast]
    rw [h1, permanent_eq_sum_row, permanent_eq_sum_row]
    refine Fintype.sum_equiv (Equiv.permCongr eCast) _ _ ?_
    intro σ
    refine Fintype.prod_equiv eCast _ _ ?_
    intro i
    simp [Matrix.submatrix_apply]
  let eFull : RandRows n T ≃
      RandRows (n - s) T × ((Fin (n - s) → {y : Fin (n + T) // y ∈ I} → Bool) ×
        (Fin s → Fin (n + T) → Bool)) :=
    { toFun := fun R =>
        (fun i k => R ⟨i.val, by omega⟩ (eCol k).1,
         (fun i y => R ⟨i.val, by omega⟩ y.1,
          fun i j => R ⟨n - s + i.val, by omega⟩ j))
      invFun := fun ⟨R1, R2, R3⟩ i j =>
        if hi : i.val < n - s then
          if hj : j ∈ I then R2 ⟨i.val, hi⟩ ⟨j, hj⟩
          else R1 ⟨i.val, hi⟩ (eCol.symm ⟨j, hj⟩)
        else
          R3 ⟨i.val - (n - s), by omega⟩ j
      left_inv := fun R => by
        ext i j
        by_cases hi : i.val < n - s
        · by_cases hj : j ∈ I
          · simp [hi, hj]
          · simp only [hi, hj, ↓reduceDIte]
            have := congrArg Subtype.val (eCol.apply_symm_apply ⟨j, hj⟩)
            dsimp at this; rw [this]
        · simp only [hi, ↓reduceDIte]
          exact congrArg (fun r => R r j) (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨R1, R2, R3⟩ => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · ext i k
          have hnot : (eCol k).1 ∉ I := (eCol k).2
          simp only [i.isLt, hnot, ↓reduceDIte]
          have : eCol.symm ⟨(eCol k).1, hnot⟩ = k := eCol.symm_apply_apply k
          rw [this]
        · ext i ⟨y, hy⟩
          simp [i.isLt, hy]
        · ext i j
          have hnot : ¬ (n - s + i.val < n - s) := by omega
          simp only [hnot, ↓reduceDIte]
          exact congrArg (fun r => R3 r j) (Fin.ext (by dsimp; omega)) }
  let Extra := (Fin (n - s) → {y : Fin (n + T) // y ∈ I} → Bool) × (Fin s → Fin (n + T) → Bool)
  have hcard_num : (Finset.univ.filter fun R : RandRows n T =>
      (subMat (combineMat F R) s hs I hI_card).permanent = z).card =
      (Finset.univ.filter fun R' : RandRows (n - s) T => (combineMat F' R').permanent = z).card *
        Fintype.card Extra := by
    rw [← Fintype.card_coe]
    have hcard_prod : (Finset.univ.filter fun R' : RandRows (n - s) T =>
        (combineMat F' R').permanent = z).card * Fintype.card Extra =
        Fintype.card ({R' : RandRows (n - s) T // (combineMat F' R').permanent = z} × Extra) := by
      symm
      rw [Fintype.card_prod, Fintype.card_subtype]
    rw [hcard_prod]
    refine Fintype.card_congr ?_
    exact
      { toFun := fun ⟨R, hR⟩ =>
          (⟨(eFull R).1, by
            have := (Finset.mem_filter.mp hR).2
            rwa [hperm_eq R] at this⟩, (eFull R).2)
        invFun := fun ⟨⟨R', hR'⟩, ex⟩ =>
          ⟨eFull.symm (R', ex), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            rw [hperm_eq]
            have h1 : (fun (i : Fin (n - s)) (k : Fin ((n - s) + T)) =>
                (eFull.symm (R', ex)) ⟨i.val, by omega⟩ (eCol k).1) = R' := by
              have := congrArg Prod.fst (eFull.apply_symm_apply (R', ex))
              exact this
            rw [h1]; exact hR'⟩⟩
        left_inv := fun ⟨R, _⟩ => by ext; exact congrFun (congrFun (eFull.symm_apply_apply R) _) _
        right_inv := fun ⟨⟨R', _⟩, ex⟩ => by
          have h := eFull.apply_symm_apply (R', ex)
          have h1 : (eFull (eFull.symm (R', ex))).1 = R' := congrArg Prod.fst h
          have h2 : (eFull (eFull.symm (R', ex))).2 = ex := congrArg Prod.snd h
          exact Prod.ext (Subtype.ext h1) h2 }
  have hcard_den : Fintype.card (RandRows n T) =
      Fintype.card (RandRows (n - s) T) * Fintype.card Extra := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr eFull
  have hprob_eq : ((Finset.univ.filter fun R : RandRows n T =>
      (subMat (combineMat F R) s hs I hI_card).permanent = z).card : ℝ) /
      (Fintype.card (RandRows n T) : ℝ) = permProb (n - s) T F' z := by
    unfold permProb
    rw [hcard_num, hcard_den, Nat.cast_mul, Nat.cast_mul]
    have hex_ne : (Fintype.card Extra : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hex_ne]
  rw [hprob_eq]
  exact permProb_le_permMaxProb hF' z

/-! ### Events `ℰ_z(s, α)`, Lemma 4.3, Proposition 2.3, Lemma 4.4, Lemma 4.6 -/

/-- The event `ℰ_z(s, α)` from Definition 4.1: strictly more than `α * C(n, s)` subsets
`I ⊆ firstNCols n T` of size `s` satisfy `per(A[-I]) ≠ z`. -/
def eventE {n T : ℕ} (F : FixedRows n T) (s : ℕ) (hs : s ≤ n) (z : ℤ) (α : ℝ)
    (R : RandRows n T) : Prop :=
  α * (Nat.choose n s : ℝ) <
    (((Finset.powersetCard s (firstNCols n T)).attach.filter fun I =>
      (subMat (combineMat F R) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent ≠ z).card : ℝ)

noncomputable instance {n T : ℕ} (F : FixedRows n T) (s : ℕ) (hs : s ≤ n) (z : ℤ) (α : ℝ) :
    DecidablePred (eventE F s hs z α) := fun _ => Classical.propDecidable _

lemma eventE_mono_alpha {n T : ℕ} (F : FixedRows n T) {s : ℕ} (hs : s ≤ n) (z : ℤ)
    {α₁ α₂ : ℝ} (hα : α₁ ≤ α₂) {R : RandRows n T} (h : eventE F s hs z α₂ R) :
    eventE F s hs z α₁ R := by
  unfold eventE at h ⊢
  have : α₁ * (Nat.choose n s : ℝ) ≤ α₂ * (Nat.choose n s : ℝ) :=
    mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg _)
  linarith

lemma eventE_zero_alpha_iff {n T : ℕ} (F : FixedRows n T) {s : ℕ} (hs : s ≤ n) (z : ℤ)
    (R : RandRows n T) :
    eventE F s hs z 0 R ↔
      ∃ (I : Finset (Fin (n + T))) (_hI_sub : I ⊆ firstNCols n T) (hI_card : I.card = s),
        (subMat (combineMat F R) s hs I hI_card).permanent ≠ z := by
  unfold eventE
  simp only [zero_mul, Nat.cast_pos, Finset.card_pos, Finset.filter_nonempty_iff,
    Finset.mem_attach, true_and, Subtype.exists, Finset.mem_powersetCard]
  constructor
  · rintro ⟨I, ⟨hsub, hcard⟩, hne⟩; exact ⟨I, hsub, hcard, hne⟩
  · rintro ⟨I, hsub, hcard, hne⟩; exact ⟨I, ⟨hsub, hcard⟩, hne⟩

lemma eventE_zero_iff {n T : ℕ} (F : FixedRows n T) (z : ℤ) (R : RandRows n T) :
    eventE F 0 (Nat.zero_le n) z 0 R ↔ (combineMat F R).permanent ≠ z := by
  rw [eventE_zero_alpha_iff]
  constructor
  · rintro ⟨I, _, hcard, hne⟩
    have hI : I = ∅ := Finset.card_eq_zero.mp hcard
    subst hI
    rwa [subMat_zero_permanent] at hne
  · intro hne
    refine ⟨∅, Finset.empty_subset _, rfl, ?_⟩
    rwa [subMat_zero_permanent]

lemma eventE_n_holds {n T : ℕ} (F : FixedRows n T) (hF : LastTNonzero n T F) (R : RandRows n T) :
    eventE F n le_rfl 0 0 R := by
  rw [eventE_zero_alpha_iff]
  refine ⟨firstNCols n T, Finset.Subset.refl _, card_firstNCols n T, ?_⟩
  have hcast : n + T - n = T := by omega
  let e : Fin (n + T - n) ≃ {y : Fin (n + T) // y ∉ firstNCols n T} :=
    Equiv.ofBijective
      (fun k => ⟨⟨n + k.val, by omega⟩, fun h => by
        have hlt : (⟨n + k.val, by omega⟩ : Fin (n + T)).val < n := (mem_firstNCols _).mp h
        dsimp at hlt; omega⟩)
      ⟨fun k1 k2 h => Fin.ext (by have := congrArg (fun x => x.1.val) h; dsimp at this; omega),
       fun ⟨y, hy⟩ => by
         have hge : n ≤ y.val := by
           by_contra hlt; push Not at hlt; exact hy ((mem_firstNCols y).mpr hlt)
         refine ⟨⟨y.val - n, by omega⟩, Subtype.ext (Fin.ext (by dsimp; omega))⟩⟩
  rw [subMat_permanent_eq_of_equiv (combineMat F R) n le_rfl (firstNCols n T) (card_firstNCols n T) e]
  let eCast : Fin (n + T - n) ≃ Fin T := finCongr hcast
  have hmat : (Matrix.of fun i k => combineMat F R ⟨i.val, by omega⟩ (e k).1) =
      (Matrix.of fun (i j : Fin T) => F i ⟨n + j.val, by omega⟩).submatrix eCast eCast := by
    ext i k
    simp only [Matrix.submatrix_apply, Matrix.of_apply, combineMat, e, eCast, finCongr_apply, Fin.val_cast]
    have hlt : i.val < T := by omega
    simp only [hlt, ↓reduceDIte]
    rfl
  rw [hmat, permanent_eq_sum_row]
  have hperm : (∑ σ : Equiv.Perm (Fin (n + T - n)),
      ∏ i, ((Matrix.of fun (i j : Fin T) => F i ⟨n + j.val, by omega⟩).submatrix eCast eCast) i (σ i)) =
      (Matrix.of fun (i j : Fin T) => F i ⟨n + j.val, by omega⟩).permanent := by
    rw [permanent_eq_sum_row]
    refine Fintype.sum_equiv (Equiv.permCongr eCast) _ _ ?_
    intro σ
    refine Fintype.prod_equiv eCast _ _ ?_
    intro i
    simp [Matrix.submatrix_apply]
  rw [hperm]
  exact hF

lemma eventE_congr_s {n T : ℕ} (F : FixedRows n T) {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ n) (hs₂ : s₂ ≤ n)
    (hs : s₁ = s₂) (z : ℤ) (α : ℝ) (R : RandRows n T) :
    eventE F s₁ hs₁ z α R ↔ eventE F s₂ hs₂ z α R := by
  subst hs; rfl

lemma eventE_eq_of_top_eq {n T : ℕ} (F : FixedRows n T) {s : ℕ} (hs : s ≤ n) (z : ℤ) (α : ℝ)
    (R1 R2 : RandRows n T)
    (htop : ∀ i : Fin (n - s), R1 ⟨i.val, by omega⟩ = R2 ⟨i.val, by omega⟩) :
    eventE F s hs z α R1 ↔ eventE F s hs z α R2 := by
  unfold eventE
  have hfilt : ((Finset.powersetCard s (firstNCols n T)).attach.filter fun I =>
      (subMat (combineMat F R1) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent ≠ z) =
      ((Finset.powersetCard s (firstNCols n T)).attach.filter fun I =>
      (subMat (combineMat F R2) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent ≠ z) := by
    apply Finset.filter_congr
    intro I _
    rw [subMat_combineMat_eq_of_top_eq F hs I.1 _ R1 R2 htop]
  rw [hfilt]

/-- Helper for Lemma 4.3 and Step 1 of Lemma 4.5:
Given `R_top : Fin (n - s) → Fin (n + T) → Bool` and a fixed `I ⊆ firstNCols n T` of size `s ≥ 1`
such that `per(A[-I]) ≠ 0`, and any subset `S ⊆ I`:
for every fixed assignment of the `(n - s)`-th row `ξ` on `Sᶜ`, at most 1 of the `2^|S|`
assignments to `ξ` on `S` satisfies `∀ i ∈ S, per(A[-(I \ {i})]) = z`. -/
lemma single_bad_assignment_on_subset {n T : ℕ} (F : FixedRows n T) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (Rtop : Fin (n - s) → Fin (n + T) → Bool)
    (I : Finset (Fin (n + T))) (hI_card : I.card = s)
    (hI_nz : (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I hI_card).permanent ≠ 0)
    (S : Finset (Fin (n + T))) (hSI : S ⊆ I) (z : ℤ)
    (ξ_out : {j : Fin (n + T) // j ∉ S} → Bool) :
    (Finset.univ.filter fun ξ_in : {j : Fin (n + T) // j ∈ S} → Bool =>
      let ξ : Fin (n + T) → Bool := fun j => if hj : j ∈ S then ξ_in ⟨j, hj⟩ else ξ_out ⟨j, hj⟩
      let R : RandRows n T := topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)
      ∀ (i : Fin (n + T)) (hi : i ∈ S),
        (subMat (combineMat F R) (s - 1) (by omega) (I.erase i)
          (by rw [Finset.card_erase_of_mem (hSI hi), hI_card])).permanent = z).card ≤ 1 := by
  -- Show any two bad assignments `ξ1, ξ2` on `S` must be equal!
  rw [Finset.card_le_one]
  intro ξ1 hξ1 ξ2 hξ2
  have h1 := (Finset.mem_filter.mp hξ1).2
  have h2 := (Finset.mem_filter.mp hξ2).2
  funext ⟨i, hiS⟩
  have hiI : i ∈ I := hSI hiS
  -- Expand `per(A[-(I.erase i)])` along row `n + T - (s - 1) - 1 = T + (n - s)` (which is `ξ`)
  let ξf1 : Fin (n + T) → Bool := fun j => if hj : j ∈ S then ξ1 ⟨j, hj⟩ else ξ_out ⟨j, hj⟩
  let ξf2 : Fin (n + T) → Bool := fun j => if hj : j ∈ S then ξ2 ⟨j, hj⟩ else ξ_out ⟨j, hj⟩
  let R1 : RandRows n T := topToFull s hsn Rtop (fun r => if r.val = 0 then ξf1 else fun _ => false)
  let R2 : RandRows n T := topToFull s hsn Rtop (fun r => if r.val = 0 then ξf2 else fun _ => false)
  have hcard_er : (I.erase i).card = s - 1 := by rw [Finset.card_erase_of_mem hiI, hI_card]
  have hexp1 := subMat_permanent_expand (combineMat F R1) (by omega : s - 1 < n) (I.erase i) hcard_er
  have hexp2 := subMat_permanent_expand (combineMat F R2) (by omega : s - 1 < n) (I.erase i) hcard_er
  -- Notice that for every `j ∈ (I.erase i)ᶜ`:
  -- (a) the minor `subMat (combineMat F R1) s _ (insert j (I.erase i)) _` only depends on `Rtop`!
  -- (b) if `j ≠ i`, then `j ∉ I`, hence `j ∉ S`, so `ξf1 j = ξ_out ⟨j, _⟩ = ξf2 j`!
  have hrow_val : ∀ (R : RandRows n T) (ξ : Fin (n + T) → Bool),
      R ⟨n - s, by omega⟩ = ξ →
      ∀ j, combineMat F R ⟨n + T - (s - 1) - 1, by omega⟩ j = signVal (ξ j) := by
    intro R ξ hR j
    simp only [combineMat, Matrix.of_apply]
    have hnot : ¬ (n + T - (s - 1) - 1 < T) := by omega
    simp only [hnot, ↓reduceDIte]
    have hidx : (⟨n + T - (s - 1) - 1 - T, by omega⟩ : Fin n) = ⟨n - s, by omega⟩ := by
      ext; dsimp; omega
    rw [hidx, hR]
  have hR1_row : R1 ⟨n - s, by omega⟩ = ξf1 := by
    ext j; simp [R1, topToFull]
  have hR2_row : R2 ⟨n - s, by omega⟩ = ξf2 := by
    ext j; simp [R2, topToFull]
  have hi_mem : i ∈ (I.erase i)ᶜ := Finset.mem_compl.mpr (Finset.notMem_erase i I)
  have hdiff : (subMat (combineMat F R1) (s - 1) (by omega) (I.erase i) hcard_er).permanent -
      (subMat (combineMat F R2) (s - 1) (by omega) (I.erase i) hcard_er).permanent =
      (signVal (ξ1 ⟨i, hiS⟩) - signVal (ξ2 ⟨i, hiS⟩)) *
        (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I hI_card).permanent := by
    rw [hexp1, hexp2, ← Finset.sum_sub_distrib]
    rw [Finset.sum_eq_single ⟨i, hi_mem⟩]
    · -- `j = i` term
      rw [hrow_val R1 ξf1 hR1_row i, hrow_val R2 ξf2 hR2_row i]
      have hξ1i : ξf1 i = ξ1 ⟨i, hiS⟩ := by simp [ξf1, hiS]
      have hξ2i : ξf2 i = ξ2 ⟨i, hiS⟩ := by simp [ξf2, hiS]
      rw [hξ1i, hξ2i]
      have hins : insert i (I.erase i) = I := Finset.insert_erase hiI
      have hminor1 : (subMat (combineMat F R1) (s - 1 + 1) (by omega) (insert i (I.erase i))
            (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi_mem), hcard_er])).permanent =
          (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I hI_card).permanent := by
        rw [subMat_permanent_congr_s (combineMat F R1) (by omega) hsn (by omega) _ hI_card hins]
        rw [subMat_combineMat_eq_of_top_eq F hsn I hI_card R1 (topToFull s hsn Rtop (fun _ _ => false))
          (fun r => by simp [R1, topToFull, r.isLt])]
      have hminor2 : (subMat (combineMat F R2) (s - 1 + 1) (by omega) (insert i (I.erase i))
            (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi_mem), hcard_er])).permanent =
          (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I hI_card).permanent := by
        rw [subMat_permanent_congr_s (combineMat F R2) (by omega) hsn (by omega) _ hI_card hins]
        rw [subMat_combineMat_eq_of_top_eq F hsn I hI_card R2 (topToFull s hsn Rtop (fun _ _ => false))
          (fun r => by simp [R2, topToFull, r.isLt])]
      rw [hminor1, hminor2]; ring
    · -- `j ≠ i` terms vanish
      intro ⟨j, hj⟩ _ hjne
      have hji : j ≠ i := fun h => hjne (Subtype.ext h)
      have hj_notI : j ∉ I := by
        have := Finset.mem_compl.mp hj
        intro hmem; exact this (Finset.mem_erase.mpr ⟨hji, hmem⟩)
      have hj_notS : j ∉ S := fun h => hj_notI (hSI h)
      rw [hrow_val R1 ξf1 hR1_row j, hrow_val R2 ξf2 hR2_row j]
      have hξeq : ξf1 j = ξf2 j := by simp [ξf1, ξf2, hj_notS]
      rw [hξeq]
      have hminor_eq : subMat (combineMat F R1) (s - 1 + 1) (by omega) (insert j (I.erase i))
            (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj), hcard_er]) =
          subMat (combineMat F R2) (s - 1 + 1) (by omega) (insert j (I.erase i))
            (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hj), hcard_er]) := by
        apply subMat_combineMat_eq_of_top_eq
        intro r
        simp [R1, R2, topToFull, show r.val < n - s by omega]
      rw [hminor_eq, sub_self]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  have h1i : (subMat (combineMat F R1) (s - 1) (by omega) (I.erase i) hcard_er).permanent = z := h1 i hiS
  have h2i : (subMat (combineMat F R2) (s - 1) (by omega) (I.erase i) hcard_er).permanent = z := h2 i hiS
  rw [h1i, h2i, sub_self] at hdiff
  have hsign_zero : signVal (ξ1 ⟨i, hiS⟩) - signVal (ξ2 ⟨i, hiS⟩) = 0 := by
    rcases mul_eq_zero.mp hdiff.symm with h | h
    · exact h
    · exact (hI_nz h).elim
  cases b1 : ξ1 ⟨i, hiS⟩ <;> cases b2 : ξ2 ⟨i, hiS⟩
  · rfl
  · simp [b1, b2, signVal] at hsign_zero
  · simp [b1, b2, signVal] at hsign_zero
  · rfl

/-- Lemma 4.3: For any `1 ≤ s ≤ n`, `z : ℤ`, and any top prefix `Rtop` satisfying `ℰ(s)`,
the probability (over the next row `ξ`) that `¬ ℰ_z(s - 1)` holds is at most `(1 / 2)^s`. -/
lemma lemma_4_3 {n T : ℕ} (F : FixedRows n T) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (z : ℤ)
    (Rtop : Fin (n - s) → Fin (n + T) → Bool)
    (hE : eventE F s hsn 0 0 (topToFull s hsn Rtop (fun _ _ => false))) :
    ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
        ¬ eventE F (s - 1) (by omega) z 0
            (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) /
      (Fintype.card (Fin (n + T) → Bool) : ℝ) ≤ (1 / 2 : ℝ) ^ s := by
  obtain ⟨I, hI_sub, hI_card, hI_nz⟩ := (eventE_zero_alpha_iff F hsn 0 _).mp hE
  -- Split `ξ : Fin (n + T) → Bool` into `ξ_in` on `I` and `ξ_out` on `Iᶜ`
  let eSplit : (Fin (n + T) → Bool) ≃
      ({j : Fin (n + T) // j ∈ I} → Bool) × ({j : Fin (n + T) // j ∉ I} → Bool) :=
    { toFun := fun ξ => (fun j => ξ j.1, fun j => ξ j.1)
      invFun := fun ⟨ξ_in, ξ_out⟩ j => if hj : j ∈ I then ξ_in ⟨j, hj⟩ else ξ_out ⟨j, hj⟩
      left_inv := fun ξ => by ext j; by_cases hj : j ∈ I <;> simp [hj]
      right_inv := fun ⟨ξ_in, ξ_out⟩ => by
        refine Prod.ext ?_ ?_
        · ext ⟨j, hj⟩; simp [hj]
        · ext ⟨j, hj⟩; simp [hj] }
  -- Any `ξ` failing `eventE F (s - 1) _ z 0` has `per(A[-(I.erase i)]) = z` for all `i ∈ I`
  have hbad_imp : ∀ ξ : Fin (n + T) → Bool,
      ¬ eventE F (s - 1) (by omega) z 0
          (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)) →
      ∀ (i : Fin (n + T)) (hi : i ∈ I),
        (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
          (s - 1) (by omega) (I.erase i) (by rw [Finset.card_erase_of_mem hi, hI_card])).permanent = z := by
    intro ξ hnot i hi
    by_contra hne
    apply hnot
    rw [eventE_zero_alpha_iff]
    exact ⟨I.erase i, (Finset.erase_subset i I).trans hI_sub,
      by rw [Finset.card_erase_of_mem hi, hI_card], hne⟩
  -- Count bad `ξ` by summing over `ξ_out`, where each fiber has ≤ 1 bad `ξ_in`
  have hcard_le : (Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      ¬ eventE F (s - 1) (by omega) z 0
          (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card ≤
      Fintype.card ({j : Fin (n + T) // j ∉ I} → Bool) := by
    have hsub : (Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
        ¬ eventE F (s - 1) (by omega) z 0
            (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card ≤
        (Finset.univ.filter fun p : ({j : Fin (n + T) // j ∈ I} → Bool) × ({j : Fin (n + T) // j ∉ I} → Bool) =>
          let ξ := eSplit.symm p
          ∀ (i : Fin (n + T)) (hi : i ∈ I),
            (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
              (s - 1) (by omega) (I.erase i) (by rw [Finset.card_erase_of_mem hi, hI_card])).permanent = z).card := by
      refine Finset.card_le_card_of_injOn eSplit ?_ (fun _ _ _ _ h => eSplit.injective h)
      intro ξ hξ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hξ ⊢
      simpa [eSplit] using hbad_imp ξ hξ
    refine le_trans hsub ?_
    rw [Finset.card_filter]
    rw [Fintype.sum_prod_type_right]
    calc ∑ ξ_out : {j : Fin (n + T) // j ∉ I} → Bool,
          ∑ ξ_in : {j : Fin (n + T) // j ∈ I} → Bool,
            (if ∀ (i : Fin (n + T)) (hi : i ∈ I),
              (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then eSplit.symm (ξ_in, ξ_out) else fun _ => false)))
                (s - 1) (by omega) (I.erase i) (by rw [Finset.card_erase_of_mem hi, hI_card])).permanent = z
             then 1 else 0)
        ≤ ∑ _ξ_out : {j : Fin (n + T) // j ∉ I} → Bool, 1 := by
          apply Finset.sum_le_sum
          intro ξ_out _
          rw [← Finset.card_filter]
          exact single_bad_assignment_on_subset F hs1 hsn Rtop I hI_card hI_nz I (Finset.Subset.refl I) z ξ_out
      _ = Fintype.card ({j : Fin (n + T) // j ∉ I} → Bool) := by simp
  have hden : Fintype.card (Fin (n + T) → Bool) =
      2 ^ s * Fintype.card ({j : Fin (n + T) // j ∉ I} → Bool) := by
    have h1 := Fintype.card_congr eSplit
    rw [h1, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hI_card]
  rw [hden, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hout_pos : (0 : ℝ) < Fintype.card ({j : Fin (n + T) // j ∉ I} → Bool) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hcard_leR : ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      ¬ eventE F (s - 1) (by omega) z 0
          (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) ≤
      (Fintype.card ({j : Fin (n + T) // j ∉ I} → Bool) : ℝ) := by exact_mod_cast hcard_le
  calc ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
        ¬ eventE F (s - 1) (by omega) z 0
            (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) /
        ((2 : ℝ) ^ s * (Fintype.card ({j : Fin (n + T) // j ∉ I} → Bool) : ℝ))
      ≤ (Fintype.card ({j : Fin (n + T) // j ∉ I} → Bool) : ℝ) /
        ((2 : ℝ) ^ s * (Fintype.card ({j : Fin (n + T) // j ∉ I} → Bool) : ℝ)) :=
        div_le_div_of_nonneg_right hcard_leR (by positivity)
    _ = (1 / 2 : ℝ) ^ s := by
        rw [one_div, inv_pow]; field_simp [hout_pos.ne']

/-- Helper: Product lower bound `∏_{k ∈ Finset.Icc 1 m} (1 - (1/2)^k) ≥ 1/4` for all `m ≥ 1`. -/
lemma prod_one_sub_half_pow_ge_quarter (m : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ s ∈ Finset.Icc 1 m, (1 - (1 / 2 : ℝ) ^ s) := by
  by_cases hm : m = 0
  · subst hm; norm_num
  · have hm1 : 1 ≤ m := by omega
    -- Stronger induction for `s ≥ 2`: `∏_{s ∈ Icc 2 m} (1 - (1/2)^s) ≥ 1/2 + (1/2)^m`
    have htail : ∀ k : ℕ, 1 ≤ k →
        (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ k ≤ ∏ s ∈ Finset.Icc 2 k, (1 - (1 / 2 : ℝ) ^ s) := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · subst hk0; norm_num
        · have hk1 : 1 ≤ k := by omega
          have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.prod_insert (by simp)]
          have hih := ih hk1
          have hnonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ (k + 1) := by
            have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
            linarith
          have hmul : ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (k + 1)) ≤
              (1 - (1 / 2 : ℝ) ^ (k + 1)) * ∏ s ∈ Finset.Icc 2 k, (1 - (1 / 2 : ℝ) ^ s) := by
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left hih hnonneg
          have halg : (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ (k + 1) ≤
              ((1 / 2 : ℝ) + (1 / 2 : ℝ) ^ k) * (1 - (1 / 2 : ℝ) ^ (k + 1)) := by
            have hpow : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
            have hle : (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
              calc (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 1 :=
                pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
                _ = 1 / 2 := pow_one _
            have hpos : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
            nlinarith
          linarith
    have hsplit : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp)]
    have h1 := htail m hm1
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ m := by positivity
    nlinarith

/-- Induction step on finite probability: for any `1 ≤ s ≤ n` and any predicate `P` on `RandRows n T`
depending only on the first `n - s` rows such that `P R → eventE F s hsn 0 0 R`, we have
`P(eventE (s-1) z 0 ∧ P) ≥ (1 - (1/2)^s) * P(P)`. -/
lemma prob_step_eventE {n T : ℕ} (F : FixedRows n T) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (z : ℤ)
    (P : (Fin (n - s) → Fin (n + T) → Bool) → Prop) [DecidablePred P]
    (hP : ∀ Rtop, P Rtop → eventE F s hsn 0 0 (topToFull s hsn Rtop (fun _ _ => false))) :
    (1 - (1 / 2 : ℝ) ^ s) *
      ((Finset.univ.filter fun R : RandRows n T => P (fun i => R ⟨i.val, by omega⟩)).card : ℝ) ≤
      ((Finset.univ.filter fun R : RandRows n T =>
        eventE F (s - 1) (by omega) z 0 R ∧ P (fun i => R ⟨i.val, by omega⟩)).card : ℝ) := by
  -- Split `RandRows n T` into `Rtop : Fin (n - s) → ...`, `ξ : Fin (n + T) → Bool`, and `Rrem : Fin (s - 1) → ...`
  let eTriple : RandRows n T ≃
      ((Fin (n - s) → Fin (n + T) → Bool) × (Fin (n + T) → Bool)) ×
        (Fin (s - 1) → Fin (n + T) → Bool) :=
    { toFun := fun R =>
        ((fun i => R ⟨i.val, by omega⟩, R ⟨n - s, by omega⟩),
         fun i => R ⟨n - s + 1 + i.val, by omega⟩)
      invFun := fun ⟨⟨Rtop, ξ⟩, Rrem⟩ i =>
        if h1 : i.val < n - s then Rtop ⟨i.val, h1⟩
        else if h2 : i.val = n - s then ξ
        else Rrem ⟨i.val - (n - s + 1), by omega⟩
      left_inv := fun R => by
        ext i j
        by_cases h1 : i.val < n - s
        · simp [h1]
        · by_cases h2 : i.val = n - s
          · simp only [h2, ↓reduceDIte, lt_self_iff_false]
            exact congrArg (fun k => R k j) (Fin.ext (by dsimp; omega))
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg (fun k => R k j) (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨⟨Rtop, ξ⟩, Rrem⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · ext i j; simp [i.isLt]
        · ext j; simp
        · ext i j
          have h1 : ¬ (n - s + 1 + i.val < n - s) := by omega
          have h2 : ¬ (n - s + 1 + i.val = n - s) := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg (fun k => Rrem k j) (Fin.ext (by dsimp; omega)) }
  have hL : (Finset.univ.filter fun R : RandRows n T => P (fun i => R ⟨i.val, by omega⟩)).card =
      (Finset.univ.filter P).card * Fintype.card (Fin (n + T) → Bool) *
        Fintype.card (Fin (s - 1) → Fin (n + T) → Bool) := by
    have h1 := Fintype.card_congr (Equiv.subtypeEquiv eTriple
      (p := fun R : RandRows n T => P (fun i => R ⟨i.val, by omega⟩))
      (q := fun p => P p.1.1)
      (fun _ => Iff.rfl))
    have h2 : Fintype.card {p : ((Fin (n - s) → Fin (n + T) → Bool) × (Fin (n + T) → Bool)) ×
        (Fin (s - 1) → Fin (n + T) → Bool) // P p.1.1} =
        (Finset.univ.filter P).card * Fintype.card (Fin (n + T) → Bool) *
          Fintype.card (Fin (s - 1) → Fin (n + T) → Bool) := by
      rw [← Fintype.card_subtype, ← Fintype.card_prod, ← Fintype.card_prod]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨⟨Rtop, ξ⟩, Rrem⟩, hP⟩ => ((⟨Rtop, hP⟩, ξ), Rrem)
          invFun := fun ⟨⟨⟨Rtop, hP⟩, ξ⟩, Rrem⟩ => ⟨((Rtop, ξ), Rrem), hP⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Fintype.card_subtype] at h1
    exact h1.trans h2
  have hR_eq : (Finset.univ.filter fun R : RandRows n T =>
      eventE F (s - 1) (by omega) z 0 R ∧ P (fun i => R ⟨i.val, by omega⟩)).card =
      (∑ Rtop ∈ Finset.univ.filter P,
        (Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
          eventE F (s - 1) (by omega) z 0
            (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card) *
        Fintype.card (Fin (s - 1) → Fin (n + T) → Bool) := by
    have h1 := Fintype.card_congr (Equiv.subtypeEquiv eTriple
      (p := fun R : RandRows n T => eventE F (s - 1) (by omega) z 0 R ∧ P (fun i => R ⟨i.val, by omega⟩))
      (q := fun p => eventE F (s - 1) (by omega) z 0
        (topToFull s hsn p.1.1 (fun r => if r.val = 0 then p.1.2 else fun _ => false)) ∧ P p.1.1)
      (fun R => by
        simp only [eTriple, Equiv.coe_fn_mk]
        refine and_congr ?_ Iff.rfl
        apply eventE_eq_of_top_eq
        intro i
        by_cases hi : i.val < n - s
        · simp [topToFull, hi]
        · have hieq : i.val = n - s := by omega
          simp only [topToFull, hi, ↓reduceDIte]
          have hsub0 : i.val - (n - s) = 0 := by omega
          simp only [hsub0, ↓reduceIte]
          exact congrArg R (Fin.ext (by dsimp; omega))))
    rw [Fintype.card_subtype] at h1
    rw [h1]
    simp only [Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [mul_comm]
    congr 1
    rw [Finset.sum_comm, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro Rtop _
    by_cases hPR : P Rtop
    · simp only [hPR, ↓reduceIte, and_true]
    · simp [hPR]
  rw [hL, hR_eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum]
  have hrem_nn : (0 : ℝ) ≤ Fintype.card (Fin (s - 1) → Fin (n + T) → Bool) := Nat.cast_nonneg _
  have hmul_reassoc : (1 - (1 / 2 : ℝ) ^ s) *
      (((Finset.univ.filter P).card : ℝ) * (Fintype.card (Fin (n + T) → Bool) : ℝ) *
        (Fintype.card (Fin (s - 1) → Fin (n + T) → Bool) : ℝ)) =
      ((1 - (1 / 2 : ℝ) ^ s) * ((Finset.univ.filter P).card : ℝ) *
        (Fintype.card (Fin (n + T) → Bool) : ℝ)) *
      (Fintype.card (Fin (s - 1) → Fin (n + T) → Bool) : ℝ) := by ring
  rw [hmul_reassoc]
  apply mul_le_mul_of_nonneg_right _ hrem_nn
  have hcard_eq : (1 - (1 / 2 : ℝ) ^ s) * ((Finset.univ.filter P).card : ℝ) *
      (Fintype.card (Fin (n + T) → Bool) : ℝ) =
      ∑ _Rtop ∈ Finset.univ.filter P,
        (1 - (1 / 2 : ℝ) ^ s) * (Fintype.card (Fin (n + T) → Bool) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hcard_eq]
  apply Finset.sum_le_sum
  intro Rtop hRtop
  have h43 := lemma_4_3 F hs1 hsn z Rtop (hP Rtop (Finset.mem_filter.mp hRtop).2)
  have hrow_pos : (0 : ℝ) < Fintype.card (Fin (n + T) → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hcompl : ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      eventE F (s - 1) (by omega) z 0
        (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) +
      ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      ¬ eventE F (s - 1) (by omega) z 0
        (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) =
      (Fintype.card (Fin (n + T) → Bool) : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n + T) → Bool)))
      (p := fun ξ => eventE F (s - 1) (by omega) z 0
        (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
    simpa using (show ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      eventE F (s - 1) (by omega) z 0
        (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) +
      ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      ¬ eventE F (s - 1) (by omega) z 0
        (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) =
      ((Finset.univ : Finset (Fin (n + T) → Bool)).card : ℝ) by exact_mod_cast this)
  have hbad_le : ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      ¬ eventE F (s - 1) (by omega) z 0
        (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) ≤
      (1 / 2 : ℝ) ^ s * (Fintype.card (Fin (n + T) → Bool) : ℝ) :=
    (div_le_iff₀ hrow_pos).mp h43
  linarith

/-- Proposition 2.3 (for `p = 1/2`): For all `n ≥ 1`, `permMaxProb n ≤ 3 / 4`. -/
theorem prop_2_3 {n : ℕ} (hn : 1 ≤ n) : permMaxProb n ≤ 3 / 4 := by
  apply permMaxProb_le_of
  intro T F z hF
  -- By induction on `k` from `n` down to `1`, show `P(eventE (n - k) 0 0) ≥ ∏_{s ∈ Icc (n-k+1) n} (1 - 2^{-s})`
  -- Equivalently, prove for all `j ≤ n` (by induction on `j`):
  -- `P(eventE (n - j) 0 0) ≥ ∏_{s ∈ Icc (n - j + 1) n} (1 - 2^{-s})`
  have hchain : ∀ j : ℕ, j < n →
      (∏ s ∈ Finset.Icc (n - j + 1) n, (1 - (1 / 2 : ℝ) ^ s)) * (Fintype.card (RandRows n T) : ℝ) ≤
        ((Finset.univ.filter fun R : RandRows n T => eventE F (n - j) (by omega) 0 0 R).card : ℝ) := by
    intro j hj
    induction j with
    | zero =>
      have hIcc : Finset.Icc (n - 0 + 1) n = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hIcc, Finset.prod_empty, one_mul]
      have hall : (Finset.univ.filter fun R : RandRows n T => eventE F (n - 0) (by omega) 0 0 R) =
          Finset.univ := by
        ext R; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact eventE_n_holds F hF R
      rw [hall, Finset.card_univ]
    | succ j ih =>
      set s : ℕ := n - j
      have hs1 : 1 ≤ s := by omega
      have hsn : s ≤ n := by omega
      have hsm1 : s - 1 = n - (j + 1) := by omega
      have hstep := prob_step_eventE F hs1 hsn 0
        (fun Rtop => eventE F s hsn 0 0 (topToFull s hsn Rtop (fun _ _ => false)))
        (fun _ h => h)
      have hPeq : (Finset.univ.filter fun R : RandRows n T =>
          eventE F s hsn 0 0 (topToFull s hsn (fun i => R ⟨i.val, by omega⟩) (fun _ _ => false))) =
          (Finset.univ.filter fun R : RandRows n T => eventE F s hsn 0 0 R) := by
        apply Finset.filter_congr
        intro R _
        exact eventE_eq_of_top_eq F hsn 0 0 _ R (fun i => by simp [topToFull, i.isLt])
      rw [hPeq] at hstep
      have hsub_card : ((Finset.univ.filter fun R : RandRows n T =>
          eventE F (s - 1) (by omega) 0 0 R ∧
            eventE F s hsn 0 0 (topToFull s hsn (fun i => R ⟨i.val, by omega⟩) (fun _ _ => false))).card : ℝ) ≤
          ((Finset.univ.filter fun R : RandRows n T => eventE F (n - (j + 1)) (by omega) 0 0 R).card : ℝ) := by
        have hle : (Finset.univ.filter fun R : RandRows n T =>
            eventE F (s - 1) (by omega) 0 0 R ∧
              eventE F s hsn 0 0 (topToFull s hsn (fun i => R ⟨i.val, by omega⟩) (fun _ _ => false))).card ≤
            (Finset.univ.filter fun R : RandRows n T => eventE F (n - (j + 1)) (by omega) 0 0 R).card := by
          apply Finset.card_le_card
          intro R hR
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
          convert hR.1
        exact_mod_cast hle
      have hIcc_ins : Finset.Icc (n - (j + 1) + 1) n = insert s (Finset.Icc (n - j + 1) n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hs_not : s ∉ Finset.Icc (n - j + 1) n := by simp [s]
      rw [hIcc_ins, Finset.prod_insert hs_not, mul_assoc]
      have hnonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ s := by
        have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      exact le_trans (mul_le_mul_of_nonneg_left (ih (by omega)) hnonneg) (le_trans hstep hsub_card)
  -- Final step from `s = 1` to `s = 0` with target `z`
  have h1 := hchain (n - 1) (by omega)
  have hnm1 : n - (n - 1) = 1 := by omega
  have hstep0 := prob_step_eventE F le_rfl hn z
    (fun Rtop => eventE F 1 hn 0 0 (topToFull 1 hn Rtop (fun _ _ => false)))
    (fun _ h => h)
  have hPeq1 : (Finset.univ.filter fun R : RandRows n T =>
      eventE F 1 hn 0 0 (topToFull 1 hn (fun i => R ⟨i.val, by omega⟩) (fun _ _ => false))) =
      (Finset.univ.filter fun R : RandRows n T => eventE F 1 hn 0 0 R) := by
    apply Finset.filter_congr
    intro R _
    exact eventE_eq_of_top_eq F hn 0 0 _ R (fun i => by simp [topToFull, i.isLt])
  rw [hPeq1] at hstep0
  have h1' : (∏ s ∈ Finset.Icc 2 n, (1 - (1 / 2 : ℝ) ^ s)) * (Fintype.card (RandRows n T) : ℝ) ≤
      ((Finset.univ.filter fun R : RandRows n T => eventE F 1 hn 0 0 R).card : ℝ) := by
    have hIcc2 : Finset.Icc (n - (n - 1) + 1) n = Finset.Icc 2 n := by
      congr 1; omega
    rw [hIcc2] at h1
    have hcard_eq : (Finset.univ.filter fun R : RandRows n T => eventE F (n - (n - 1)) (by omega) 0 0 R).card =
        (Finset.univ.filter fun R : RandRows n T => eventE F 1 hn 0 0 R).card := by
      congr 1; ext R
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact eventE_congr_s F (by omega) hn (by omega) 0 0 R
    rwa [hcard_eq] at h1
  have hIcc1 : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hne_z : (1 / 4 : ℝ) * (Fintype.card (RandRows n T) : ℝ) ≤
      ((Finset.univ.filter fun R : RandRows n T => (combineMat F R).permanent ≠ z).card : ℝ) := by
    have hprod_ge := prod_one_sub_half_pow_ge_quarter n
    rw [hIcc1, Finset.prod_insert (by simp)] at hprod_ge
    have hsub0 : ((Finset.univ.filter fun R : RandRows n T =>
        eventE F 0 (Nat.zero_le n) z 0 R ∧
          eventE F 1 hn 0 0 (topToFull 1 hn (fun i => R ⟨i.val, by omega⟩) (fun _ _ => false))).card : ℝ) ≤
        ((Finset.univ.filter fun R : RandRows n T => (combineMat F R).permanent ≠ z).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (fun R hR => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hR ⊢
        exact (eventE_zero_iff F z R).mp hR.1)
    calc (1 / 4 : ℝ) * (Fintype.card (RandRows n T) : ℝ)
        ≤ (1 - (1 / 2 : ℝ) ^ 1) * (∏ s ∈ Finset.Icc 2 n, (1 - (1 / 2 : ℝ) ^ s)) *
            (Fintype.card (RandRows n T) : ℝ) :=
          mul_le_mul_of_nonneg_right hprod_ge (Nat.cast_nonneg _)
      _ = (1 - (1 / 2 : ℝ) ^ 1) * ((∏ s ∈ Finset.Icc 2 n, (1 - (1 / 2 : ℝ) ^ s)) *
            (Fintype.card (RandRows n T) : ℝ)) := by ring
      _ ≤ (1 - (1 / 2 : ℝ) ^ 1) *
            ((Finset.univ.filter fun R : RandRows n T => eventE F 1 hn 0 0 R).card : ℝ) :=
          mul_le_mul_of_nonneg_left h1' (by norm_num)
      _ ≤ ((Finset.univ.filter fun R : RandRows n T => (combineMat F R).permanent ≠ z).card : ℝ) :=
          le_trans hstep0 hsub0
  unfold permProb
  have htot : ((Finset.univ.filter fun R : RandRows n T => (combineMat F R).permanent = z).card : ℝ) +
      ((Finset.univ.filter fun R : RandRows n T => (combineMat F R).permanent ≠ z).card : ℝ) =
      (Fintype.card (RandRows n T) : ℝ) := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (RandRows n T)))
      (p := fun R => (combineMat F R).permanent = z)
    rw [Finset.card_univ] at this
    exact_mod_cast this
  rw [div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  linarith

/-- Lemma 4.4: For `1 ≤ s ≤ n` and `0 < α < 1 / 2`,
`ℙ[¬ ℰ(s, α)] ≤ (1 + 2 * α) * permMaxProb (n - s)`. -/
lemma lemma_4_4 {n T : ℕ} (F : FixedRows n T) (hF : LastTNonzero n T F)
    {s : ℕ} (hs : s ≤ n) {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    ((Finset.univ.filter fun R : RandRows n T => ¬ eventE F s hs 0 α R).card : ℝ) /
      (Fintype.card (RandRows n T) : ℝ) ≤ (1 + 2 * α) * permMaxProb (n - s) := by
  let allI := (Finset.powersetCard s (firstNCols n T)).attach
  have hallI_card : allI.card = Nat.choose n s := by
    simp [allI, card_firstNCols]
  have hchoose_pos : (0 : ℝ) < Nat.choose n s := Nat.cast_pos.mpr (Nat.choose_pos hs)
  have htot_pos : (0 : ℝ) < Fintype.card (RandRows n T) := Nat.cast_pos.mpr Fintype.card_pos
  -- If `¬ eventE F s hs 0 α R`, then at least `(1 - α) * C(n, s)` sets `I` have `per(A[-I]) = 0`
  have hmarkov : (1 - α) * (Nat.choose n s : ℝ) *
      ((Finset.univ.filter fun R : RandRows n T => ¬ eventE F s hs 0 α R).card : ℝ) ≤
      ∑ I ∈ allI, ((Finset.univ.filter fun R : RandRows n T =>
        (subMat (combineMat F R) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent = 0).card : ℝ) := by
    calc (1 - α) * (Nat.choose n s : ℝ) *
          ((Finset.univ.filter fun R : RandRows n T => ¬ eventE F s hs 0 α R).card : ℝ)
        = ∑ _R ∈ Finset.univ.filter (fun R : RandRows n T => ¬ eventE F s hs 0 α R),
            (1 - α) * (Nat.choose n s : ℝ) := by simp [mul_comm]
      _ ≤ ∑ R ∈ Finset.univ.filter (fun R : RandRows n T => ¬ eventE F s hs 0 α R),
            ((allI.filter fun I =>
              (subMat (combineMat F R) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent = 0).card : ℝ) := by
          apply Finset.sum_le_sum
          intro R hR
          have hnot : ¬ eventE F s hs 0 α R := (Finset.mem_filter.mp hR).2
          unfold eventE at hnot
          push Not at hnot
          have hsum_card : ((allI.filter fun I =>
              (subMat (combineMat F R) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent = 0).card : ℝ) +
              ((allI.filter fun I =>
              (subMat (combineMat F R) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent ≠ 0).card : ℝ) =
              (Nat.choose n s : ℝ) := by
            have := Finset.card_filter_add_card_filter_not (s := allI)
              (p := fun I => (subMat (combineMat F R) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent = 0)
            rw [hallI_card] at this
            exact_mod_cast this
          linarith
      _ ≤ ∑ R : RandRows n T,
            ((allI.filter fun I =>
              (subMat (combineMat F R) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent = 0).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
      _ = ∑ I ∈ allI, ((Finset.univ.filter fun R : RandRows n T =>
            (subMat (combineMat F R) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent = 0).card : ℝ) := by
          simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          exact Finset.sum_comm
  have hsum_le : ∑ I ∈ allI, ((Finset.univ.filter fun R : RandRows n T =>
        (subMat (combineMat F R) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent = 0).card : ℝ) ≤
      (Nat.choose n s : ℝ) * (Fintype.card (RandRows n T) : ℝ) * permMaxProb (n - s) := by
    calc ∑ I ∈ allI, ((Finset.univ.filter fun R : RandRows n T =>
          (subMat (combineMat F R) s hs I.1 (Finset.mem_powersetCard.mp I.2).2).permanent = 0).card : ℝ)
        ≤ ∑ _I ∈ allI, (Fintype.card (RandRows n T) : ℝ) * permMaxProb (n - s) := by
          apply Finset.sum_le_sum
          intro I _
          have hI := subMat_permProb_le F hF hs I.1 (Finset.mem_powersetCard.mp I.2).1
            (Finset.mem_powersetCard.mp I.2).2 0
          have := (div_le_iff₀ htot_pos).mp hI
          linarith
      _ = (Nat.choose n s : ℝ) * (Fintype.card (RandRows n T) : ℝ) * permMaxProb (n - s) := by
          simp [hallI_card, mul_assoc]
  have h1ma : 0 < 1 - α := by linarith
  have hdiv : ((Finset.univ.filter fun R : RandRows n T => ¬ eventE F s hs 0 α R).card : ℝ) /
      (Fintype.card (RandRows n T) : ℝ) ≤ permMaxProb (n - s) / (1 - α) := by
    rw [div_le_div_iff₀ htot_pos h1ma]
    have hcomb := le_trans hmarkov hsum_le
    nlinarith
  have hinv : 1 / (1 - α) ≤ 1 + 2 * α := by
    rw [div_le_iff₀ h1ma]
    nlinarith
  calc ((Finset.univ.filter fun R : RandRows n T => ¬ eventE F s hs 0 α R).card : ℝ) /
        (Fintype.card (RandRows n T) : ℝ)
      ≤ permMaxProb (n - s) / (1 - α) := hdiv
    _ = permMaxProb (n - s) * (1 / (1 - α)) := by ring
    _ ≤ permMaxProb (n - s) * (1 + 2 * α) :=
        mul_le_mul_of_nonneg_left hinv (permMaxProb_nonneg (n - s))
    _ = (1 + 2 * α) * permMaxProb (n - s) := by ring

/-- Lemma 4.6: Dense bipartite double counting for `ℱ ⊆ powersetCard s U` where `|U| = n`. -/
lemma lemma_4_6 {ι : Type*} [DecidableEq ι] {U : Finset ι} {n s : ℕ} (hU : U.card = n)
    (hs1 : 1 ≤ s) (hsn : s ≤ n) {α : ℝ} (hα : 0 < α)
    (ℱ : Finset (Finset ι)) (hℱ_sub : ℱ ⊆ Finset.powersetCard s U)
    (hℱ_card : α * (Nat.choose n s : ℝ) ≤ (ℱ.card : ℝ)) :
    ∃ ℋ : Finset (Finset ι × Finset ι),
      (∀ p ∈ ℋ, p.1 ∈ ℱ ∧ p.2 ⊆ p.1 ∧ p.2.card = s - 1) ∧
      (α / 2) * (s : ℝ) * (Nat.choose n s : ℝ) ≤ (ℋ.card : ℝ) ∧
      ∀ p ∈ ℋ, (α / 2) * ((n - s + 1 : ℕ) : ℝ) ≤
        ((ℋ.filter fun q => q.2 = p.2).card : ℝ) := by
  let allEdges : Finset (Finset ι × Finset ι) :=
    (ℱ ×ˢ Finset.powersetCard (s - 1) U).filter fun p => p.2 ⊆ p.1
  have hallEdges_card : allEdges.card = s * ℱ.card := by
    rw [Finset.card_filter, Finset.sum_product]
    have hrow : ∀ I ∈ ℱ, ∑ J ∈ Finset.powersetCard (s - 1) U, (if J ⊆ I then 1 else 0) = s := by
      intro I hI
      rw [← Finset.card_filter]
      have hIsub : I ⊆ U := (Finset.mem_powersetCard.mp (hℱ_sub hI)).1
      have hIcard : I.card = s := (Finset.mem_powersetCard.mp (hℱ_sub hI)).2
      have heq : (Finset.powersetCard (s - 1) U).filter (fun J => J ⊆ I) = Finset.powersetCard (s - 1) I := by
        ext J
        simp only [Finset.mem_filter, Finset.mem_powersetCard]
        constructor
        · rintro ⟨⟨_, hc⟩, hJI⟩; exact ⟨hJI, hc⟩
        · rintro ⟨hJI, hc⟩; exact ⟨⟨hJI.trans hIsub, hc⟩, hJI⟩
      rw [heq, Finset.card_powersetCard, hIcard]
      have hsm1 : s - 1 ≤ s := Nat.sub_le s 1
      rw [← Nat.choose_symm hsm1]
      have : s - (s - 1) = 1 := by omega
      rw [this, Nat.choose_one_right]
    rw [Finset.sum_congr rfl hrow]
    simp [mul_comm]
  -- Define `deg G` as number of `I ∈ ℱ` with `G ⊆ I`
  let deg (G : Finset ι) : ℕ := (ℱ.filter fun I => G ⊆ I).card
  let ℋ : Finset (Finset ι × Finset ι) :=
    allEdges.filter fun p => (α / 2) * ((n - s + 1 : ℕ) : ℝ) < (deg p.2 : ℝ)
  have hℋ_sub : ∀ p ∈ ℋ, p.1 ∈ ℱ ∧ p.2 ⊆ p.1 ∧ p.2.card = s - 1 := by
    intro p hp
    have h1 := (Finset.mem_filter.mp hp).1
    have h2 := Finset.mem_filter.mp h1
    have h3 := Finset.mem_product.mp h2.1
    exact ⟨h3.1, h2.2, (Finset.mem_powersetCard.mp h3.2).2⟩
  -- Number of removed edges (with `deg G ≤ (α/2)*(n - s + 1)`) is at most `C(n, s-1) * (α/2)*(n-s+1) = (α/2)*s*C(n, s)`
  let remEdges := allEdges.filter fun p => (deg p.2 : ℝ) ≤ (α / 2) * ((n - s + 1 : ℕ) : ℝ)
  have hpart : ℋ.card + remEdges.card = allEdges.card := by
    have := Finset.card_filter_add_card_filter_not (s := allEdges)
      (p := fun p => (α / 2) * ((n - s + 1 : ℕ) : ℝ) < (deg p.2 : ℝ))
    simpa only [ℋ, remEdges, not_lt] using this
  have hrem_le : (remEdges.card : ℝ) ≤ (α / 2) * (s : ℝ) * (Nat.choose n s : ℝ) := by
    have hrem_sum : remEdges.card =
        ∑ G ∈ (Finset.powersetCard (s - 1) U).filter (fun G => (deg G : ℝ) ≤ (α / 2) * ((n - s + 1 : ℕ) : ℝ)),
          deg G := by
      rw [Finset.card_filter, Finset.sum_filter, Finset.sum_product_right, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro G _
      split_ifs with hG
      · exact (Finset.card_filter _ _).symm
      · simp
    rw [hrem_sum, Nat.cast_sum]
    have hbinom_id : (s : ℝ) * (Nat.choose n s : ℝ) =
        ((n - s + 1 : ℕ) : ℝ) * (Nat.choose n (s - 1) : ℝ) := by
      have hnat : n.choose s * s = n.choose (s - 1) * (n - s + 1) := by
        have h1 := Nat.choose_succ_right_eq n (s - 1)
        have hs' : s - 1 + 1 = s := by omega
        have hsub : n - (s - 1) = n - s + 1 := by omega
        rw [hs', hsub] at h1
        linarith
      have hR : (Nat.choose n s : ℝ) * (s : ℝ) = (Nat.choose n (s - 1) : ℝ) * ((n - s + 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat
      linarith
    calc ∑ G ∈ (Finset.powersetCard (s - 1) U).filter (fun G => (deg G : ℝ) ≤ (α / 2) * ((n - s + 1 : ℕ) : ℝ)),
          (deg G : ℝ)
        ≤ ∑ _G ∈ (Finset.powersetCard (s - 1) U).filter (fun G => (deg G : ℝ) ≤ (α / 2) * ((n - s + 1 : ℕ) : ℝ)),
            (α / 2) * ((n - s + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum (fun G hG => (Finset.mem_filter.mp hG).2)
      _ ≤ ∑ _G ∈ Finset.powersetCard (s - 1) U, (α / 2) * ((n - s + 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (Nat.choose n (s - 1) : ℝ) * ((α / 2) * ((n - s + 1 : ℕ) : ℝ)) := by
          simp [Finset.card_powersetCard, hU]
      _ = (α / 2) * (s : ℝ) * (Nat.choose n s : ℝ) := by
          calc (Nat.choose n (s - 1) : ℝ) * ((α / 2) * ((n - s + 1 : ℕ) : ℝ))
              = (α / 2) * (((n - s + 1 : ℕ) : ℝ) * (Nat.choose n (s - 1) : ℝ)) := by ring
            _ = (α / 2) * ((s : ℝ) * (Nat.choose n s : ℝ)) := by rw [← hbinom_id]
            _ = (α / 2) * (s : ℝ) * (Nat.choose n s : ℝ) := by ring
  have hℋ_card : (α / 2) * (s : ℝ) * (Nat.choose n s : ℝ) ≤ (ℋ.card : ℝ) := by
    have hallR : (allEdges.card : ℝ) = (s : ℝ) * (ℱ.card : ℝ) := by exact_mod_cast hallEdges_card
    have hpartR : (ℋ.card : ℝ) + (remEdges.card : ℝ) = (allEdges.card : ℝ) := by exact_mod_cast hpart
    have hs_nn : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hmul : α * (s : ℝ) * (Nat.choose n s : ℝ) ≤ (s : ℝ) * (ℱ.card : ℝ) := by
      have := mul_le_mul_of_nonneg_left hℱ_card hs_nn
      linarith
    linarith
  refine ⟨ℋ, hℋ_sub, hℋ_card, ?_⟩
  intro p hp
  have hdeg_gt : (α / 2) * ((n - s + 1 : ℕ) : ℝ) < (deg p.2 : ℝ) := (Finset.mem_filter.mp hp).2
  have hp2_mem : p.2 ∈ Finset.powersetCard (s - 1) U :=
    (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1).2
  have hfib_eq : (ℋ.filter fun q => q.2 = p.2).card = deg p.2 := by
    unfold deg
    refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
    · intro q hq
      have hqℋ := (Finset.mem_filter.mp hq).1
      have hq2 := (Finset.mem_filter.mp hq).2
      have hq_all := hℋ_sub q hqℋ
      exact Finset.mem_filter.mpr ⟨hq_all.1, hq2 ▸ hq_all.2.1⟩
    · intro q1 hq1 q2 hq2 heq
      have h1 := (Finset.mem_filter.mp hq1).2
      have h2 := (Finset.mem_filter.mp hq2).2
      exact Prod.ext heq (h1.trans h2.symm)
    · intro I hI
      have hIℱ := (Finset.mem_filter.mp hI).1
      have hp2I := (Finset.mem_filter.mp hI).2
      refine ⟨(I, p.2), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hIℱ, hp2_mem⟩, hp2I⟩, hdeg_gt⟩, rfl⟩, rfl⟩
  rw [hfib_eq]
  exact hdeg_gt.le

end PermanentRecursion

/-! ### Stage 3A: Helpers and Lemma 4.5 -/

namespace PermanentRecursion

open VuPermanentProof VuPermanentProof.FinDist

/-- `uniformSign a` has `Q ≤ 1 / 2` whenever `a ≠ 0`. -/
lemma uniformSign_Q_le_half {a : ℤ} (ha : a ≠ 0) : (uniformSign a).Q ≤ 1 / 2 :=
  le_of_eq (Q_uniformSign_of_ne_zero ha)

private lemma conv_w_congr_left {μ₁ μ₂ ν : FinDist} (h : ∀ z, μ₁.w z = μ₂.w z) (c : ℤ) :
    (conv μ₁ ν).w c = (conv μ₂ ν).w c := by
  change ∑ x ∈ μ₁.supp, μ₁.w x * ν.w (c - x) = ∑ x ∈ μ₂.supp, μ₂.w x * ν.w (c - x)
  have h1 : ∑ x ∈ μ₁.supp, μ₁.w x * ν.w (c - x) = ∑ x ∈ μ₁.supp ∪ μ₂.supp, μ₁.w x * ν.w (c - x) :=
    Finset.sum_subset Finset.subset_union_left (fun x _ hx => by rw [μ₁.w_zero_outside x hx, zero_mul])
  have h2 : ∑ x ∈ μ₂.supp, μ₂.w x * ν.w (c - x) = ∑ x ∈ μ₁.supp ∪ μ₂.supp, μ₂.w x * ν.w (c - x) :=
    Finset.sum_subset Finset.subset_union_right (fun x _ hx => by rw [μ₂.w_zero_outside x hx, zero_mul])
  rw [h1, h2]
  exact Finset.sum_congr rfl (fun x _ => by rw [h x])

/-- The probability that a partial Rademacher sum `∑ j ∈ S, signVal (ξ j) * v j` equals `c`
is `(finsetConv S (fun j => uniformSign (v j))).w c`. -/
lemma prob_rademacher_sum_eq_finsetConv_w {m : ℕ} (S : Finset (Fin m)) (v : Fin m → ℤ) (c : ℤ) :
    ((Finset.univ.filter fun ξ : Fin m → Bool => ∑ j ∈ S, signVal (ξ j) * v j = c).card : ℝ) /
      (Fintype.card (Fin m → Bool) : ℝ) =
      (finsetConv S (fun j => uniformSign (v j))).w c := by
  induction S using Finset.induction_on generalizing c with
  | empty =>
    have hempty : (finsetConv (∅ : Finset (Fin m)) (fun j => uniformSign (v j))).w c =
        if c = 0 then 1 else 0 := by
      unfold finsetConv; simp [listConv, delta]
    rw [hempty]
    simp only [Finset.sum_empty]
    have hpos : (0 : ℝ) < Fintype.card (Fin m → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    by_cases hc : c = 0
    · subst hc; simp
    · have hne : (0 : ℤ) ≠ c := Ne.symm hc
      simp [hc, hne]
  | @insert a S ha ih =>
    -- Split `ξ` by `ξ a = true` vs `ξ a = false`
    let fTrue := Finset.univ.filter fun ξ : Fin m → Bool =>
      ξ a = true ∧ ∑ j ∈ S, signVal (ξ j) * v j = c - v a
    let fFalse := Finset.univ.filter fun ξ : Fin m → Bool =>
      ξ a = false ∧ ∑ j ∈ S, signVal (ξ j) * v j = c + v a
    have hsplit : (Finset.univ.filter fun ξ : Fin m → Bool =>
        ∑ j ∈ insert a S, signVal (ξ j) * v j = c).card = fTrue.card + fFalse.card := by
      rw [← Finset.card_union_of_disjoint]
      · congr 1; ext ξ
        simp only [fTrue, fFalse, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.sum_insert ha]
        cases hξa : ξ a
        · simp only [Bool.false_eq_true, false_and, true_and, false_or, signVal, Bool.false_eq_true,
            ↓reduceIte, neg_one_mul]
          omega
        · simp only [true_and, Bool.true_eq_false, false_and, or_false, signVal, ↓reduceIte, one_mul]
          omega
      · rw [Finset.disjoint_left]; intro ξ h1 h2
        have ht := (Finset.mem_filter.mp h1).2.1
        have hf := (Finset.mem_filter.mp h2).2.1
        rw [ht] at hf; exact Bool.noConfusion hf
    have hcard_half : ∀ (b : Bool) (t : ℤ),
        2 * (Finset.univ.filter fun ξ : Fin m → Bool =>
          ξ a = b ∧ ∑ j ∈ S, signVal (ξ j) * v j = t).card =
        (Finset.univ.filter fun ξ : Fin m → Bool =>
          ∑ j ∈ S, signVal (ξ j) * v j = t).card := by
      intro b t
      let flip : (Fin m → Bool) → (Fin m → Bool) := fun ξ j => if j = a then !ξ a else ξ j
      have hflip_inv : ∀ ξ, flip (flip ξ) = ξ := by
        intro ξ; ext j; by_cases hj : j = a <;> simp [flip, hj]
      have hflip_sum : ∀ ξ, ∑ j ∈ S, signVal (flip ξ j) * v j = ∑ j ∈ S, signVal (ξ j) * v j := by
        intro ξ
        apply Finset.sum_congr rfl
        intro j hj
        have hne : j ≠ a := fun h => ha (h ▸ hj)
        simp [flip, hne]
      let A1 := Finset.univ.filter fun ξ : Fin m → Bool =>
        ξ a = b ∧ ∑ j ∈ S, signVal (ξ j) * v j = t
      let A2 := Finset.univ.filter fun ξ : Fin m → Bool =>
        ξ a = !b ∧ ∑ j ∈ S, signVal (ξ j) * v j = t
      have hcard_eq : A1.card = A2.card := by
        refine Finset.card_bij (fun ξ _ => flip ξ) ?_ ?_ ?_
        · intro ξ hξ
          have h := (Finset.mem_filter.mp hξ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · simp [flip, h.1]
          · rw [hflip_sum]; exact h.2
        · intro ξ1 _ ξ2 _ heq
          have := congrArg flip heq
          simpa [hflip_inv] using this
        · intro ξ hξ
          have h := (Finset.mem_filter.mp hξ).2
          refine ⟨flip ξ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, hflip_inv ξ⟩
          · simp [flip, h.1]
          · rw [hflip_sum]; exact h.2
      have hunion : A1.card + A2.card = (Finset.univ.filter fun ξ : Fin m → Bool =>
          ∑ j ∈ S, signVal (ξ j) * v j = t).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1; ext ξ
          simp only [A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          cases ξ a <;> cases b <;> simp
        · rw [Finset.disjoint_left]; intro ξ h1 h2
          have e1 := (Finset.mem_filter.mp h1).2.1
          have e2 := (Finset.mem_filter.mp h2).2.1
          rw [e1] at e2; cases b <;> simp at e2
      dsimp only [A1] at hcard_eq hunion
      omega
    have hfT : (fTrue.card : ℝ) / (Fintype.card (Fin m → Bool) : ℝ) =
        (1 / 2 : ℝ) * (finsetConv S (fun j => uniformSign (v j))).w (c - v a) := by
      have h2 := hcard_half true (c - v a)
      have h2R : 2 * (fTrue.card : ℝ) = ((Finset.univ.filter fun ξ : Fin m → Bool =>
          ∑ j ∈ S, signVal (ξ j) * v j = c - v a).card : ℝ) := by exact_mod_cast h2
      rw [← ih (c - v a), ← h2R]; ring
    have hfF : (fFalse.card : ℝ) / (Fintype.card (Fin m → Bool) : ℝ) =
        (1 / 2 : ℝ) * (finsetConv S (fun j => uniformSign (v j))).w (c + v a) := by
      have h2 := hcard_half false (c + v a)
      have h2R : 2 * (fFalse.card : ℝ) = ((Finset.univ.filter fun ξ : Fin m → Bool =>
          ∑ j ∈ S, signVal (ξ j) * v j = c + v a).card : ℝ) := by exact_mod_cast h2
      rw [← ih (c + v a), ← h2R]; ring
    rw [hsplit, Nat.cast_add, add_div, hfT, hfF]
    rw [Finset.insert_eq, finsetConv_union_w (Finset.disjoint_singleton_left.mpr ha)]
    rw [conv_w_congr_left (fun x => finsetConv_singleton_w a (fun j => uniformSign (v j)) x)]
    -- Expand `(conv (uniformSign (v a)) D).w c`
    let D := finsetConv S (fun j => uniformSign (v j))
    show (1 / 2 : ℝ) * D.w (c - v a) + (1 / 2 : ℝ) * D.w (c + v a) = (conv (uniformSign (v a)) D).w c
    simp only [conv, uniformSign]
    by_cases hva : v a = -v a
    · have h0 : v a = 0 := by omega
      simp only [h0, neg_zero, Finset.pair_eq_singleton, Finset.sum_singleton, ↓reduceIte,
        sub_zero, add_zero]
      ring
    · have hv0 : v a ≠ 0 := by omega
      rw [Finset.sum_pair hva]
      simp [hva, Ne.symm hva, hv0]

/-- The symmetrized weight `(symm (finsetConv K (fun j => uniformSign (v j)))).w 0` equals the
probability over two independent Rademacher vectors `ξ₁, ξ₂` that
`∑ j ∈ K, (signVal (ξ₁ j) - signVal (ξ₂ j)) * v j = 0`. -/
lemma prob_rademacher_diff_eq_symm_w_zero {m : ℕ} (K : Finset (Fin m)) (v : Fin m → ℤ) :
    ((Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        ∑ j ∈ K, (signVal (p.1 j) - signVal (p.2 j)) * v j = 0).card : ℝ) /
      (Fintype.card ((Fin m → Bool) × (Fin m → Bool)) : ℝ) =
      (symm (finsetConv K (fun j => uniformSign (v j)))).w 0 := by
  let D := finsetConv K (fun j => uniformSign (v j))
  have hsymm : (symm D).w 0 = ∑ x ∈ D.supp, D.w x * D.w x := by
    change ∑ x ∈ D.supp, D.w x * (neg D).w (0 - x) = _
    apply Finset.sum_congr rfl
    intro x _
    simp [neg]
  rw [hsymm]
  let f : (Fin m → Bool) → ℤ := fun ξ => ∑ j ∈ K, signVal (ξ j) * v j
  have hrange : ∀ ξ : Fin m → Bool, f ξ ∈ D.supp := by
    intro ξ
    have hw_pos : 0 < D.w (f ξ) := by
      rw [← prob_rademacher_sum_eq_finsetConv_w K v (f ξ)]
      apply div_pos
      · exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨ξ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)
      · exact Nat.cast_pos.mpr Fintype.card_pos
    by_contra hnot
    rw [D.w_zero_outside _ hnot] at hw_pos
    exact lt_irrefl 0 hw_pos
  have hcard' : (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
      ∑ j ∈ K, (signVal (p.1 j) - signVal (p.2 j)) * v j = 0).card =
      ∑ x ∈ D.supp, (Finset.univ.filter fun ξ : Fin m → Bool => f ξ = x).card *
        (Finset.univ.filter fun ξ : Fin m → Bool => f ξ = x).card := by
    have h1 : (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
        ∑ j ∈ K, (signVal (p.1 j) - signVal (p.2 j)) * v j = 0) =
        D.supp.biUnion (fun x =>
          (Finset.univ.filter fun ξ : Fin m → Bool => f ξ = x) ×ˢ
          (Finset.univ.filter fun ξ : Fin m → Bool => f ξ = x)) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_product]
      have hsub : ∑ j ∈ K, (signVal (p.1 j) - signVal (p.2 j)) * v j = f p.1 - f p.2 := by
        simp only [f, sub_mul, Finset.sum_sub_distrib]
      rw [hsub, sub_eq_zero]
      constructor
      · intro hp; exact ⟨f p.1, hrange p.1, rfl, hp.symm⟩
      · rintro ⟨x, _, h1, h2⟩; exact h1.trans h2.symm
    rw [h1, Finset.card_biUnion]
    · simp only [Finset.card_product]
    · intro x _ y _ hxy
      rw [Function.onFun, Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
      have h2 := (Finset.mem_filter.mp (Finset.mem_product.mp hp2).1).2
      exact hxy (h1.symm.trans h2)
  rw [hcard', Nat.cast_sum, Fintype.card_prod, Nat.cast_mul, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  rw [← prob_rademacher_sum_eq_finsetConv_w K v x, Nat.cast_mul]
  ring

/-- Equation (4.2) of Hunter–Kwan–Sauermann:
For fixed `Rtop` and `(I, J)` with `J ⊆ I ⊆ firstNCols n T`, `|I| = s`, `|J| = s - 1`,
and `per(A[-I]) ≠ 0`, the probability over row `ξ` that `I` is not parental (i.e., `per(A[-J']) = z`
for every `(s-1)`-subset `J' ⊆ I`) is at most `(1/2)^(s-1) * ℙ_ξ[per(A[-J]) = z]`. -/
lemma not_parental_prob_le {n T : ℕ} (F : FixedRows n T) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (z : ℤ) (Rtop : Fin (n - s) → Fin (n + T) → Bool)
    (I J : Finset (Fin (n + T))) (hI_card : I.card = s) (hJ_sub : J ⊆ I) (hJ_card : J.card = s - 1)
    (hI_nz : (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I hI_card).permanent ≠ 0) :
    ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ I →
        (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
          (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) ≤
    (1 / 2 : ℝ) ^ (s - 1) *
      ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
        (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
          (s - 1) (by omega) J hJ_card).permanent = z).card : ℝ) := by
  let Rξ : (Fin (n + T) → Bool) → RandRows n T :=
    fun ξ => topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)
  let eSplit : (Fin (n + T) → Bool) ≃ ({i : Fin (n + T) // i ∈ J} → Bool) × ({i : Fin (n + T) // i ∉ J} → Bool) :=
    { toFun := fun ξ => (fun i => ξ i.1, fun i => ξ i.1)
      invFun := fun ⟨ξin, ξout⟩ j => if hj : j ∈ J then ξin ⟨j, hj⟩ else ξout ⟨j, hj⟩
      left_inv := fun ξ => by ext j; by_cases hj : j ∈ J <;> simp [hj]
      right_inv := fun ⟨ξin, ξout⟩ => by
        refine Prod.ext ?_ ?_
        · ext ⟨j, hj⟩; simp [hj]
        · ext ⟨j, hj⟩; simp [hj] }
  -- `per(A[-J])` depends only on `ξout`
  have hJ_indep : ∀ ξ1 ξ2 : Fin (n + T) → Bool,
      (∀ j, j ∉ J → ξ1 j = ξ2 j) →
      (subMat (combineMat F (Rξ ξ1)) (s - 1) (by omega) J hJ_card).permanent =
      (subMat (combineMat F (Rξ ξ2)) (s - 1) (by omega) J hJ_card).permanent := by
    intro ξ1 ξ2 hagree
    rw [subMat_permanent_expand (combineMat F (Rξ ξ1)) (by omega : s - 1 < n) J hJ_card,
        subMat_permanent_expand (combineMat F (Rξ ξ2)) (by omega : s - 1 < n) J hJ_card]
    apply Finset.sum_congr rfl
    intro j _
    have hj_not : j.1 ∉ J := Finset.mem_compl.mp j.2
    have hrow_eq : combineMat F (Rξ ξ1) ⟨n + T - (s - 1) - 1, by omega⟩ j.1 =
        combineMat F (Rξ ξ2) ⟨n + T - (s - 1) - 1, by omega⟩ j.1 := by
      simp only [combineMat, Matrix.of_apply, Rξ, topToFull]
      have hnotT : ¬ (n + T - (s - 1) - 1 < T) := by omega
      have hnotLT : ¬ (n + T - (s - 1) - 1 - T < n - s) := by omega
      have hsub0 : n + T - (s - 1) - 1 - T - (n - s) = 0 := by omega
      simp only [hnotT, hnotLT, hsub0, ↓reduceDIte, ↓reduceIte]
      rw [hagree j.1 hj_not]
    have hsub_eq : subMat (combineMat F (Rξ ξ1)) (s - 1 + 1) (by omega) (insert j.1 J)
        (by rw [Finset.card_insert_of_notMem hj_not, hJ_card]) =
        subMat (combineMat F (Rξ ξ2)) (s - 1 + 1) (by omega) (insert j.1 J)
        (by rw [Finset.card_insert_of_notMem hj_not, hJ_card]) := by
      apply subMat_combineMat_eq_of_top_eq
      intro r
      simp [Rξ, topToFull, (by omega : r.val < n - s)]
    rw [hrow_eq, hsub_eq]
  -- For fixed `ξout`, at most 1 `ξin` makes `I` not parental
  have hfiber_le : ∀ ξout : {i : Fin (n + T) // i ∉ J} → Bool,
      (Finset.univ.filter fun ξin : {i : Fin (n + T) // i ∈ J} → Bool =>
        ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ I →
          (subMat (combineMat F (Rξ (eSplit.symm (ξin, ξout)))) (s - 1) (by omega) J' hJ').permanent = z).card ≤ 1 := by
    intro ξout
    rw [Finset.card_le_one]
    intro ξin1 h1_mem ξin2 h2_mem
    have h1 := (Finset.mem_filter.mp h1_mem).2
    have h2 := (Finset.mem_filter.mp h2_mem).2
    ext ⟨i, hiJ⟩
    have hiI : i ∈ I := hJ_sub hiJ
    let J' := I.erase i
    have hJ'_card : J'.card = s - 1 := by rw [Finset.card_erase_of_mem hiI, hI_card]
    have hJ'_sub : J' ⊆ I := Finset.erase_subset i I
    have heq1 := h1 J' hJ'_card hJ'_sub
    have heq2 := h2 J' hJ'_card hJ'_sub
    -- Expand `per(A[-J'])` for `ξin1` and `ξin2`: they differ ONLY at `i`!
    have hexp : ∀ ξin : {i : Fin (n + T) // i ∈ J} → Bool,
        (subMat (combineMat F (Rξ (eSplit.symm (ξin, ξout)))) (s - 1) (by omega) J' hJ'_card).permanent =
        signVal (ξin ⟨i, hiJ⟩) *
          (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I hI_card).permanent +
        ∑ j ∈ J'ᶜ.attach.erase ⟨i, Finset.mem_compl.mpr (Finset.notMem_erase i I)⟩,
          combineMat F (Rξ (eSplit.symm (ξin, ξout))) ⟨n + T - (s - 1) - 1, by omega⟩ j.1 *
          (subMat (combineMat F (Rξ (eSplit.symm (ξin, ξout)))) (s - 1 + 1) (by omega) (insert j.1 J')
            (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp j.2), hJ'_card])).permanent := by
      intro ξin
      rw [subMat_permanent_expand (combineMat F (Rξ (eSplit.symm (ξin, ξout)))) (by omega : s - 1 < n) J' hJ'_card]
      have hi_mem : i ∈ J'ᶜ := Finset.mem_compl.mpr (Finset.notMem_erase i I)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_attach J'ᶜ ⟨i, hi_mem⟩)]
      congr 1
      have hrow : combineMat F (Rξ (eSplit.symm (ξin, ξout))) ⟨n + T - (s - 1) - 1, by omega⟩ i =
          signVal (ξin ⟨i, hiJ⟩) := by
        simp only [combineMat, Rξ, topToFull, eSplit, Equiv.coe_fn_symm_mk]
        have hnotT : ¬ (n + T - (s - 1) - 1 < T) := by omega
        have hnotLT : ¬ (n + T - (s - 1) - 1 - T < n - s) := by omega
        have hsub0 : n + T - (s - 1) - 1 - T - (n - s) = 0 := by omega
        simp [hnotT, hnotLT, hsub0, hiJ]
      rw [hrow]
      congr 1
      have hins : insert i J' = I := Finset.insert_erase hiI
      rw [subMat_permanent_congr_s _ (by omega) hsn (by omega) _ hI_card hins]
      congr 1
      apply subMat_combineMat_eq_of_top_eq
      intro r; simp [Rξ, topToFull, r.isLt]
    have hrest_eq :
        (∑ j ∈ J'ᶜ.attach.erase ⟨i, Finset.mem_compl.mpr (Finset.notMem_erase i I)⟩,
          combineMat F (Rξ (eSplit.symm (ξin1, ξout))) ⟨n + T - (s - 1) - 1, by omega⟩ j.1 *
          (subMat (combineMat F (Rξ (eSplit.symm (ξin1, ξout)))) (s - 1 + 1) (by omega) (insert j.1 J')
            (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp j.2), hJ'_card])).permanent) =
        (∑ j ∈ J'ᶜ.attach.erase ⟨i, Finset.mem_compl.mpr (Finset.notMem_erase i I)⟩,
          combineMat F (Rξ (eSplit.symm (ξin2, ξout))) ⟨n + T - (s - 1) - 1, by omega⟩ j.1 *
          (subMat (combineMat F (Rξ (eSplit.symm (ξin2, ξout)))) (s - 1 + 1) (by omega) (insert j.1 J')
            (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp j.2), hJ'_card])).permanent) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj_ne : j.1 ≠ i := fun heq => (Finset.mem_erase.mp hj).1 (Subtype.ext heq)
      have hj_notI : j.1 ∉ I := fun hmem =>
        Finset.mem_compl.mp j.2 (Finset.mem_erase.mpr ⟨hj_ne, hmem⟩)
      have hj_notJ : j.1 ∉ J := fun hmem => hj_notI (hJ_sub hmem)
      congr 1
      · simp only [combineMat, Rξ, topToFull, eSplit, Equiv.coe_fn_symm_mk]
        have hnotT : ¬ (n + T - (s - 1) - 1 < T) := by omega
        have hnotLT : ¬ (n + T - (s - 1) - 1 - T < n - s) := by omega
        have hsub0 : n + T - (s - 1) - 1 - T - (n - s) = 0 := by omega
        simp [hnotT, hnotLT, hsub0, hj_notJ]
      · congr 1
        apply subMat_combineMat_eq_of_top_eq
        intro r; simp [Rξ, topToFull, (by omega : r.val < n - s)]
    rw [hexp ξin1] at heq1
    rw [hexp ξin2, ← hrest_eq] at heq2
    have hmul : signVal (ξin1 ⟨i, hiJ⟩) *
        (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I hI_card).permanent =
        signVal (ξin2 ⟨i, hiJ⟩) *
        (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I hI_card).permanent := by
      linarith
    have hsign_eq : signVal (ξin1 ⟨i, hiJ⟩) = signVal (ξin2 ⟨i, hiJ⟩) := mul_right_cancel₀ hI_nz hmul
    cases hb1 : ξin1 ⟨i, hiJ⟩ <;> cases hb2 : ξin2 ⟨i, hiJ⟩ <;> simp [hb1, hb2, signVal] at hsign_eq ⊢
  -- Now sum over `ξout` where `per(A[-J]) = z`
  let Pout : ({i : Fin (n + T) // i ∉ J} → Bool) → Prop := fun ξout =>
    (subMat (combineMat F (Rξ (eSplit.symm (fun _ => false, ξout)))) (s - 1) (by omega) J hJ_card).permanent = z
  have hL_le : (Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ I →
        (subMat (combineMat F (Rξ ξ)) (s - 1) (by omega) J' hJ').permanent = z).card ≤
      (Finset.univ.filter Pout).card := by
    have h1 := Fintype.card_congr (Equiv.subtypeEquiv eSplit
      (p := fun ξ : Fin (n + T) → Bool =>
        ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ I →
          (subMat (combineMat F (Rξ ξ)) (s - 1) (by omega) J' hJ').permanent = z)
      (q := fun p =>
        ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ I →
          (subMat (combineMat F (Rξ (eSplit.symm p))) (s - 1) (by omega) J' hJ').permanent = z)
      (fun ξ => by rw [eSplit.symm_apply_apply]))
    rw [Fintype.card_subtype, Fintype.card_subtype] at h1
    rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
    calc ∑ ξout : {i : Fin (n + T) // i ∉ J} → Bool,
          ∑ ξin : {i : Fin (n + T) // i ∈ J} → Bool,
            (if ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ I →
              (subMat (combineMat F (Rξ (eSplit.symm (ξin, ξout)))) (s - 1) (by omega) J' hJ').permanent = z
            then 1 else 0)
        ≤ ∑ ξout : {i : Fin (n + T) // i ∉ J} → Bool, if Pout ξout then 1 else 0 := by
          apply Finset.sum_le_sum
          intro ξout _
          rw [← Finset.card_filter]
          by_cases hP : Pout ξout
          · simp only [hP, ↓reduceIte]; exact hfiber_le ξout
          · simp only [hP, ↓reduceIte]
            apply Nat.le_zero.mpr
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro ξin _ hnp
            have hJeq := hnp J hJ_card hJ_sub
            have hsame := hJ_indep (eSplit.symm (ξin, ξout)) (eSplit.symm (fun _ => false, ξout))
              (fun j hj => by simp [eSplit, hj])
            exact hP (hsame.symm.trans hJeq)
      _ = (Finset.univ.filter Pout).card := (Finset.card_filter _ _).symm
  have hR_eq : (Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      (subMat (combineMat F (Rξ ξ)) (s - 1) (by omega) J hJ_card).permanent = z).card =
      2 ^ (s - 1) * (Finset.univ.filter Pout).card := by
    have h1 := Fintype.card_congr (Equiv.subtypeEquiv eSplit
      (p := fun ξ : Fin (n + T) → Bool =>
        (subMat (combineMat F (Rξ ξ)) (s - 1) (by omega) J hJ_card).permanent = z)
      (q := fun p => Pout p.2)
      (fun ξ => by
        dsimp only [Pout]
        have hsame := hJ_indep ξ (eSplit.symm (fun _ => false, (eSplit ξ).2))
          (fun j hj => by simp [eSplit, hj])
        rw [hsame]))
    have h2 : Fintype.card {p : ({i : Fin (n + T) // i ∈ J} → Bool) × ({i : Fin (n + T) // i ∉ J} → Bool) //
        Pout p.2} = 2 ^ (s - 1) * (Finset.univ.filter Pout).card := by
      have hcard_in : Fintype.card ({i : Fin (n + T) // i ∈ J} → Bool) = 2 ^ (s - 1) := by
        simp [hJ_card]
      rw [← hcard_in, ← Fintype.card_subtype, ← Fintype.card_prod]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨a, b⟩, hb⟩ => (a, ⟨b, hb⟩)
          invFun := fun ⟨a, ⟨b, hb⟩⟩ => ⟨(a, b), hb⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Fintype.card_subtype] at h1
    exact h1.trans h2
  rw [hR_eq, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hL_leR : ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ I →
        (subMat (combineMat F (Rξ ξ)) (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) ≤
      ((Finset.univ.filter Pout).card : ℝ) := by exact_mod_cast hL_le
  have hpow : (1 / 2 : ℝ) ^ (s - 1) * ((2 : ℝ) ^ (s - 1) * ((Finset.univ.filter Pout).card : ℝ)) =
      ((Finset.univ.filter Pout).card : ℝ) := by
    rw [← mul_assoc, ← mul_pow]; norm_num
  linarith

/-- Row-permutation invariance of `Matrix.permanent`. -/
lemma permanent_submatrix_row_perm {m : ℕ} (M : Matrix (Fin m) (Fin m) ℤ) (ρ : Equiv.Perm (Fin m)) :
    (M.submatrix ρ id).permanent = M.permanent := by
  rw [permanent_eq_sum_row, permanent_eq_sum_row]
  refine Fintype.sum_equiv (Equiv.mulRight ρ.symm) _ _ ?_
  intro σ
  refine Fintype.prod_equiv ρ _ _ ?_
  intro i
  simp [Matrix.submatrix_apply]

/-- Step 3 of Lemma 4.5: Moving a nonzero modified row `w` (supported on `firstNCols n T \ J`)
into the `(T + 1)`-th fixed row bounds the probability over `Rtop` that
`∑ i ∈ firstNCols n T \ J, w i * per(A[-(J + i)]) = 0` by `permMaxProb (n - s)`. -/
lemma modified_row_perm_prob_le {n T : ℕ} (F : FixedRows n T) (hF : LastTNonzero n T F)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (J : Finset (Fin (n + T))) (hJ_sub : J ⊆ firstNCols n T) (hJ_card : J.card = s - 1)
    (w : Fin (n + T) → ℤ) (hw_supp : ∀ j, j ∉ firstNCols n T \ J → w j = 0)
    (j₀ : Fin (n + T)) (hj₀ : j₀ ∈ firstNCols n T \ J) (hw_nz : w j₀ ≠ 0) :
    ((Finset.univ.filter fun Rtop : Fin (n - s) → Fin (n + T) → Bool =>
      ∑ i ∈ (firstNCols n T \ J).attach, w i.1 *
        (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn (insert i.1 J)
          (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp i.2).2, hJ_card]; omega)).permanent = 0).card : ℝ) /
    (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ) ≤ permMaxProb (n - s) := by
  have hdiff_card : (firstNCols n T \ J).card = n - s + 1 := by
    rw [Finset.card_sdiff_of_subset hJ_sub, card_firstNCols, hJ_card]; omega
  let remFirst := (firstNCols n T \ J).erase j₀
  have hrem_card : remFirst.card = n - s := by
    rw [Finset.card_erase_of_mem hj₀, hdiff_card]; omega
  let embRem := remFirst.orderEmbOfFin hrem_card
  have hlast_notJ : ∀ j : Fin T, (⟨n + j.val, by omega⟩ : Fin (n + T)) ∉ J := by
    intro j hmem
    have hlt := (mem_firstNCols _).mp (hJ_sub hmem)
    dsimp at hlt; omega
  let eColFun : Fin ((n - s) + (T + 1)) → Fin (n + T) := fun k =>
    if h1 : k.val < n - s then embRem ⟨k.val, h1⟩
    else if h2 : k.val = n - s then j₀
    else ⟨n + (k.val - (n - s + 1)), by omega⟩
  have heColFun_notJ : ∀ k, eColFun k ∉ J := by
    intro k; dsimp only [eColFun]
    split_ifs with h1 h2
    · exact (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase
        (Finset.orderEmbOfFin_mem remFirst hrem_card ⟨k.val, h1⟩))).2
    · exact (Finset.mem_sdiff.mp hj₀).2
    · exact hlast_notJ ⟨k.val - (n - s + 1), by omega⟩
  let eCol : Fin ((n - s) + (T + 1)) ≃ {y : Fin (n + T) // y ∉ J} :=
    Equiv.ofBijective (fun k => ⟨eColFun k, heColFun_notJ k⟩)
      ⟨fun k1 k2 h => by
         have hv : eColFun k1 = eColFun k2 := Subtype.mk.inj h
         dsimp only [eColFun] at hv
         by_cases a1 : k1.val < n - s <;> by_cases b1 : k2.val < n - s
         · simp only [a1, b1, ↓reduceDIte] at hv
           exact Fin.ext (Fin.mk.inj (embRem.injective hv))
         · simp only [a1, b1, ↓reduceDIte] at hv
           by_cases b2 : k2.val = n - s
           · simp only [b2, ↓reduceDIte] at hv
             exfalso
             have hmem := Finset.orderEmbOfFin_mem remFirst hrem_card ⟨k1.val, a1⟩
             dsimp only [remFirst] at hmem
             rw [hv] at hmem; exact Finset.notMem_erase j₀ _ hmem
           · simp only [b2, ↓reduceDIte] at hv
             exfalso
             have hlt := (mem_firstNCols _).mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase
               (Finset.orderEmbOfFin_mem remFirst hrem_card ⟨k1.val, a1⟩))).1
             have hv' := congrArg Fin.val hv; dsimp only [embRem] at hv'; omega
         · simp only [a1, b1, ↓reduceDIte] at hv
           by_cases a2 : k1.val = n - s
           · simp only [a2, ↓reduceDIte] at hv
             exfalso
             have hmem := Finset.orderEmbOfFin_mem remFirst hrem_card ⟨k2.val, b1⟩
             dsimp only [remFirst] at hmem
             rw [← hv] at hmem; exact Finset.notMem_erase j₀ _ hmem
           · simp only [a2, ↓reduceDIte] at hv
             exfalso
             have hlt := (mem_firstNCols _).mp (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase
               (Finset.orderEmbOfFin_mem remFirst hrem_card ⟨k2.val, b1⟩))).1
             have hv' := congrArg Fin.val hv; dsimp only [embRem] at hv'; omega
         · simp only [a1, b1, ↓reduceDIte] at hv
           by_cases a2 : k1.val = n - s <;> by_cases b2 : k2.val = n - s
           · exact Fin.ext (by omega)
           · simp only [a2, b2, ↓reduceDIte] at hv
             exfalso
             have hlt := (mem_firstNCols _).mp (Finset.mem_sdiff.mp hj₀).1
             have hv' := congrArg Fin.val hv; dsimp at hv'; omega
           · simp only [a2, b2, ↓reduceDIte] at hv
             exfalso
             have hlt := (mem_firstNCols _).mp (Finset.mem_sdiff.mp hj₀).1
             have hv' := congrArg Fin.val hv; dsimp at hv'; omega
           · simp only [a2, b2, ↓reduceDIte] at hv
             have hv' := congrArg Fin.val hv; dsimp at hv'; exact Fin.ext (by omega),
       fun ⟨y, hy⟩ => by
         by_cases hy0 : y = j₀
         · refine ⟨⟨n - s, by omega⟩, Subtype.ext ?_⟩
           change eColFun ⟨n - s, by omega⟩ = y
           rw [hy0]
           have h1 : ¬ (n - s < n - s) := Nat.lt_irrefl _
           simp only [eColFun, h1, ↓reduceDIte]
         · by_cases hlt : y.val < n
           · have hyR : y ∈ Set.range embRem := by
               rw [Finset.range_orderEmbOfFin]
               exact Finset.mem_erase.mpr ⟨hy0, Finset.mem_sdiff.mpr ⟨(mem_firstNCols y).mpr hlt, hy⟩⟩
             obtain ⟨k, hk⟩ := hyR
             refine ⟨⟨k.val, by omega⟩, Subtype.ext ?_⟩
             change eColFun ⟨k.val, by omega⟩ = y
             simp [eColFun, k.isLt, hk]
           · refine ⟨⟨(n - s + 1) + (y.val - n), by omega⟩, Subtype.ext ?_⟩
             change eColFun ⟨(n - s + 1) + (y.val - n), by omega⟩ = y
             have h1 : ¬ ((n - s + 1) + (y.val - n) < n - s) := by omega
             have h2 : ¬ ((n - s + 1) + (y.val - n) = n - s) := by omega
             simp only [eColFun, h1, h2, ↓reduceDIte]
             ext; dsimp; omega⟩
  -- Helper evaluations of `eCol`
  have heCol_j₀ : (eCol ⟨n - s, by omega⟩).1 = j₀ := by
    change eColFun ⟨n - s, by omega⟩ = j₀
    simp only [eColFun, lt_self_iff_false, ↓reduceDIte]
  have heCol_last : ∀ j : Fin T, (eCol ⟨(n - s) + (j.val + 1), by omega⟩).1 = ⟨n + j.val, by omega⟩ := by
    intro j
    change eColFun ⟨(n - s) + (j.val + 1), by omega⟩ = ⟨n + j.val, by omega⟩
    have h1 : ¬ ((n - s) + (j.val + 1) < n - s) := by omega
    have h2 : ¬ ((n - s) + (j.val + 1) = n - s) := by omega
    simp only [eColFun, h1, h2, ↓reduceDIte]
    ext; dsimp; omega
  -- Define `F' : FixedRows (n - s) (T + 1)`
  let F' : FixedRows (n - s) (T + 1) := fun i k =>
    if hi : i.val < T then F ⟨i.val, hi⟩ (eCol k).1
    else w (eCol k).1
  have hF' : LastTNonzero (n - s) (T + 1) F' := by
    unfold LastTNonzero at hF ⊢
    let Mlast : Matrix (Fin (T + 1)) (Fin (T + 1)) ℤ :=
      Matrix.of fun i j => F' i ⟨(n - s) + j.val, by omega⟩
    change Mlast.permanent ≠ 0
    rw [permanent_expand_last Mlast]
    have hsum_single : (∑ j : Fin (T + 1),
        Mlast (Fin.last T) j * (Mlast.submatrix Fin.castSucc j.succAbove).permanent) =
        Mlast (Fin.last T) 0 * (Mlast.submatrix Fin.castSucc (0 : Fin (T + 1)).succAbove).permanent := by
      refine Finset.sum_eq_single (0 : Fin (T + 1)) ?_ (fun h => (h (Finset.mem_univ _)).elim)
      intro j _ hj0
      have hjpos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
      have hnotT : ¬ ((Fin.last T).val < T) := by simp
      have hcol : (eCol ⟨(n - s) + j.val, by omega⟩).1 = ⟨n + (j.val - 1), by omega⟩ := by
        have hfin : (⟨(n - s) + j.val, by omega⟩ : Fin ((n - s) + (T + 1))) =
            ⟨(n - s) + ((j.val - 1) + 1), by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hfin]
        exact heCol_last ⟨j.val - 1, by omega⟩
      have hw0 : w (eCol ⟨(n - s) + j.val, by omega⟩).1 = 0 := by
        rw [hcol]
        apply hw_supp
        intro hmem
        have hlt := (mem_firstNCols _).mp (Finset.mem_sdiff.mp hmem).1
        dsimp at hlt; omega
      simp only [Mlast, Matrix.of_apply, F', hnotT, ↓reduceDIte, hw0, zero_mul]
    rw [hsum_single]
    have h0entry : Mlast (Fin.last T) 0 = w j₀ := by
      have hnotT : ¬ ((Fin.last T).val < T) := by simp
      have hfin : (⟨(n - s) + (0 : Fin (T + 1)).val, by omega⟩ : Fin ((n - s) + (T + 1))) =
          ⟨n - s, by omega⟩ := Fin.ext (by simp)
      simp only [Mlast, Matrix.of_apply, F', hnotT, ↓reduceDIte, hfin, heCol_j₀]
    have hsubmat : Mlast.submatrix Fin.castSucc (0 : Fin (T + 1)).succAbove =
        Matrix.of fun (i j : Fin T) => F i ⟨n + j.val, by omega⟩ := by
      ext i j
      simp only [Mlast, Matrix.submatrix_apply, Matrix.of_apply, F', Fin.val_castSucc, i.isLt,
        ↓reduceDIte, Fin.succAbove_zero, Fin.val_succ]
      have hfin : (⟨(n - s) + (j.val + 1), by omega⟩ : Fin ((n - s) + (T + 1))) =
          ⟨(n - s) + (j.val + 1), by omega⟩ := rfl
      rw [heCol_last j]
    rw [h0entry, hsubmat]
    exact mul_ne_zero hw_nz hF
  -- Relate `(combineMat F' R').permanent` to the linear combination over `firstNCols n T \ J`
  have hperm_eq : ∀ Rtop : Fin (n - s) → Fin (n + T) → Bool,
      (combineMat F' (fun (i : Fin (n - s)) (k : Fin ((n - s) + (T + 1))) => Rtop i (eCol k).1)).permanent =
      ∑ i ∈ (firstNCols n T \ J).attach, w i.1 *
        (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn (insert i.1 J)
          (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp i.2).2, hJ_card]; omega)).permanent := by
    intro Rtop
    let R' : RandRows (n - s) (T + 1) := fun i k => Rtop i (eCol k).1
    let m := (n - s) + T
    have hm1 : (n - s) + (T + 1) = m + 1 := by omega
    let eCast : Fin (m + 1) ≃ Fin ((n - s) + (T + 1)) := finCongr hm1.symm
    -- Row permutation moving row `T` to `Fin.last m`
    let ρ : Equiv.Perm (Fin (m + 1)) :=
      { toFun := fun i =>
          if h1 : i.val < T then i
          else if h2 : i.val < m then ⟨i.val + 1, by omega⟩
          else ⟨T, by omega⟩
        invFun := fun i =>
          if h1 : i.val < T then i
          else if h2 : i.val = T then Fin.last m
          else ⟨i.val - 1, by omega⟩
        left_inv := fun i => by
          by_cases h1 : i.val < T
          · simp [h1]
          · by_cases h2 : i.val < m
            · have ha : ¬ (i.val + 1 < T) := by omega
              have hb : ¬ (i.val + 1 = T) := by omega
              simp only [h1, h2, ↓reduceDIte, ha, hb]; ext; dsimp
            · have ha : ¬ (T < T) := Nat.lt_irrefl _
              simp only [h1, h2, ↓reduceDIte, ha]; ext; simp only [Fin.val_last]; omega
        right_inv := fun i => by
          by_cases h1 : i.val < T
          · simp [h1]
          · by_cases h2 : i.val = T
            · have ha : ¬ ((Fin.last m).val < T) := by simp [m]
              have hb : ¬ ((Fin.last m).val < m) := by simp
              simp only [h1, ↓reduceDIte]
              simp only [h2, ↓reduceDIte]
              simp only [ha, hb, ↓reduceDIte]
              exact Fin.ext (by dsimp; omega)
            · have ha : ¬ (i.val - 1 < T) := by omega
              have hb : i.val - 1 < m := by omega
              simp only [h1, h2, ↓reduceDIte, ha, hb]; ext; dsimp; omega }
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
      ((combineMat F' R').submatrix eCast eCast).submatrix ρ id
    have hM_eq : (combineMat F' R').permanent = M.permanent := by
      have h1 : ((combineMat F' R').submatrix eCast eCast).permanent = (combineMat F' R').permanent := by
        rw [permanent_eq_sum_row, permanent_eq_sum_row]
        refine Fintype.sum_equiv (Equiv.permCongr eCast) _ _ ?_
        intro σ
        refine Fintype.prod_equiv eCast _ _ ?_
        intro i; simp [Matrix.submatrix_apply]
      rw [← h1, ← permanent_submatrix_row_perm _ ρ]
    rw [hM_eq, permanent_expand_last M]
    -- The last row of `M` is `w (eCol (eCast j)).1`
    have hlast_M : ∀ j : Fin (m + 1), M (Fin.last m) j = w (eCol (eCast j)).1 := by
      intro j
      have hρlast : (ρ (Fin.last m)).val = T := by
        have ha : ¬ ((Fin.last m).val < T) := by simp [m]
        have hb : ¬ ((Fin.last m).val < m) := by simp
        simp only [ρ, Equiv.coe_fn_mk, ha, hb, ↓reduceDIte]
      have hnotT : ¬ (T < T) := Nat.lt_irrefl _
      change combineMat F' R' (eCast (ρ (Fin.last m))) (eCast j) = w (eCol (eCast j)).1
      simp only [combineMat, Matrix.of_apply, eCast, finCongr_apply, Fin.val_cast, hρlast,
        (by omega : T < T + 1), ↓reduceDIte, F', hnotT]
    -- Only columns `j` with `(eCol (eCast j)).1 ∈ firstNCols n T \ J` contribute
    have hsum_filter : (∑ j : Fin (m + 1),
        M (Fin.last m) j * (M.submatrix Fin.castSucc j.succAbove).permanent) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => (eCol (eCast j)).1 ∈ firstNCols n T \ J),
          w (eCol (eCast j)).1 * (M.submatrix Fin.castSucc j.succAbove).permanent := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      rw [hlast_M j]
      by_cases hj : (eCol (eCast j)).1 ∈ firstNCols n T \ J
      · simp [hj]
      · simp [hj, hw_supp _ hj]
    rw [hsum_filter]
    refine Finset.sum_bij (fun j hj => ⟨(eCol (eCast j)).1, (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_attach _ _
    · intro j1 _ j2 _ heq
      have h1 : eCol (eCast j1) = eCol (eCast j2) := Subtype.ext (Subtype.mk.inj heq)
      exact eCast.injective (eCol.injective h1)
    · intro ⟨y, hy⟩ _
      have hy_notJ : y ∉ J := (Finset.mem_sdiff.mp hy).2
      let j := eCast.symm (eCol.symm ⟨y, hy_notJ⟩)
      refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Subtype.ext ?_⟩
      · simp [j, hy]
      · simp [j]
    · intro j hj
      congr 1
      let y0 := (eCol (eCast j)).1
      have hy0_mem : y0 ∈ firstNCols n T \ J := (Finset.mem_filter.mp hj).2
      have hy0_notJ : y0 ∉ J := (Finset.mem_sdiff.mp hy0_mem).2
      have hcard_ins : (insert y0 J).card = s := by
        rw [Finset.card_insert_of_notMem hy0_notJ, hJ_card]; omega
      have hcast_m : n + T - s = m := by dsimp only [m]; omega
      let eSub : Fin (n + T - s) ≃ {y : Fin (n + T) // y ∉ insert y0 J} :=
        (finCongr hcast_m).trans (Equiv.ofBijective
          (fun r => ⟨(eCol (eCast (j.succAbove r))).1, by
            intro hmem
            rw [Finset.mem_insert] at hmem
            rcases hmem with heq | hJmem
            · have h1 : eCol (eCast (j.succAbove r)) = eCol (eCast j) := Subtype.ext heq
              exact Fin.succAbove_ne j r (eCast.injective (eCol.injective h1))
            · exact (eCol (eCast (j.succAbove r))).2 hJmem⟩)
          ⟨fun r1 r2 h => by
             have h1 : eCol (eCast (j.succAbove r1)) = eCol (eCast (j.succAbove r2)) :=
               Subtype.ext (Subtype.mk.inj h)
             exact Fin.succAbove_right_injective (eCast.injective (eCol.injective h1)),
           fun ⟨y, hy⟩ => by
             have hyJ : y ∉ J := fun h => hy (Finset.mem_insert_of_mem h)
             let r0 := eCast.symm (eCol.symm ⟨y, hyJ⟩)
             have hr0_ne : r0 ≠ j := fun h => by
               have : y = y0 := by
                 have := congrArg (fun x => (eCol (eCast x)).1) h
                 simpa [r0, y0] using this
               exact hy (this ▸ Finset.mem_insert_self y0 J)
             obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hr0_ne
             refine ⟨r, Subtype.ext ?_⟩
             simp [hr, r0]⟩)
      rw [subMat_permanent_eq_of_equiv _ s hsn (insert y0 J) hcard_ins eSub]
      let eM : Fin m ≃ Fin (n + T - s) := finCongr hcast_m.symm
      have hmat : M.submatrix Fin.castSucc j.succAbove =
          (Matrix.of fun (i k : Fin (n + T - s)) =>
            combineMat F (topToFull s hsn Rtop (fun _ _ => false)) ⟨i.val, by omega⟩ (eSub k).1).submatrix eM eM := by
        ext i k
        have hcol_eq : (eSub (Fin.cast hcast_m.symm k)).1 = (eCol (Fin.cast hm1.symm (j.succAbove k))).1 := by
          change (eCol (eCast (j.succAbove (finCongr hcast_m (finCongr hcast_m.symm k))))).1 = _
          simp [eCast]
        simp only [M, Matrix.submatrix_apply, Matrix.of_apply, id_eq, eM, finCongr_apply,
          Fin.val_cast]
        by_cases hi : i.val < T
        · have hρi : (ρ i.castSucc).val = i.val := by
            simp only [ρ, Equiv.coe_fn_mk, Fin.val_castSucc, hi, ↓reduceDIte]
          simp only [combineMat, Matrix.of_apply, eCast, finCongr_apply, Fin.val_cast, hρi,
            (by omega : i.val < T + 1), hi, ↓reduceDIte, F', hcol_eq]
        · have hρi : (ρ i.castSucc).val = i.val + 1 := by
            have hltm : i.val < m := i.isLt
            simp only [ρ, Equiv.coe_fn_mk, Fin.val_castSucc, hi, hltm, ↓reduceDIte]
          have hnotT1 : ¬ (i.val + 1 < T + 1) := by omega
          have hsub_lt : i.val - T < n - s := by omega
          have hsub_eq : i.val + 1 - (T + 1) = i.val - T := by omega
          simp only [combineMat, Matrix.of_apply, eCast, finCongr_apply, Fin.val_cast, hρi, hnotT1, hi, ↓reduceDIte,
            R', topToFull, hsub_lt, hsub_eq, hcol_eq]
      rw [hmat, permanent_eq_sum_row, permanent_eq_sum_row]
      refine Fintype.sum_equiv (Equiv.permCongr eM) _ _ ?_
      intro σ
      refine Fintype.prod_equiv eM _ _ ?_
      intro i; simp [Matrix.submatrix_apply]
  -- Split `Rtop` into `R'` and the unused columns `J`
  let eTop : (Fin (n - s) → Fin (n + T) → Bool) ≃
      RandRows (n - s) (T + 1) × (Fin (n - s) → {y : Fin (n + T) // y ∈ J} → Bool) :=
    { toFun := fun Rtop => (fun i k => Rtop i (eCol k).1, fun i y => Rtop i y.1)
      invFun := fun ⟨R', ex⟩ i j =>
        if hj : j ∈ J then ex i ⟨j, hj⟩ else R' i (eCol.symm ⟨j, hj⟩)
      left_inv := fun Rtop => by
        ext i j
        by_cases hj : j ∈ J
        · simp [hj]
        · simp only [hj, ↓reduceDIte]
          have := congrArg Subtype.val (eCol.apply_symm_apply ⟨j, hj⟩)
          dsimp at this; rw [this]
      right_inv := fun ⟨R', ex⟩ => by
        refine Prod.ext ?_ ?_
        · ext i k
          have hnot : (eCol k).1 ∉ J := (eCol k).2
          simp only [hnot, ↓reduceDIte, eCol.symm_apply_apply]
        · ext i ⟨y, hy⟩; simp [hy] }
  let Extra := Fin (n - s) → {y : Fin (n + T) // y ∈ J} → Bool
  have hcard_num : (Finset.univ.filter fun Rtop : Fin (n - s) → Fin (n + T) → Bool =>
      ∑ i ∈ (firstNCols n T \ J).attach, w i.1 *
        (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn (insert i.1 J)
          (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp i.2).2, hJ_card]; omega)).permanent = 0).card =
      (Finset.univ.filter fun R' : RandRows (n - s) (T + 1) => (combineMat F' R').permanent = 0).card *
        Fintype.card Extra := by
    have h1 := Fintype.card_congr (Equiv.subtypeEquiv eTop
      (p := fun Rtop => ∑ i ∈ (firstNCols n T \ J).attach, w i.1 *
        (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn (insert i.1 J)
          (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp i.2).2, hJ_card]; omega)).permanent = 0)
      (q := fun p => (combineMat F' p.1).permanent = 0)
      (fun Rtop => by rw [← hperm_eq Rtop]; rfl))
    have h2 : Fintype.card {p : RandRows (n - s) (T + 1) × Extra // (combineMat F' p.1).permanent = 0} =
        (Finset.univ.filter fun R' : RandRows (n - s) (T + 1) => (combineMat F' R').permanent = 0).card *
          Fintype.card Extra := by
      rw [← Fintype.card_subtype, ← Fintype.card_prod]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨a, b⟩, ha⟩ => (⟨a, ha⟩, b)
          invFun := fun ⟨⟨a, ha⟩, b⟩ => ⟨(a, b), ha⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [Fintype.card_subtype] at h1
    exact h1.trans h2
  have hcard_den : Fintype.card (Fin (n - s) → Fin (n + T) → Bool) =
      Fintype.card (RandRows (n - s) (T + 1)) * Fintype.card Extra := by
    rw [← Fintype.card_prod]; exact Fintype.card_congr eTop
  have hprob_eq : ((Finset.univ.filter fun Rtop : Fin (n - s) → Fin (n + T) → Bool =>
      ∑ i ∈ (firstNCols n T \ J).attach, w i.1 *
        (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn (insert i.1 J)
          (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp i.2).2, hJ_card]; omega)).permanent = 0).card : ℝ) /
      (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ) = permProb (n - s) (T + 1) F' 0 := by
    unfold permProb
    rw [hcard_num, hcard_den, Nat.cast_mul, Nat.cast_mul]
    have hex_ne : (Fintype.card Extra : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    field_simp [hex_ne]
  rw [hprob_eq]
  exact permProb_le_permMaxProb hF' 0

/-- Coefficient `per(A[-(J + i)])` for `i ∉ J` (and `0` for `i ∈ J`), depending only on `Rtop`. -/
noncomputable def coeffJ {n T : ℕ} (F : FixedRows n T) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (Rtop : Fin (n - s) → Fin (n + T) → Bool)
    (J : Finset (Fin (n + T))) (hJ_card : J.card = s - 1) (i : Fin (n + T)) : ℤ :=
  if hi : i ∉ J then
    (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn (insert i J)
      (by rw [Finset.card_insert_of_notMem hi, hJ_card]; omega)).permanent
  else 0

/-- Claim 4.7 (for `p = 1/2`):
For fixed `Rtop` and `J ⊆ firstNCols n T` of size `s - 1` such that at least `(α / 2) * (n - s + 1)`
indices `i ∈ firstNCols n T \ J` satisfy `coeffJ F hs1 hsn Rtop J hJ_card i ≠ 0`, and
`1 ≤ k`, `2 / α ≤ k`, `16 * k < n - s + 1`, we have
`ℙ_ξ[per(A[-J]) = z] ≤ 4000 * √(k / (n - s + 1)) * avg_K ℙ_{ξ₁, ξ₂}[∑_{i ∈ K} (ξ₁ i - ξ₂ i) coeffJ i = 0]`. -/
lemma claim_4_7_bound {n T : ℕ} (F : FixedRows n T) {s k : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {α : ℝ} (hα : 0 < α) (hk1 : 1 ≤ k) (hk_low : 2 / α ≤ (k : ℝ))
    (hk_high : 16 * k < n - s + 1) (z : ℤ)
    (Rtop : Fin (n - s) → Fin (n + T) → Bool)
    (J : Finset (Fin (n + T))) (hJ_sub : J ⊆ firstNCols n T) (hJ_card : J.card = s - 1)
    (hdeg : (α / 2) * ((n - s + 1 : ℕ) : ℝ) ≤
      (((firstNCols n T \ J).filter fun i => coeffJ F hs1 hsn Rtop J hJ_card i ≠ 0).card : ℝ)) :
    ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
        (s - 1) (by omega) J hJ_card).permanent = z).card : ℝ) /
      (Fintype.card (Fin (n + T) → Bool) : ℝ) ≤
    4000 * Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ)) *
      ((∑ K ∈ Finset.powersetCard k (firstNCols n T \ J),
        ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
          ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) * coeffJ F hs1 hsn Rtop J hJ_card i = 0).card : ℝ) /
          (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
        (Nat.choose (n - s + 1) k : ℝ)) := by
  let S := firstNCols n T \ J
  have hS_card : S.card = n - s + 1 := by
    rw [Finset.card_sdiff_of_subset hJ_sub, card_firstNCols, hJ_card]; omega
  set m : ℕ := n - s + 1
  let emb := S.orderEmbOfFin hS_card
  let v : Fin m → ℤ := fun j => coeffJ F hs1 hsn Rtop J hJ_card (emb j)
  let μ : Fin m → FinDist := fun j => uniformSign (v j)
  -- Apply `corollary_3_6_half` to `μ` with `γ = α / 2`
  have hgood : ∃ I : Finset (Fin m), (α / 2) * (m : ℝ) ≤ (I.card : ℝ) ∧ ∀ j ∈ I, (μ j).Q ≤ 1 / 2 := by
    let I := Finset.univ.filter fun j : Fin m => v j ≠ 0
    refine ⟨I, ?_, fun j hj => uniformSign_Q_le_half (Finset.mem_filter.mp hj).2⟩
    have hI_eq : I.card = (S.filter fun i => coeffJ F hs1 hsn Rtop J hJ_card i ≠ 0).card := by
      refine Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_
      · intro j hj
        exact Finset.mem_filter.mpr ⟨Finset.orderEmbOfFin_mem S hS_card j, (Finset.mem_filter.mp hj).2⟩
      · intro j1 _ j2 _ heq; exact emb.injective heq
      · intro i hi
        have hiS : i ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin]; exact (Finset.mem_filter.mp hi).1
        obtain ⟨j, hj⟩ := hiS
        refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hj⟩
        have hnz := (Finset.mem_filter.mp hi).2
        dsimp only [v]; rwa [hj]
    rw [hI_eq]; exact hdeg
  have hcor := corollary_3_6_half (γ := α / 2) (by linarith) hk1 (by rw [div_div_eq_mul_div]; linarith)
    hk_high μ hgood
  -- Step A: `ℙ_ξ[per(A[-J]) = z] ≤ (finsetConv Finset.univ μ).Q`
  have hmem_range : ∀ {i : Fin (n + T)}, i ∈ S → i ∈ Set.range emb := by
    intro i hi; rw [Finset.range_orderEmbOfFin]; exact hi
  let eSplit : (Fin (n + T) → Bool) ≃ (Fin m → Bool) × ({i : Fin (n + T) // i ∉ S} → Bool) :=
    { toFun := fun ξ => (fun j => ξ (emb j), fun i => ξ i.1)
      invFun := fun ⟨ξS, ξO⟩ i =>
        if hi : i ∈ S then ξS (Classical.choose (hmem_range hi))
        else ξO ⟨i, hi⟩
      left_inv := fun ξ => by
        ext i
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceDIte]
          exact congrArg ξ (Classical.choose_spec (hmem_range hi))
        · simp [hi]
      right_inv := fun ⟨ξS, ξO⟩ => by
        refine Prod.ext ?_ ?_
        · ext j
          have hj : emb j ∈ S := Finset.orderEmbOfFin_mem S hS_card j
          simp only [hj, ↓reduceDIte]
          exact congrArg ξS (emb.injective (Classical.choose_spec (hmem_range hj)))
        · ext ⟨i, hi⟩; simp [hi] }
  have hperm_split : ∀ ξ : Fin (n + T) → Bool,
      (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
        (s - 1) (by omega) J hJ_card).permanent =
      (∑ j : Fin m, signVal (ξ (emb j)) * v j) +
      (∑ i ∈ Jᶜ \ S, signVal (ξ i) * coeffJ F hs1 hsn Rtop J hJ_card i) := by
    intro ξ
    rw [subMat_permanent_expand _ (by omega : s - 1 < n) J hJ_card]
    have hsum_Jc : (∑ i ∈ Jᶜ.attach,
        combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))
          ⟨n + T - (s - 1) - 1, by omega⟩ i.1 *
        (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
          (s - 1 + 1) (by omega) (insert i.1 J)
          (by rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp i.2), hJ_card])).permanent) =
        ∑ i ∈ Jᶜ, signVal (ξ i) * coeffJ F hs1 hsn Rtop J hJ_card i := by
      refine Finset.sum_bij (fun i _ => i.1) (fun i _ => i.2) (fun _ _ _ _ h => Subtype.ext h)
        (fun i hi => ⟨⟨i, hi⟩, Finset.mem_attach _ _, rfl⟩) ?_
      intro i _
      have hi_notJ : i.1 ∉ J := Finset.mem_compl.mp i.2
      congr 1
      · simp only [combineMat, Matrix.of_apply, topToFull]
        have hnotT : ¬ (n + T - (s - 1) - 1 < T) := by omega
        have hnotLT : ¬ (n + T - (s - 1) - 1 - T < n - s) := by omega
        have hsub0 : n + T - (s - 1) - 1 - T - (n - s) = 0 := by omega
        simp [hnotT, hnotLT, hsub0]
      · simp only [coeffJ, hi_notJ]
        rw [subMat_permanent_congr_s _ (by omega) hsn (by omega) _
          (by rw [Finset.card_insert_of_notMem hi_notJ, hJ_card]; omega) rfl]
        congr 1
        apply subMat_combineMat_eq_of_top_eq
        intro r; simp [topToFull, r.isLt]
    rw [hsum_Jc]
    have hS_sub_Jc : S ⊆ Jᶜ := fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp hi).2
    rw [← Finset.sum_sdiff hS_sub_Jc, add_comm]
    congr 1
    symm
    refine Finset.sum_bij (fun j _ => emb j) (fun j _ => Finset.orderEmbOfFin_mem S hS_card j)
      (fun _ _ _ _ h => emb.injective h)
      (fun i hi => by
        obtain ⟨j, hj⟩ := hmem_range hi
        exact ⟨j, Finset.mem_univ _, hj⟩)
      (fun j _ => rfl)
  have hQ_bound : ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
      (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
        (s - 1) (by omega) J hJ_card).permanent = z).card : ℝ) /
      (Fintype.card (Fin (n + T) → Bool) : ℝ) ≤ (finsetConv Finset.univ μ).Q := by
    have hcard_eq : (Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
        (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
          (s - 1) (by omega) J hJ_card).permanent = z).card =
        ∑ ξO : {i : Fin (n + T) // i ∉ S} → Bool,
          (Finset.univ.filter fun ξS : Fin m → Bool =>
            ∑ j : Fin m, signVal (ξS j) * v j =
              z - ∑ i ∈ Jᶜ \ S, signVal (eSplit.symm (fun _ => false, ξO) i) *
                coeffJ F hs1 hsn Rtop J hJ_card i).card := by
      have h1 := Fintype.card_congr (Equiv.subtypeEquiv eSplit
        (p := fun ξ => (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
          (s - 1) (by omega) J hJ_card).permanent = z)
        (q := fun p => ∑ j : Fin m, signVal (p.1 j) * v j =
          z - ∑ i ∈ Jᶜ \ S, signVal (eSplit.symm (fun _ => false, p.2) i) *
            coeffJ F hs1 hsn Rtop J hJ_card i)
        (fun ξ => by
          rw [hperm_split ξ]
          have hO_eq : ∑ i ∈ Jᶜ \ S, signVal (ξ i) * coeffJ F hs1 hsn Rtop J hJ_card i =
              ∑ i ∈ Jᶜ \ S, signVal (eSplit.symm (fun _ => false, (eSplit ξ).2) i) *
                coeffJ F hs1 hsn Rtop J hJ_card i := by
            apply Finset.sum_congr rfl
            intro i hi
            have hi_notS : i ∉ S := (Finset.mem_sdiff.mp hi).2
            simp [eSplit, hi_notS]
          rw [hO_eq]; exact eq_sub_iff_add_eq.symm))
      rw [Fintype.card_subtype, Fintype.card_subtype] at h1
      rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro ξO _
      exact (Finset.card_filter _ _).symm
    have hden : Fintype.card (Fin (n + T) → Bool) =
        Fintype.card (Fin m → Bool) * Fintype.card ({i : Fin (n + T) // i ∉ S} → Bool) := by
      rw [← Fintype.card_prod]; exact Fintype.card_congr eSplit
    rw [hcard_eq, hden, Nat.cast_sum, Nat.cast_mul]
    have hm_pos : (0 : ℝ) < Fintype.card (Fin m → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    have ho_pos : (0 : ℝ) < Fintype.card ({i : Fin (n + T) // i ∉ S} → Bool) := Nat.cast_pos.mpr Fintype.card_pos
    rw [div_le_iff₀ (mul_pos hm_pos ho_pos)]
    calc ∑ ξO : {i : Fin (n + T) // i ∉ S} → Bool,
          ((Finset.univ.filter fun ξS : Fin m → Bool =>
            ∑ j : Fin m, signVal (ξS j) * v j =
              z - ∑ i ∈ Jᶜ \ S, signVal (eSplit.symm (fun _ => false, ξO) i) *
                coeffJ F hs1 hsn Rtop J hJ_card i).card : ℝ)
        ≤ ∑ _ξO : {i : Fin (n + T) // i ∉ S} → Bool,
            (finsetConv Finset.univ μ).Q * (Fintype.card (Fin m → Bool) : ℝ) := by
          apply Finset.sum_le_sum
          intro ξO _
          rw [← div_le_iff₀ hm_pos, prob_rademacher_sum_eq_finsetConv_w]
          exact w_le_Q _ _
      _ = (finsetConv Finset.univ μ).Q *
            ((Fintype.card (Fin m → Bool) : ℝ) * (Fintype.card ({i : Fin (n + T) // i ∉ S} → Bool) : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  -- Step B: `avgThinnedZero k μ` equals the RHS average over `K ∈ powersetCard k S`
  have havg_eq : avgThinnedZero k μ =
      (∑ K ∈ Finset.powersetCard k S,
        ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
          ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) * coeffJ F hs1 hsn Rtop J hJ_card i = 0).card : ℝ) /
          (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
        (Nat.choose m k : ℝ) := by
    unfold avgThinnedZero
    congr 1
    refine Finset.sum_bij (fun K _ => K.image emb) ?_ ?_ ?_ ?_
    · intro K hK
      have hKc := (Finset.mem_powersetCard.mp hK).2
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.orderEmbOfFin_mem S hS_card j
      · rw [Finset.card_image_of_injective K emb.injective, hKc]
    · intro K1 _ K2 _ heq
      ext j
      constructor
      · intro hj
        have : emb j ∈ K2.image emb := heq ▸ Finset.mem_image_of_mem emb hj
        obtain ⟨j', hj', hjj⟩ := Finset.mem_image.mp this
        exact emb.injective hjj ▸ hj'
      · intro hj
        have : emb j ∈ K1.image emb := heq.symm ▸ Finset.mem_image_of_mem emb hj
        obtain ⟨j', hj', hjj⟩ := Finset.mem_image.mp this
        exact emb.injective hjj ▸ hj'
    · intro K' hK'
      have hK'sub := (Finset.mem_powersetCard.mp hK').1
      have hK'card := (Finset.mem_powersetCard.mp hK').2
      let K := Finset.univ.filter fun j : Fin m => emb j ∈ K'
      have himg : K.image emb = K' := by
        ext x
        simp only [K, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨j, hj, rfl⟩; exact hj
        · intro hx
          obtain ⟨j, hj⟩ := hmem_range (hK'sub hx)
          exact ⟨j, hj.symm ▸ hx, hj⟩
      refine ⟨K, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, himg⟩
      have h1 := Finset.card_image_of_injective K emb.injective
      rw [himg, hK'card] at h1; exact h1.symm
    · intro K _
      rw [← prob_rademacher_diff_eq_symm_w_zero K v]
      let ePair : ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) ≃
          ((Fin m → Bool) × (Fin m → Bool)) ×
          (({i : Fin (n + T) // i ∉ S} → Bool) × ({i : Fin (n + T) // i ∉ S} → Bool)) :=
        { toFun := fun ⟨ξ1, ξ2⟩ => (((eSplit ξ1).1, (eSplit ξ2).1), ((eSplit ξ1).2, (eSplit ξ2).2))
          invFun := fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => (eSplit.symm (a1, b1), eSplit.symm (a2, b2))
          left_inv := fun ⟨ξ1, ξ2⟩ => by simp
          right_inv := fun ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩ => by simp }
      let Extra2 := ({i : Fin (n + T) // i ∉ S} → Bool) × ({i : Fin (n + T) // i ∉ S} → Bool)
      have hnum : (Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
          ∑ i ∈ K.image emb, (signVal (p.1 i) - signVal (p.2 i)) * coeffJ F hs1 hsn Rtop J hJ_card i = 0).card =
          (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
            ∑ j ∈ K, (signVal (p.1 j) - signVal (p.2 j)) * v j = 0).card * Fintype.card Extra2 := by
        have h1 := Fintype.card_congr (Equiv.subtypeEquiv ePair
          (p := fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
            ∑ i ∈ K.image emb, (signVal (p.1 i) - signVal (p.2 i)) * coeffJ F hs1 hsn Rtop J hJ_card i = 0)
          (q := fun q => ∑ j ∈ K, (signVal (q.1.1 j) - signVal (q.1.2 j)) * v j = 0)
          (fun p => by rw [Finset.sum_image (fun _ _ _ _ h => emb.injective h)]; rfl))
        have h2 : Fintype.card {q : ((Fin m → Bool) × (Fin m → Bool)) × Extra2 //
            ∑ j ∈ K, (signVal (q.1.1 j) - signVal (q.1.2 j)) * v j = 0} =
            (Finset.univ.filter fun p : (Fin m → Bool) × (Fin m → Bool) =>
              ∑ j ∈ K, (signVal (p.1 j) - signVal (p.2 j)) * v j = 0).card * Fintype.card Extra2 := by
          rw [← Fintype.card_subtype, ← Fintype.card_prod]
          exact Fintype.card_congr
            { toFun := fun ⟨⟨a, b⟩, ha⟩ => (⟨a, ha⟩, b)
              invFun := fun ⟨⟨a, ha⟩, b⟩ => ⟨(a, b), ha⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [Fintype.card_subtype] at h1
        exact h1.trans h2
      have hden : Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) =
          Fintype.card ((Fin m → Bool) × (Fin m → Bool)) * Fintype.card Extra2 := by
        rw [← Fintype.card_prod]; exact Fintype.card_congr ePair
      rw [hnum, hden, Nat.cast_mul, Nat.cast_mul]
      have hex_ne : (Fintype.card Extra2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp [hex_ne]
  rw [← havg_eq]
  exact le_trans hQ_bound hcor

/-! ### Stage 3B: Lemma 4.5, Theorem 2.2, and Exponential Anticoncentration -/

/-- Binomial identity `s * C(n, s) = (n - s + 1) * C(n, s - 1)` for `1 ≤ s ≤ n`. -/
lemma mul_choose_eq_sub_mul_choose {n s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) :
    s * Nat.choose n s = (n - s + 1) * Nat.choose n (s - 1) := by
  have h := Nat.choose_succ_right_eq n (s - 1)
  have hs_eq : s - 1 + 1 = s := by omega
  have hsub_eq : n - (s - 1) = n - s + 1 := by omega
  rw [hs_eq, hsub_eq] at h
  linarith

/-- Helper for Step 1 of Lemma 4.5: given `Rtop` satisfying `eventE F s hsn 0 α` and the dense
bipartite family `ℋ` from `lemma_4_6`, any `ξ` failing `eventE F (s-1) _ z (α / (4 * s))`
has at least `|ℋ| / 2` pairs `(I, J) ∈ ℋ` where `I` is not parental. -/
lemma not_parental_card_ge_half {n T : ℕ} (F : FixedRows n T) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (z : ℤ) {α : ℝ} (hα : 0 < α)
    (Rtop : Fin (n - s) → Fin (n + T) → Bool)
    (ℋ : Finset (Finset (Fin (n + T)) × Finset (Fin (n + T))))
    (hℋ_mem : ∀ p ∈ ℋ, p.1 ⊆ firstNCols n T ∧ p.1.card = s ∧ p.2 ⊆ p.1 ∧ p.2.card = s - 1)
    (hℋ_card : (α / 2) * (s : ℝ) * (Nat.choose n s : ℝ) ≤ (ℋ.card : ℝ))
    (ξ : Fin (n + T) → Bool)
    (hbad : ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
        (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))) :
    (ℋ.card : ℝ) / 2 ≤
      ((ℋ.filter fun p =>
        ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
          (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
            (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) := by
  let Rξ := topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)
  let badJ := (Finset.powersetCard (s - 1) (firstNCols n T)).attach.filter fun J' =>
    (subMat (combineMat F Rξ) (s - 1) (by omega) J'.1 (Finset.mem_powersetCard.mp J'.2).2).permanent ≠ z
  have hbadJ_le : (badJ.card : ℝ) ≤ (α / (4 * (s : ℝ))) * (Nat.choose n (s - 1) : ℝ) := by
    unfold eventE at hbad; push Not at hbad; exact hbad
  let parH := ℋ.filter fun p =>
    ∃ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 ∧
      (subMat (combineMat F Rξ) (s - 1) (by omega) J' hJ').permanent ≠ z
  let notParH := ℋ.filter fun p =>
    ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
      (subMat (combineMat F Rξ) (s - 1) (by omega) J' hJ').permanent = z
  have hsplit : parH.card + notParH.card = ℋ.card := by
    have h := Finset.card_filter_add_card_filter_not (s := ℋ)
      (p := fun p => ∃ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 ∧
        (subMat (combineMat F Rξ) (s - 1) (by omega) J' hJ').permanent ≠ z)
    have hnotPar_eq : notParH = ℋ.filter (fun p => ¬ ∃ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 ∧
        (subMat (combineMat F Rξ) (s - 1) (by omega) J' hJ').permanent ≠ z) := by
      ext p; simp only [notParH, Finset.mem_filter, not_exists, not_and, not_not]
    rw [hnotPar_eq]; exact h
  -- Bound `parH.card ≤ s * (n - s + 1) * badJ.card`
  have hpar_le : parH.card ≤ s * (n - s + 1) * badJ.card := by
    have hsub_bi : parH ⊆ badJ.biUnion fun J' => ℋ.filter fun p => J'.1 ⊆ p.1 := by
      intro p hp
      obtain ⟨hpH, J', hJ'c, hJ'sub, hJ'nz⟩ := Finset.mem_filter.mp hp
      have hJ'U : J' ⊆ firstNCols n T := hJ'sub.trans (hℋ_mem p hpH).1
      have hJ'mem : J' ∈ Finset.powersetCard (s - 1) (firstNCols n T) :=
        Finset.mem_powersetCard.mpr ⟨hJ'U, hJ'c⟩
      refine Finset.mem_biUnion.mpr ⟨⟨J', hJ'mem⟩, ?_, Finset.mem_filter.mpr ⟨hpH, hJ'sub⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hJ'nz⟩
    calc parH.card
        ≤ (badJ.biUnion fun J' => ℋ.filter fun p => J'.1 ⊆ p.1).card := Finset.card_le_card hsub_bi
      _ ≤ ∑ J' ∈ badJ, (ℋ.filter fun p => J'.1 ⊆ p.1).card := Finset.card_biUnion_le
      _ ≤ ∑ _J' ∈ badJ, s * (n - s + 1) := by
          apply Finset.sum_le_sum
          intro J' _
          have hJ'subU : J'.1 ⊆ firstNCols n T := (Finset.mem_powersetCard.mp J'.2).1
          have hJ'card : J'.1.card = s - 1 := (Finset.mem_powersetCard.mp J'.2).2
          let supI := (firstNCols n T \ J'.1).image (fun x => insert x J'.1)
          have hsupI_card : supI.card ≤ n - s + 1 := by
            calc supI.card ≤ (firstNCols n T \ J'.1).card := Finset.card_image_le
              _ = n - s + 1 := by rw [Finset.card_sdiff_of_subset hJ'subU, card_firstNCols, hJ'card]; omega
          have hsub_fib : (ℋ.filter fun p => J'.1 ⊆ p.1) ⊆
              supI.biUnion fun I => (Finset.powersetCard (s - 1) I).image (fun J => (I, J)) := by
            intro p hp
            obtain ⟨hpH, hJ'p1⟩ := Finset.mem_filter.mp hp
            obtain ⟨hp1U, hp1c, hp21, hp2c⟩ := hℋ_mem p hpH
            have hdiff_card : (p.1 \ J'.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hJ'p1, hp1c, hJ'card]; omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff_card
            have hx_mem : x ∈ p.1 \ J'.1 := hx ▸ Finset.mem_singleton_self x
            have hx_U : x ∈ firstNCols n T \ J'.1 :=
              Finset.mem_sdiff.mpr ⟨hp1U (Finset.mem_sdiff.mp hx_mem).1, (Finset.mem_sdiff.mp hx_mem).2⟩
            have hp1_eq : insert x J'.1 = p.1 := by
              ext y; constructor
              · intro hy
                rcases Finset.mem_insert.mp hy with rfl | hyJ
                · exact (Finset.mem_sdiff.mp hx_mem).1
                · exact hJ'p1 hyJ
              · intro hyp
                by_cases hyJ : y ∈ J'.1
                · exact Finset.mem_insert_of_mem hyJ
                · have : y ∈ p.1 \ J'.1 := Finset.mem_sdiff.mpr ⟨hyp, hyJ⟩
                  rw [hx, Finset.mem_singleton] at this
                  exact this ▸ Finset.mem_insert_self x J'.1
            refine Finset.mem_biUnion.mpr ⟨p.1, ?_, ?_⟩
            · exact Finset.mem_image.mpr ⟨x, hx_U, hp1_eq⟩
            · exact Finset.mem_image.mpr ⟨p.2, Finset.mem_powersetCard.mpr ⟨hp21, hp2c⟩, rfl⟩
          calc (ℋ.filter fun p => J'.1 ⊆ p.1).card
              ≤ (supI.biUnion fun I => (Finset.powersetCard (s - 1) I).image (fun J => (I, J))).card :=
                Finset.card_le_card hsub_fib
            _ ≤ ∑ I ∈ supI, ((Finset.powersetCard (s - 1) I).image (fun J => (I, J))).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ _I ∈ supI, s := by
                apply Finset.sum_le_sum
                intro I hI
                obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hI
                have hIc : (insert x J'.1).card = s := by
                  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hx).2, hJ'card]; omega
                calc ((Finset.powersetCard (s - 1) (insert x J'.1)).image (fun J => (insert x J'.1, J))).card
                    ≤ (Finset.powersetCard (s - 1) (insert x J'.1)).card := Finset.card_image_le
                  _ = Nat.choose s (s - 1) := by rw [Finset.card_powersetCard, hIc]
                  _ = s := by
                      have hsm1 : s - 1 ≤ s := Nat.sub_le s 1
                      rw [← Nat.choose_symm hsm1]
                      have : s - (s - 1) = 1 := by omega
                      rw [this, Nat.choose_one_right]
            _ = supI.card * s := by simp
            _ ≤ (n - s + 1) * s := Nat.mul_le_mul_right s hsupI_card
            _ = s * (n - s + 1) := Nat.mul_comm _ _
      _ = badJ.card * (s * (n - s + 1)) := by simp
      _ = s * (n - s + 1) * badJ.card := Nat.mul_comm _ _
  have hpar_leR : (parH.card : ℝ) ≤ (ℋ.card : ℝ) / 2 := by
    have hbinom : ((s : ℝ) * (Nat.choose n s : ℝ)) =
        ((n - s + 1 : ℕ) : ℝ) * (Nat.choose n (s - 1) : ℝ) := by
      exact_mod_cast mul_choose_eq_sub_mul_choose hs1 hsn
    have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : (parH.card : ℝ) ≤ (s : ℝ) * ((n - s + 1 : ℕ) : ℝ) * (badJ.card : ℝ) := by
      exact_mod_cast hpar_le
    have h2 : (s : ℝ) * ((n - s + 1 : ℕ) : ℝ) * (badJ.card : ℝ) ≤
        (s : ℝ) * ((n - s + 1 : ℕ) : ℝ) * ((α / (4 * (s : ℝ))) * (Nat.choose n (s - 1) : ℝ)) :=
      mul_le_mul_of_nonneg_left hbadJ_le (by positivity)
    have h3 : (s : ℝ) * ((n - s + 1 : ℕ) : ℝ) * ((α / (4 * (s : ℝ))) * (Nat.choose n (s - 1) : ℝ)) =
        (α / 4) * ((s : ℝ) * (Nat.choose n s : ℝ)) := by
      rw [hbinom]; field_simp [hs_pos.ne']
    linarith
  have hsplitR : (parH.card : ℝ) + (notParH.card : ℝ) = (ℋ.card : ℝ) := by exact_mod_cast hsplit
  linarith

/-- Conditional bound (Eq. 4.3 trivial corollary) for Lemma 4.5:
for fixed `Rtop` satisfying `eventE F s hsn 0 α`,
`ℙ_ξ[¬ eventE (s-1) z (α / (4 * s))] ≤ 2 * (1 / 2)^(s - 1)`. -/
lemma lemma_4_5_cond_trivial {n T : ℕ} (F : FixedRows n T) {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (z : ℤ) {α : ℝ} (hα : 0 < α)
    (Rtop : Fin (n - s) → Fin (n + T) → Bool)
    (hE : eventE F s hsn 0 α (topToFull s hsn Rtop (fun _ _ => false))) :
    ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
        ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
            (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) /
      (Fintype.card (Fin (n + T) → Bool) : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (s - 1) := by
  let ℱ := (Finset.powersetCard s (firstNCols n T)).filter fun I =>
    ∃ hIc : I.card = s, (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I hIc).permanent ≠ 0
  have hℱ_sub : ℱ ⊆ Finset.powersetCard s (firstNCols n T) := Finset.filter_subset _ _
  have hℱ_card : α * (Nat.choose n s : ℝ) ≤ (ℱ.card : ℝ) := by
    unfold eventE at hE
    have hcard_eq : ℱ.card = ((Finset.powersetCard s (firstNCols n T)).attach.filter fun I =>
        (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I.1
          (Finset.mem_powersetCard.mp I.2).2).permanent ≠ 0).card := by
      refine Finset.card_bij (fun I hI => ⟨I, hℱ_sub hI⟩) ?_ ?_ ?_
      · intro I hI
        obtain ⟨_, hIc, hnz⟩ := Finset.mem_filter.mp hI
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hnz⟩
      · intro I1 _ I2 _ heq; exact Subtype.mk.inj heq
      · intro I hI
        have hnz := (Finset.mem_filter.mp hI).2
        exact ⟨I.1, Finset.mem_filter.mpr ⟨I.2, (Finset.mem_powersetCard.mp I.2).2, hnz⟩, rfl⟩
    rw [hcard_eq]; exact le_of_lt hE
  obtain ⟨ℋ, hℋ_mem, hℋ_card, _⟩ := lemma_4_6 (card_firstNCols n T) hs1 hsn hα ℱ hℱ_sub hℱ_card
  have hℋ_pos : (0 : ℝ) < (ℋ.card : ℝ) := by
    have h1 : (0 : ℝ) < (α / 2) * (s : ℝ) * (Nat.choose n s : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hc_pos : (0 : ℝ) < (Nat.choose n s : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hsn)
      positivity
    linarith
  have hℋ_mem' : ∀ p ∈ ℋ, p.1 ⊆ firstNCols n T ∧ p.1.card = s ∧ p.2 ⊆ p.1 ∧ p.2.card = s - 1 := by
    intro p hp
    obtain ⟨hp1, hp21, hp2c⟩ := hℋ_mem p hp
    have hp1' := Finset.mem_powersetCard.mp (hℱ_sub hp1)
    exact ⟨hp1'.1, hp1'.2, hp21, hp2c⟩
  let badΞ := Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
    ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
        (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))
  have htot_pos : (0 : ℝ) < Fintype.card (Fin (n + T) → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  have hdouble : ((ℋ.card : ℝ) / 2) * (badΞ.card : ℝ) ≤
      ∑ p ∈ ℋ, ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
        ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
          (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
            (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) := by
    calc ((ℋ.card : ℝ) / 2) * (badΞ.card : ℝ)
        = ∑ _ξ ∈ badΞ, ((ℋ.card : ℝ) / 2) := by simp [mul_comm]
      _ ≤ ∑ ξ ∈ badΞ, ((ℋ.filter fun p =>
            ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
              (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) := by
          apply Finset.sum_le_sum
          intro ξ hξ
          exact not_parental_card_ge_half F hs1 hsn z hα Rtop ℋ hℋ_mem' hℋ_card ξ
            (Finset.mem_filter.mp hξ).2
      _ ≤ ∑ ξ : Fin (n + T) → Bool, ((ℋ.filter fun p =>
            ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
              (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
      _ = ∑ p ∈ ℋ, ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
            ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
              (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) := by
          simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
          exact Finset.sum_comm
  have hsum_le : ∑ p ∈ ℋ, ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
        ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
          (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
            (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) ≤
      (ℋ.card : ℝ) * ((1 / 2 : ℝ) ^ (s - 1) * (Fintype.card (Fin (n + T) → Bool) : ℝ)) := by
    calc ∑ p ∈ ℋ, ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
            ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
              (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                (s - 1) (by omega) J' hJ').permanent = z).card : ℝ)
        ≤ ∑ _p ∈ ℋ, ((1 / 2 : ℝ) ^ (s - 1) * (Fintype.card (Fin (n + T) → Bool) : ℝ)) := by
          apply Finset.sum_le_sum
          intro p hp
          obtain ⟨hp1F, hp21, hp2c⟩ := hℋ_mem p hp
          obtain ⟨_, hp1c, hp1nz⟩ := Finset.mem_filter.mp hp1F
          have hnp := not_parental_prob_le F hs1 hsn z Rtop p.1 p.2 hp1c hp21 hp2c hp1nz
          have hle_tot : ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
              (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                (s - 1) (by omega) p.2 hp2c).permanent = z).card : ℝ) ≤
              (Fintype.card (Fin (n + T) → Bool) : ℝ) := by
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
          exact hnp.trans (mul_le_mul_of_nonneg_left hle_tot (by positivity))
      _ = (ℋ.card : ℝ) * ((1 / 2 : ℝ) ^ (s - 1) * (Fintype.card (Fin (n + T) → Bool) : ℝ)) := by
          simp
  rw [div_le_iff₀ htot_pos]
  nlinarith

/-- Conditional bound (Steps 1–2) for Lemma 4.5 when `k` satisfies the Claim 4.7 hypotheses. -/
lemma lemma_4_5_cond_k {n T : ℕ} (F : FixedRows n T) {s k : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    {α : ℝ} (hα : 0 < α) (hk1 : 1 ≤ k) (hk_low : 2 / α ≤ (k : ℝ))
    (hk_high : 16 * k < n - s + 1) (z : ℤ)
    (Rtop : Fin (n - s) → Fin (n + T) → Bool)
    (hE : eventE F s hsn 0 α (topToFull s hsn Rtop (fun _ _ => false))) :
    ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
        ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
            (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) /
      (Fintype.card (Fin (n + T) → Bool) : ℝ) ≤
    (16000 / α) * (1 / 2 : ℝ) ^ (s - 1) * Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ)) *
      ((∑ J ∈ (Finset.powersetCard (s - 1) (firstNCols n T)).attach,
        (∑ K ∈ Finset.powersetCard k (firstNCols n T \ J.1),
          ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
            ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
              coeffJ F hs1 hsn Rtop J.1 (Finset.mem_powersetCard.mp J.2).2 i = 0).card : ℝ) /
            (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
          (Nat.choose (n - s + 1) k : ℝ)) /
        (Nat.choose n (s - 1) : ℝ)) := by
  let ℱ := (Finset.powersetCard s (firstNCols n T)).filter fun I =>
    ∃ hIc : I.card = s, (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I hIc).permanent ≠ 0
  have hℱ_sub : ℱ ⊆ Finset.powersetCard s (firstNCols n T) := Finset.filter_subset _ _
  have hℱ_card : α * (Nat.choose n s : ℝ) ≤ (ℱ.card : ℝ) := by
    unfold eventE at hE
    have hcard_eq : ℱ.card = ((Finset.powersetCard s (firstNCols n T)).attach.filter fun I =>
        (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn I.1
          (Finset.mem_powersetCard.mp I.2).2).permanent ≠ 0).card := by
      refine Finset.card_bij (fun I hI => ⟨I, hℱ_sub hI⟩) ?_ ?_ ?_
      · intro I hI
        obtain ⟨_, hIc, hnz⟩ := Finset.mem_filter.mp hI
        exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hnz⟩
      · intro I1 _ I2 _ heq; exact Subtype.mk.inj heq
      · intro I hI
        have hnz := (Finset.mem_filter.mp hI).2
        exact ⟨I.1, Finset.mem_filter.mpr ⟨I.2, (Finset.mem_powersetCard.mp I.2).2, hnz⟩, rfl⟩
    rw [hcard_eq]; exact le_of_lt hE
  obtain ⟨ℋ, hℋ_mem, hℋ_card, hℋ_deg⟩ := lemma_4_6 (card_firstNCols n T) hs1 hsn hα ℱ hℱ_sub hℱ_card
  have hℋ_mem' : ∀ p ∈ ℋ, p.1 ⊆ firstNCols n T ∧ p.1.card = s ∧ p.2 ⊆ p.1 ∧ p.2.card = s - 1 := by
    intro p hp
    obtain ⟨hp1, hp21, hp2c⟩ := hℋ_mem p hp
    have hp1' := Finset.mem_powersetCard.mp (hℱ_sub hp1)
    exact ⟨hp1'.1, hp1'.2, hp21, hp2c⟩
  let badΞ := Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
    ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
        (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))
  have htot_pos : (0 : ℝ) < Fintype.card (Fin (n + T) → Bool) := Nat.cast_pos.mpr Fintype.card_pos
  -- Step A: `((α / 4) * s * C(n, s)) * ℙ_ξ[badΞ] ≤ ∑ p ∈ ℋ, (1/2)^(s-1) * ℙ_ξ[per(A[-p.2]) = z]`
  have hstepA : (α / 4) * (s : ℝ) * (Nat.choose n s : ℝ) *
      ((badΞ.card : ℝ) / (Fintype.card (Fin (n + T) → Bool) : ℝ)) ≤
      ∑ p ∈ ℋ, (1 / 2 : ℝ) ^ (s - 1) *
        (((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
          ∃ hpc : p.2.card = s - 1,
            (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
              (s - 1) (by omega) p.2 hpc).permanent = z).card : ℝ) /
          (Fintype.card (Fin (n + T) → Bool) : ℝ)) := by
    have hdouble : ((α / 4) * (s : ℝ) * (Nat.choose n s : ℝ)) * (badΞ.card : ℝ) ≤
        ∑ p ∈ ℋ, ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
          ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
            (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
              (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) := by
      calc ((α / 4) * (s : ℝ) * (Nat.choose n s : ℝ)) * (badΞ.card : ℝ)
          ≤ ((ℋ.card : ℝ) / 2) * (badΞ.card : ℝ) := by
            apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
            linarith
        _ = ∑ _ξ ∈ badΞ, ((ℋ.card : ℝ) / 2) := by simp [mul_comm]
        _ ≤ ∑ ξ ∈ badΞ, ((ℋ.filter fun p =>
              ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
                (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                  (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) := by
            apply Finset.sum_le_sum
            intro ξ hξ
            exact not_parental_card_ge_half F hs1 hsn z hα Rtop ℋ hℋ_mem' hℋ_card ξ
              (Finset.mem_filter.mp hξ).2
        _ ≤ ∑ ξ : Fin (n + T) → Bool, ((ℋ.filter fun p =>
              ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
                (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                  (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.cast_nonneg _)
        _ = ∑ p ∈ ℋ, ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
              ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
                (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                  (s - 1) (by omega) J' hJ').permanent = z).card : ℝ) := by
            simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
            exact Finset.sum_comm
    have hdiv : ((α / 4) * (s : ℝ) * (Nat.choose n s : ℝ)) * (badΞ.card : ℝ) /
        (Fintype.card (Fin (n + T) → Bool) : ℝ) ≤
        (∑ p ∈ ℋ, ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
          ∀ (J' : Finset (Fin (n + T))) (hJ' : J'.card = s - 1), J' ⊆ p.1 →
            (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
              (s - 1) (by omega) J' hJ').permanent = z).card : ℝ)) /
        (Fintype.card (Fin (n + T) → Bool) : ℝ) :=
      div_le_div_of_nonneg_right hdouble htot_pos.le
    rw [mul_div_assoc, Finset.sum_div] at hdiv
    refine hdiv.trans (Finset.sum_le_sum fun p hp => ?_)
    obtain ⟨hp1F, hp21, hp2c⟩ := hℋ_mem p hp
    obtain ⟨_, hp1c, hp1nz⟩ := Finset.mem_filter.mp hp1F
    have hnp := not_parental_prob_le F hs1 hsn z Rtop p.1 p.2 hp1c hp21 hp2c hp1nz
    have hfilt_eq : (Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
        (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
          (s - 1) (by omega) p.2 hp2c).permanent = z) =
        (Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
        ∃ hpc : p.2.card = s - 1,
          (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
            (s - 1) (by omega) p.2 hpc).permanent = z) := by
      ext ξ; simp [hp2c]
    rw [← hfilt_eq]
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hnp htot_pos.le
  -- Define `avgK J` for `J ∈ (powersetCard (s - 1) (firstNCols n T)).attach`
  let avgK (J : {x // x ∈ Finset.powersetCard (s - 1) (firstNCols n T)}) : ℝ :=
    (∑ K ∈ Finset.powersetCard k (firstNCols n T \ J.1),
      ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
        ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
          coeffJ F hs1 hsn Rtop J.1 (Finset.mem_powersetCard.mp J.2).2 i = 0).card : ℝ) /
        (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
      (Nat.choose (n - s + 1) k : ℝ)
  have havgK_nonneg : ∀ J, 0 ≤ avgK J := by
    intro J; unfold avgK
    apply div_nonneg (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)
  -- Step B: Apply `claim_4_7_bound` to each `p ∈ ℋ` and group by `p.2`
  let allJ := (Finset.powersetCard (s - 1) (firstNCols n T)).attach
  have hstepB : ∑ p ∈ ℋ, (1 / 2 : ℝ) ^ (s - 1) *
        (((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
          ∃ hpc : p.2.card = s - 1,
            (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
              (s - 1) (by omega) p.2 hpc).permanent = z).card : ℝ) /
          (Fintype.card (Fin (n + T) → Bool) : ℝ)) ≤
      (1 / 2 : ℝ) ^ (s - 1) * (4000 * Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ))) *
        (((n - s + 1 : ℕ) : ℝ) * ∑ J ∈ allJ, avgK J) := by
    -- Rewrite sum over `ℋ` by fibers over `J ∈ allJ`
    have hsum_part : ∑ p ∈ ℋ, (1 / 2 : ℝ) ^ (s - 1) *
          (((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
            ∃ hpc : p.2.card = s - 1,
              (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                (s - 1) (by omega) p.2 hpc).permanent = z).card : ℝ) /
            (Fintype.card (Fin (n + T) → Bool) : ℝ)) =
        ∑ J ∈ allJ, ∑ p ∈ ℋ.filter (fun q => q.2 = J.1), (1 / 2 : ℝ) ^ (s - 1) *
          (((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
            ∃ hpc : p.2.card = s - 1,
              (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                (s - 1) (by omega) p.2 hpc).permanent = z).card : ℝ) /
            (Fintype.card (Fin (n + T) → Bool) : ℝ)) := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext p
        simp only [Finset.mem_biUnion, Finset.mem_filter, allJ, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · intro hp
          obtain ⟨hp1U, _, hp21, hp2c⟩ := hℋ_mem' p hp
          exact ⟨p.2, Finset.mem_powersetCard.mpr ⟨hp21.trans hp1U, hp2c⟩, hp, rfl⟩
        · rintro ⟨_, _, hp, _⟩; exact hp
      · intro J1 _ J2 _ hne
        exact Finset.disjoint_left.mpr fun p hp1 hp2 => by
          have e1 := (Finset.mem_filter.mp hp1).2
          have e2 := (Finset.mem_filter.mp hp2).2
          exact hne (Subtype.ext (e1.symm.trans e2))
    rw [hsum_part, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro J _
    by_cases hne : (ℋ.filter fun q => q.2 = J.1).Nonempty
    · obtain ⟨p0, hp0⟩ := hne
      obtain ⟨hp0H, hp0J⟩ := Finset.mem_filter.mp hp0
      have hJ_sub : J.1 ⊆ firstNCols n T := (Finset.mem_powersetCard.mp J.2).1
      have hJ_card : J.1.card = s - 1 := (Finset.mem_powersetCard.mp J.2).2
      -- Verify `hdeg` for `J.1`
      have hdegJ : (α / 2) * ((n - s + 1 : ℕ) : ℝ) ≤
          (((firstNCols n T \ J.1).filter fun i => coeffJ F hs1 hsn Rtop J.1 hJ_card i ≠ 0).card : ℝ) := by
        have hd0 := hℋ_deg p0 hp0H
        rw [hp0J] at hd0
        refine hd0.trans ?_
        have hcard_inj : (ℋ.filter fun q => q.2 = J.1).card ≤
            ((firstNCols n T \ J.1).filter fun i => coeffJ F hs1 hsn Rtop J.1 hJ_card i ≠ 0).card := by
          have hinj : ∀ q ∈ ℋ.filter (fun q => q.2 = J.1),
              ∃ x ∈ (firstNCols n T \ J.1).filter (fun i => coeffJ F hs1 hsn Rtop J.1 hJ_card i ≠ 0),
                q.1 = insert x J.1 := by
            intro q hq
            obtain ⟨hqH, hqJ⟩ := Finset.mem_filter.mp hq
            obtain ⟨hq1F, hq21, _⟩ := hℋ_mem q hqH
            obtain ⟨hq1P, hq1c, hq1nz⟩ := Finset.mem_filter.mp hq1F
            have hq1U : q.1 ⊆ firstNCols n T := (Finset.mem_powersetCard.mp hq1P).1
            rw [hqJ] at hq21
            have hdiff : (q.1 \ J.1).card = 1 := by
              rw [Finset.card_sdiff_of_subset hq21, hq1c, hJ_card]; omega
            obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
            have hx_mem : x ∈ q.1 \ J.1 := hx ▸ Finset.mem_singleton_self x
            have hx_notJ : x ∉ J.1 := (Finset.mem_sdiff.mp hx_mem).2
            have hx_q1 : x ∈ q.1 := (Finset.mem_sdiff.mp hx_mem).1
            have hq1_eq : q.1 = insert x J.1 := by
              ext y; constructor
              · intro hy
                by_cases hyJ : y ∈ J.1
                · exact Finset.mem_insert_of_mem hyJ
                · have : y ∈ q.1 \ J.1 := Finset.mem_sdiff.mpr ⟨hy, hyJ⟩
                  rw [hx, Finset.mem_singleton] at this
                  exact this ▸ Finset.mem_insert_self x J.1
              · intro hy
                rcases Finset.mem_insert.mp hy with rfl | hyJ
                · exact hx_q1
                · exact hq21 hyJ
            refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hq1U hx_q1, hx_notJ⟩, ?_⟩, hq1_eq⟩
            unfold coeffJ
            split_ifs
            have hnz_eq : ∀ (A : Finset (Fin (n + T))) (hA : A.card = s), A = q.1 →
                (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn A hA).permanent ≠ 0 := by
              rintro A hA rfl; exact hq1nz
            exact hnz_eq _ _ hq1_eq.symm
          choose f hf_mem hf_eq using hinj
          refine Finset.card_le_card_of_injOn
            (fun q => if hq : q ∈ ℋ.filter (fun q => q.2 = J.1) then f q hq else ⟨0, by omega⟩)
            (fun q hq => by
              have hq' := Finset.mem_coe.mp hq
              simp only [hq', ↓reduceDIte]
              exact Finset.mem_coe.mpr (hf_mem q hq')) ?_
          intro q1 hq1 q2 hq2 heq
          have hq1' := Finset.mem_coe.mp hq1
          have hq2' := Finset.mem_coe.mp hq2
          simp only [hq1', hq2', ↓reduceDIte] at heq
          have e1 := hf_eq q1 hq1'
          have e2 := hf_eq q2 hq2'
          have eJ1 := (Finset.mem_filter.mp hq1').2
          have eJ2 := (Finset.mem_filter.mp hq2').2
          exact Prod.ext (e1.trans (by rw [heq]; exact e2.symm)) (eJ1.trans eJ2.symm)
        exact_mod_cast hcard_inj
      -- Fiber size is at most `n - s + 1`
      have hfib_le : (ℋ.filter fun q => q.2 = J.1).card ≤ n - s + 1 := by
        have hsub_fib : (ℋ.filter fun q => q.2 = J.1) ⊆
            (firstNCols n T \ J.1).image (fun x => (insert x J.1, J.1)) := by
          intro q hq
          obtain ⟨hqH, hqJ⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq1U, hq1c, hq21, _⟩ := hℋ_mem' q hqH
          rw [hqJ] at hq21
          have hdiff : (q.1 \ J.1).card = 1 := by
            rw [Finset.card_sdiff_of_subset hq21, hq1c, hJ_card]; omega
          obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff
          have hx_mem : x ∈ q.1 \ J.1 := hx ▸ Finset.mem_singleton_self x
          refine Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hq1U (Finset.mem_sdiff.mp hx_mem).1,
            (Finset.mem_sdiff.mp hx_mem).2⟩, Prod.ext ?_ hqJ.symm⟩
          ext y; constructor
          · intro hy
            rcases Finset.mem_insert.mp hy with rfl | hyJ
            · exact (Finset.mem_sdiff.mp hx_mem).1
            · exact hq21 hyJ
          · intro hy
            by_cases hyJ : y ∈ J.1
            · exact Finset.mem_insert_of_mem hyJ
            · have : y ∈ q.1 \ J.1 := Finset.mem_sdiff.mpr ⟨hy, hyJ⟩
              rw [hx, Finset.mem_singleton] at this
              exact this ▸ Finset.mem_insert_self x J.1
        calc (ℋ.filter fun q => q.2 = J.1).card
            ≤ ((firstNCols n T \ J.1).image (fun x => (insert x J.1, J.1))).card := Finset.card_le_card hsub_fib
          _ ≤ (firstNCols n T \ J.1).card := Finset.card_image_le
          _ = n - s + 1 := by rw [Finset.card_sdiff_of_subset hJ_sub, card_firstNCols, hJ_card]; omega
      have hclaim := claim_4_7_bound F hs1 hsn hα hk1 hk_low hk_high z Rtop J.1 hJ_sub hJ_card hdegJ
      calc ∑ p ∈ ℋ.filter (fun q => q.2 = J.1), (1 / 2 : ℝ) ^ (s - 1) *
              (((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
                ∃ hpc : p.2.card = s - 1,
                  (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                    (s - 1) (by omega) p.2 hpc).permanent = z).card : ℝ) /
                (Fintype.card (Fin (n + T) → Bool) : ℝ))
          ≤ ∑ _p ∈ ℋ.filter (fun q => q.2 = J.1),
              (1 / 2 : ℝ) ^ (s - 1) * (4000 * Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ)) * avgK J) := by
            apply Finset.sum_le_sum
            intro p hp
            have hpJ : p.2 = J.1 := (Finset.mem_filter.mp hp).2
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have hfilt_eq : (Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
                ∃ hpc : p.2.card = s - 1,
                  (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                    (s - 1) (by omega) p.2 hpc).permanent = z) =
                (Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
                  (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                    (s - 1) (by omega) J.1 hJ_card).permanent = z) := by
              ext ξ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨hpc, hperm⟩
                have hEq : ∀ (A : Finset (Fin (n + T))) (hA : A.card = s - 1), A = J.1 →
                    (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                      (s - 1) (by omega) A hA).permanent = z →
                    (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                      (s - 1) (by omega) J.1 hJ_card).permanent = z := by
                  rintro A hA rfl h; exact h
                exact hEq p.2 hpc hpJ hperm
              · intro hperm
                refine ⟨hpJ.symm ▸ hJ_card, ?_⟩
                have hEq : ∀ (A : Finset (Fin (n + T))) (hA : A.card = s - 1), A = J.1 →
                    (subMat (combineMat F (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false)))
                      (s - 1) (by omega) A hA).permanent = z := by
                  rintro A hA rfl; exact hperm
                exact hEq p.2 _ hpJ
            rw [hfilt_eq]
            exact hclaim
        _ = ((ℋ.filter fun q => q.2 = J.1).card : ℝ) *
              ((1 / 2 : ℝ) ^ (s - 1) * (4000 * Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ)) * avgK J)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((n - s + 1 : ℕ) : ℝ) *
              ((1 / 2 : ℝ) ^ (s - 1) * (4000 * Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ)) * avgK J)) := by
            apply mul_le_mul_of_nonneg_right (by exact_mod_cast hfib_le)
            exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (havgK_nonneg J))
        _ = (1 / 2 : ℝ) ^ (s - 1) * (4000 * Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ))) *
              (((n - s + 1 : ℕ) : ℝ) * avgK J) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty]
      exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (mul_nonneg (Nat.cast_nonneg _) (havgK_nonneg J))
  -- Combine Step A and Step B using `s * C(n, s) = (n - s + 1) * C(n, s - 1)`
  have hcomb := hstepA.trans hstepB
  have hbinom : ((s : ℝ) * (Nat.choose n s : ℝ)) =
      ((n - s + 1 : ℕ) : ℝ) * (Nat.choose n (s - 1) : ℝ) := by
    exact_mod_cast mul_choose_eq_sub_mul_choose hs1 hsn
  have hns_pos : (0 : ℝ) < ((n - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hch_pos : (0 : ℝ) < (Nat.choose n (s - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hcoeff_pos : (0 : ℝ) < (α / 4) * ((n - s + 1 : ℕ) : ℝ) * (Nat.choose n (s - 1) : ℝ) := by positivity
  have hcomb' : ((α / 4) * ((n - s + 1 : ℕ) : ℝ) * (Nat.choose n (s - 1) : ℝ)) *
      ((badΞ.card : ℝ) / (Fintype.card (Fin (n + T) → Bool) : ℝ)) ≤
      (1 / 2 : ℝ) ^ (s - 1) * (4000 * Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ))) *
        (((n - s + 1 : ℕ) : ℝ) * ∑ J ∈ allJ, avgK J) := by
    have : (α / 4) * (s : ℝ) * (Nat.choose n s : ℝ) =
        (α / 4) * ((n - s + 1 : ℕ) : ℝ) * (Nat.choose n (s - 1) : ℝ) := by
      rw [mul_assoc, hbinom]; ring
    rwa [← this]
  have hdiv := div_le_div_of_nonneg_right hcomb' hcoeff_pos.le
  rw [mul_div_cancel_left₀ _ hcoeff_pos.ne'] at hdiv
  refine hdiv.trans_eq ?_
  field_simp [hα.ne', hns_pos.ne', hch_pos.ne']
  ring

/-- Averaging the thinned difference probability over `Rtop` (Step 3 of Lemma 4.5). -/
lemma avg_rtop_thinned_le {n T : ℕ} (F : FixedRows n T) (hF : LastTNonzero n T F)
    {s k : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n)
    (J : Finset (Fin (n + T))) (hJ_sub : J ⊆ firstNCols n T) (hJ_card : J.card = s - 1)
    (K : Finset (Fin (n + T))) (hK_sub : K ⊆ firstNCols n T \ J) (hK_card : K.card = k) :
    (∑ Rtop : Fin (n - s) → Fin (n + T) → Bool,
      ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
        ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
          coeffJ F hs1 hsn Rtop J hJ_card i = 0).card : ℝ) /
        (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
      (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ) ≤
    (1 / 2 : ℝ) ^ k + permMaxProb (n - s) := by
  let Np : ℝ := Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool))
  let Nr : ℝ := Fintype.card (Fin (n - s) → Fin (n + T) → Bool)
  have hNp_pos : 0 < Np := Nat.cast_pos.mpr Fintype.card_pos
  have hNr_pos : 0 < Nr := Nat.cast_pos.mpr Fintype.card_pos
  -- Swap sums over `Rtop` and `p`
  have hswap : (∑ Rtop : Fin (n - s) → Fin (n + T) → Bool,
      ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
        ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
          coeffJ F hs1 hsn Rtop J hJ_card i = 0).card : ℝ) / Np) / Nr =
      (∑ p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool),
        ((Finset.univ.filter fun Rtop : Fin (n - s) → Fin (n + T) → Bool =>
          ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
            coeffJ F hs1 hsn Rtop J hJ_card i = 0).card : ℝ) / Nr) / Np := by
    rw [← Finset.sum_div, div_div, ← Finset.sum_div, div_div, mul_comm Np Nr]
    congr 1
    simp_rw [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    exact Finset.sum_comm
  rw [hswap]
  -- Split `p` into `eqK` (where `∀ i ∈ K, p.1 i = p.2 i`) and its complement
  let eqK := Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
    ∀ i ∈ K, p.1 i = p.2 i
  have heqK_prob : (eqK.card : ℝ) / Np = (1 / 2 : ℝ) ^ k := by
    let ePair : ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) ≃
        ((Fin (n + T) → Bool) × ({i : Fin (n + T) // i ∈ K} → Bool)) ×
          ({i : Fin (n + T) // i ∉ K} → Bool) :=
      { toFun := fun ⟨ξ1, ξ2⟩ => ((ξ1, fun i => ξ2 i.1), fun i => ξ2 i.1)
        invFun := fun ⟨⟨ξ1, ξ2in⟩, ξ2out⟩ =>
          (ξ1, fun i => if hi : i ∈ K then ξ2in ⟨i, hi⟩ else ξ2out ⟨i, hi⟩)
        left_inv := fun ⟨ξ1, ξ2⟩ => by
          refine Prod.ext rfl ?_; ext i; by_cases hi : i ∈ K <;> simp [hi]
        right_inv := fun ⟨⟨ξ1, ξ2in⟩, ξ2out⟩ => by
          refine Prod.ext (Prod.ext rfl ?_) ?_
          · ext ⟨i, hi⟩; simp [hi]
          · ext ⟨i, hi⟩; simp [hi] }
    have hcard_eq : eqK.card = Fintype.card (Fin (n + T) → Bool) *
        Fintype.card ({i : Fin (n + T) // i ∉ K} → Bool) := by
      have h1 := Fintype.card_congr (Equiv.subtypeEquiv ePair
        (p := fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) => ∀ i ∈ K, p.1 i = p.2 i)
        (q := fun q => q.1.2 = fun i => q.1.1 i.1)
        (fun ⟨ξ1, ξ2⟩ => by
          simp only [ePair, Equiv.coe_fn_mk, funext_iff, Subtype.forall]
          exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩))
      rw [Fintype.card_subtype] at h1
      rw [h1, ← Fintype.card_prod]
      exact Fintype.card_congr
        { toFun := fun ⟨⟨⟨ξ1, _⟩, ξ2out⟩, _⟩ => (ξ1, ξ2out)
          invFun := fun ⟨ξ1, ξ2out⟩ => ⟨⟨⟨ξ1, fun i => ξ1 i.1⟩, ξ2out⟩, rfl⟩
          left_inv := fun ⟨⟨⟨ξ1, ξ2in⟩, ξ2out⟩, h⟩ => by
            dsimp at h; subst h; rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    have hcard_tot : Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) =
        Fintype.card (Fin (n + T) → Bool) * Fintype.card ({i : Fin (n + T) // i ∉ K} → Bool) *
          Fintype.card ({i : Fin (n + T) // i ∈ K} → Bool) := by
      have h1 := Fintype.card_congr ePair
      exact h1.trans (by simp only [Fintype.card_prod]; ring)
    have hK_pow : Fintype.card ({i : Fin (n + T) // i ∈ K} → Bool) = 2 ^ k := by
      simp [hK_card]
    dsimp only [Np]
    rw [hcard_eq, hcard_tot, hK_pow, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hne1 : (Fintype.card (Fin (n + T) → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hne2 : (Fintype.card ({i : Fin (n + T) // i ∉ K} → Bool) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [one_div_pow]
    field_simp [hne1, hne2]
    push_cast; ring
  have hbound_p : ∀ p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool),
      ((Finset.univ.filter fun Rtop : Fin (n - s) → Fin (n + T) → Bool =>
        ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
          coeffJ F hs1 hsn Rtop J hJ_card i = 0).card : ℝ) / Nr ≤
      (if p ∈ eqK then (1 : ℝ) else 0) + permMaxProb (n - s) := by
    intro p
    by_cases hp : p ∈ eqK
    · simp only [hp, ↓reduceIte]
      have hle1 : ((Finset.univ.filter fun Rtop : Fin (n - s) → Fin (n + T) → Bool =>
          ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
            coeffJ F hs1 hsn Rtop J hJ_card i = 0).card : ℝ) / Nr ≤ 1 := by
        rw [div_le_one hNr_pos]
        dsimp only [Nr]
        exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      linarith [permMaxProb_nonneg (n - s)]
    · simp only [hp, ↓reduceIte, zero_add]
      have hex : ∃ j₀ ∈ K, p.1 j₀ ≠ p.2 j₀ := by
        by_contra hall; push Not at hall
        exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall⟩)
      obtain ⟨j₀, hj₀K, hj₀ne⟩ := hex
      let w : Fin (n + T) → ℤ := fun i => if i ∈ K then signVal (p.1 i) - signVal (p.2 i) else 0
      have hw_supp : ∀ j, j ∉ firstNCols n T \ J → w j = 0 := by
        intro j hj
        have hjK : j ∉ K := fun h => hj (hK_sub h)
        simp [w, hjK]
      have hw_nz : w j₀ ≠ 0 := by
        simp only [w, hj₀K, ↓reduceIte]
        cases h1 : p.1 j₀ <;> cases h2 : p.2 j₀
        · exact absurd (h1.trans h2.symm) hj₀ne
        · simp [signVal]
        · simp [signVal]
        · exact absurd (h1.trans h2.symm) hj₀ne
      have hmod := modified_row_perm_prob_le F hF hs1 hsn J hJ_sub hJ_card w hw_supp j₀ (hK_sub hj₀K) hw_nz
      have hfilt_eq : (Finset.univ.filter fun Rtop : Fin (n - s) → Fin (n + T) → Bool =>
          ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
            coeffJ F hs1 hsn Rtop J hJ_card i = 0) =
          (Finset.univ.filter fun Rtop : Fin (n - s) → Fin (n + T) → Bool =>
          ∑ i ∈ (firstNCols n T \ J).attach, w i.1 *
            (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn (insert i.1 J)
              (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp i.2).2, hJ_card]; omega)).permanent = 0) := by
        ext Rtop
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hsum_eq : ∑ i ∈ (firstNCols n T \ J).attach, w i.1 *
            (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn (insert i.1 J)
              (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp i.2).2, hJ_card]; omega)).permanent =
            ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) * coeffJ F hs1 hsn Rtop J hJ_card i := by
          have h1 : ∑ i ∈ (firstNCols n T \ J).attach, w i.1 *
              (subMat (combineMat F (topToFull s hsn Rtop (fun _ _ => false))) s hsn (insert i.1 J)
                (by rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp i.2).2, hJ_card]; omega)).permanent =
              ∑ i ∈ firstNCols n T \ J, w i * coeffJ F hs1 hsn Rtop J hJ_card i := by
            rw [← Finset.sum_attach (firstNCols n T \ J)]
            apply Finset.sum_congr rfl
            intro i _
            unfold coeffJ
            have hi : i.1 ∉ J := (Finset.mem_sdiff.mp i.2).2
            split_ifs
            rfl
          rw [h1, ← Finset.sum_subset hK_sub]
          · apply Finset.sum_congr rfl; intro i hi; simp [w, hi]
          · intro i _ hiK; simp [w, hiK]
        rw [hsum_eq]
      rw [hfilt_eq]
      exact hmod
  calc (∑ p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool),
        ((Finset.univ.filter fun Rtop : Fin (n - s) → Fin (n + T) → Bool =>
          ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
            coeffJ F hs1 hsn Rtop J hJ_card i = 0).card : ℝ) / Nr) / Np
      ≤ (∑ p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool),
          ((if p ∈ eqK then (1 : ℝ) else 0) + permMaxProb (n - s))) / Np :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => hbound_p p) hNp_pos.le
    _ = (eqK.card : ℝ) / Np + permMaxProb (n - s) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          add_div]
        have h1 : ((Finset.univ.filter fun p => p ∈ eqK).card : ℝ) = (eqK.card : ℝ) := by
          congr 2; ext p; simp
        rw [h1, mul_div_cancel_left₀ _ hNp_pos.ne']
    _ = (1 / 2 : ℝ) ^ k + permMaxProb (n - s) := by rw [heqK_prob]

/-- Lemma 4.5 (explicit version for `p = 1/2`):
for `0 < α ≤ 1`, letting `ν = min (1 / 32) ((α^2 / 32000)^2)`, whenever
`2 / α + 1 ≤ ν * (n / 2)`, for all `1 ≤ s ≤ n` and `z : ℤ`,
`ℙ[¬ ℰ_z(s-1, α/(4s)) ∧ ℰ_0(s, α)] ≤ α * (1/2)^s * permMaxProb (n - s) + 4 * exp(-(ν * log 2 / 2) * n)`. -/
lemma lemma_4_5 {n T : ℕ} (F : FixedRows n T) (hF : LastTNonzero n T F)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) (z : ℤ)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hn : 2 / α + 1 ≤ min (1 / 32 : ℝ) ((α ^ 2 / 32000) ^ 2) * ((n : ℝ) / 2)) :
    ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ))) R ∧ eventE F s hsn 0 α R).card : ℝ) /
      (Fintype.card (RandRows n T) : ℝ) ≤
    α * (1 / 2 : ℝ) ^ s * permMaxProb (n - s) +
      4 * Real.exp (-(min (1 / 32 : ℝ) ((α ^ 2 / 32000) ^ 2) * Real.log 2 / 2) * (n : ℝ)) := by
  set ν : ℝ := min (1 / 32 : ℝ) ((α ^ 2 / 32000) ^ 2)
  have hν_pos : 0 < ν := lt_min (by norm_num) (by positivity)
  have hν_le1 : ν ≤ 1 / 32 := min_le_left _ _
  have hν_le2 : ν ≤ (α ^ 2 / 32000) ^ 2 := min_le_right _ _
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Split `RandRows n T` into `(Rtop, ξ, Rrem)` as in `prob_step_eventE`
  let eTriple : RandRows n T ≃
      ((Fin (n - s) → Fin (n + T) → Bool) × (Fin (n + T) → Bool)) ×
        (Fin (s - 1) → Fin (n + T) → Bool) :=
    { toFun := fun R =>
        ((fun i => R ⟨i.val, by omega⟩, R ⟨n - s, by omega⟩),
         fun i => R ⟨n - s + 1 + i.val, by omega⟩)
      invFun := fun ⟨⟨Rtop, ξ⟩, Rrem⟩ i =>
        if h1 : i.val < n - s then Rtop ⟨i.val, h1⟩
        else if h2 : i.val = n - s then ξ
        else Rrem ⟨i.val - (n - s + 1), by omega⟩
      left_inv := fun R => by
        ext i j
        by_cases h1 : i.val < n - s
        · simp [h1]
        · by_cases h2 : i.val = n - s
          · simp only [h2, ↓reduceDIte, lt_self_iff_false]
            exact congrArg (fun k => R k j) (Fin.ext (by dsimp; omega))
          · simp only [h1, h2, ↓reduceDIte]
            exact congrArg (fun k => R k j) (Fin.ext (by dsimp; omega))
      right_inv := fun ⟨⟨Rtop, ξ⟩, Rrem⟩ => by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · ext i j; simp [i.isLt]
        · ext j; simp
        · ext i j
          have h1 : ¬ (n - s + 1 + i.val < n - s) := by omega
          have h2 : ¬ (n - s + 1 + i.val = n - s) := by omega
          simp only [h1, h2, ↓reduceDIte]
          exact congrArg (fun k => Rrem k j) (Fin.ext (by dsimp; omega)) }
  let goodTop := Finset.univ.filter fun Rtop : Fin (n - s) → Fin (n + T) → Bool =>
    eventE F s hsn 0 α (topToFull s hsn Rtop (fun _ _ => false))
  -- Rewrite LHS as average over `Rtop ∈ goodTop` of `ℙ_ξ[badΞ Rtop]`
  have hLHS_eq : ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ))) R ∧ eventE F s hsn 0 α R).card : ℝ) /
      (Fintype.card (RandRows n T) : ℝ) =
      (∑ Rtop ∈ goodTop,
        ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
          ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
              (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) /
          (Fintype.card (Fin (n + T) → Bool) : ℝ)) /
        (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ) := by
    have hcard_num : (Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ))) R ∧ eventE F s hsn 0 α R).card =
        (∑ Rtop ∈ goodTop, (Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
          ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
              (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card) *
          Fintype.card (Fin (s - 1) → Fin (n + T) → Bool) := by
      have h1 := Fintype.card_congr (Equiv.subtypeEquiv eTriple
        (p := fun R : RandRows n T =>
          ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ))) R ∧ eventE F s hsn 0 α R)
        (q := fun q =>
          ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
              (topToFull s hsn q.1.1 (fun r => if r.val = 0 then q.1.2 else fun _ => false)) ∧
          eventE F s hsn 0 α (topToFull s hsn q.1.1 (fun _ _ => false)))
        (fun R => by
          have htop1 : ∀ i : Fin (n - s),
              R ⟨i.val, by omega⟩ =
              topToFull s hsn (fun k => R ⟨k.val, by omega⟩) (fun _ _ => false) ⟨i.val, by omega⟩ := by
            intro i; simp [topToFull, i.isLt]
          have htop2 : ∀ i : Fin (n - (s - 1)),
              R ⟨i.val, by omega⟩ =
              topToFull s hsn (fun k => R ⟨k.val, by omega⟩)
                (fun r => if r.val = 0 then R ⟨n - s, by omega⟩ else fun _ => false) ⟨i.val, by omega⟩ := by
            intro i
            by_cases hi : i.val < n - s
            · simp [topToFull, hi]
            · have heq : i.val = n - s := by omega
              simp only [topToFull, hi, ↓reduceDIte]
              have hsub : i.val - (n - s) = 0 := by omega
              simp only [hsub, ↓reduceIte]
              exact congrArg R (Fin.ext heq)
          have he1 := eventE_eq_of_top_eq F hsn 0 α R _ htop1
          have he2 := eventE_eq_of_top_eq F (by omega : s - 1 ≤ n) z (α / (4 * (s : ℝ))) R _ htop2
          exact and_congr (not_congr he2) he1))
      rw [Fintype.card_subtype] at h1
      have h2 : Fintype.card {q : ((Fin (n - s) → Fin (n + T) → Bool) × (Fin (n + T) → Bool)) ×
            (Fin (s - 1) → Fin (n + T) → Bool) //
            ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
              (topToFull s hsn q.1.1 (fun r => if r.val = 0 then q.1.2 else fun _ => false)) ∧
            eventE F s hsn 0 α (topToFull s hsn q.1.1 (fun _ _ => false))} =
          (Finset.univ.filter fun p : (Fin (n - s) → Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
            ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
              (topToFull s hsn p.1 (fun r => if r.val = 0 then p.2 else fun _ => false)) ∧
            eventE F s hsn 0 α (topToFull s hsn p.1 (fun _ _ => false))).card *
          Fintype.card (Fin (s - 1) → Fin (n + T) → Bool) := by
        rw [← Fintype.card_subtype, ← Fintype.card_prod]
        exact Fintype.card_congr
          { toFun := fun ⟨⟨a, b⟩, ha⟩ => (⟨a, ha⟩, b)
            invFun := fun ⟨⟨a, ha⟩, b⟩ => ⟨(a, b), ha⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [h1, h2]
      congr 1
      rw [Finset.card_filter, Fintype.sum_prod_type]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro Rtop _
      by_cases hR : eventE F s hsn 0 α (topToFull s hsn Rtop (fun _ _ => false))
      · simp only [hR, and_true, Finset.card_filter, ↓reduceIte]
      · simp only [hR, and_false, ite_false, Finset.sum_const_zero]
    have hcard_den : Fintype.card (RandRows n T) =
        Fintype.card (Fin (n - s) → Fin (n + T) → Bool) *
          Fintype.card (Fin (n + T) → Bool) *
          Fintype.card (Fin (s - 1) → Fin (n + T) → Bool) := by
      have h := Fintype.card_congr eTriple
      exact h.trans (by simp only [Fintype.card_prod])
    rw [hcard_num, hcard_den, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sum,
      ← Finset.sum_div, div_div]
    have hrem_ne : (Fintype.card (Fin (s - 1) → Fin (n + T) → Bool) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [mul_div_mul_right _ _ hrem_ne, mul_comm (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ)]
  rw [hLHS_eq]
  have hNr_pos : (0 : ℝ) < Fintype.card (Fin (n - s) → Fin (n + T) → Bool) :=
    Nat.cast_pos.mpr Fintype.card_pos
  by_cases hs_big : n ≤ 2 * s
  · -- Case 1: `s ≥ n / 2` — use `lemma_4_5_cond_trivial`
    have havg_le : (∑ Rtop ∈ goodTop,
        ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
          ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
              (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) /
          (Fintype.card (Fin (n + T) → Bool) : ℝ)) /
        (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ (s - 1) := by
      calc (∑ Rtop ∈ goodTop,
            ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
              ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
                  (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) /
              (Fintype.card (Fin (n + T) → Bool) : ℝ)) /
            (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ)
          ≤ (∑ _Rtop ∈ goodTop, (2 * (1 / 2 : ℝ) ^ (s - 1))) /
              (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ) :=
            div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun Rtop hR =>
                lemma_4_5_cond_trivial F hs1 hsn z hα0 Rtop (Finset.mem_filter.mp hR).2)
              hNr_pos.le
        _ = ((goodTop.card : ℝ) / (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ)) *
              (2 * (1 / 2 : ℝ) ^ (s - 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 1 * (2 * (1 / 2 : ℝ) ^ (s - 1)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [div_le_one hNr_pos]
            exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
        _ = 2 * (1 / 2 : ℝ) ^ (s - 1) := one_mul _
    have hpow_le : 2 * (1 / 2 : ℝ) ^ (s - 1) ≤
        4 * Real.exp (-(ν * Real.log 2 / 2) * (n : ℝ)) := by
      have hs_eq : 2 * (1 / 2 : ℝ) ^ (s - 1) = 4 * (1 / 2 : ℝ) ^ s := by
        cases s with
        | zero => omega
        | succ m => simp [pow_succ]; ring
      rw [hs_eq]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      have hhalf : (1 / 2 : ℝ) ^ s = Real.exp (-(s : ℝ) * Real.log 2) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, ← Real.rpow_natCast,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
        ring_nf
      rw [hhalf]
      apply Real.exp_le_exp.mpr
      have hsR : (n : ℝ) / 2 ≤ (s : ℝ) := by
        have : (n : ℝ) ≤ 2 * (s : ℝ) := by exact_mod_cast hs_big
        linarith
      have hν1 : ν ≤ 1 := hν_le1.trans (by norm_num)
      have hνs : ν * ((n : ℝ) / 2) ≤ (s : ℝ) := by
        have : ν * ((n : ℝ) / 2) ≤ 1 * ((n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hν1 (by positivity)
        linarith
      nlinarith
    have hfirst_nonneg : 0 ≤ α * (1 / 2 : ℝ) ^ s * permMaxProb (n - s) := by
      have := permMaxProb_nonneg (n - s); positivity
    linarith
  · -- Case 2: `2 * s < n` — use `lemma_4_5_cond_k` + `avg_rtop_thinned_le`
    push Not at hs_big
    let k : ℕ := Nat.floor (ν * ((n - s + 1 : ℕ) : ℝ))
    have hns_ge : (n : ℝ) / 2 ≤ ((n - s + 1 : ℕ) : ℝ) := by
      have : n ≤ 2 * (n - s + 1) := by omega
      have hR : (n : ℝ) ≤ 2 * ((n - s + 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hk_ge_real : ν * ((n : ℝ) / 2) - 1 ≤ (k : ℝ) := by
      have h1 : ν * ((n - s + 1 : ℕ) : ℝ) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
      have h2 : ν * ((n : ℝ) / 2) ≤ ν * ((n - s + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hns_ge hν_pos.le
      linarith
    have hk_low : 2 / α ≤ (k : ℝ) := by linarith
    have hk1 : 1 ≤ k := by
      have h2 : (1 : ℝ) ≤ 2 / α := by rw [le_div_iff₀ hα0]; linarith
      exact_mod_cast (h2.trans hk_low)
    have hk_le_real : (k : ℝ) ≤ ν * ((n - s + 1 : ℕ) : ℝ) := Nat.floor_le (by positivity)
    have hk_high : 16 * k < n - s + 1 := by
      have h1 : (16 * k : ℝ) ≤ 16 * (ν * ((n - s + 1 : ℕ) : ℝ)) := by linarith
      have h2 : 16 * (ν * ((n - s + 1 : ℕ) : ℝ)) ≤ (1 / 2) * ((n - s + 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) ≤ ((n - s + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith
      have h3 : (0 : ℝ) < ((n - s + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have h4 : (16 : ℝ) * (k : ℝ) < ((n - s + 1 : ℕ) : ℝ) := by linarith
      have h4' : ((16 * k : ℕ) : ℝ) < ((n - s + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_ofNat]; exact h4
      exact_mod_cast h4'
    let allJ := (Finset.powersetCard (s - 1) (firstNCols n T)).attach
    have hcoeff_le : (16000 / α) * (1 / 2 : ℝ) ^ (s - 1) *
        Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ)) ≤ α * (1 / 2 : ℝ) ^ s := by
      have hsqrt_le : Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ)) ≤ α ^ 2 / 32000 := by
        have hdiv : (k : ℝ) / ((n - s + 1 : ℕ) : ℝ) ≤ (α ^ 2 / 32000) ^ 2 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega : 0 < n - s + 1))]
          exact hk_le_real.trans (mul_le_mul_of_nonneg_right hν_le2 (Nat.cast_nonneg _))
        calc Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ))
            ≤ Real.sqrt ((α ^ 2 / 32000) ^ 2) := Real.sqrt_le_sqrt hdiv
          _ = α ^ 2 / 32000 := Real.sqrt_sq (by positivity)
      have hs_eq : (1 / 2 : ℝ) ^ (s - 1) = 2 * (1 / 2 : ℝ) ^ s := by
        cases s with
        | zero => omega
        | succ m => simp [pow_succ]; ring
      rw [hs_eq]
      calc (16000 / α) * (2 * (1 / 2 : ℝ) ^ s) * Real.sqrt ((k : ℝ) / ((n - s + 1 : ℕ) : ℝ))
          ≤ (16000 / α) * (2 * (1 / 2 : ℝ) ^ s) * (α ^ 2 / 32000) :=
            mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
        _ = α * (1 / 2 : ℝ) ^ s := by field_simp [hα0.ne']; ring
    -- Apply `lemma_4_5_cond_k` on each `Rtop ∈ goodTop`, extend sum to all `Rtop`, swap, and apply `avg_rtop_thinned_le`
    have hstep1 : (∑ Rtop ∈ goodTop,
        ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
          ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
              (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) /
          (Fintype.card (Fin (n + T) → Bool) : ℝ)) /
        (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ) ≤
        (α * (1 / 2 : ℝ) ^ s) *
        ((∑ Rtop : Fin (n - s) → Fin (n + T) → Bool,
          ((∑ J ∈ allJ,
            (∑ K ∈ Finset.powersetCard k (firstNCols n T \ J.1),
              ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
                ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
                  coeffJ F hs1 hsn Rtop J.1 (Finset.mem_powersetCard.mp J.2).2 i = 0).card : ℝ) /
                (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
              (Nat.choose (n - s + 1) k : ℝ)) /
            (Nat.choose n (s - 1) : ℝ))) /
          (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ)) := by
      rw [← mul_div_assoc, Finset.mul_sum]
      apply div_le_div_of_nonneg_right _ hNr_pos.le
      calc ∑ Rtop ∈ goodTop,
            ((Finset.univ.filter fun ξ : Fin (n + T) → Bool =>
              ¬ eventE F (s - 1) (by omega) z (α / (4 * (s : ℝ)))
                  (topToFull s hsn Rtop (fun r => if r.val = 0 then ξ else fun _ => false))).card : ℝ) /
              (Fintype.card (Fin (n + T) → Bool) : ℝ)
          ≤ ∑ Rtop ∈ goodTop, (α * (1 / 2 : ℝ) ^ s) *
              ((∑ J ∈ allJ,
                (∑ K ∈ Finset.powersetCard k (firstNCols n T \ J.1),
                  ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
                    ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
                      coeffJ F hs1 hsn Rtop J.1 (Finset.mem_powersetCard.mp J.2).2 i = 0).card : ℝ) /
                    (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
                  (Nat.choose (n - s + 1) k : ℝ)) /
                (Nat.choose n (s - 1) : ℝ)) := by
            apply Finset.sum_le_sum
            intro Rtop hR
            have hc := lemma_4_5_cond_k F hs1 hsn hα0 hk1 hk_low hk_high z Rtop
              (Finset.mem_filter.mp hR).2
            refine hc.trans (mul_le_mul_of_nonneg_right hcoeff_le ?_)
            apply div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg
              (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
        _ ≤ ∑ Rtop : Fin (n - s) → Fin (n + T) → Bool, (α * (1 / 2 : ℝ) ^ s) *
              ((∑ J ∈ allJ,
                (∑ K ∈ Finset.powersetCard k (firstNCols n T \ J.1),
                  ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
                    ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
                      coeffJ F hs1 hsn Rtop J.1 (Finset.mem_powersetCard.mp J.2).2 i = 0).card : ℝ) /
                    (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
                  (Nat.choose (n - s + 1) k : ℝ)) /
                (Nat.choose n (s - 1) : ℝ)) := by
            apply Finset.sum_le_univ_sum_of_nonneg
            intro Rtop
            apply mul_nonneg (by positivity)
            apply div_nonneg (Finset.sum_nonneg fun _ _ => div_nonneg
              (Finset.sum_nonneg fun _ _ => by positivity) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    -- Swap sums and apply `avg_rtop_thinned_le`
    have havg_bound : (∑ Rtop : Fin (n - s) → Fin (n + T) → Bool,
          ((∑ J ∈ allJ,
            (∑ K ∈ Finset.powersetCard k (firstNCols n T \ J.1),
              ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
                ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
                  coeffJ F hs1 hsn Rtop J.1 (Finset.mem_powersetCard.mp J.2).2 i = 0).card : ℝ) /
                (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
              (Nat.choose (n - s + 1) k : ℝ)) /
            (Nat.choose n (s - 1) : ℝ))) /
          (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ) ≤
        (1 / 2 : ℝ) ^ k + permMaxProb (n - s) := by
      have hswap1 : (∑ Rtop : Fin (n - s) → Fin (n + T) → Bool,
            ((∑ J ∈ allJ,
              (∑ K ∈ Finset.powersetCard k (firstNCols n T \ J.1),
                ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
                  ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
                    coeffJ F hs1 hsn Rtop J.1 (Finset.mem_powersetCard.mp J.2).2 i = 0).card : ℝ) /
                  (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
                (Nat.choose (n - s + 1) k : ℝ)) /
              (Nat.choose n (s - 1) : ℝ))) /
            (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ) =
          (∑ J ∈ allJ,
            (∑ K ∈ Finset.powersetCard k (firstNCols n T \ J.1),
              (∑ Rtop : Fin (n - s) → Fin (n + T) → Bool,
                ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
                  ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
                    coeffJ F hs1 hsn Rtop J.1 (Finset.mem_powersetCard.mp J.2).2 i = 0).card : ℝ) /
                  (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
                (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ)) /
              (Nat.choose (n - s + 1) k : ℝ)) /
            (Nat.choose n (s - 1) : ℝ) := by
        rw [← Finset.sum_div, Finset.sum_comm, div_right_comm, Finset.sum_div]
        congr 1
        apply Finset.sum_congr rfl
        intro J _
        rw [← Finset.sum_div, Finset.sum_comm, div_right_comm, Finset.sum_div]
      rw [hswap1]
      have hch1_pos : (0 : ℝ) < (Nat.choose n (s - 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hch2_pos : (0 : ℝ) < (Nat.choose (n - s + 1) k : ℝ) :=
        Nat.cast_pos.mpr (Nat.choose_pos (by omega))
      have hallJ_card : allJ.card = Nat.choose n (s - 1) := by
        simp [allJ, card_firstNCols]
      calc (∑ J ∈ allJ,
            (∑ K ∈ Finset.powersetCard k (firstNCols n T \ J.1),
              (∑ Rtop : Fin (n - s) → Fin (n + T) → Bool,
                ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
                  ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
                    coeffJ F hs1 hsn Rtop J.1 (Finset.mem_powersetCard.mp J.2).2 i = 0).card : ℝ) /
                  (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
                (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ)) /
              (Nat.choose (n - s + 1) k : ℝ)) /
            (Nat.choose n (s - 1) : ℝ)
          ≤ (∑ _J ∈ allJ, ((1 / 2 : ℝ) ^ k + permMaxProb (n - s))) /
              (Nat.choose n (s - 1) : ℝ) := by
            apply div_le_div_of_nonneg_right _ hch1_pos.le
            apply Finset.sum_le_sum
            intro J _
            have hJ_sub : J.1 ⊆ firstNCols n T := (Finset.mem_powersetCard.mp J.2).1
            have hJ_card : J.1.card = s - 1 := (Finset.mem_powersetCard.mp J.2).2
            have hpow_card : (Finset.powersetCard k (firstNCols n T \ J.1)).card =
                Nat.choose (n - s + 1) k := by
              rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hJ_sub, card_firstNCols, hJ_card]
              congr 1; omega
            calc (∑ K ∈ Finset.powersetCard k (firstNCols n T \ J.1),
                  (∑ Rtop : Fin (n - s) → Fin (n + T) → Bool,
                    ((Finset.univ.filter fun p : (Fin (n + T) → Bool) × (Fin (n + T) → Bool) =>
                      ∑ i ∈ K, (signVal (p.1 i) - signVal (p.2 i)) *
                        coeffJ F hs1 hsn Rtop J.1 hJ_card i = 0).card : ℝ) /
                      (Fintype.card ((Fin (n + T) → Bool) × (Fin (n + T) → Bool)) : ℝ)) /
                    (Fintype.card (Fin (n - s) → Fin (n + T) → Bool) : ℝ)) /
                  (Nat.choose (n - s + 1) k : ℝ)
                ≤ (∑ _K ∈ Finset.powersetCard k (firstNCols n T \ J.1),
                    ((1 / 2 : ℝ) ^ k + permMaxProb (n - s))) /
                    (Nat.choose (n - s + 1) k : ℝ) := by
                  apply div_le_div_of_nonneg_right _ hch2_pos.le
                  apply Finset.sum_le_sum
                  intro K hK
                  exact avg_rtop_thinned_le F hF hs1 hsn J.1 hJ_sub hJ_card K
                    (Finset.mem_powersetCard.mp hK).1 (Finset.mem_powersetCard.mp hK).2
              _ = (1 / 2 : ℝ) ^ k + permMaxProb (n - s) := by
                  rw [Finset.sum_const, hpow_card, nsmul_eq_mul, mul_div_cancel_left₀ _ hch2_pos.ne']
        _ = (1 / 2 : ℝ) ^ k + permMaxProb (n - s) := by
            rw [Finset.sum_const, hallJ_card, nsmul_eq_mul, mul_div_cancel_left₀ _ hch1_pos.ne']
    have hfin := hstep1.trans (mul_le_mul_of_nonneg_left havg_bound (by positivity))
    have hpow_exp : α * (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ k ≤
        4 * Real.exp (-(ν * Real.log 2 / 2) * (n : ℝ)) := by
      have h1 : α * (1 / 2 : ℝ) ^ s ≤ 1 := by
        have h2 : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        nlinarith
      have h2 : (1 / 2 : ℝ) ^ k = Real.exp (-(k : ℝ) * Real.log 2) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, inv_pow, ← Real.rpow_natCast,
          Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), ← Real.exp_neg]
        ring_nf
      have h3 : Real.exp (-(k : ℝ) * Real.log 2) ≤
          2 * Real.exp (-(ν * Real.log 2 / 2) * (n : ℝ)) := by
        have h2eq : (2 : ℝ) * Real.exp (-(ν * Real.log 2 / 2) * (n : ℝ)) =
            Real.exp (Real.log 2 - (ν * Real.log 2 / 2) * (n : ℝ)) := by
          rw [show Real.log 2 - (ν * Real.log 2 / 2) * (n : ℝ) =
              Real.log 2 + (-(ν * Real.log 2 / 2) * (n : ℝ)) by ring,
            Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        rw [h2eq]
        apply Real.exp_le_exp.mpr
        nlinarith
      calc α * (1 / 2 : ℝ) ^ s * (1 / 2 : ℝ) ^ k
          ≤ 1 * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = Real.exp (-(k : ℝ) * Real.log 2) := by rw [one_mul, h2]
        _ ≤ 2 * Real.exp (-(ν * Real.log 2 / 2) * (n : ℝ)) := h3
        _ ≤ 4 * Real.exp (-(ν * Real.log 2 / 2) * (n : ℝ)) := by
            have := Real.exp_pos (-(ν * Real.log 2 / 2) * (n : ℝ)); linarith
    linarith

/-- Eq. (4.9): For `1 ≤ s ≤ n` and `0 < α < 1 / 2`,
`ℙ[¬ ℰ(s-1) ∧ ℰ(s) ∧ ¬ ℰ(s, α)] ≤ (1 + 2 * α) * (1 / 2)^s * permMaxProb (n - s)`. -/
lemma eq_4_9 {n T : ℕ} (F : FixedRows n T) (hF : LastTNonzero n T F)
    {s : ℕ} (hs1 : 1 ≤ s) (hsn : s ≤ n) {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s - 1) (by omega) 0 0 R ∧ eventE F s hsn 0 0 R ∧ ¬ eventE F s hsn 0 α R).card : ℝ) /
      (Fintype.card (RandRows n T) : ℝ) ≤
    (1 + 2 * α) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s) := by
  let P : (Fin (n - s) → Fin (n + T) → Bool) → Prop := fun Rtop =>
    eventE F s hsn 0 0 (topToFull s hsn Rtop (fun _ _ => false)) ∧
    ¬ eventE F s hsn 0 α (topToFull s hsn Rtop (fun _ _ => false))
  classical
  have hstep := prob_step_eventE F hs1 hsn 0 P (fun _ h => h.1)
  have hP_iff : ∀ R : RandRows n T,
      P (fun i => R ⟨i.val, by omega⟩) ↔ (eventE F s hsn 0 0 R ∧ ¬ eventE F s hsn 0 α R) := by
    intro R
    have htop : ∀ i : Fin (n - s),
        topToFull s hsn (fun k => R ⟨k.val, by omega⟩) (fun _ _ => false) ⟨i.val, by omega⟩ =
        R ⟨i.val, by omega⟩ := by
      intro i; simp [topToFull, i.isLt]
    have h1 := eventE_eq_of_top_eq F hsn 0 0 _ R htop
    have h2 := eventE_eq_of_top_eq F hsn 0 α _ R htop
    exact and_congr h1 (not_congr h2)
  have hcard_split :
      (Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s - 1) (by omega) 0 0 R ∧ P (fun i => R ⟨i.val, by omega⟩)).card +
      (Finset.univ.filter fun R : RandRows n T =>
        eventE F (s - 1) (by omega) 0 0 R ∧ P (fun i => R ⟨i.val, by omega⟩)).card =
      (Finset.univ.filter fun R : RandRows n T => P (fun i => R ⟨i.val, by omega⟩)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext R
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      tauto
    · exact Finset.disjoint_left.mpr fun R h1 h2 =>
        (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hcard_le : ((Finset.univ.filter fun R : RandRows n T =>
      ¬ eventE F (s - 1) (by omega) 0 0 R ∧ eventE F s hsn 0 0 R ∧ ¬ eventE F s hsn 0 α R).card : ℝ) ≤
      (1 / 2 : ℝ) ^ s * ((Finset.univ.filter fun R : RandRows n T => ¬ eventE F s hsn 0 α R).card : ℝ) := by
    have heq1 : (Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s - 1) (by omega) 0 0 R ∧ eventE F s hsn 0 0 R ∧ ¬ eventE F s hsn 0 α R) =
        (Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s - 1) (by omega) 0 0 R ∧ P (fun i => R ⟨i.val, by omega⟩)) := by
      ext R; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP_iff]
    have hP_sub : (Finset.univ.filter fun R : RandRows n T => P (fun i => R ⟨i.val, by omega⟩)).card ≤
        (Finset.univ.filter fun R : RandRows n T => ¬ eventE F s hsn 0 α R).card := by
      apply Finset.card_le_card
      intro R hR
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hP_iff R).mp (Finset.mem_filter.mp hR).2).2⟩
    have hsplitR : ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s - 1) (by omega) 0 0 R ∧ P (fun i => R ⟨i.val, by omega⟩)).card : ℝ) +
        ((Finset.univ.filter fun R : RandRows n T =>
        eventE F (s - 1) (by omega) 0 0 R ∧ P (fun i => R ⟨i.val, by omega⟩)).card : ℝ) =
        ((Finset.univ.filter fun R : RandRows n T => P (fun i => R ⟨i.val, by omega⟩)).card : ℝ) := by
      exact_mod_cast hcard_split
    have hP_subR : ((Finset.univ.filter fun R : RandRows n T => P (fun i => R ⟨i.val, by omega⟩)).card : ℝ) ≤
        ((Finset.univ.filter fun R : RandRows n T => ¬ eventE F s hsn 0 α R).card : ℝ) := by
      exact_mod_cast hP_sub
    rw [heq1]
    have hpow_nonneg : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s := by positivity
    nlinarith
  have htot_pos : (0 : ℝ) < Fintype.card (RandRows n T) := Nat.cast_pos.mpr Fintype.card_pos
  have h44 := lemma_4_4 F hF hsn hα0 hαhalf
  calc ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s - 1) (by omega) 0 0 R ∧ eventE F s hsn 0 0 R ∧ ¬ eventE F s hsn 0 α R).card : ℝ) /
        (Fintype.card (RandRows n T) : ℝ)
      ≤ ((1 / 2 : ℝ) ^ s * ((Finset.univ.filter fun R : RandRows n T => ¬ eventE F s hsn 0 α R).card : ℝ)) /
          (Fintype.card (RandRows n T) : ℝ) := div_le_div_of_nonneg_right hcard_le htot_pos.le
    _ = (1 / 2 : ℝ) ^ s * (((Finset.univ.filter fun R : RandRows n T => ¬ eventE F s hsn 0 α R).card : ℝ) /
          (Fintype.card (RandRows n T) : ℝ)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ s * ((1 + 2 * α) * permMaxProb (n - s)) :=
          mul_le_mul_of_nonneg_left h44 (by positivity)
    _ = (1 + 2 * α) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s) := by ring

/-- Product lower bound `1 / 4 ≤ ∏_{k=1}^t (1 - (1/2)^k)` for all `t : ℕ`. -/
lemma prod_one_sub_half_pow_ge_quarter (t : ℕ) :
    (1 / 4 : ℝ) ≤ ∏ k ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) ^ k) := by
  have h1 : ∀ m : ℕ, 1 - (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ (m + 2) ≤
      ∏ k ∈ Finset.Icc 3 (m + 2), (1 - (1 / 2 : ℝ) ^ k) := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.reduceAdd, Finset.Icc_eq_empty (by omega : ¬ 3 ≤ 2), Finset.prod_empty]
      norm_num
    | succ m ih =>
      have hIcc : Finset.Icc 3 (m + 1 + 2) = insert (m + 3) (Finset.Icc 3 (m + 2)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
      have hfac_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ (m + 3) := by
        have : (1 / 2 : ℝ) ^ (m + 3) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      have h1' : (1 - (1 / 2 : ℝ) ^ (m + 3)) * (1 - (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ (m + 2)) ≤
          (1 - (1 / 2 : ℝ) ^ (m + 3)) * ∏ k ∈ Finset.Icc 3 (m + 2), (1 - (1 / 2 : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left ih hfac_nonneg
      have hpow : (1 / 2 : ℝ) ^ (m + 3) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 2) := by
        rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]; ring
      have h2' : 1 - (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ (m + 1 + 2) ≤
          (1 - (1 / 2 : ℝ) ^ (m + 3)) * (1 - (1 / 2 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ (m + 2)) := by
        rw [show m + 1 + 2 = m + 3 by omega, hpow]
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 2) := by positivity
        have hle : (1 / 2 : ℝ) ^ (m + 2) ≤ 1 / 4 := by
          calc (1 / 2 : ℝ) ^ (m + 2) = (1 / 2 : ℝ) ^ m * (1 / 2 : ℝ) ^ 2 := by rw [pow_add]
            _ ≤ 1 * (1 / 2 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
            _ = 1 / 4 := by norm_num
        nlinarith
      exact h2'.trans h1'
  match t with
  | 0 => simp; norm_num
  | 1 =>
    have : Finset.Icc 1 1 = {1} := by decide
    rw [this]; simp; norm_num
  | 2 =>
    have : Finset.Icc 1 2 = {1, 2} := by decide
    rw [this]; simp; norm_num
  | m + 3 =>
    have hsplit : Finset.Icc 1 (m + 3) = insert 1 (insert 2 (Finset.Icc 3 (m + 3))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have h3 := h1 (m + 1)
    rw [show m + 1 + 2 = m + 3 by omega] at h3
    have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (m + 3) := by positivity
    nlinarith

/-- Eq. (4.10): For `1 ≤ t ≤ n`, `0 < α < 1 / 2`, and `z : ℤ`,
`ℙ[¬ ℰ_z(0) ∧ ℰ(t) ∧ ¬ ℰ(t, α)] ≤ (1 + 2 * α) * (3 / 4) * permMaxProb (n - t)`. -/
lemma eq_4_10 {n T : ℕ} (F : FixedRows n T) (hF : LastTNonzero n T F)
    {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n) (z : ℤ) {α : ℝ} (hα0 : 0 < α) (hαhalf : α < 1 / 2) :
    ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) /
      (Fintype.card (RandRows n T) : ℝ) ≤
    (1 + 2 * α) * (3 / 4 : ℝ) * permMaxProb (n - t) := by
  classical
  -- Inductively descend from `s = t` to `s = 1` keeping `eventE F s _ 0 0 ∧ (eventE F t _ 0 0 ∧ ¬ eventE F t _ 0 α)`
  have hdesc : ∀ m : ℕ, (hm : m ≤ t - 1) →
      (∏ k ∈ Finset.Icc (t - m + 1) t, (1 - (1 / 2 : ℝ) ^ k)) *
        ((Finset.univ.filter fun R : RandRows n T =>
          eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) ≤
      ((Finset.univ.filter fun R : RandRows n T =>
        eventE F (t - m) (by omega) 0 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.sub_zero, Finset.Icc_eq_empty (by omega : ¬ t + 1 ≤ t), Finset.prod_empty, one_mul]
      have heq : (Finset.univ.filter fun R : RandRows n T =>
          eventE F t htn 0 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R) =
          (Finset.univ.filter fun R : RandRows n T =>
          eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R) := by
        ext R; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
      rw [heq]
    | succ m ih =>
      intro hm
      set s := t - m
      have hs1 : 1 ≤ s := by omega
      have hsn : s ≤ n := by omega
      have hsm1 : t - (m + 1) = s - 1 := by omega
      let P : (Fin (n - s) → Fin (n + T) → Bool) → Prop := fun Rtop =>
        eventE F s hsn 0 0 (topToFull s hsn Rtop (fun _ _ => false)) ∧
        eventE F t htn 0 0 (topToFull s hsn Rtop (fun _ _ => false)) ∧
        ¬ eventE F t htn 0 α (topToFull s hsn Rtop (fun _ _ => false))
      have hP_iff : ∀ R : RandRows n T,
          P (fun i => R ⟨i.val, by omega⟩) ↔
          (eventE F s hsn 0 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R) := by
        intro R
        have htop_s : ∀ i : Fin (n - s),
            topToFull s hsn (fun k => R ⟨k.val, by omega⟩) (fun _ _ => false) ⟨i.val, by omega⟩ =
            R ⟨i.val, by omega⟩ := by
          intro i; simp [topToFull, i.isLt]
        have htop_t : ∀ i : Fin (n - t),
            topToFull s hsn (fun k => R ⟨k.val, by omega⟩) (fun _ _ => false) ⟨i.val, by omega⟩ =
            R ⟨i.val, by omega⟩ := by
          intro i
          have hilt : i.val < n - s := by omega
          simp [topToFull, hilt]
        exact and_congr (eventE_eq_of_top_eq F hsn 0 0 _ R htop_s)
          (and_congr (eventE_eq_of_top_eq F htn 0 0 _ R htop_t)
            (not_congr (eventE_eq_of_top_eq F htn 0 α _ R htop_t)))
      have hstep := prob_step_eventE F hs1 hsn 0 P (fun _ h => h.1)
      have hIcc : Finset.Icc (t - (m + 1) + 1) t = insert s (Finset.Icc (t - m + 1) t) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_assoc]
      have hfac_nonneg : 0 ≤ 1 - (1 / 2 : ℝ) ^ s := by
        have : (1 / 2 : ℝ) ^ s ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        linarith
      calc (1 - (1 / 2 : ℝ) ^ s) * ((∏ k ∈ Finset.Icc (t - m + 1) t, (1 - (1 / 2 : ℝ) ^ k)) *
              ((Finset.univ.filter fun R : RandRows n T =>
                eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ))
          ≤ (1 - (1 / 2 : ℝ) ^ s) *
              ((Finset.univ.filter fun R : RandRows n T =>
                eventE F s hsn 0 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) :=
            mul_le_mul_of_nonneg_left (ih (by omega)) hfac_nonneg
        _ = (1 - (1 / 2 : ℝ) ^ s) *
              ((Finset.univ.filter fun R : RandRows n T => P (fun i => R ⟨i.val, by omega⟩)).card : ℝ) := by
            congr 3; ext R; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP_iff]
        _ ≤ ((Finset.univ.filter fun R : RandRows n T =>
              eventE F (s - 1) (by omega) 0 0 R ∧ P (fun i => R ⟨i.val, by omega⟩)).card : ℝ) := hstep
        _ ≤ ((Finset.univ.filter fun R : RandRows n T =>
              eventE F (t - (m + 1)) (by omega) 0 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) := by
            have hsub : (Finset.univ.filter fun R : RandRows n T =>
                eventE F (s - 1) (by omega) 0 0 R ∧ P (fun i => R ⟨i.val, by omega⟩)) ⊆
                (Finset.univ.filter fun R : RandRows n T =>
                eventE F (t - (m + 1)) (by omega) 0 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R) := by
              intro R hR
              obtain ⟨hE1, hP⟩ := (Finset.mem_filter.mp hR).2
              have hP' := (hP_iff R).mp hP
              refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hP'.2.1, hP'.2.2⟩
              exact (eventE_congr_s F (by omega) (by omega) hsm1 0 0 R).mpr hE1
            exact_mod_cast Finset.card_le_card hsub
  -- One final step from `s = 1` to `s = 0` with target `z`
  have h1 := hdesc (t - 1) le_rfl
  have htm : t - (t - 1) = 1 := by omega
  let P1 : (Fin (n - 1) → Fin (n + T) → Bool) → Prop := fun Rtop =>
    eventE F 1 (by omega) 0 0 (topToFull 1 (by omega) Rtop (fun _ _ => false)) ∧
    eventE F t htn 0 0 (topToFull 1 (by omega) Rtop (fun _ _ => false)) ∧
    ¬ eventE F t htn 0 α (topToFull 1 (by omega) Rtop (fun _ _ => false))
  have hP1_iff : ∀ R : RandRows n T,
      P1 (fun i => R ⟨i.val, by omega⟩) ↔
      (eventE F 1 (by omega) 0 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R) := by
    intro R
    have htop_1 : ∀ i : Fin (n - 1),
        topToFull 1 (by omega) (fun k => R ⟨k.val, by omega⟩) (fun _ _ => false) ⟨i.val, by omega⟩ =
        R ⟨i.val, by omega⟩ := by
      intro i; simp [topToFull, i.isLt]
    have htop_t : ∀ i : Fin (n - t),
        topToFull 1 (by omega) (fun k => R ⟨k.val, by omega⟩) (fun _ _ => false) ⟨i.val, by omega⟩ =
        R ⟨i.val, by omega⟩ := by
      intro i
      have hilt : i.val < n - 1 := by omega
      simp [topToFull, hilt]
    exact and_congr (eventE_eq_of_top_eq F (by omega) 0 0 _ R htop_1)
      (and_congr (eventE_eq_of_top_eq F htn 0 0 _ R htop_t)
        (not_congr (eventE_eq_of_top_eq F htn 0 α _ R htop_t)))
  have hstep0 := prob_step_eventE F le_rfl (by omega : 1 ≤ n) z P1 (fun _ h => h.1)
  have hgood_ge : (1 / 4 : ℝ) *
      ((Finset.univ.filter fun R : RandRows n T => eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) ≤
      ((Finset.univ.filter fun R : RandRows n T =>
        eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) := by
    have hIcc_full : Finset.Icc 1 t = insert 1 (Finset.Icc (t - (t - 1) + 1) t) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hprod_eq : ∏ k ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) ^ k) =
        (1 - (1 / 2 : ℝ) ^ 1) * ∏ k ∈ Finset.Icc (t - (t - 1) + 1) t, (1 - (1 / 2 : ℝ) ^ k) := by
      rw [hIcc_full, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
    calc (1 / 4 : ℝ) *
          ((Finset.univ.filter fun R : RandRows n T => eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ)
        ≤ (∏ k ∈ Finset.Icc 1 t, (1 - (1 / 2 : ℝ) ^ k)) *
            ((Finset.univ.filter fun R : RandRows n T => eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) :=
          mul_le_mul_of_nonneg_right (prod_one_sub_half_pow_ge_quarter t) (Nat.cast_nonneg _)
      _ = (1 - (1 / 2 : ℝ) ^ 1) *
            ((∏ k ∈ Finset.Icc (t - (t - 1) + 1) t, (1 - (1 / 2 : ℝ) ^ k)) *
              ((Finset.univ.filter fun R : RandRows n T => eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ)) := by
          rw [hprod_eq, mul_assoc]
      _ ≤ (1 - (1 / 2 : ℝ) ^ 1) *
            ((Finset.univ.filter fun R : RandRows n T =>
              eventE F (t - (t - 1)) (by omega) 0 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) :=
          mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = (1 - (1 / 2 : ℝ) ^ 1) *
            ((Finset.univ.filter fun R : RandRows n T => P1 (fun i => R ⟨i.val, by omega⟩)).card : ℝ) := by
          congr 3; ext R
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP1_iff]
          exact and_congr (eventE_congr_s F (by omega) (by omega) htm 0 0 R) Iff.rfl
      _ ≤ ((Finset.univ.filter fun R : RandRows n T =>
            eventE F (1 - 1) (by omega) z 0 R ∧ P1 (fun i => R ⟨i.val, by omega⟩)).card : ℝ) := hstep0
      _ ≤ ((Finset.univ.filter fun R : RandRows n T =>
            eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) := by
          have hsub : (Finset.univ.filter fun R : RandRows n T =>
              eventE F (1 - 1) (by omega) z 0 R ∧ P1 (fun i => R ⟨i.val, by omega⟩)) ⊆
              (Finset.univ.filter fun R : RandRows n T =>
              eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R) := by
            intro R hR
            obtain ⟨hE0, hP1⟩ := (Finset.mem_filter.mp hR).2
            have hP1' := (hP1_iff R).mp hP1
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hE0, hP1'.2.1, hP1'.2.2⟩
          exact_mod_cast Finset.card_le_card hsub
  have hcard_split :
      (Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card +
      (Finset.univ.filter fun R : RandRows n T =>
        eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card =
      (Finset.univ.filter fun R : RandRows n T => eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext R; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    · exact Finset.disjoint_left.mpr fun R h1 h2 =>
        (Finset.mem_filter.mp h1).2.1 (Finset.mem_filter.mp h2).2.1
  have hsplitR : ((Finset.univ.filter fun R : RandRows n T =>
      ¬ eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) +
      ((Finset.univ.filter fun R : RandRows n T =>
      eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) =
      ((Finset.univ.filter fun R : RandRows n T => eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) := by
    exact_mod_cast hcard_split
  have hsub_t : ((Finset.univ.filter fun R : RandRows n T => eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) ≤
      ((Finset.univ.filter fun R : RandRows n T => ¬ eventE F t htn 0 α R).card : ℝ) := by
    have hsub : (Finset.univ.filter fun R : RandRows n T => eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R) ⊆
        (Finset.univ.filter fun R : RandRows n T => ¬ eventE F t htn 0 α R) := fun R hR =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hR).2.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have htot_pos : (0 : ℝ) < Fintype.card (RandRows n T) := Nat.cast_pos.mpr Fintype.card_pos
  have h44 := lemma_4_4 F hF htn hα0 hαhalf
  calc ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F t htn 0 0 R ∧ ¬ eventE F t htn 0 α R).card : ℝ) /
        (Fintype.card (RandRows n T) : ℝ)
      ≤ ((3 / 4 : ℝ) * ((Finset.univ.filter fun R : RandRows n T => ¬ eventE F t htn 0 α R).card : ℝ)) /
          (Fintype.card (RandRows n T) : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) htot_pos.le
    _ = (3 / 4 : ℝ) * (((Finset.univ.filter fun R : RandRows n T => ¬ eventE F t htn 0 α R).card : ℝ) /
          (Fintype.card (RandRows n T) : ℝ)) := by ring
    _ ≤ (3 / 4 : ℝ) * ((1 + 2 * α) * permMaxProb (n - t)) :=
        mul_le_mul_of_nonneg_left h44 (by norm_num)
    _ = (1 + 2 * α) * (3 / 4 : ℝ) * permMaxProb (n - t) := by ring

/-- Descending sequence `α_s` for `t = 16`, `α_16 = 1 / 600`, satisfying `α_{s-1} = α_s / (4 * s)`. -/
noncomputable def alphaSeq (s : ℕ) : ℝ :=
  if s ≤ 16 then (1 / 600 : ℝ) / ((4 : ℝ) ^ (16 - s) * ((Nat.factorial 16 / Nat.factorial s : ℕ) : ℝ))
  else 1 / 600

lemma alphaSeq_pos (s : ℕ) : 0 < alphaSeq s := by
  unfold alphaSeq
  split_ifs with h
  · have hdiv_pos : 0 < Nat.factorial 16 / Nat.factorial s :=
      Nat.div_pos (Nat.factorial_le h) (Nat.factorial_pos s)
    have hR : (0 : ℝ) < ((Nat.factorial 16 / Nat.factorial s : ℕ) : ℝ) := Nat.cast_pos.mpr hdiv_pos
    positivity
  · norm_num

lemma alphaSeq_le_16 (s : ℕ) (hs : s ≤ 16) : alphaSeq s ≤ 1 / 600 := by
  unfold alphaSeq
  simp only [hs, ↓reduceIte]
  have hdiv_ge : 1 ≤ Nat.factorial 16 / Nat.factorial s :=
    Nat.div_pos (Nat.factorial_le hs) (Nat.factorial_pos s)
  have h1 : (1 : ℝ) ≤ (4 : ℝ) ^ (16 - s) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ((Nat.factorial 16 / Nat.factorial s : ℕ) : ℝ) := by exact_mod_cast hdiv_ge
  have hden : (1 : ℝ) ≤ (4 : ℝ) ^ (16 - s) * ((Nat.factorial 16 / Nat.factorial s : ℕ) : ℝ) := by
    nlinarith
  exact div_le_self (by norm_num) hden

lemma alphaSeq_16 : alphaSeq 16 = 1 / 600 := by
  unfold alphaSeq
  simp [Nat.div_self (Nat.factorial_pos 16)]

lemma alphaSeq_step {s : ℕ} (hs1 : 1 ≤ s) (hs16 : s ≤ 16) :
    alphaSeq (s - 1) = alphaSeq s / (4 * (s : ℝ)) := by
  unfold alphaSeq
  have hsm1 : s - 1 ≤ 16 := by omega
  simp only [hs16, hsm1, ↓reduceIte]
  have hpow : (4 : ℝ) ^ (16 - (s - 1)) = 4 * (4 : ℝ) ^ (16 - s) := by
    rw [show 16 - (s - 1) = (16 - s) + 1 by omega, pow_succ]; ring
  have hfac_dvd : Nat.factorial s ∣ Nat.factorial 16 := Nat.factorial_dvd_factorial hs16
  have hfac_sm1_dvd : Nat.factorial (s - 1) ∣ Nat.factorial 16 := Nat.factorial_dvd_factorial hsm1
  have hfac_step : Nat.factorial s = s * Nat.factorial (s - 1) := by
    cases s with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  have hdiv_eq : Nat.factorial 16 / Nat.factorial (s - 1) =
      s * (Nat.factorial 16 / Nat.factorial s) := by
    have hmul1 := Nat.mul_div_cancel' hfac_dvd
    have hmul2 := Nat.mul_div_cancel' hfac_sm1_dvd
    have hne : Nat.factorial (s - 1) ≠ 0 := (Nat.factorial_pos _).ne'
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (s - 1))
    calc Nat.factorial (s - 1) * (Nat.factorial 16 / Nat.factorial (s - 1))
        = Nat.factorial 16 := hmul2
      _ = Nat.factorial s * (Nat.factorial 16 / Nat.factorial s) := hmul1.symm
      _ = (s * Nat.factorial (s - 1)) * (Nat.factorial 16 / Nat.factorial s) := by rw [hfac_step]
      _ = Nat.factorial (s - 1) * (s * (Nat.factorial 16 / Nat.factorial s)) := by ring
  have hdiv_eqR : ((Nat.factorial 16 / Nat.factorial (s - 1) : ℕ) : ℝ) =
      (s : ℝ) * ((Nat.factorial 16 / Nat.factorial s : ℕ) : ℝ) := by
    exact_mod_cast hdiv_eq
  rw [hpow, hdiv_eqR]
  have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdiv_ne : ((Nat.factorial 16 / Nat.factorial s : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.div_pos (Nat.factorial_le hs16) (Nat.factorial_pos s)).ne'
  have h4_ne : (4 : ℝ) ^ (16 - s) ≠ 0 := by positivity
  field_simp [hs_ne, hdiv_ne, h4_ne]

lemma alphaSeq_mono {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) (h2 : s₂ ≤ 16) : alphaSeq s₁ ≤ alphaSeq s₂ := by
  induction s₂ with
  | zero =>
    have : s₁ = 0 := by omega
    subst this; exact le_rfl
  | succ m ih =>
    by_cases heq : s₁ = m + 1
    · subst heq; exact le_rfl
    · have h1 : s₁ ≤ m := by omega
      have hstep := alphaSeq_step (s := m + 1) (by omega) h2
      have hstep' : alphaSeq m = alphaSeq (m + 1) / (4 * ((m + 1 : ℕ) : ℝ)) := by simpa using hstep
      have hle : alphaSeq m ≤ alphaSeq (m + 1) := by
        rw [hstep']
        have hden : (1 : ℝ) ≤ 4 * ((m + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
          linarith
        exact div_le_self (alphaSeq_pos (m + 1)).le hden
      exact (ih h1 (by omega)).trans hle

/-- Event decomposition (Eq. 4.6–4.8) for `theorem_2_2`. -/
lemma permProb_event_decomp {n T : ℕ} (F : FixedRows n T) (hF : LastTNonzero n T F)
    (hn16 : 16 ≤ n) (z : ℤ) :
    ((Finset.univ.filter fun R : RandRows n T => (combineMat F R).permanent = z).card : ℝ) ≤
      ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F 16 hn16 0 0 R ∧ ¬ eventE F 16 hn16 0 (alphaSeq 16) R).card : ℝ) +
      ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F 0 (Nat.zero_le n) z (alphaSeq 1 / (4 * (1 : ℝ))) R ∧ eventE F 1 (by omega) 0 (alphaSeq 1) R).card : ℝ) +
      (∑ s ∈ (Finset.Icc 2 16).attach, ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s.1 - 1) (by have := (Finset.mem_Icc.mp s.2).2; omega) 0 (alphaSeq s.1 / (4 * (s.1 : ℝ))) R ∧
        eventE F s.1 (by have := (Finset.mem_Icc.mp s.2).2; omega) 0 (alphaSeq s.1) R).card : ℝ)) +
      (∑ s ∈ (Finset.Icc 17 n).attach, ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s.1 - 1) (by have := (Finset.mem_Icc.mp s.2).2; omega) 0 0 R ∧
        eventE F s.1 (Finset.mem_Icc.mp s.2).2 0 0 R ∧
        ¬ eventE F s.1 (Finset.mem_Icc.mp s.2).2 0 (alphaSeq 16) R).card : ℝ)) +
      (∑ s ∈ (Finset.Icc 17 n).attach, ((Finset.univ.filter fun R : RandRows n T =>
        ¬ eventE F (s.1 - 1) (by have := (Finset.mem_Icc.mp s.2).2; omega) 0 (alphaSeq 16 / (4 * (s.1 : ℝ))) R ∧
        eventE F s.1 (Finset.mem_Icc.mp s.2).2 0 (alphaSeq 16) R).card : ℝ)) := by
  classical
  let badZ := Finset.univ.filter fun R : RandRows n T => (combineMat F R).permanent = z
  let A_t := Finset.univ.filter fun R : RandRows n T =>
    ¬ eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F 16 hn16 0 0 R ∧ ¬ eventE F 16 hn16 0 (alphaSeq 16) R
  let B_1 := Finset.univ.filter fun R : RandRows n T =>
    ¬ eventE F 0 (Nat.zero_le n) z (alphaSeq 1 / (4 * (1 : ℝ))) R ∧ eventE F 1 (by omega) 0 (alphaSeq 1) R
  let B_low (s : ℕ) (hs : s ≤ n) := Finset.univ.filter fun R : RandRows n T =>
    ¬ eventE F (s - 1) (by omega) 0 (alphaSeq s / (4 * (s : ℝ))) R ∧ eventE F s hs 0 (alphaSeq s) R
  let C_hi (s : ℕ) (hs : s ≤ n) := Finset.univ.filter fun R : RandRows n T =>
    ¬ eventE F (s - 1) (by omega) 0 0 R ∧ eventE F s hs 0 0 R ∧ ¬ eventE F s hs 0 (alphaSeq 16) R
  let D_hi (s : ℕ) (hs : s ≤ n) := Finset.univ.filter fun R : RandRows n T =>
    ¬ eventE F (s - 1) (by omega) 0 (alphaSeq 16 / (4 * (s : ℝ))) R ∧ eventE F s hs 0 (alphaSeq 16) R
  have hpt : ∀ R : RandRows n T, R ∈ badZ →
      R ∈ A_t ∨ R ∈ B_1 ∨
      (∃ s ∈ (Finset.Icc 2 16).attach, R ∈ B_low s.1 (by have := (Finset.mem_Icc.mp s.2).2; omega)) ∨
      (∃ s ∈ (Finset.Icc 17 n).attach, R ∈ C_hi s.1 (Finset.mem_Icc.mp s.2).2) ∨
      (∃ s ∈ (Finset.Icc 17 n).attach, R ∈ D_hi s.1 (Finset.mem_Icc.mp s.2).2) := by
    intro R hR
    have hnotE0 : ¬ eventE F 0 (Nat.zero_le n) z 0 R := by
      rw [eventE_zero_iff]; push Not; exact (Finset.mem_filter.mp hR).2
    have hEn : eventE F n le_rfl 0 0 R := eventE_n_holds F hF R
    by_cases hE16 : eventE F 16 hn16 0 0 R
    · by_cases hE16a : eventE F 16 hn16 0 (alphaSeq 16) R
      · by_cases hall : ∀ s : ℕ, (hs : s ≤ 16) → 1 ≤ s → eventE F s (by omega) 0 (alphaSeq s) R
        · right; left
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hall 1 (by omega) le_rfl⟩
          intro h
          exact hnotE0 (eventE_mono_alpha F (Nat.zero_le n) z (by have := alphaSeq_pos 1; positivity) h)
        · push Not at hall
          let Sbad := (Finset.Icc 1 15).filter fun k =>
            ∃ hk : k ≤ n, ¬ eventE F k hk 0 (alphaSeq k) R
          have hSbad_ne : Sbad.Nonempty := by
            obtain ⟨k, hk16, hk1, hknot⟩ := hall
            have hk15 : k ≤ 15 := by
              by_contra hgt
              have hkeq : k = 16 := by omega
              subst hkeq; exact hknot hE16a
            exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk1, hk15⟩, by omega, hknot⟩⟩
          let k0 := Sbad.max' hSbad_ne
          have hk0_mem : k0 ∈ Sbad := Finset.max'_mem Sbad hSbad_ne
          have hk0_range := Finset.mem_Icc.mp (Finset.mem_filter.mp hk0_mem).1
          obtain ⟨hk0n, hk0not⟩ := (Finset.mem_filter.mp hk0_mem).2
          have hs_mem : k0 + 1 ∈ Finset.Icc 2 16 := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hs_holds : eventE F (k0 + 1) (by omega) 0 (alphaSeq (k0 + 1)) R := by
            by_cases h16 : k0 + 1 = 16
            · have hE' : eventE F (k0 + 1) (by omega) 0 (alphaSeq 16) R :=
                (eventE_congr_s F (by omega) hn16 h16 0 (alphaSeq 16) R).mpr hE16a
              have hαeq : alphaSeq (k0 + 1) = alphaSeq 16 := congrArg alphaSeq h16
              rwa [hαeq]
            · by_contra hnot
              have hmem : k0 + 1 ∈ Sbad :=
                Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hnot⟩
              have hle := Finset.le_max' Sbad (k0 + 1) hmem
              omega
          right; right; left
          refine ⟨⟨k0 + 1, hs_mem⟩, Finset.mem_attach _ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hs_holds⟩⟩
          have hstep_a := alphaSeq_step (s := k0 + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hstep_a ⊢
          rw [← hstep_a]
          exact hk0not
      · left
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnotE0, hE16, hE16a⟩
    · let Sgood := (Finset.Icc 17 n).filter fun s =>
        ∃ hs : s ≤ n, eventE F s hs 0 0 R
      have hSgood_ne : Sgood.Nonempty := by
        by_cases h16n : n = 16
        · subst h16n; exact absurd hEn hE16
        · exact ⟨n, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, le_rfl, hEn⟩⟩
      let s0 := Sgood.min' hSgood_ne
      have hs0_mem : s0 ∈ Sgood := Finset.min'_mem Sgood hSgood_ne
      have hs0_range := Finset.mem_Icc.mp (Finset.mem_filter.mp hs0_mem).1
      obtain ⟨hs0n, hs0holds⟩ := (Finset.mem_filter.mp hs0_mem).2
      have hsm1_not : ¬ eventE F (s0 - 1) (by omega) 0 0 R := by
        by_cases h17 : s0 = 17
        · have h16' : s0 - 1 = 16 := by omega
          exact (eventE_congr_s F (by omega) hn16 h16' 0 0 R).not.mpr hE16
        · intro hholds
          have hmem : s0 - 1 ∈ Sgood :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, hholds⟩
          have hle := Finset.min'_le Sgood (s0 - 1) hmem
          omega
      by_cases hs0a : eventE F s0 hs0n 0 (alphaSeq 16) R
      · right; right; right; right
        refine ⟨⟨s0, Finset.mem_Icc.mpr hs0_range⟩, Finset.mem_attach _ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hs0a⟩⟩
        intro h
        have hpos : (0 : ℝ) ≤ alphaSeq 16 / (4 * (s0 : ℝ)) := by
          have := alphaSeq_pos 16; positivity
        exact hsm1_not (eventE_mono_alpha F (by omega) 0 hpos h)
      · right; right; right; left
        exact ⟨⟨s0, Finset.mem_Icc.mpr hs0_range⟩, Finset.mem_attach _ _,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm1_not, hs0holds, hs0a⟩⟩
  have hind : ∀ R : RandRows n T,
      (if R ∈ badZ then (1 : ℝ) else 0) ≤
      (if R ∈ A_t then (1 : ℝ) else 0) + (if R ∈ B_1 then (1 : ℝ) else 0) +
      (∑ s ∈ (Finset.Icc 2 16).attach, if R ∈ B_low s.1 (by have := (Finset.mem_Icc.mp s.2).2; omega) then (1 : ℝ) else 0) +
      (∑ s ∈ (Finset.Icc 17 n).attach, if R ∈ C_hi s.1 (Finset.mem_Icc.mp s.2).2 then (1 : ℝ) else 0) +
      (∑ s ∈ (Finset.Icc 17 n).attach, if R ∈ D_hi s.1 (Finset.mem_Icc.mp s.2).2 then (1 : ℝ) else 0) := by
    intro R
    have hnn1 : 0 ≤ (if R ∈ A_t then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hnn2 : 0 ≤ (if R ∈ B_1 then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    have hnn3 : 0 ≤ ∑ s ∈ (Finset.Icc 2 16).attach,
        if R ∈ B_low s.1 (by have := (Finset.mem_Icc.mp s.2).2; omega) then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hnn4 : 0 ≤ ∑ s ∈ (Finset.Icc 17 n).attach,
        if R ∈ C_hi s.1 (Finset.mem_Icc.mp s.2).2 then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    have hnn5 : 0 ≤ ∑ s ∈ (Finset.Icc 17 n).attach,
        if R ∈ D_hi s.1 (Finset.mem_Icc.mp s.2).2 then (1 : ℝ) else 0 :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
    by_cases hR : R ∈ badZ
    · simp only [hR, ↓reduceIte]
      rcases hpt R hR with h | h | ⟨s, hs, h⟩ | ⟨s, hs, h⟩ | ⟨s, hs, h⟩
      · simp only [h, ↓reduceIte]; linarith
      · simp only [h, ↓reduceIte]; linarith
      · have h1 : (1 : ℝ) ≤ ∑ s' ∈ (Finset.Icc 2 16).attach,
            if R ∈ B_low s'.1 (by have := (Finset.mem_Icc.mp s'.2).2; omega) then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum (f := fun s' : {x // x ∈ Finset.Icc 2 16} =>
            if R ∈ B_low s'.1 (by have := (Finset.mem_Icc.mp s'.2).2; omega) then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hs
          simpa [h] using this
        linarith
      · have h1 : (1 : ℝ) ≤ ∑ s' ∈ (Finset.Icc 17 n).attach,
            if R ∈ C_hi s'.1 (Finset.mem_Icc.mp s'.2).2 then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum (f := fun s' : {x // x ∈ Finset.Icc 17 n} =>
            if R ∈ C_hi s'.1 (Finset.mem_Icc.mp s'.2).2 then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hs
          simpa [h] using this
        linarith
      · have h1 : (1 : ℝ) ≤ ∑ s' ∈ (Finset.Icc 17 n).attach,
            if R ∈ D_hi s'.1 (Finset.mem_Icc.mp s'.2).2 then (1 : ℝ) else 0 := by
          have := Finset.single_le_sum (f := fun s' : {x // x ∈ Finset.Icc 17 n} =>
            if R ∈ D_hi s'.1 (Finset.mem_Icc.mp s'.2).2 then (1 : ℝ) else 0)
            (fun _ _ => by split_ifs <;> norm_num) hs
          simpa [h] using this
        linarith
    · simp only [hR, ↓reduceIte]; linarith
  have hcard_sum : ∀ S : Finset (RandRows n T),
      (∑ R : RandRows n T, if R ∈ S then (1 : ℝ) else 0) = (S.card : ℝ) := by
    intro S
    simp only [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hswap1 : (∑ R : RandRows n T, ∑ s ∈ (Finset.Icc 2 16).attach,
      if R ∈ B_low s.1 (by have := (Finset.mem_Icc.mp s.2).2; omega) then (1 : ℝ) else 0) =
      ∑ s ∈ (Finset.Icc 2 16).attach, ((B_low s.1 (by have := (Finset.mem_Icc.mp s.2).2; omega)).card : ℝ) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => hcard_sum _
  have hswap2 : (∑ R : RandRows n T, ∑ s ∈ (Finset.Icc 17 n).attach,
      if R ∈ C_hi s.1 (Finset.mem_Icc.mp s.2).2 then (1 : ℝ) else 0) =
      ∑ s ∈ (Finset.Icc 17 n).attach, ((C_hi s.1 (Finset.mem_Icc.mp s.2).2).card : ℝ) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => hcard_sum _
  have hswap3 : (∑ R : RandRows n T, ∑ s ∈ (Finset.Icc 17 n).attach,
      if R ∈ D_hi s.1 (Finset.mem_Icc.mp s.2).2 then (1 : ℝ) else 0) =
      ∑ s ∈ (Finset.Icc 17 n).attach, ((D_hi s.1 (Finset.mem_Icc.mp s.2).2).card : ℝ) := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun s _ => hcard_sum _
  have hsum' := Finset.sum_le_sum (s := Finset.univ) fun R _ => hind R
  simp only [Finset.sum_add_distrib] at hsum'
  rw [hcard_sum badZ, hcard_sum A_t, hcard_sum B_1, hswap1, hswap2, hswap3] at hsum'
  exact hsum'

/-- Theorem 2.2 (explicit form for `p = 1/2`, `t = 16`, `ε = 1/200`):
there exist `δ > 0` and `N : ℕ` (`N ≥ 16`) such that for all `n ≥ N`,
`permMaxProb n ≤ exp(-δ * n) + (1/200) * ∑_{s=1}^{16} (1/2)^s permMaxProb (n - s)
  + (1 + 1/200) * (3/4) * permMaxProb (n - 16)
  + (1 + 1/200) * ∑_{s=17}^n (1/2)^s permMaxProb (n - s)`. -/
theorem theorem_2_2 :
    ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧ 16 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      permMaxProb n ≤
        Real.exp (-δ * (n : ℝ)) +
        (1 / 200 : ℝ) * (∑ s ∈ Finset.Icc 1 16, (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) +
        (1 + 1 / 200 : ℝ) * (3 / 4 : ℝ) * permMaxProb (n - 16) +
        (1 + 1 / 200 : ℝ) * (∑ s ∈ Finset.Icc 17 n, (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) := by
  have hαmin_pos : 0 < alphaSeq 1 := alphaSeq_pos 1
  have hαmin_le : ∀ s : ℕ, 1 ≤ s → s ≤ 16 → alphaSeq 1 ≤ alphaSeq s :=
    fun s hs1 hs16 => alphaSeq_mono hs1 hs16
  obtain ⟨νmin, hνmin_pos, hνmin_le⟩ :
      ∃ νmin : ℝ, 0 < νmin ∧
        ∀ α : ℝ, alphaSeq 1 ≤ α → νmin ≤ min (1 / 32 : ℝ) ((α ^ 2 / 32000) ^ 2) := by
    refine ⟨min (1 / 32 : ℝ) (((alphaSeq 1) ^ 2 / 32000) ^ 2),
      lt_min (by norm_num) (by positivity), ?_⟩
    intro α hα
    apply le_min (min_le_left _ _)
    refine (min_le_right _ _).trans ?_
    have hsq : (alphaSeq 1) ^ 2 ≤ α ^ 2 := by nlinarith
    have hdiv : (alphaSeq 1) ^ 2 / 32000 ≤ α ^ 2 / 32000 := by linarith
    nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨δ, hδ_pos, h2δ⟩ : ∃ δ : ℝ, 0 < δ ∧ 2 * δ = νmin * Real.log 2 / 2 :=
    ⟨νmin * Real.log 2 / 4, by positivity, by ring⟩
  -- Choose `N` large enough for `lemma_4_5` on all `α ≥ alphaSeq 1` and for `4 * n * exp(-2*δ*n) ≤ exp(-δ*n)`
  let N : ℕ := max 16 (max (Nat.ceil (2 * (2 / alphaSeq 1 + 1) / νmin)) (Nat.ceil (8 / δ ^ 2)))
  refine ⟨δ, N, hδ_pos, le_max_left _ _, ?_⟩
  intro n hnN
  have hn16 : 16 ≤ n := (le_max_left _ _).trans hnN
  have hn_l45 : 2 / alphaSeq 1 + 1 ≤ νmin * ((n : ℝ) / 2) := by
    have h1 : (Nat.ceil (2 * (2 / alphaSeq 1 + 1) / νmin) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hnN
    have h2 : 2 * (2 / alphaSeq 1 + 1) / νmin ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    rw [div_le_iff₀ hνmin_pos] at h2
    linarith
  have hn_exp : 4 * (n : ℝ) * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ)) ≤
      Real.exp (-δ * (n : ℝ)) := by
    have h1 : (Nat.ceil (8 / δ ^ 2) : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hnN
    have h2 : 8 / δ ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans h1
    have h3 : 8 ≤ (n : ℝ) * δ ^ 2 := (div_le_iff₀ (by positivity)).mp h2
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have h4n_le : 4 * (n : ℝ) ≤ Real.exp (δ * (n : ℝ)) := by
      have hexp := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ δ * (n : ℝ)) 3
      simp [Finset.sum_range_succ, Nat.factorial] at hexp
      nlinarith
    have hsplit : Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ)) =
        Real.exp (-δ * (n : ℝ)) * Real.exp (-(δ * (n : ℝ))) := by
      rw [← Real.exp_add]; congr 1; rw [← h2δ]; ring
    rw [hsplit]
    have hprod : 4 * (n : ℝ) * Real.exp (-(δ * (n : ℝ))) ≤ 1 := by
      rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
      exact h4n_le
    have := Real.exp_pos (-δ * (n : ℝ))
    nlinarith
  -- Bound `permProb n T F z` for arbitrary valid `(T, F, z)`
  apply permMaxProb_le_of
  intro T F z hF
  have htot_pos : (0 : ℝ) < Fintype.card (RandRows n T) := Nat.cast_pos.mpr Fintype.card_pos
  -- Step 1: Event decomposition (Eq. 4.6, 4.7, 4.8)
  -- For any `R` with `(combineMat F R).permanent = z`, `¬ eventE 0 z 0 R` and `eventE n 0 0 R` hold.
  let badZ := Finset.univ.filter fun R : RandRows n T => (combineMat F R).permanent = z
  let A_t := Finset.univ.filter fun R : RandRows n T =>
    ¬ eventE F 0 (Nat.zero_le n) z 0 R ∧ eventE F 16 hn16 0 0 R ∧ ¬ eventE F 16 hn16 0 (alphaSeq 16) R
  let B_1 := Finset.univ.filter fun R : RandRows n T =>
    ¬ eventE F 0 (Nat.zero_le n) z (alphaSeq 1 / (4 * (1 : ℝ))) R ∧ eventE F 1 (by omega) 0 (alphaSeq 1) R
  let B_low (s : ℕ) (hs : s ≤ n) := Finset.univ.filter fun R : RandRows n T =>
    ¬ eventE F (s - 1) (by omega) 0 (alphaSeq s / (4 * (s : ℝ))) R ∧ eventE F s hs 0 (alphaSeq s) R
  let C_hi (s : ℕ) (hs : s ≤ n) := Finset.univ.filter fun R : RandRows n T =>
    ¬ eventE F (s - 1) (by omega) 0 0 R ∧ eventE F s hs 0 0 R ∧ ¬ eventE F s hs 0 (alphaSeq 16) R
  let D_hi (s : ℕ) (hs : s ≤ n) := Finset.univ.filter fun R : RandRows n T =>
    ¬ eventE F (s - 1) (by omega) 0 (alphaSeq 16 / (4 * (s : ℝ))) R ∧ eventE F s hs 0 (alphaSeq 16) R
  have hcover : (badZ.card : ℝ) ≤
      (A_t.card : ℝ) + (B_1.card : ℝ) +
      (∑ s ∈ (Finset.Icc 2 16).attach, ((B_low s.1 (by have := (Finset.mem_Icc.mp s.2).2; omega)).card : ℝ)) +
      (∑ s ∈ (Finset.Icc 17 n).attach, ((C_hi s.1 (Finset.mem_Icc.mp s.2).2).card : ℝ)) +
      (∑ s ∈ (Finset.Icc 17 n).attach, ((D_hi s.1 (Finset.mem_Icc.mp s.2).2).card : ℝ)) :=
    permProb_event_decomp F hF hn16 z
  -- Helper: `lemma_4_5` applies to any `α ∈ [alphaSeq 1, 1/600]` with error bounded by `4 * exp(-(νmin * log 2 / 2) * n)`
  have hl45_unif : ∀ (s : ℕ) (hs1 : 1 ≤ s) (hsn : s ≤ n) (z' : ℤ) (α : ℝ),
      alphaSeq 1 ≤ α → α ≤ 1 / 600 →
      ((Finset.univ.filter fun R : RandRows n T =>
          ¬ eventE F (s - 1) (by omega) z' (α / (4 * (s : ℝ))) R ∧ eventE F s hsn 0 α R).card : ℝ) /
        (Fintype.card (RandRows n T) : ℝ) ≤
      (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s) +
        4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ)) := by
    intro s hs1 hsn z' α hα_lo hα_hi
    have hα0 : 0 < α := lt_of_lt_of_le hαmin_pos hα_lo
    have hα1 : α ≤ 1 := hα_hi.trans (by norm_num)
    have hν_ge : νmin ≤ min (1 / 32 : ℝ) ((α ^ 2 / 32000) ^ 2) := hνmin_le α hα_lo
    have hn_α : 2 / α + 1 ≤ min (1 / 32 : ℝ) ((α ^ 2 / 32000) ^ 2) * ((n : ℝ) / 2) := by
      have hinv : 2 / α ≤ 2 / alphaSeq 1 := div_le_div_of_nonneg_left (by norm_num) hαmin_pos hα_lo
      have hmul : νmin * ((n : ℝ) / 2) ≤ min (1 / 32 : ℝ) ((α ^ 2 / 32000) ^ 2) * ((n : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hν_ge (by positivity)
      linarith
    have h45 := lemma_4_5 F hF hs1 hsn z' hα0 hα1 hn_α
    have hterm1 : α * (1 / 2 : ℝ) ^ s * permMaxProb (n - s) ≤
        (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s) := by
      have := permMaxProb_nonneg (n - s)
      apply mul_le_mul_of_nonneg_right _ this
      apply mul_le_mul_of_nonneg_right hα_hi (by positivity)
    have hterm2 : 4 * Real.exp (-(min (1 / 32 : ℝ) ((α ^ 2 / 32000) ^ 2) * Real.log 2 / 2) * (n : ℝ)) ≤
        4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
      have hrate : νmin * Real.log 2 / 2 ≤ min (1 / 32 : ℝ) ((α ^ 2 / 32000) ^ 2) * Real.log 2 / 2 := by
        nlinarith
      nlinarith
    linarith
  -- Step 2: Divide `hcover` by `Fintype.card (RandRows n T)` and apply bounds term by term
  have hdiv : permProb n T F z ≤
      (A_t.card : ℝ) / (Fintype.card (RandRows n T) : ℝ) +
      (B_1.card : ℝ) / (Fintype.card (RandRows n T) : ℝ) +
      (∑ s ∈ (Finset.Icc 2 16).attach, ((B_low s.1 (by have := (Finset.mem_Icc.mp s.2).2; omega)).card : ℝ) /
        (Fintype.card (RandRows n T) : ℝ)) +
      (∑ s ∈ (Finset.Icc 17 n).attach, ((C_hi s.1 (Finset.mem_Icc.mp s.2).2).card : ℝ) /
        (Fintype.card (RandRows n T) : ℝ)) +
      (∑ s ∈ (Finset.Icc 17 n).attach, ((D_hi s.1 (Finset.mem_Icc.mp s.2).2).card : ℝ) /
        (Fintype.card (RandRows n T) : ℝ)) := by
    unfold permProb
    have h := div_le_div_of_nonneg_right hcover htot_pos.le
    simpa only [add_div, Finset.sum_div] using h
  -- Term A_t via `eq_4_10`
  have hAt : (A_t.card : ℝ) / (Fintype.card (RandRows n T) : ℝ) ≤
      (1 + 1 / 200 : ℝ) * (3 / 4 : ℝ) * permMaxProb (n - 16) := by
    have h := eq_4_10 F hF (by omega : 1 ≤ 16) hn16 z (alphaSeq_pos 16) (by rw [alphaSeq_16]; norm_num)
    dsimp only [A_t]
    rw [alphaSeq_16] at h ⊢
    have hnn := permMaxProb_nonneg (n - 16)
    linarith only [h, hnn]
  -- Term B_1 via `hl45_unif`
  have hB1 : (B_1.card : ℝ) / (Fintype.card (RandRows n T) : ℝ) ≤
      (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ 1 * permMaxProb (n - 1) +
        4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ)) := by
    simpa only [B_1, Nat.sub_self, Nat.cast_one] using
      hl45_unif 1 le_rfl (by omega) z (alphaSeq 1) le_rfl (alphaSeq_le_16 1 (by omega))
  -- Terms B_low via `hl45_unif`
  have hBlow : (∑ s ∈ (Finset.Icc 2 16).attach,
      ((B_low s.1 (by have := (Finset.mem_Icc.mp s.2).2; omega)).card : ℝ) /
        (Fintype.card (RandRows n T) : ℝ)) ≤
      (∑ s ∈ Finset.Icc 2 16, (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) +
        ((Finset.Icc 2 16).card : ℝ) * (4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ))) := by
    calc ∑ s ∈ (Finset.Icc 2 16).attach,
            ((B_low s.1 (by have := (Finset.mem_Icc.mp s.2).2; omega)).card : ℝ) /
              (Fintype.card (RandRows n T) : ℝ)
        ≤ ∑ s ∈ (Finset.Icc 2 16).attach,
            ((1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s.1 * permMaxProb (n - s.1) +
              4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ))) := by
          apply Finset.sum_le_sum
          intro s _
          have hr := Finset.mem_Icc.mp s.2
          exact hl45_unif s.1 (by omega) (by omega) 0 (alphaSeq s.1)
            (hαmin_le s.1 (by omega) hr.2) (alphaSeq_le_16 s.1 hr.2)
      _ = (∑ s ∈ Finset.Icc 2 16, (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) +
            ((Finset.Icc 2 16).card : ℝ) * (4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ))) := by
          rw [Finset.sum_add_distrib,
            Finset.sum_attach (Finset.Icc 2 16) (fun s => (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s)),
            Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  -- Terms C_hi via `eq_4_9`
  have hChi : (∑ s ∈ (Finset.Icc 17 n).attach,
      ((C_hi s.1 (Finset.mem_Icc.mp s.2).2).card : ℝ) /
        (Fintype.card (RandRows n T) : ℝ)) ≤
      ∑ s ∈ Finset.Icc 17 n, (1 + 2 * (1 / 600 : ℝ)) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s) := by
    calc ∑ s ∈ (Finset.Icc 17 n).attach,
            ((C_hi s.1 (Finset.mem_Icc.mp s.2).2).card : ℝ) /
              (Fintype.card (RandRows n T) : ℝ)
        ≤ ∑ s ∈ (Finset.Icc 17 n).attach,
            (1 + 2 * (1 / 600 : ℝ)) * (1 / 2 : ℝ) ^ s.1 * permMaxProb (n - s.1) := by
          apply Finset.sum_le_sum
          intro s _
          have hr := Finset.mem_Icc.mp s.2
          have h := eq_4_9 F hF (by omega : 1 ≤ s.1) hr.2 (alphaSeq_pos 16) (by rw [alphaSeq_16]; norm_num)
          dsimp only [C_hi]
          rw [alphaSeq_16] at h ⊢
          exact h
      _ = ∑ s ∈ Finset.Icc 17 n, (1 + 2 * (1 / 600 : ℝ)) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s) := by
          rw [Finset.sum_attach (Finset.Icc 17 n) (fun s => (1 + 2 * (1 / 600 : ℝ)) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s))]
  -- Terms D_hi via `hl45_unif`
  have hDhi : (∑ s ∈ (Finset.Icc 17 n).attach,
      ((D_hi s.1 (Finset.mem_Icc.mp s.2).2).card : ℝ) /
        (Fintype.card (RandRows n T) : ℝ)) ≤
      (∑ s ∈ Finset.Icc 17 n, (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) +
        ((Finset.Icc 17 n).card : ℝ) * (4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ))) := by
    calc ∑ s ∈ (Finset.Icc 17 n).attach,
            ((D_hi s.1 (Finset.mem_Icc.mp s.2).2).card : ℝ) /
              (Fintype.card (RandRows n T) : ℝ)
        ≤ ∑ s ∈ (Finset.Icc 17 n).attach,
            ((1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s.1 * permMaxProb (n - s.1) +
              4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ))) := by
          apply Finset.sum_le_sum
          intro s _
          have hr := Finset.mem_Icc.mp s.2
          exact hl45_unif s.1 (by omega) hr.2 0 (alphaSeq 16)
            (hαmin_le 16 (by omega) le_rfl) (alphaSeq_le_16 16 le_rfl)
      _ = (∑ s ∈ Finset.Icc 17 n, (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) +
            ((Finset.Icc 17 n).card : ℝ) * (4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ))) := by
          rw [Finset.sum_add_distrib,
            Finset.sum_attach (Finset.Icc 17 n) (fun s => (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s)),
            Finset.sum_const, Finset.card_attach, nsmul_eq_mul]
  -- Assemble all five bounds
  have hlow_sum : (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ 1 * permMaxProb (n - 1) +
      (∑ s ∈ Finset.Icc 2 16, (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) ≤
      (1 / 200 : ℝ) * (∑ s ∈ Finset.Icc 1 16, (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) := by
    have hIcc : Finset.Icc 1 16 = insert 1 (Finset.Icc 2 16) := by decide
    rw [hIcc, Finset.sum_insert (by decide), mul_add, Finset.mul_sum]
    have h1 : (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ 1 * permMaxProb (n - 1) ≤
        (1 / 200 : ℝ) * ((1 / 2 : ℝ) ^ 1 * permMaxProb (n - 1)) := by
      have := permMaxProb_nonneg (n - 1); nlinarith
    have h2 : ∑ s ∈ Finset.Icc 2 16, (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s) ≤
        ∑ s ∈ Finset.Icc 2 16, (1 / 200 : ℝ) * ((1 / 2 : ℝ) ^ s * permMaxProb (n - s)) := by
      apply Finset.sum_le_sum
      intro s _
      have := permMaxProb_nonneg (n - s)
      have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ s * permMaxProb (n - s) := by positivity
      nlinarith
    linarith
  have hhi_sum : (∑ s ∈ Finset.Icc 17 n, (1 + 2 * (1 / 600 : ℝ)) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) +
      (∑ s ∈ Finset.Icc 17 n, (1 / 600 : ℝ) * (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) =
      (1 + 1 / 200 : ℝ) * (∑ s ∈ Finset.Icc 17 n, (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _; ring
  have herr_sum : 4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ)) +
      ((Finset.Icc 2 16).card : ℝ) * (4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ))) +
      ((Finset.Icc 17 n).card : ℝ) * (4 * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ))) =
      4 * (n : ℝ) * Real.exp (-(νmin * Real.log 2 / 2) * (n : ℝ)) := by
    have hc1 : (Finset.Icc 2 16).card = 15 := by decide
    have hc2 : (Finset.Icc 17 n).card = n - 16 := by simp [Nat.card_Icc]
    rw [hc1, hc2]
    have hns : ((n - 16 : ℕ) : ℝ) = (n : ℝ) - 16 := Nat.cast_sub hn16
    rw [hns]; ring
  linarith only [hdiv, hAt, hB1, hBlow, hChi, hDhi, hlow_sum, hhi_sum, herr_sum, hn_exp]

/-- Geometric tail bound `∑_{s=a}^b (2/3)^s ≤ 3 * (2/3)^a` for all `a, b : ℕ`. -/
lemma sum_two_thirds_pow_le (a b : ℕ) :
    ∑ s ∈ Finset.Icc a b, (2 / 3 : ℝ) ^ s ≤ 3 * (2 / 3 : ℝ) ^ a := by
  by_cases hab : a ≤ b
  · have hsum : (1 - (2 / 3 : ℝ)) * (∑ s ∈ Finset.Icc a b, (2 / 3 : ℝ) ^ s) =
        (2 / 3 : ℝ) ^ a - (2 / 3 : ℝ) ^ (b + 1) := by
      have hlen : b = a + (b - a) := by omega
      generalize hk : b - a = k
      have hb : b = a + k := by omega
      subst hb
      clear hab hlen hk
      induction k with
      | zero =>
        simp only [Nat.add_zero, Finset.Icc_self, Finset.sum_singleton, pow_succ]; ring
      | succ k ih =>
        have hIcc : Finset.Icc a (a + (k + 1)) = insert (a + (k + 1)) (Finset.Icc a (a + k)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), mul_add, ih]
        rw [show a + (k + 1) + 1 = (a + (k + 1)) + 1 by omega,
          show a + (k + 1) = (a + k) + 1 by omega, pow_succ, pow_succ]
        ring
    have hpow_nonneg : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (b + 1) := by positivity
    linarith
  · rw [Finset.Icc_eq_empty hab, Finset.sum_empty]
    positivity

/-- Exponential anticoncentration for `permMaxProb n` (Hunter–Kwan–Sauermann Theorem 1.2 for `p = 1/2`). -/
theorem permMaxProb_exp_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, permMaxProb n ≤ Real.exp (-c * (n : ℝ)) := by
  obtain ⟨δ, N0, hδ_pos, hN0_16, hrec⟩ := theorem_2_2
  -- Enlarge `N` so that `exp(-δ * N / 2) ≤ 1 / 25`
  let N : ℕ := max N0 (Nat.ceil (2 * Real.log 25 / δ))
  have hN_ge : N0 ≤ N := le_max_left _ _
  have hN_exp : Real.exp (-δ * (N : ℝ) / 2) ≤ 1 / 25 := by
    have h1 : (Nat.ceil (2 * Real.log 25 / δ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast le_max_right N0 _
    have h2 : 2 * Real.log 25 / δ ≤ (N : ℝ) := (Nat.le_ceil _).trans h1
    have h3 : Real.log 25 ≤ δ * (N : ℝ) / 2 := by
      have := (div_le_iff₀ hδ_pos).mp h2; linarith
    have h4 : Real.exp (-δ * (N : ℝ) / 2) ≤ Real.exp (-Real.log 25) :=
      Real.exp_le_exp.mpr (by linarith)
    rwa [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 25), ← one_div] at h4
  -- Choose `c > 0`
  let c : ℝ := min (Real.log (4 / 3) / ((N : ℝ) + 1)) (min (δ / 2) (Real.log (22 / 21) / 16))
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog2221_pos : 0 < Real.log (22 / 21) := Real.log_pos (by norm_num)
  have hc_pos : 0 < c := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hc_le1 : c ≤ Real.log (4 / 3) / ((N : ℝ) + 1) := min_le_left _ _
  have hc_le2 : c ≤ δ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hc_le3 : c ≤ Real.log (22 / 21) / 16 := (min_le_right _ _).trans (min_le_right _ _)
  have hexp_c : Real.exp c ≤ 4 / 3 := by
    have h1 : c ≤ Real.log (4 / 3) := hc_le1.trans (div_le_self hlog43_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) N]))
    calc Real.exp c ≤ Real.exp (Real.log (4 / 3)) := Real.exp_le_exp.mpr h1
      _ = 4 / 3 := Real.exp_log (by norm_num)
  have hexp_16c : Real.exp (16 * c) ≤ 22 / 21 := by
    have h1 : 16 * c ≤ Real.log (22 / 21) := by linarith
    calc Real.exp (16 * c) ≤ Real.exp (Real.log (22 / 21)) := Real.exp_le_exp.mpr h1
      _ = 22 / 21 := Real.exp_log (by norm_num)
  refine ⟨c, hc_pos, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hnN : n ≤ N
    · -- Base cases `n ≤ N`
      by_cases hn0 : n = 0
      · subst hn0; simp [permMaxProb_le_one]
      · have h1 : permMaxProb n ≤ 3 / 4 := prop_2_3 (by omega)
        have h2 : c * (n : ℝ) ≤ Real.log (4 / 3) := by
          have hnR : (n : ℝ) ≤ (N : ℝ) + 1 := by
            have : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hnN
            linarith
          calc c * (n : ℝ) ≤ (Real.log (4 / 3) / ((N : ℝ) + 1)) * ((N : ℝ) + 1) :=
                mul_le_mul hc_le1 hnR (Nat.cast_nonneg _) (by positivity)
            _ = Real.log (4 / 3) := by
                have hne : ((N : ℝ) + 1) ≠ 0 := by positivity
                field_simp [hne]
        have h3 : (3 / 4 : ℝ) ≤ Real.exp (-c * (n : ℝ)) := by
          have h4 : Real.exp (-Real.log (4 / 3)) ≤ Real.exp (-c * (n : ℝ)) :=
            Real.exp_le_exp.mpr (by linarith)
          rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 4 / 3)] at h4
          linarith
        exact h1.trans h3
    · -- Inductive step `n > N ≥ N0 ≥ 16`
      push Not at hnN
      have hnN0 : N0 ≤ n := hN_ge.trans hnN.le
      have hn16 : 16 ≤ n := hN0_16.trans hnN0
      have hrec_n := hrec n hnN0
      -- Multiply both sides by `exp(c * n)` and show RHS ≤ 1
      have hmul : permMaxProb n * Real.exp (c * (n : ℝ)) ≤ 1 := by
        have hterm_exp : Real.exp (-δ * (n : ℝ)) * Real.exp (c * (n : ℝ)) ≤ 1 / 25 := by
          rw [← Real.exp_add]
          have hle : -δ * (n : ℝ) + c * (n : ℝ) ≤ -δ * (N : ℝ) / 2 := by
            have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN.le
            nlinarith
          exact (Real.exp_le_exp.mpr hle).trans hN_exp
        have hsum_step : ∀ s : ℕ, 1 ≤ s → s ≤ n →
            (1 / 2 : ℝ) ^ s * permMaxProb (n - s) * Real.exp (c * (n : ℝ)) ≤ (2 / 3 : ℝ) ^ s := by
          intro s hs1 hsn
          have hih := ih (n - s) (by omega)
          have hnsR : ((n - s : ℕ) : ℝ) = (n : ℝ) - (s : ℝ) := Nat.cast_sub hsn
          rw [hnsR] at hih
          have hexp_split : Real.exp (-c * ((n : ℝ) - (s : ℝ))) * Real.exp (c * (n : ℝ)) =
              (Real.exp c) ^ s := by
            rw [← Real.exp_add, ← Real.exp_nat_mul]
            congr 1; ring
          calc (1 / 2 : ℝ) ^ s * permMaxProb (n - s) * Real.exp (c * (n : ℝ))
              ≤ (1 / 2 : ℝ) ^ s * Real.exp (-c * ((n : ℝ) - (s : ℝ))) * Real.exp (c * (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hih (by positivity))
                  (Real.exp_pos _).le
            _ = (1 / 2 : ℝ) ^ s * (Real.exp c) ^ s := by rw [mul_assoc, hexp_split]
            _ = ((1 / 2 : ℝ) * Real.exp c) ^ s := by rw [← mul_pow]
            _ ≤ (2 / 3 : ℝ) ^ s := by
                apply pow_le_pow_left₀ (by positivity)
                linarith
        have hterm_low : (1 / 200 : ℝ) * (∑ s ∈ Finset.Icc 1 16, (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) *
            Real.exp (c * (n : ℝ)) ≤ 1 / 25 := by
          rw [mul_assoc, Finset.sum_mul]
          have h1 : ∑ s ∈ Finset.Icc 1 16, (1 / 2 : ℝ) ^ s * permMaxProb (n - s) * Real.exp (c * (n : ℝ)) ≤
              ∑ s ∈ Finset.Icc 1 16, (2 / 3 : ℝ) ^ s :=
            Finset.sum_le_sum fun s hs => hsum_step s (Finset.mem_Icc.mp hs).1 ((Finset.mem_Icc.mp hs).2.trans hn16)
          have h2 := sum_two_thirds_pow_le 1 16
          norm_num at h2
          linarith
        have hterm_mid : (1 + 1 / 200 : ℝ) * (3 / 4 : ℝ) * permMaxProb (n - 16) *
            Real.exp (c * (n : ℝ)) ≤ 22 / 25 := by
          have hih := ih (n - 16) (by omega)
          have hnsR : ((n - 16 : ℕ) : ℝ) = (n : ℝ) - 16 := Nat.cast_sub hn16
          rw [hnsR] at hih
          have hexp_split : Real.exp (-c * ((n : ℝ) - 16)) * Real.exp (c * (n : ℝ)) = Real.exp (16 * c) := by
            rw [← Real.exp_add]; congr 1; ring
          calc (1 + 1 / 200 : ℝ) * (3 / 4 : ℝ) * permMaxProb (n - 16) * Real.exp (c * (n : ℝ))
              ≤ (1 + 1 / 200 : ℝ) * (3 / 4 : ℝ) * Real.exp (-c * ((n : ℝ) - 16)) * Real.exp (c * (n : ℝ)) := by
                have := Real.exp_pos (c * (n : ℝ)); nlinarith
            _ = (1 + 1 / 200 : ℝ) * (3 / 4 : ℝ) * Real.exp (16 * c) := by rw [mul_assoc, hexp_split]
            _ ≤ (1 + 1 / 200 : ℝ) * (3 / 4 : ℝ) * (22 / 21 : ℝ) := by nlinarith
            _ ≤ 22 / 25 := by norm_num
        have hterm_hi : (1 + 1 / 200 : ℝ) * (∑ s ∈ Finset.Icc 17 n, (1 / 2 : ℝ) ^ s * permMaxProb (n - s)) *
            Real.exp (c * (n : ℝ)) ≤ 1 / 25 := by
          rw [mul_assoc, Finset.sum_mul]
          have h1 : ∑ s ∈ Finset.Icc 17 n, (1 / 2 : ℝ) ^ s * permMaxProb (n - s) * Real.exp (c * (n : ℝ)) ≤
              ∑ s ∈ Finset.Icc 17 n, (2 / 3 : ℝ) ^ s :=
            Finset.sum_le_sum fun s hs =>
              hsum_step s (by have := (Finset.mem_Icc.mp hs).1; omega) (Finset.mem_Icc.mp hs).2
          have h2 := sum_two_thirds_pow_le 17 n
          have h3 : (1 + 1 / 200 : ℝ) * (3 * (2 / 3 : ℝ) ^ 17) ≤ 1 / 25 := by norm_num
          nlinarith
        have hrec_mul := mul_le_mul_of_nonneg_right hrec_n (Real.exp_pos (c * (n : ℝ))).le
        simp only [add_mul] at hrec_mul
        linarith
      have hfin := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(c * (n : ℝ)))).le
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one, one_mul] at hfin
      simpa [neg_mul] using hfin

/-- Direct sign-matrix permanent probability bound from `permMaxProb_exp_bound` (with `T = 0`). -/
theorem signPermanent_prob_exp_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → ∀ x : ℤ,
      ((Finset.univ.filter fun a : Fin n → Fin n → Bool =>
        (Matrix.of fun i j => if a i j then (1 : ℤ) else -1).permanent = x).card : ℝ) /
        (Fintype.card (Fin n → Fin n → Bool) : ℝ) ≤ Real.exp (-c * n) := by
  obtain ⟨c, hc_pos, hbound⟩ := permMaxProb_exp_bound
  refine ⟨c, hc_pos, ?_⟩
  intro n _ x
  have hprob_eq : ((Finset.univ.filter fun a : Fin n → Fin n → Bool =>
        (Matrix.of fun i j => if a i j then (1 : ℤ) else -1).permanent = x).card : ℝ) /
        (Fintype.card (Fin n → Fin n → Bool) : ℝ) = permProb n 0 Fin.elim0 x := by
    unfold permProb
    have hcard : (Finset.univ.filter fun a : Fin n → Fin n → Bool =>
          (Matrix.of fun i j => if a i j then (1 : ℤ) else -1).permanent = x).card =
        (Finset.univ.filter fun R : RandRows n 0 =>
          (combineMat Fin.elim0 R).permanent = x).card := by
      apply congrArg Finset.card
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hmat : combineMat Fin.elim0 a = Matrix.of fun i j => if a i j then (1 : ℤ) else -1 := by
        ext i j; simp [combineMat, signVal]
      rw [hmat]
    rw [hcard]
    rfl
  rw [hprob_eq]
  exact (permProb_le_permMaxProb (lastTNonzero_zero n Fin.elim0) x).trans (hbound n)

end PermanentRecursion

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
  obtain ⟨c, hc_pos, hbound⟩ := PermanentRecursion.signPermanent_prob_exp_bound
  refine ⟨c, hc_pos, ?_⟩
  intro n hn x
  have hcast : (permanentProbability n x : ℝ) =
      ((Finset.univ.filter fun a : Fin n → Fin n → Bool =>
        (Matrix.of fun i j => if a i j then (1 : ℤ) else -1).permanent = x).card : ℝ) /
        (Fintype.card (Fin n → Fin n → Bool) : ℝ) := by
    simp only [permanentProbability, signPermanent, Finset.dens, NNRat.cast_div, NNRat.cast_natCast]
    rfl
  rw [hcast]
  exact hbound n hn x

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
    (permanentProbability n x : ℝ) ≤ Real.exp (-c * n) :=
  Arxiv.«2005.02797».vu_permanent.variants.exponential

end Arxiv
