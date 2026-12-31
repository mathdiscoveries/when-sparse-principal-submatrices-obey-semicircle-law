/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Suff

/-!
# The mean fourth power trace

The exact mean of the trace of the fourth power of a sample, by the number of distinct indices in a closed
walk of four steps, and the limits of the inclusion probabilities.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

variable {n : ℕ}

theorem trace_pow_four {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) :
    (B ^ 4).trace = ∑ i, ∑ j, ∑ a, ∑ b, B i j * B j a * (B a b * B b i) := by
  have h : B ^ 4 = (B * B) * (B * B) := by rw [show 4 = 2 + 2 by rfl, pow_add, sq]
  rw [h, Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [diag_apply, Matrix.mul_apply]
  simp only [Matrix.mul_apply, sum_mul_sum]
  rw [sum_comm]

theorem trace_pad_four (S : Finset (Fin n)) (B : Matrix (Fin n) (Fin n) ℝ) :
    (pad S B ^ 4).trace = ∑ i, ∑ j, ∑ a, ∑ b, B i j * B j a * (B a b * B b i) *
      if ({i, j, a, b} : Finset (Fin n)) ⊆ S then 1 else 0 := by
  rw [trace_pow_four]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [pad_apply, insert_subset_iff, singleton_subset_iff]
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;>
    simp [hi, hj, ha, hb]

/-- The inclusion probability of a closed walk, by its coincidences. -/
theorem incP_walk (p : ℕ → ℝ) {i j a b : Fin n} (h1 : i ≠ j) (h2 : j ≠ a) (h3 : a ≠ b) (h4 : b ≠ i) :
    p #({i, j, a, b} : Finset (Fin n)) = p 4 + (p 3 - p 4) * (if i = a then 1 else 0) +
      (p 3 - p 4) * (if j = b then 1 else 0) +
      (p 2 - 2 * p 3 + p 4) * ((if i = a then 1 else 0) * if j = b then 1 else 0) := by
  by_cases h5 : i = a <;> by_cases h6 : j = b
  · subst h5; subst h6
    have : ({i, j, i, j} : Finset (Fin n)) = {i, j} := by ext x; simp
    rw [this, card_pair h1]; simp; ring
  · subst h5
    have : ({i, j, i, b} : Finset (Fin n)) = {i, j, b} := by ext x; simp <;> tauto
    rw [this, card_eq_three.2 ⟨i, j, b, h1, h4.symm, h6, rfl⟩]; simp [h6]
  · subst h6
    have : ({i, j, a, j} : Finset (Fin n)) = {i, j, a} := by ext x; simp <;> tauto
    rw [this, card_eq_three.2 ⟨i, j, a, h1, h5, h2, rfl⟩]; simp [h5]
  · have : #({i, j, a, b} : Finset (Fin n)) = 4 := by
      rw [card_insert_of_notMem (by simp [h1, h5, h4.symm]), card_eq_three.2 ⟨j, a, b, h2, h6, h3, rfl⟩]
    rw [this]; simp [h5, h6]

/-- **The mean fourth power trace.** -/
theorem mean_trace_four {k : ℕ} (hk : k ≤ n) {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm)
    (hd : ∀ i, B i i = 0) :
    sampleMean k (fun S => (pad S B ^ 4).trace) = incP k n 4 * (B ^ 4).trace +
      2 * (incP k n 3 - incP k n 4) * ∑ i, rowE B i ^ 2 +
      (incP k n 2 - 2 * incP k n 3 + incP k n 4) * ∑ i, ∑ l, B i l ^ 4 := by
  simp only [trace_pad_four, sampleMean_sum, sampleMean_mul_left, sampleMean_subset hk]
  have h1 : ∀ i j a b, B i j * B j a * (B a b * B b i) * incP k n #({i, j, a, b} : Finset (Fin n)) =
      incP k n 4 * (B i j * B j a * (B a b * B b i)) +
      (incP k n 3 - incP k n 4) * (B i j * B j a * (B a b * B b i) * if i = a then 1 else 0) +
      (incP k n 3 - incP k n 4) * (B i j * B j a * (B a b * B b i) * if j = b then 1 else 0) +
      (incP k n 2 - 2 * incP k n 3 + incP k n 4) *
        (B i j * B j a * (B a b * B b i) * ((if i = a then 1 else 0) * if j = b then 1 else 0)) := by
    intro i j a b
    by_cases e1 : i = j
    · subst e1; simp [hd]
    by_cases e2 : j = a
    · subst e2; simp [hd]
    by_cases e3 : a = b
    · subst e3; simp [hd]
    by_cases e4 : b = i
    · subst e4; simp [hd]
    rw [incP_walk (incP k n) e1 e2 e3 e4]; ring
  simp only [h1, sum_add_distrib, ← mul_sum]
  have e0 : (B ^ 4).trace = ∑ i, ∑ j, ∑ a, B i j * B j a * ∑ b, B a b * B b i := by
    rw [trace_pow_four]; simp only [mul_sum]
  rw [← e0]
  have e1 : ∑ i, ∑ j, ∑ a, ∑ b, (B i j * B j a * (B a b * B b i) * if i = a then 1 else 0) =
      ∑ i, rowE B i ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [rowE, sq, sum_mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b _ => ?_
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [hB.apply i j, hB.apply i b]; ring
  have e2 : ∑ i, ∑ j, ∑ a, ∑ b, (B i j * B j a * (B a b * B b i) * if j = b then 1 else 0) =
      ∑ i, rowE B i ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [rowE, sq, sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rw [hB.apply j i, hB.apply j a]; ring
  have e3 : ∑ i, ∑ j, ∑ a, ∑ b, (B i j * B j a * (B a b * B b i) *
      ((if i = a then 1 else 0) * if j = b then 1 else 0)) = ∑ i, ∑ l, B i l ^ 4 := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true, ite_mul, one_mul, zero_mul]
    rw [hB.apply i j]; ring
  rw [e1, e2, e3]; ring

/-- The inclusion probabilities are asymptotic to the powers of `q`. -/
theorem incP_ratio {n k : ℕ → ℕ} (h : IsSampling n k) (v : ℕ) :
    Tendsto (fun j => incP (k j) (n j) v / frac (k j) (n j) ^ v) atTop (𝓝 1) := by
  have hkt : Tendsto (fun j => (k j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.size
  have hnt : Tendsto (fun j => (n j : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun j => by exact_mod_cast h.le j) hkt
  induction v with
  | zero => simp [incP]
  | succ v ih =>
    have h1 : ∀ m : ℕ → ℕ, Tendsto (fun j => (m j : ℝ)) atTop atTop →
        Tendsto (fun j => (((m j : ℕ) : ℝ) - v) / m j) atTop (𝓝 1) := by
      intro m hm
      have : Tendsto (fun j => 1 - (v : ℝ) * (m j : ℝ)⁻¹) atTop (𝓝 (1 - v * 0)) :=
        (hm.inv_tendsto_atTop.const_mul _).const_sub 1
      rw [mul_zero, sub_zero] at this
      refine this.congr' ?_
      filter_upwards [hm.eventually_gt_atTop 0] with j hj
      field_simp
    have h2 := ih.mul ((h1 k hkt).div (h1 n hnt) one_ne_zero)
    rw [div_one, mul_one] at h2
    refine h2.congr' ?_
    filter_upwards [hkt.eventually_gt_atTop (v : ℝ), hnt.eventually_gt_atTop (v : ℝ)] with j hj hj'
    have hkv : v ≤ k j := by exact_mod_cast hj.le
    have hnv : v ≤ n j := by exact_mod_cast hj'.le
    have hk0 : (0 : ℝ) < k j := (Nat.cast_nonneg v).trans_lt hj
    have hn0 : (0 : ℝ) < n j := (Nat.cast_nonneg v).trans_lt hj'
    rw [incP, incP, Nat.descFactorial_succ, Nat.descFactorial_succ]
    push_cast [Nat.cast_sub hkv, Nat.cast_sub hnv]
    have hd : ((n j).descFactorial v : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.2 hnv).ne'
    have h3 : (n j : ℝ) - v ≠ 0 := by linarith
    rw [Pi.div_apply, frac, div_pow, div_pow]
    field_simp
    ring

end SemicircleCriterionSparseRandomPrincipalSubmatrices
