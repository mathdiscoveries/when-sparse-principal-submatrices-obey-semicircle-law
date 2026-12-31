/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Powers as integrals over levels

A power `|x|^p` with `p > 2` is the integral over the levels `t > 0` of truncated squares. An inequality between
truncated sums at every level therefore gives an inequality between the sums of the powers.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open MeasureTheory Set Finset

/-- The square of the excess over the level `2 t`. -/
def psi (t y : ℝ) : ℝ := max (|y| - 2 * t) 0 ^ 2

/-- The square above the level `t`, and a high power below it, matched at the level. -/
def lay (N : ℕ) (t x : ℝ) : ℝ := if t < x then x ^ 2 else t ^ (2 - N : ℝ) * x ^ N

theorem lay_nonneg {N : ℕ} {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) : 0 ≤ lay N t x := by
  rw [lay]; split_ifs <;> positivity

theorem integrableOn_Ioc_rpow {r b : ℝ} (hr : -1 < r) (hb : 0 ≤ b) :
    IntegrableOn (fun t : ℝ => t ^ r) (Ioc 0 b) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1 (intervalIntegral.intervalIntegrable_rpow' hr)

theorem setIntegral_Ioc_rpow {r b : ℝ} (hr : -1 < r) (hb : 0 ≤ b) :
    ∫ t in Ioc 0 b, t ^ r = b ^ (r + 1) / (r + 1) := by
  rw [← intervalIntegral.integral_of_le hb, integral_rpow (Or.inl hr), Real.zero_rpow (by linarith), sub_zero]

/-- The integral of the truncated squares over the levels. -/
theorem psi_integral {p : ℝ} (hp : 2 < p) (y : ℝ) :
    IntegrableOn (fun t => t ^ (p - 3) * psi t y) (Ioi 0) ∧
      ∫ t in Ioi 0, t ^ (p - 3) * psi t y = 8 / (2 ^ p * (p * (p - 1) * (p - 2))) * |y| ^ p := by
  set x := |y| with hx
  have hx0 : 0 ≤ x := abs_nonneg y
  have h2 : 0 ≤ x / 2 := by linarith
  set g : ℝ → ℝ := fun t => x ^ 2 * t ^ (p - 3) - 4 * x * t ^ (p - 2) + 4 * t ^ (p - 1) with hg
  have hgi : IntegrableOn g (Ioc 0 (x / 2)) :=
    (((integrableOn_Ioc_rpow (by linarith) h2).const_mul _).sub
      ((integrableOn_Ioc_rpow (by linarith) h2).const_mul _)).add
        ((integrableOn_Ioc_rpow (by linarith) h2).const_mul _)
  have e1 : EqOn (fun t => t ^ (p - 3) * psi t y) ((Ioc 0 (x / 2)).indicator g) (Ioi 0) := by
    intro t ht
    have ht' : (0 : ℝ) < t := ht
    by_cases h : t ≤ x / 2
    · rw [indicator_of_mem (show t ∈ Ioc 0 (x / 2) from ⟨ht', h⟩), hg]
      simp only [psi, ← hx]
      rw [max_eq_left (by linarith), show p - 2 = p - 3 + 1 by ring, show p - 1 = p - 3 + 1 + 1 by ring,
        Real.rpow_add_one ht'.ne', Real.rpow_add_one ht'.ne', Real.rpow_add_one ht'.ne']
      ring
    · rw [indicator_of_notMem fun h' => h h'.2]
      simp only [psi, ← hx]
      rw [max_eq_right (by linarith [not_le.1 h])]; simp
  have hsub : Ioc 0 (x / 2) ⊆ Ioi 0 := fun t ht => ht.1
  refine ⟨?_, ?_⟩
  · rw [integrableOn_congr_fun e1 measurableSet_Ioi, integrableOn_indicator_iff measurableSet_Ioc.nullMeasurableSet]
    rwa [Set.inter_eq_left.2 hsub]
  · rw [setIntegral_congr_fun measurableSet_Ioi e1, setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 hsub]
    have i1 := (integrableOn_Ioc_rpow (r := p - 3) (by linarith) h2).const_mul (x ^ 2)
    have i2 := (integrableOn_Ioc_rpow (r := p - 2) (by linarith) h2).const_mul (4 * x)
    have i3 := (integrableOn_Ioc_rpow (r := p - 1) (by linarith) h2).const_mul 4
    refine (integral_add (i1.sub i2) i3).trans ?_
    refine (congrArg₂ (· + ·) (integral_sub i1 i2) rfl).trans ?_
    rw [integral_const_mul, integral_const_mul, integral_const_mul,
      setIntegral_Ioc_rpow (by linarith) h2, setIntegral_Ioc_rpow (by linarith) h2,
      setIntegral_Ioc_rpow (by linarith) h2]
    rcases eq_or_lt_of_le hx0 with h | h
    · rw [← h, zero_div, Real.zero_rpow (show p - 3 + 1 ≠ 0 by linarith),
        Real.zero_rpow (show p - 2 + 1 ≠ 0 by linarith), Real.zero_rpow (show p - 1 + 1 ≠ 0 by linarith),
        Real.zero_rpow (show p ≠ 0 by linarith)]
      simp
    · have h3 : 0 < x / 2 := by linarith
      have h4 : x ^ p = 2 ^ p * (x / 2) ^ p := by
        rw [← Real.mul_rpow (by norm_num) h3.le]; congr 1; ring
      have h5 : (x / 2) ^ (p - 3 + 1) = (x / 2) ^ p / (x / 2) ^ 2 := by
        rw [show p - 3 + 1 = p - 2 by ring, Real.rpow_sub h3]; norm_num
      have h6 : (x / 2) ^ (p - 2 + 1) = (x / 2) ^ p / (x / 2) := by
        rw [show p - 2 + 1 = p - 1 by ring, Real.rpow_sub h3, Real.rpow_one]
      rw [h4, h5, h6, show p - 1 + 1 = p by ring]
      have a1 : p - 2 ≠ 0 := by linarith
      have a2 : p - 1 ≠ 0 := by linarith
      have a3 : p ≠ 0 := by linarith
      have a4 : p - 3 + 1 ≠ 0 := by linarith
      have a5 : p - 2 + 1 ≠ 0 := by linarith
      have a6 : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos two_pos p).ne'
      rw [show p - 3 + 1 = p - 2 by ring, show p - 2 + 1 = p - 1 by ring]
      field_simp
      ring

/-- The integral of the matched truncation over the levels. -/
theorem lay_integral {p : ℝ} (hp : 2 < p) {N : ℕ} (hN : p < N) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t => t ^ (p - 3) * lay N t x) (Ioi 0) ∧
      ∫ t in Ioi 0, t ^ (p - 3) * lay N t x = (1 / (p - 2) + 1 / (N - p)) * x ^ p := by
  rcases eq_or_lt_of_le hx with h | h
  · have hN0 : N ≠ 0 := by rintro rfl; norm_num at hN; linarith
    have e : EqOn (fun t : ℝ => t ^ (p - 3) * lay N t x) (fun _ => 0) (Ioi 0) := fun t ht => by
      simp only [lay, ← h]
      rw [ite_eq_right (not_lt.2 (le_of_lt ht)), zero_pow hN0]; simp
    rw [integrableOn_congr_fun e measurableSet_Ioi, setIntegral_congr_fun measurableSet_Ioi e, ← h,
      Real.zero_rpow (by linarith)]
    simp
  have e1 : EqOn (fun t : ℝ => t ^ (p - 3) * lay N t x) (fun t => x ^ 2 * t ^ (p - 3)) (Ioo 0 x) := by
    intro t ht
    simp only [lay]; rw [ite_eq_left ht.2]; ring
  have e2 : EqOn (fun t : ℝ => t ^ (p - 3) * lay N t x) (fun t => x ^ N * t ^ (p - 1 - N)) (Ioi x) := by
    intro t ht
    have ht0 : 0 < t := h.trans ht
    simp only [lay]
    rw [ite_eq_right (not_lt.2 (le_of_lt ht)), ← mul_assoc, ← Real.rpow_add ht0]
    rw [show p - 3 + (2 - N) = p - 1 - (N : ℝ) by ring]; ring
  have hN' : p - 1 - (N : ℝ) < -1 := by linarith
  have i1 : IntegrableOn (fun t : ℝ => t ^ (p - 3) * lay N t x) (Ioo 0 x) := by
    rw [integrableOn_congr_fun e1 measurableSet_Ioo]
    exact ((integrableOn_Ioc_rpow (by linarith) h.le).mono_set Ioo_subset_Ioc_self).const_mul _
  have i1' : IntegrableOn (fun t : ℝ => t ^ (p - 3) * lay N t x) (Ioc 0 x) := by
    rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  have i2 : IntegrableOn (fun t : ℝ => t ^ (p - 3) * lay N t x) (Ioi x) := by
    rw [integrableOn_congr_fun e2 measurableSet_Ioi]
    exact (integrableOn_Ioi_rpow_of_lt hN' h).const_mul _
  rw [← Ioc_union_Ioi_eq_Ioi h.le]
  refine ⟨i1'.union i2, ?_⟩
  rw [setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi i1' i2,
    integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo e1,
    setIntegral_congr_fun measurableSet_Ioi e2, ← integral_Ioc_eq_integral_Ioo, integral_const_mul,
    integral_const_mul, setIntegral_Ioc_rpow (by linarith) h.le, integral_Ioi_rpow_of_lt hN' h]
  have h5 : x ^ (p - 3 + 1) = x ^ p / x ^ 2 := by
    rw [show p - 3 + 1 = p - 2 by ring, Real.rpow_sub h]; norm_num
  have h6 : x ^ (p - 1 - (N : ℝ) + 1) = x ^ p / x ^ N := by
    rw [show p - 1 - (N : ℝ) + 1 = p - N by ring, Real.rpow_sub h, Real.rpow_natCast]
  rw [h5, h6, show p - 3 + 1 = p - 2 by ring, show p - 1 - (N : ℝ) + 1 = -(N - p) by ring]
  have a1 : p - 2 ≠ 0 := by linarith
  have a2 : (N : ℝ) - p ≠ 0 := by linarith
  field_simp

/-- **From levels to powers.** -/
theorem layer_cake {p : ℝ} (hp : 2 < p) {N : ℕ} (hN : p < N) : ∃ c : ℝ, 0 ≤ c ∧
    ∀ (α β : Type) [Fintype α] [Fintype β] (w y : α → ℝ) (v x : β → ℝ), (∀ b, 0 ≤ x b) →
      (∀ t : ℝ, 0 < t → ∑ a, w a * psi t (y a) ≤ ∑ b, v b * lay N t (x b)) →
      ∑ a, w a * |y a| ^ p ≤ c * ∑ b, v b * x b ^ p := by
  set c1 : ℝ := 8 / (2 ^ p * (p * (p - 1) * (p - 2))) with hc1
  set c2 : ℝ := 1 / (p - 2) + 1 / (N - p) with hc2
  have h1 : 0 < c1 := by
    have : 0 < p * (p - 1) * (p - 2) := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    positivity
  have h2 : 0 < c2 := add_pos (one_div_pos.2 (by linarith)) (one_div_pos.2 (by linarith))
  refine ⟨c2 / c1, by positivity, fun α β _ _ w y v x hx H => ?_⟩
  have i1 : ∀ a, IntegrableOn (fun t => w a * (t ^ (p - 3) * psi t (y a))) (Ioi 0) := fun a =>
    (psi_integral hp (y a)).1.const_mul _
  have i2 : ∀ b, IntegrableOn (fun t => v b * (t ^ (p - 3) * lay N t (x b))) (Ioi 0) := fun b =>
    (lay_integral hp hN (hx b)).1.const_mul _
  have h3 : ∫ t in Ioi 0, ∑ a, w a * (t ^ (p - 3) * psi t (y a)) ≤
      ∫ t in Ioi 0, ∑ b, v b * (t ^ (p - 3) * lay N t (x b)) := by
    refine setIntegral_mono_on (integrable_finsetSum _ fun a _ => i1 a)
      (integrable_finsetSum _ fun b _ => i2 b) measurableSet_Ioi fun t ht => ?_
    have h4 := mul_le_mul_of_nonneg_left (H t ht) (Real.rpow_nonneg (le_of_lt ht) (p - 3))
    rw [mul_sum, mul_sum] at h4
    calc _ = ∑ a, t ^ (p - 3) * (w a * psi t (y a)) := sum_congr rfl fun a _ => by ring
      _ ≤ _ := h4
      _ = _ := sum_congr rfl fun a _ => by ring
  rw [integral_finsetSum _ fun a _ => i1 a, integral_finsetSum _ fun b _ => i2 b] at h3
  simp only [integral_const_mul, (psi_integral hp _).2, (lay_integral hp hN (hx _)).2] at h3
  have e1 : ∑ a, w a * (c1 * |y a| ^ p) = c1 * ∑ a, w a * |y a| ^ p := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  have e2 : ∑ b, v b * (c2 * x b ^ p) = c2 * ∑ b, v b * x b ^ p := by
    rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
  rw [e1, e2] at h3
  rw [div_mul_eq_mul_div, le_div_iff₀ h1]
  linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices
