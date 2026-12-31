/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Semicircle
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Moments of the semicircle law

The odd moments vanish and the even moments are Catalan numbers times powers of the variance, so the moments
satisfy the recursion of the diagonal entries of powers. Integrals of continuous functions against the law
only see the interval from `-2 √s` to `2 √s`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open MeasureTheory Finset

/-- The moment `∫ x^h dσ_s`. -/
def smom (s : ℝ) (h : ℕ) : ℝ := ∫ x, x ^ h ∂semicircle s

/-- The integral of `sin^m` over the half circle. -/
def sinI (m : ℕ) : ℝ := ∫ x in (-(Real.pi / 2))..(Real.pi / 2), Real.sin x ^ m

theorem sinI_step (m : ℕ) : sinI (m + 2) = (m + 1) / (m + 2) * sinI m := by
  rw [sinI, integral_sin_pow, sinI, Real.cos_neg, Real.cos_pi_div_two]
  simp

theorem sinI_zero : sinI 0 = Real.pi := by
  simp [sinI]

theorem sinI_one : sinI 1 = 0 := by
  simp [sinI, integral_sin]

theorem sinI_odd (j : ℕ) : sinI (2 * j + 1) = 0 := by
  induction j with
  | zero => exact sinI_one
  | succ j ih => rw [show 2 * (j + 1) + 1 = (2 * j + 1) + 2 by ring, sinI_step, ih, mul_zero]

theorem sinI_even (j : ℕ) : sinI (2 * j) = Real.pi * (j.centralBinom / 4 ^ j) := by
  induction j with
  | zero => simp [sinI_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, sinI_step, ih]
    have h : ((j : ℝ) + 1) * (j + 1).centralBinom = 2 * (2 * j + 1) * j.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ j
    have h2 : ((j + 1).centralBinom : ℝ) = 2 * (2 * j + 1) * j.centralBinom / (j + 1) := by
      field_simp; linarith
    rw [h2]; push_cast; field_simp; ring

theorem smom_eq {s : ℝ} (hs : 0 < s) (m : ℕ) :
    smom s m = 2 / Real.pi * ((2 * √s) ^ m * (sinI m / (m + 2))) := by
  have h1 : ∀ u : ℝ, √(1 - u ^ 2) * (2 * √s * u) ^ m = (2 * √s) ^ m * (√(1 - u ^ 2) * u ^ m) := fun u => by
    rw [mul_pow]; ring
  rw [smom, integral_semicircle hs, intervalIntegral.integral_congr fun u _ => h1 u,
    intervalIntegral.integral_const_mul, integral_sqrt_mul (fun u => u ^ m) (by fun_prop)]
  congr 2
  have h2 : ∀ x : ℝ, Real.cos x ^ 2 * Real.sin x ^ m = Real.sin x ^ m - Real.sin x ^ (m + 2) := fun x => by
    rw [Real.cos_sq']; ring
  rw [intervalIntegral.integral_congr fun x _ => h2 x, intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun x => Real.sin x ^ m).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun x => Real.sin x ^ (m + 2)).intervalIntegrable _ _)]
  have := sinI_step m
  rw [sinI, sinI] at this
  rw [this, sinI]
  field_simp; ring

theorem smom_odd {s : ℝ} (hs : 0 < s) (j : ℕ) : smom s (2 * j + 1) = 0 := by
  rw [smom_eq hs, sinI_odd]; simp

theorem smom_even {s : ℝ} (hs : 0 < s) (j : ℕ) : smom s (2 * j) = s ^ j * catalan j := by
  have h1 : ((j : ℝ) + 1) * catalan j = j.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom j
  have h2 : (2 * √s) ^ (2 * j) = 4 ^ j * s ^ j := by
    rw [pow_mul, mul_pow, Real.sq_sqrt hs.le, mul_pow]; norm_num
  have hpi := Real.pi_pos.ne'
  rw [smom_eq hs, sinI_even, h2, ← h1]
  push_cast
  field_simp

theorem smom_zero {s : ℝ} (hs : 0 < s) : smom s 0 = 1 := by simpa using smom_even hs 0

/-- The recursion of the moments. -/
theorem smom_rec {s : ℝ} (hs : 0 < s) (h : ℕ) :
    smom s (h + 1) = s * ∑ a ∈ range h, smom s a * smom s (h - 1 - a) := by
  rcases Nat.even_or_odd' h with ⟨j, rfl | rfl⟩
  · rw [smom_odd hs, sum_eq_zero, mul_zero]
    intro a ha
    have ha' := mem_range.1 ha
    rcases Nat.even_or_odd' a with ⟨b, rfl | rfl⟩
    · rw [show 2 * j - 1 - 2 * b = 2 * (j - 1 - b) + 1 by omega, smom_odd hs, mul_zero]
    · rw [smom_odd hs, zero_mul]
  · have h1 : ∑ a ∈ range (2 * j + 1), smom s a * smom s (2 * j + 1 - 1 - a) =
        ∑ b ∈ range (j + 1), smom s (2 * b) * smom s (2 * (j - b)) := by
      symm
      refine sum_nbij (fun b => 2 * b) ?_ ?_ ?_ ?_ |>.trans (sum_subset (filter_subset
        (fun a => Even a) _) ?_)
      · intro b hb
        have := mem_range.1 hb
        exact mem_filter.2 ⟨mem_range.2 (by omega), even_two_mul b⟩
      · intro a _ b _ hab; simpa using hab
      · intro a ha
        obtain ⟨h1, h2⟩ := mem_filter.1 (mem_coe.1 ha)
        obtain ⟨b, hb⟩ := h2
        have := mem_range.1 h1
        exact ⟨b, mem_coe.2 (mem_range.2 (by omega)), by simp only; omega⟩
      · intro b hb
        rw [show 2 * j + 1 - 1 - 2 * b = 2 * (j - b) by omega]
      · intro a ha ha'
        have hodd : Odd a := by
          rw [← Nat.not_even_iff_odd]; exact fun h => ha' (mem_filter.2 ⟨ha, h⟩)
        obtain ⟨b, rfl⟩ := hodd
        rw [smom_odd hs, zero_mul]
    rw [h1, show 2 * j + 1 + 1 = 2 * (j + 1) by ring, smom_even hs, catalan_succ, ← Fin.sum_univ_eq_sum_range
      (fun b => smom s (2 * b) * smom s (2 * (j - b)))]
    push_cast
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun b _ => ?_
    have hb : (b : ℕ) ≤ j := Nat.lt_succ_iff.1 b.2
    rw [smom_even hs, smom_even hs, show s ^ (j + 1) = s * (s ^ (b : ℕ) * s ^ (j - b)) by
      rw [← pow_add, Nat.add_sub_cancel' hb, pow_succ]; ring]
    ring

/-! ## Integrals of continuous functions -/

theorem semi_sub {s : ℝ} (hs : 0 < s) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, (f x - g x) ∂semicircle s = ∫ x, f x ∂semicircle s - ∫ x, g x ∂semicircle s := by
  rw [integral_semicircle hs, integral_semicircle hs, integral_semicircle hs, ← mul_sub,
    ← intervalIntegral.integral_sub ((by fun_prop : Continuous fun u : ℝ =>
      √(1 - u ^ 2) * f (2 * √s * u)).intervalIntegrable _ _)
      ((by fun_prop : Continuous fun u : ℝ => √(1 - u ^ 2) * g (2 * √s * u)).intervalIntegrable _ _)]
  simp only [mul_sub]

theorem semi_add {s : ℝ} (hs : 0 < s) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    ∫ x, (f x + g x) ∂semicircle s = ∫ x, f x ∂semicircle s + ∫ x, g x ∂semicircle s := by
  have : ∫ x, (f x - -g x) ∂semicircle s = ∫ x, f x ∂semicircle s - ∫ x, -g x ∂semicircle s :=
    semi_sub hs hf hg.neg
  have h0 : ∫ x, -g x ∂semicircle s = -∫ x, g x ∂semicircle s := integral_neg _
  simp only [sub_neg_eq_add] at this
  rw [this, h0, sub_neg_eq_add]

theorem semi_const {s : ℝ} (hs : 0 < s) (c : ℝ) : ∫ _x, c ∂semicircle s = c := by
  have := isProbabilityMeasure_semicircle hs
  rw [integral_const, probReal_univ, one_smul]

/-- Monotonicity, with the inequality required on the support only. -/
theorem semi_mono {s : ℝ} (hs : 0 < s) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, |x| ≤ 2 * √s → f x ≤ g x) : ∫ x, f x ∂semicircle s ≤ ∫ x, g x ∂semicircle s := by
  have hpi := Real.pi_pos
  rw [integral_semicircle hs, integral_semicircle hs]
  refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on (by norm_num)
    ((by fun_prop : Continuous fun u : ℝ => √(1 - u ^ 2) * f (2 * √s * u)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ => √(1 - u ^ 2) * g (2 * √s * u)).intervalIntegrable _ _)
    fun u hu => ?_) (by positivity)
  refine mul_le_mul_of_nonneg_left (h _ ?_) (Real.sqrt_nonneg _)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √s)]
  exact mul_le_of_le_one_right (by positivity) (abs_le.2 hu)

theorem semi_abs_sub {s : ℝ} (hs : 0 < s) {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {ε : ℝ}
    (h : ∀ x, |x| ≤ 2 * √s → |f x - g x| ≤ ε) :
    |∫ x, f x ∂semicircle s - ∫ x, g x ∂semicircle s| ≤ ε := by
  rw [← semi_sub hs hf hg, abs_le]
  constructor
  · rw [← semi_const hs (-ε)]
    exact semi_mono hs continuous_const (hf.sub hg) fun x hx => (abs_le.1 (h x hx)).1
  · refine le_trans (semi_mono hs (hf.sub hg) continuous_const fun x hx => (abs_le.1 (h x hx)).2) ?_
    rw [semi_const hs]

theorem smom_even_le {s : ℝ} (hs : 0 < s) (l : ℕ) : smom s (2 * l) ≤ (4 * s) ^ l := by
  rw [← semi_const hs ((4 * s) ^ l)]
  refine semi_mono hs (by fun_prop) continuous_const fun x hx => ?_
  rw [pow_mul]
  refine pow_le_pow_left₀ (sq_nonneg _) ?_ l
  have := pow_le_pow_left₀ (abs_nonneg x) hx 2
  rwa [sq_abs, mul_pow, Real.sq_sqrt hs.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at this

theorem semi_poly {s : ℝ} (hs : 0 < s) (P : Polynomial ℝ) :
    ∫ x, P.eval x ∂semicircle s = ∑ i ∈ range (P.natDegree + 1), P.coeff i * smom s i := by
  have h : ∀ N : ℕ, ∫ x, ∑ i ∈ range N, P.coeff i * x ^ i ∂semicircle s =
      ∑ i ∈ range N, P.coeff i * smom s i := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      simp only [sum_range_succ]
      rw [semi_add hs (by fun_prop) (by fun_prop), ih, integral_const_mul]
      rfl
  simp only [Polynomial.eval_eq_sum_range]
  exact h _

/-- A continuous function of polynomial growth is close to a polynomial, up to a small multiple of a high
even power. -/
theorem exists_poly_near {s : ℝ} (hs : 0 < s) {f : ℝ → ℝ} (hf : Continuous f) {A : ℝ} {D : ℕ}
    (hA : ∀ x, |f x| ≤ A * (1 + |x| ^ D)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (P : Polynomial ℝ) (l : ℕ) (δ : ℝ), 1 ≤ l ∧ 0 ≤ δ ∧ δ * smom s (2 * l) ≤ ε ∧
      ∀ x, |f x - P.eval x| ≤ ε + δ * x ^ (2 * l) := by
  set R : ℝ := 2 * √s + 1 with hR
  have hs' := Real.sqrt_nonneg s
  have hR1 : 1 ≤ R := by linarith
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-R) R f hf.continuousOn ε hε
  set N := max D P.natDegree with hN
  set M : ℝ := 2 * |A| + ∑ i ∈ range (P.natDegree + 1), |P.coeff i| with hM
  have hM0 : 0 ≤ M := add_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
  have hgrow : ∀ x : ℝ, 1 ≤ |x| → |f x - P.eval x| ≤ M * |x| ^ N := by
    intro x hx
    have h1 : |f x| ≤ 2 * |A| * |x| ^ N := by
      have h2 : |x| ^ D ≤ |x| ^ N := pow_le_pow_right₀ hx (le_max_left _ _)
      have h3 : (1 : ℝ) ≤ |x| ^ N := one_le_pow₀ hx
      calc |f x| ≤ A * (1 + |x| ^ D) := hA x
        _ ≤ |A| * (1 + |x| ^ D) := mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity)
        _ ≤ |A| * (2 * |x| ^ N) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ = _ := by ring
    have h2 : |P.eval x| ≤ (∑ i ∈ range (P.natDegree + 1), |P.coeff i|) * |x| ^ N := by
      rw [Polynomial.eval_eq_sum_range, sum_mul]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
      rw [abs_mul, abs_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx ?_) (abs_nonneg _)
      exact (Nat.lt_succ_iff.1 (mem_range.1 hi)).trans (le_max_right _ _)
    calc _ ≤ |f x| + |P.eval x| := abs_sub _ _
      _ ≤ _ := by rw [hM, add_mul]; exact add_le_add h1 h2
  have hq : 4 * s / R ^ 2 < 1 := by
    rw [div_lt_one (by positivity), hR]
    nlinarith [Real.sq_sqrt hs.le]
  have hq0 : 0 ≤ 4 * s / R ^ 2 := by positivity
  obtain ⟨l₀, hl₀⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < ε / (M * R ^ N + 1)) hq
  set l := max l₀ (N + 1) with hl
  have hl1 : (4 * s / R ^ 2) ^ l < ε / (M * R ^ N + 1) :=
    (pow_le_pow_of_le_one hq0 hq.le (le_max_left _ _)).trans_lt hl₀
  have hNl : N ≤ 2 * l := by have := le_max_right l₀ (N + 1); omega
  refine ⟨P, l, M * R ^ N / R ^ (2 * l), by have := le_max_right l₀ (N + 1); omega, by positivity,
    ?_, fun x => ?_⟩
  · have h1 := smom_even_le hs l
    have h2 : 0 < M * R ^ N + 1 := by positivity
    rw [lt_div_iff₀ h2] at hl1
    have h3 : 0 ≤ (4 * s / R ^ 2) ^ l := by positivity
    calc _ ≤ M * R ^ N / R ^ (2 * l) * (4 * s) ^ l :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (4 * s / R ^ 2) ^ l * (M * R ^ N) := by rw [div_pow, ← pow_mul]; field_simp
      _ ≤ _ := by nlinarith
  · have h0 : 0 ≤ M * R ^ N / R ^ (2 * l) * x ^ (2 * l) := by
      have : 0 ≤ x ^ (2 * l) := (even_two_mul l).pow_nonneg x
      positivity
    rcases le_total |x| R with h | h
    · have := hP x (abs_le.1 h)
      rw [abs_sub_comm] at this
      linarith
    · refine ((hgrow x (hR1.trans h)).trans ?_).trans (le_add_of_nonneg_left hε.le)
      have h1 : |x| ^ N ≤ R ^ N / R ^ (2 * l) * |x| ^ (2 * l) := by
        have hR0 : 0 < R := by linarith
        have h2 : R ^ (2 * l - N) ≤ |x| ^ (2 * l - N) := pow_le_pow_left₀ hR0.le h _
        have h3 : R ^ (2 * l) = R ^ N * R ^ (2 * l - N) := by rw [← pow_add]; congr 1; omega
        have h4 : |x| ^ (2 * l) = |x| ^ N * |x| ^ (2 * l - N) := by rw [← pow_add]; congr 1; omega
        have hRN : 0 < R ^ N := by positivity
        have hRl : 0 < R ^ (2 * l - N) := by positivity
        rw [h3, h4, div_mul_eq_div_div, div_self hRN.ne', one_div, inv_mul_eq_div, le_div_iff₀ hRl]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
      rw [← (even_two_mul l).pow_abs x]
      calc _ ≤ M * (R ^ N / R ^ (2 * l) * |x| ^ (2 * l)) := mul_le_mul_of_nonneg_left h1 hM0
        _ = _ := by ring

end SemicircleCriterionSparseRandomPrincipalSubmatrices
