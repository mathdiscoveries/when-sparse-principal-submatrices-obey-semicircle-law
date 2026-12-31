/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Shape

/-!
# The minimum of a loss for a sequence of functionals

The upper bound uses the schedule built from the roots of the limit problem. The lower bound uses the limit shape of
schedules of bounded loss.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology Polynomial

/-- The product of the squared steps other than step `b`. -/
def amp (θ : ℕ → ℝ) (b i : ℕ) : ℝ := ∏ c ∈ Icc 1 i, θ (skip b c) ^ 2

theorem amp_nonneg (θ : ℕ → ℝ) (b i : ℕ) : 0 ≤ amp θ b i := prod_nonneg fun _ _ => sq_nonneg _

/-- A squared exit polynomial in terms of one factor and the roots of the others. -/
theorem exit_sq {D : Dat} (h : D.OK) {θ t : ℕ → ℝ} {b i : ℕ} (hb : b < i)
    (ht : ∀ c ∈ Icc 1 (i - 1), ∀ y, 1 - θ (skip b c) * (1 - D.lam y) = θ (skip b c) * √D.q * (y - t c)) (y : ℝ) :
    res θ i (D.lam y) ^ 2 =
      amp θ b (i - 1) * D.q ^ (i - 1) * ((1 - θ b * (1 - D.lam y)) ^ 2 * rootProduct t (i - 1) y ^ 2) := by
  rw [res, prod_skip hb, prod_congr rfl fun c hc => ht c hc y, prod_mul_distrib, prod_mul_distrib, prod_const,
    Nat.card_Icc, Nat.add_sub_cancel, amp, prod_pow, rootProduct]
  have := h.r_sq
  calc _ = (∏ c ∈ Icc 1 (i - 1), θ (skip b c)) ^ 2 * (√D.q ^ 2) ^ (i - 1) *
        ((1 - θ b * (1 - D.lam y)) ^ 2 * (∏ c ∈ Icc 1 (i - 1), (y - t c)) ^ 2) := by ring
    _ = _ := by rw [this]

theorem zpow_q {q : ℝ} (hq : 0 < q) {i : ℕ} (hi : 1 ≤ i) : q ^ (1 - (i : ℤ)) * q ^ (i - 1) = 1 := by
  rw [show (1 - (i : ℤ)) = -((i - 1 : ℕ) : ℤ) by push_cast [Nat.cast_sub hi]; ring, zpow_neg, zpow_natCast]
  exact inv_mul_cancel₀ (pow_pos hq _).ne'

theorem exit_mean {D : Dat} (h : D.OK) {θ t : ℕ → ℝ} {b i : ℕ} (hb : b < i) 
    (ht : ∀ c ∈ Icc 1 (i - 1), ∀ y, 1 - θ (skip b c) * (1 - D.lam y) = θ (skip b c) * √D.q * (y - t c)) :
    D.q ^ (1 - (i : ℤ)) * D.N (fun y => res θ i (D.lam y) ^ 2) =
      amp θ b (i - 1) * D.N fun y => (1 - θ b * (1 - D.lam y)) ^ 2 * rootProduct t (i - 1) y ^ 2 := by
  simp only [exit_sq h hb ht]
  rw [h.mul, ← mul_assoc, mul_comm (amp θ b (i - 1)) (D.q ^ (i - 1)), ← mul_assoc, zpow_q h.q_pos (by omega), one_mul]

/-- The limits of the weighted powers. -/
def tau (α ℓ : ℝ) (m l : ℕ) : ℝ := α ^ 2 * smom (α * (1 - α)) l + if l = 2 * m then ℓ else 0

theorem tau_sum {α ℓ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {m i : ℕ} (hi : i ≤ m) (t : ℕ → ℝ) :
    ∑ u ∈ range (2 * i + 1), (rootP t i ^ 2).coeff u * tau α ℓ m u =
      α ^ 2 * ∫ y, rootProduct t i y ^ 2 ∂semicircle (α * (1 - α)) + if i = m then ℓ else 0 := by
  have hs : 0 < α * (1 - α) := mul_pos hα.1 (by linarith [hα.2])
  have h1 : ∫ y, rootProduct t i y ^ 2 ∂semicircle (α * (1 - α)) =
      ∑ u ∈ range (2 * i + 1), (rootP t i ^ 2).coeff u * smom (α * (1 - α)) u := by
    rw [← semi_poly' hs _ (by rw [rootP_sq_deg]; omega)]
    simp only [eval_pow, rootP_eval]
  simp only [tau, mul_add, sum_add_distrib, h1, mul_sum]
  congr 1
  · exact sum_congr rfl fun u _ => by ring
  · rw [sum_range_succ, sum_eq_zero fun u hu => ?_, rootP_sq_top, zero_add, one_mul]
    · by_cases h : i = m
      · simp [h]
      · rw [ite_eq_right (by omega), ite_eq_right h]
    · rw [ite_eq_right (by have := mem_range.1 hu; omega), mul_zero]

theorem loss_index {f : ℕ → ℝ} (m : ℕ) : ∑ i ∈ Icc 2 (m + 1), f i = ∑ i ∈ Icc 1 m, f (i + 1) :=
  (sum_nbij' (fun i => i - 1) (fun i => i + 1) (by simp only [mem_Icc]; omega) (by simp only [mem_Icc]; omega)
    (by simp only [mem_Icc]; omega) (by simp only [mem_Icc]; omega) fun i hi => by
      rw [Nat.sub_add_cancel (by have := (mem_Icc.1 hi).1; omega)])

/-- The limits of the weighted powers add up to the limit loss plus `topFactor α m w * ℓ`. -/
theorem limit_sum {α ℓ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} (hm : 1 ≤ m) (w t : ℕ → ℝ) :
    ∑ i ∈ Icc 2 (m + 1), w i * ((1 / (1 - α)) ^ 2) ^ (i - 1) *
      (α ^ 2 * ∫ y, rootProduct t (i - 1) y ^ 2 ∂semicircle (α * (1 - α)) + if i - 1 = m then ℓ else 0) =
      limitLoss α m w t + topFactor α m w * ℓ := by
  rw [loss_index, limitLoss]
  simp only [Nat.add_sub_cancel, mul_add, sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [← pow_mul, one_div, inv_pow]; ring
  · rw [sum_eq_single m (fun i _ hi => by rw [ite_eq_right hi, mul_zero]) fun h => absurd (mem_Icc.2 ⟨hm, le_rfl⟩) h,
      ite_eq_left rfl, topFactor, ← pow_mul, one_div, inv_pow]; ring

section
variable {D : ℕ → Dat} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (L : Lim D α) {m : ℕ} {ℓ : ℝ}
  (hW : ∀ l ≤ 2 * m, Tendsto (fun j => (D j).N fun y => (D j).lam y ^ 2 * y ^ l) atTop (𝓝 (tau α ℓ m l)))
include hα L hW

theorem weighted_lim {t : ℕ → ℕ → ℝ} {t0 : ℕ → ℝ} (ht : ∀ c, 1 ≤ c → Tendsto (fun j => t j c) atTop (𝓝 (t0 c)))
    {i : ℕ} (hi : i ≤ m) :
    Tendsto (fun j => (D j).N fun y => (D j).lam y ^ 2 * rootProduct (t j) i y ^ 2) atTop
      (𝓝 (α ^ 2 * ∫ y, rootProduct t0 i y ^ 2 ∂semicircle (α * (1 - α)) + if i = m then ℓ else 0)) := by
  have h1 := CL.fun_lim (N := fun j => (D j).N) (φ := fun j y => (D j).lam y ^ 2) (CL.root ht i) (D := 2 * i + 1)
    (fun j => by rw [rootP_sq_deg]; omega) fun u hu => hW u (by omega)
  rw [tau_sum hα hi] at h1
  simpa only [eval_pow, rootP_eval] using h1

/-- **The upper bound**: schedules built from given roots reach the limit loss plus
`topFactor α m w * ℓ`. -/
theorem upper_loss (hm : 1 ≤ m) (w t : ℕ → ℝ) :
    ∃ θ : ℕ → ℕ → ℝ, Tendsto (fun j => (D j).loss m w (θ j)) atTop (𝓝 (limitLoss α m w t + topFactor α m w * ℓ)) := by
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  set θ : ℕ → ℕ → ℝ := fun j c => if c = 0 then 1 else 1 / (1 - (D j).a - √(D j).q * t c) with hθ
  refine ⟨θ, ?_⟩
  have h1 : ∀ c, Tendsto (fun j => 1 - (D j).a - √(D j).q * t c) atTop (𝓝 (1 - α)) := fun c => by
    simpa using (L.a.const_sub 1).sub (L.r.mul_const (t c))
  have h2 : ∀ c, 1 ≤ c → Tendsto (fun j => θ j c) atTop (𝓝 (1 / (1 - α))) := fun c hc => by
    simp only [hθ, ite_eq_right (by omega : ¬ c = 0)]
    exact tendsto_const_nhds.div (h1 c) hα1.ne'
  have h3 : ∀ᶠ j in atTop, ∀ c ∈ Icc 1 m, 0 < 1 - (D j).a - √(D j).q * t c :=
    (eventually_all_finset _).2 fun c _ => (h1 c).eventually_const_lt hα1
  have hsk : ∀ c, 1 ≤ c → skip 0 c = c := fun c hc => by simp [skip]; omega
  rw [← limit_sum hα hm]
  have h4 : Tendsto (fun j => ∑ i ∈ Icc 2 (m + 1), w i * amp (θ j) 0 (i - 1) *
      (D j).N fun y => (D j).lam y ^ 2 * rootProduct t (i - 1) y ^ 2) atTop (𝓝 (∑ i ∈ Icc 2 (m + 1),
      w i * ((1 / (1 - α)) ^ 2) ^ (i - 1) * (α ^ 2 * ∫ y, rootProduct t (i - 1) y ^ 2 ∂semicircle (α * (1 - α)) +
        if i - 1 = m then ℓ else 0))) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    have hi' := mem_Icc.1 hi
    refine Tendsto.mul (Tendsto.const_mul _ ?_)
      (weighted_lim hα L hW (t := fun _ => t) (fun c _ => tendsto_const_nhds) (by omega))
    have h5 : Tendsto (fun j => amp (θ j) 0 (i - 1)) atTop (𝓝 (∏ _c ∈ Icc 1 (i - 1), (1 / (1 - α)) ^ 2)) :=
      tendsto_finsetProd _ fun c hc => by
        rw [hsk c (mem_Icc.1 hc).1]; exact (h2 c (mem_Icc.1 hc).1).pow 2
    rwa [prod_const, Nat.card_Icc, Nat.add_sub_cancel] at h5
  refine h4.congr' ?_
  filter_upwards [h3] with j hj
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_Icc.1 hi
  have h6 : θ j 0 = 1 := by simp [hθ]
  have h7 : res (θ j) i 0 = 0 := prod_eq_zero (mem_range.2 (by omega : 0 < i)) (by rw [h6]; ring)
  have h8 := exit_mean (L.ok j) (θ := θ j) (t := t) (b := 0) (i := i) (by omega) fun c hc y => by
    have hc' := mem_Icc.1 hc
    have h9 := (hj c (mem_Icc.2 ⟨hc'.1, by omega⟩)).ne'
    rw [hsk c hc'.1]
    simp only [hθ, ite_eq_right (by omega : ¬ c = 0), Dat.lam]
    field_simp; ring
  rw [h7, zero_pow two_ne_zero, mul_zero, zero_add, mul_assoc (w i) ((D j).q ^ _), h8, h6, mul_assoc]
  simp only [one_mul, sub_sub_cancel]
end

/-! ## Roots of a schedule of bounded loss -/

/-- The roots of a shape converge along a subsequence and every weighted exit is bounded below. -/
theorem Shape.roots {D : ℕ → Dat} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (L : Lim D α) {m : ℕ} {w : ℕ → ℝ}
    (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) {θ : ℕ → ℕ → ℝ} {b : ℕ} {B : ℝ} (H : Shape D α m w θ b B) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (t : ℕ → ℕ → ℝ) (t0 : ℕ → ℝ), (∀ c, Tendsto (fun j => t j c) atTop (𝓝 (t0 c))) ∧
      (∀ᶠ j in atTop, ∀ c, |t j c| ≤ B) ∧
      ∀ᶠ j in atTop, ∀ i ∈ Icc 2 (m + 1), b < i →
        w i * (amp (θ (φ j)) b (i - 1) * (D (φ j)).N fun y => (1 - θ (φ j) b * (1 - (D (φ j)).lam y)) ^ 2 *
          rootProduct (t j) (i - 1) y ^ 2) ≤
        w i * (D (φ j)).q ^ (1 - (i : ℤ)) * ((D (φ j)).κ * res (θ (φ j)) i 0 ^ 2 +
          (D (φ j)).N fun y => res (θ (φ j)) i ((D (φ j)).lam y) ^ 2) := by
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  have h1 : ∀ᶠ j in atTop, ∀ c ∈ Icc 1 m, 1 ≤ θ j (skip b c) :=
    (eventually_all_finset _).2 fun c hc => by
      have hc' := mem_Icc.1 hc
      refine (H.lim (skip b c) (skip_le hc'.2) (skip_ne hc'.1)).eventually_const_le ?_
      rw [lt_div_iff₀ hα1]; linarith [hα.1]
  set t : ℕ → ℕ → ℝ := fun j c => if c ∈ Icc 1 m then
    -(1 - θ j (skip b c) * (1 - (D j).a)) / (θ j (skip b c) * √(D j).q) else 0 with ht
  have h2 : ∀ᶠ j in atTop, ∀ c, |t j c| ≤ B := by
    filter_upwards [h1, H.size] with j hj hs c
    simp only [ht]
    split_ifs with hc
    · have hc' := mem_Icc.1 hc
      have hr := (L.ok j).r_pos
      have h3 := (le_max_left _ _).trans (hs _ (skip_le hc'.2) (skip_ne hc'.1))
      have h4 := hj c hc
      rw [abs_div, abs_neg, abs_of_pos (mul_pos (by linarith) hr : 0 < θ j (skip b c) * √(D j).q),
        div_le_iff₀ (mul_pos (by linarith) hr)]
      refine h3.trans (mul_le_mul_of_nonneg_left ?_ H.C_pos.le)
      nlinarith
    · rw [abs_zero]; exact H.C_pos.le
  obtain ⟨t0, φ, hφ, h3⟩ := tendsto_subseq_box h2
  refine ⟨φ, hφ, fun j => t (φ j), t0, h3, hφ.tendsto_atTop.eventually h2, ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually h1] with j hj i hi hbi
  have hi' := mem_Icc.1 hi
  have hok := L.ok (φ j)
  have h5 := exit_mean hok (θ := θ (φ j)) (t := t (φ j)) (b := b) (i := i) hbi fun c hc y => by
    have hc' := mem_Icc.1 hc
    have hc2 : c ∈ Icc 1 m := mem_Icc.2 ⟨hc'.1, by omega⟩
    have h6 : 0 < θ (φ j) (skip b c) := by linarith [hj c hc2]
    have h7 := hok.r_pos
    simp only [ht, ite_eq_left hc2, factor_eq]
    field_simp; ring
  rw [← h5, mul_assoc (w i)]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (zpow_nonneg hok.q_pos.le _)) (hw i hi)
  exact le_add_of_nonneg_left (mul_nonneg hok.κ_nonneg (sq_nonneg _))

theorem lam_y {D : Dat} (h : D.OK) {y : ℝ} (h0 : 0 ≤ D.lam y) (h1 : D.lam y ≤ 1) : |y| ≤ 1 / √D.q := by
  have hr := h.r_pos
  rw [le_div_iff₀ hr, ← abs_of_pos hr, ← abs_mul, abs_le, mul_comm]
  rw [Dat.lam] at h0 h1
  constructor <;> linarith [h.a_pos, h.a_lt]

theorem root_le {D : Dat} (h : D.OK) {t : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (ht : ∀ c, |t c| ≤ B) {i m : ℕ} (hi : i ≤ m) {y : ℝ}
    (h0 : 0 ≤ D.lam y) (h1 : D.lam y ≤ 1) : rootProduct t i y ^ 2 * D.q ^ m ≤ (1 + B) ^ (2 * m) := by
  have hr := h.r_pos
  have h2 : |rootProduct t i y| ≤ ((1 + B) / √D.q) ^ i := by
    rw [rootProduct, abs_prod]
    refine (prod_le_prod₀ (g := fun _ => (1 + B) / √D.q) (fun _ _ => abs_nonneg _) fun c _ => ?_).trans (by simp [div_pow])
    refine (abs_sub _ _).trans ?_
    rw [add_div]
    refine add_le_add (lam_y h h0 h1) ((ht c).trans ?_)
    rw [le_div_iff₀ hr]; exact mul_le_of_le_one_right hB h.r_le
  have h3 : 1 ≤ (1 + B) / √D.q := by rw [le_div_iff₀ hr]; linarith [h.r_le]
  have h4 := h2.trans (pow_le_pow_right₀ h3 hi)
  calc rootProduct t i y ^ 2 * D.q ^ m = |rootProduct t i y| ^ 2 * (√D.q ^ m) ^ 2 := by
        rw [sq_abs, ← pow_mul, mul_comm m, pow_mul, h.r_sq]
    _ ≤ (((1 + B) / √D.q) ^ m) ^ 2 * (√D.q ^ m) ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h4 2) (sq_nonneg _)
    _ = _ := by
        have : (√D.q ^ m) ≠ 0 := (pow_pos hr _).ne'
        rw [div_pow]; field_simp; ring

/-- The change of the fast factor to the eigenvalue costs a term of order `q`. -/
theorem fast_term {D : Dat} (h : D.OK) {t : ℕ → ℝ} {B x : ℝ} (hB : 0 ≤ B) (ht : ∀ c, |t c| ≤ B) {i m : ℕ} (hi : i ≤ m)
    (hx : (1 - x) ^ 2 ≤ B * D.q ^ (m + 1)) :
    D.N (fun y => ((1 - x) * (1 - D.lam y)) ^ 2 * rootProduct t i y ^ 2) ≤ B * (1 + B) ^ (2 * m) * D.q := by
  refine (h.mono _ (fun _ => B * (1 + B) ^ (2 * m) * D.q) fun y h0 h1 => ?_).trans (h.const _).le
  have h2 := root_le h hB ht hi h0 h1
  have h3 : (1 - D.lam y) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  calc ((1 - x) * (1 - D.lam y)) ^ 2 * rootProduct t i y ^ 2 =
        (1 - x) ^ 2 * (1 - D.lam y) ^ 2 * rootProduct t i y ^ 2 := by ring
    _ ≤ (B * D.q ^ (m + 1)) * 1 * rootProduct t i y ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul hx h3 (sq_nonneg _) (mul_nonneg hB (pow_nonneg h.q_pos.le _))) (sq_nonneg _)
    _ = B * D.q * (rootProduct t i y ^ 2 * D.q ^ m) := by ring
    _ ≤ B * D.q * (1 + B) ^ (2 * m) := mul_le_mul_of_nonneg_left h2 (mul_nonneg hB h.q_pos.le)
    _ = _ := by ring

theorem amp_lim {D : ℕ → Dat} {α : ℝ} {m : ℕ} {w : ℕ → ℝ} {θ : ℕ → ℕ → ℝ} {b : ℕ} {B : ℝ} (H : Shape D α m w θ b B)
    {i : ℕ} (hi : i ≤ m) : Tendsto (fun j => amp (θ j) b i) atTop (𝓝 (((1 / (1 - α)) ^ 2) ^ i)) := by
  have h5 : Tendsto (fun j => amp (θ j) b i) atTop (𝓝 (∏ _c ∈ Icc 1 i, (1 / (1 - α)) ^ 2)) :=
    tendsto_finsetProd _ fun c hc => by
      have := mem_Icc.1 hc
      exact (H.lim _ (skip_le (this.2.trans hi)) (skip_ne this.1)).pow 2
  rwa [prod_const, Nat.card_Icc, Nat.add_sub_cancel] at h5

/-- **The lower bound** for schedules of bounded loss, along a subsequence. -/
theorem lower_loss {D : ℕ → Dat} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (L : Lim D α) {m : ℕ} (hm : 1 ≤ m) {ℓ : ℝ}
    (hW : ∀ l ≤ 2 * m, Tendsto (fun j => (D j).N fun y => (D j).lam y ^ 2 * y ^ l) atTop (𝓝 (tau α ℓ m l)))
    {w : ℕ → ℝ} (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) (hw1 : 0 < w (m + 1)) {θ : ℕ → ℕ → ℝ} {K : ℝ}
    (hK : ∀ j, (D j).loss m w (θ j) ≤ K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᶠ j in atTop,
      limitOptimum α m w + topFactor α m w * ℓ - δ < (D (φ j)).loss m w (θ (φ j)) := by
  obtain ⟨φ1, hφ1, b, B, H⟩ := exists_shape hα L hm hw hw1 hK
  obtain ⟨φ2, hφ2, t, t0, h1, h2, h3⟩ := H.roots hα (L.comp hφ1) hw
  have hφ : StrictMono fun j => φ1 (φ2 j) := hφ1.comp hφ2
  have L2 := L.comp hφ
  refine ⟨_, hφ, ?_⟩
  set G := limitLoss α m w t0 + topFactor α m w * ℓ with hG
  have hG1 : limitOptimum α m w + topFactor α m w * ℓ ≤ G := by
    obtain ⟨t1, ht1⟩ := limit_attained α hα m w hw
    exact add_le_add_left (ciInf_le ⟨_, Set.forall_mem_range.2 ht1⟩ t0) _
  obtain ⟨ε, hε0, hε1, hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ G - δ < (1 - ε) * G := by
    refine ⟨min (1 / 2) (δ / (2 * (|G| + 1))), by positivity, (min_le_left _ _).trans_lt (by norm_num), ?_⟩
    have h4 := min_le_right (1 / 2) (δ / (2 * (|G| + 1)))
    have h5 : 0 < min (1 / 2) (δ / (2 * (|G| + 1))) := by positivity
    have h6 := mul_le_mul_of_nonneg_left (le_abs_self G) h5.le
    have h7 := mul_le_mul_of_nonneg_right h4 (abs_nonneg G)
    have h8 : δ / (2 * (|G| + 1)) * |G| ≤ δ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith [abs_nonneg G]
    linarith
  have h4 : Tendsto (fun j => ∑ i ∈ Icc 2 (m + 1), w i * (amp (θ (φ1 (φ2 j))) b (i - 1) *
      ((1 - ε) * ((D (φ1 (φ2 j))).N fun y => (D (φ1 (φ2 j))).lam y ^ 2 * rootProduct (t j) (i - 1) y ^ 2) -
        1 / ε * (B * (1 + B) ^ (2 * m) * (D (φ1 (φ2 j))).q)))) atTop (𝓝 ((1 - ε) * G)) := by
    rw [hG, ← limit_sum hα hm, mul_sum]
    refine tendsto_finsetSum _ fun i hi => ?_
    have hi' := mem_Icc.1 hi
    have h5 := weighted_lim hα L2 (fun l hl => (hW l hl).comp hφ.tendsto_atTop) (fun c _ => h1 c) (by omega : i - 1 ≤ m)
    have h6 : Tendsto (fun j => amp (θ (φ1 (φ2 j))) b (i - 1)) atTop _ :=
      (amp_lim H (by omega : i - 1 ≤ m)).comp hφ2.tendsto_atTop
    have h7 := (h6.mul ((h5.const_mul (1 - ε)).sub ((L2.q.const_mul (B * (1 + B) ^ (2 * m))).const_mul (1 / ε)))).const_mul (w i)
    convert h7 using 2
    ring
  filter_upwards [h4.eventually_const_lt hε, h2, h3, hφ2.tendsto_atTop.eventually H.fast] with j h5 h6 h7 h8
  refine (show _ ≤ G - δ by linarith).trans_lt (h5.trans_le (sum_le_sum fun i hi => ?_))
  have hi' := mem_Icc.1 hi
  have hok := L2.ok j
  rcases (hw i hi).eq_or_lt with h9 | h9
  · rw [← h9]; simp
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (amp_nonneg _ _ _)) h9.le)
    (h7 i hi (H.b_lt i hi h9))
  have h10 := fast_term hok H.C_pos.le h6 (by omega : i - 1 ≤ m) h8
  set Dj := D (φ1 (φ2 j))
  set x := θ (φ1 (φ2 j)) b
  have h11 : (1 - ε) * (Dj.N fun y => Dj.lam y ^ 2 * rootProduct (t j) (i - 1) y ^ 2) ≤
      (Dj.N fun y => (1 - x * (1 - Dj.lam y)) ^ 2 * rootProduct (t j) (i - 1) y ^ 2) +
      1 / ε * Dj.N fun y => ((1 - x) * (1 - Dj.lam y)) ^ 2 * rootProduct (t j) (i - 1) y ^ 2 := by
    rw [← hok.mul, ← hok.mul, ← hok.add]
    refine hok.mono _ _ fun y _ _ => ?_
    have h12 : (1 - ε) * Dj.lam y ^ 2 ≤ (1 - x * (1 - Dj.lam y)) ^ 2 + 1 / ε * ((1 - x) * (1 - Dj.lam y)) ^ 2 := by
      have h13 : 1 - x * (1 - Dj.lam y) = Dj.lam y + (1 - x) * (1 - Dj.lam y) := by ring
      rw [h13]
      set e := (1 - x) * (1 - Dj.lam y)
      have h14 : (Dj.lam y + e) ^ 2 + 1 / ε * e ^ 2 - (1 - ε) * Dj.lam y ^ 2 = (ε * Dj.lam y + e) ^ 2 / ε + e ^ 2 := by
        field_simp; ring
      have : 0 ≤ (ε * Dj.lam y + e) ^ 2 / ε + e ^ 2 := by positivity
      linarith
    have := mul_le_mul_of_nonneg_right h12 (sq_nonneg (rootProduct (t j) (i - 1) y))
    linarith
  have h12 := mul_le_mul_of_nonneg_left h10 (by positivity : 0 ≤ 1 / ε)
  linarith

theorem pow_le_root {t : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B) (ht : ∀ c, |t c| ≤ B) (m : ℕ) (y : ℝ) :
    y ^ (2 * m) ≤ 4 ^ m * rootProduct t m y ^ 2 + (2 * B) ^ (2 * m) := by
  have h0 : y ^ (2 * m) = |y| ^ (2 * m) := by rw [pow_mul, pow_mul, sq_abs]
  rw [h0]
  rcases le_total |y| (2 * B) with h | h
  · exact (pow_le_pow_left₀ (abs_nonneg _) h _).trans (le_add_of_nonneg_left (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have h1 : (|y| / 2) ^ m ≤ |rootProduct t m y| := by
      rw [rootProduct, abs_prod]
      have := prod_le_prod₀ (s := Icc 1 m) (f := fun _ => |y| / 2) (g := fun c => |y - t c|) (fun _ _ => by positivity)
        fun c _ => by
          have := abs_sub_abs_le_abs_sub y (t c)
          linarith [ht c]
      simpa [div_pow] using this
    have h2 := pow_le_pow_left₀ (by positivity) h1 2
    rw [sq_abs, ← pow_mul, mul_comm m 2, div_pow, pow_mul 2 2 m] at h2
    norm_num at h2
    rw [div_le_iff₀ (by positivity)] at h2
    linarith

/-- **Bounded loss bounds the weighted top power** along a subsequence. -/
theorem bounded_top {D : ℕ → Dat} {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (L : Lim D α) {m : ℕ} (hm : 1 ≤ m)
    {w : ℕ → ℝ} (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) (hw1 : 0 < w (m + 1)) {θ : ℕ → ℕ → ℝ} {K : ℝ}
    (hK : ∀ j, (D j).loss m w (θ j) ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ M : ℝ, ∀ᶠ j in atTop,
      (D (φ j)).N (fun y => (D (φ j)).lam y ^ 2 * y ^ (2 * m)) ≤ M := by
  obtain ⟨φ1, hφ1, b, B, H⟩ := exists_shape hα L hm hw hw1 hK
  obtain ⟨φ2, hφ2, t, t0, h1, h2, h3⟩ := H.roots hα (L.comp hφ1) hw
  have hφ : StrictMono fun j => φ1 (φ2 j) := hφ1.comp hφ2
  have L2 := L.comp hφ
  have hα1 : 0 < 1 - α := by linarith [hα.2]
  set A := ((1 / (1 - α)) ^ 2) ^ m with hA
  have hA0 : 0 < A := by positivity
  have hB := H.C_pos
  have h4 : Tendsto (fun j => amp (θ (φ1 (φ2 j))) b m) atTop (𝓝 A) := (amp_lim H le_rfl).comp hφ2.tendsto_atTop
  refine ⟨_, hφ, 4 ^ m * (2 * (K / w (m + 1) * (2 / A)) + 2 * (B * (1 + B) ^ (2 * m))) + (2 * B) ^ (2 * m), ?_⟩
  filter_upwards [h4.eventually_const_le (by linarith : A / 2 < A), h2, h3, hφ2.tendsto_atTop.eventually H.fast]
    with j h5 h6 h7 h8
  have hok := L2.ok j
  have hi : m + 1 ∈ Icc 2 (m + 1) := mem_Icc.2 ⟨by omega, le_rfl⟩
  have h9 := (h7 _ hi (H.b_lt _ hi hw1)).trans ((hok.term_le hw hi).trans (hK _))
  rw [Nat.add_sub_cancel] at h9
  have h10 := fast_term hok hB.le h6 le_rfl h8
  change _ ≤ K at h9
  set Dj := D (φ1 (φ2 j))
  set x := θ (φ1 (φ2 j)) b
  set V := Dj.N fun y => (1 - x * (1 - Dj.lam y)) ^ 2 * rootProduct (t j) m y ^ 2 with hV
  have hV0 : 0 ≤ V := hok.nonneg fun _ _ _ => by positivity
  have h11 : V ≤ K / w (m + 1) * (2 / A) := by
    have h12 := (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h5 hV0) hw1.le).trans h9
    rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
    linarith
  have h12 : Dj.N (fun y => Dj.lam y ^ 2 * y ^ (2 * m)) ≤ 4 ^ m * (2 * V + 2 * Dj.N fun y =>
      ((1 - x) * (1 - Dj.lam y)) ^ 2 * rootProduct (t j) m y ^ 2) + (2 * B) ^ (2 * m) := by
    rw [hV, ← hok.mul, ← hok.mul, ← hok.add, ← hok.mul, ← hok.const ((2 * B) ^ (2 * m)), ← hok.add]
    refine hok.mono _ _ fun y y0 y1 => ?_
    have h13 := pow_le_root hB.le h6 m y
    have h14 : Dj.lam y ^ 2 ≤ 1 := pow_le_one₀ y0 y1
    have h15 : Dj.lam y ^ 2 ≤ 2 * (1 - x * (1 - Dj.lam y)) ^ 2 + 2 * ((1 - x) * (1 - Dj.lam y)) ^ 2 := by
      nlinarith [sq_nonneg ((1 - x * (1 - Dj.lam y)) + (1 - x) * (1 - Dj.lam y))]
    have h16 := mul_le_mul_of_nonneg_left h13 (sq_nonneg (Dj.lam y))
    have h17 := mul_le_mul_of_nonneg_right h15 (by positivity : 0 ≤ 4 ^ m * rootProduct (t j) m y ^ 2)
    have h18 := mul_le_mul_of_nonneg_right h14 (by positivity : 0 ≤ (2 * B) ^ (2 * m))
    linarith
  have h13 : B * (1 + B) ^ (2 * m) * Dj.q ≤ B * (1 + B) ^ (2 * m) := mul_le_of_le_one_right (by positivity) hok.q_le
  refine h12.trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _)
  linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices
