/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Trunc
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Size

/-!
# Matrices that are close in the normalized squared distance

The three conditions pass from a matrix to a matrix at small normalized squared distance, and so do the
averages of a bounded continuous function over the spectra of the samples.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The squared distance of two matrices. -/
def dist2 (X Z : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ l, (X i l - Z i l) ^ 2

theorem dist2_nonneg (X Z : Matrix ι ι ℝ) : 0 ≤ dist2 X Z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _

theorem dist2_comm (X Z : Matrix ι ι ℝ) : dist2 X Z = dist2 Z X :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- The scalar comparison behind every transfer of a squared tail. -/
theorem cut_transfer {ε : ℝ} (x y : ℝ) :
    cut ε x ^ 2 ≤ 4 * (x - y) ^ 2 + 4 * cut (ε / 2) y ^ 2 := by
  rw [cut, cut]
  split_ifs with h1 h2 h2
  · nlinarith [sq_nonneg (x - 2 * y)]
  · have h3 : |x| ≤ 2 * |x - y| := by
      have := abs_sub_abs_le_abs_sub x y
      linarith [not_lt.1 h2]
    have h4 := pow_le_pow_left₀ (abs_nonneg x) h3 2
    rw [mul_pow, sq_abs, sq_abs] at h4
    linarith
  · nlinarith [sq_nonneg (x - y), sq_nonneg y]
  · nlinarith [sq_nonneg (x - y)]

theorem rowE_transfer (X Z : Matrix ι ι ℝ) {η : ℝ} (hη : 0 < η) :
    ∑ i, |rowE X i - rowE Z i| ≤ (1 + η⁻¹) * dist2 X Z + η * ∑ i, rowE Z i := by
  rw [dist2, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [rowE, rowE, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  generalize X i l = x
  generalize Z i l = z
  have h1 : x ^ 2 - z ^ 2 = (x - z) ^ 2 + 2 * ((x - z) * z) := by ring
  have h2 : 2 * |(x - z) * z| ≤ η⁻¹ * (x - z) ^ 2 + η * z ^ 2 := by
    rw [abs_mul]
    have h3 : 0 ≤ η⁻¹ * (|x - z| - η * |z|) ^ 2 := by positivity
    have h4 : η⁻¹ * (|x - z| - η * |z|) ^ 2 = η⁻¹ * |x - z| ^ 2 + η * |z| ^ 2 - 2 * (|x - z| * |z|) := by
      field_simp; ring
    rw [sq_abs, sq_abs] at h4
    linarith
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
  linarith

theorem spec_transfer {X Z : Matrix ι ι ℝ} (hX : X.IsSymm) (hZ : Z.IsSymm) (ε : ℝ) :
    spectralSum X (fun x => cut ε x ^ 2) ≤ 4 * dist2 X Z + 4 * spectralSum Z (fun x => cut (ε / 2) x ^ 2) := by
  obtain ⟨x, y, w, hw, h1, h2, hx, hy, -, hF⟩ := exists_overlap hX hZ
  rw [hx, hy, dist2, ← hF, mul_sum, mul_sum]
  have e1 : ∑ a, cut ε (x a) ^ 2 = ∑ a, ∑ b, w a b * cut ε (x a) ^ 2 := by
    simp only [← sum_mul, h1, one_mul]
  have e2 : ∑ b, 4 * cut (ε / 2) (y b) ^ 2 = ∑ a, ∑ b, w a b * (4 * cut (ε / 2) (y b) ^ 2) := by
    rw [sum_comm]; simp only [← sum_mul, h2, one_mul]
  rw [e1, e2, ← sum_add_distrib]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun b _ => ?_
  nlinarith [mul_le_mul_of_nonneg_left (cut_transfer (ε := ε) (x a) (y b)) (hw a b)]

theorem ent_transfer (X Z : Matrix ι ι ℝ) (ε : ℝ) :
    ∑ i, ∑ l, cut ε (X i l) ^ 2 ≤ 4 * dist2 X Z + 4 * ∑ i, ∑ l, cut (ε / 2) (Z i l) ^ 2 := by
  rw [dist2, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun l _ => cut_transfer _ _

/-! ## Sequences -/

variable {n k : ℕ → ℕ}

/-- The three conditions for matrices in the units of `X = √q A`. -/
structure Conds (n k : ℕ → ℕ) (X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) : Prop where
  symm : ∀ j, (X j).IsSymm
  row : Tendsto (fun j => (∑ i, |rowE (X j) i / frac (k j) (n j) - s|) / n j) atTop (𝓝 0)
  ent : ∀ ε : ℝ, 0 < ε → Tendsto (fun j =>
    (∑ i, ∑ l, cut (ε * frac (k j) (n j)) (X j i l) ^ 2) / k j) atTop (𝓝 0)
  spec : ∀ ε : ℝ, 0 < ε → Tendsto (fun j => spectralSum (X j) (fun x => cut ε x ^ 2) / k j) atTop (𝓝 0)

/-- The normalized squared size stays bounded. -/
theorem Conds.bdd (hs : IsSampling n k) {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (H : Conds n k X s) : ∃ C, 0 ≤ C ∧ ∀ j, (∑ i, rowE (X j) i) / k j ≤ C := by
  obtain ⟨M, hM⟩ := H.row.bddAbove_range
  have hM' : ∀ j, (∑ i, |rowE (X j) i / frac (k j) (n j) - s|) / n j ≤ M := fun j => hM ⟨j, rfl⟩
  refine ⟨max (M + |s|) 0, le_max_right _ _, fun j => le_trans ?_ (le_max_left _ _)⟩
  have hn : (0 : ℝ) < n j := by exact_mod_cast hs.n_pos j
  have hq := hs.frac_pos j
  have h1 : (∑ i, rowE (X j) i) / k j = (∑ i, rowE (X j) i / frac (k j) (n j)) / n j := by
    rw [← sum_div, div_div, hs.frac_mul]
  rw [h1]
  refine le_trans ?_ (add_le_add (hM' j) le_rfl)
  rw [div_add' _ _ _ hn.ne']
  refine div_le_div_of_nonneg_right ?_ hn.le
  have h2 : |s| * n j = ∑ _i : Fin (n j), |s| := by simp [mul_comm]
  rw [h2, ← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    linarith [le_abs_self (rowE (X j) i / frac (k j) (n j) - s), le_abs_self s]

theorem Conds.close (hs : IsSampling n k) {X Z : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ}
    (H : Conds n k X s) (hZ : ∀ j, (Z j).IsSymm)
    (hd : Tendsto (fun j => dist2 (Z j) (X j) / k j) atTop (𝓝 0)) : Conds n k Z s := by
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast hs.one_le j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast hs.n_pos j
  have hq := hs.frac_pos
  obtain ⟨C, hC0, hC⟩ := H.bdd hs
  refine ⟨hZ, ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · refine tendsto_zero_of_le (fun j => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (hn j).le)
      fun ε hε => ?_
    set η := ε / (C + 1) with hη
    have hη0 : 0 < η := by positivity
    refine ⟨fun j => (∑ i, |rowE (X j) i / frac (k j) (n j) - s|) / n j +
      ((1 + η⁻¹) * (dist2 (Z j) (X j) / k j) + η * C), 0 + ((1 + η⁻¹) * 0 + η * C), ?_,
      H.row.add ((hd.const_mul _).add_const _), Eventually.of_forall fun j => ?_⟩
    · rw [mul_zero, zero_add, zero_add, hη, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      nlinarith
    · have h1 := rowE_transfer (Z j) (X j) hη0
      have h2 : (∑ i, |rowE (Z j) i - rowE (X j) i|) / k j ≤
          (1 + η⁻¹) * (dist2 (Z j) (X j) / k j) + η * C := by
        calc _ ≤ ((1 + η⁻¹) * dist2 (Z j) (X j) + η * ∑ i, rowE (X j) i) / k j :=
              div_le_div_of_nonneg_right h1 (hk j).le
          _ = (1 + η⁻¹) * (dist2 (Z j) (X j) / k j) + η * ((∑ i, rowE (X j) i) / k j) := by ring
          _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left (hC j) hη0.le)
      have h3 : (∑ i, |rowE (Z j) i - rowE (X j) i|) / k j =
          (∑ i, |rowE (Z j) i / frac (k j) (n j) - rowE (X j) i / frac (k j) (n j)|) / n j := by
        simp only [← sub_div, abs_div, abs_of_pos (hq j), ← sum_div]
        rw [div_div, hs.frac_mul]
      rw [h3] at h2
      refine le_trans ?_ (add_le_add le_rfl h2)
      rw [← add_div, ← sum_add_distrib]
      refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (hn j).le
      have := abs_sub_le (rowE (Z j) i / frac (k j) (n j)) (rowE (X j) i / frac (k j) (n j)) s
      linarith
  · refine squeeze_zero (fun j => div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (hk j).le) (fun j => ?_) (by simpa using (hd.const_mul 4).add ((H.ent (ε / 2) (by linarith)).const_mul 4))
    have := div_le_div_of_nonneg_right (ent_transfer (Z j) (X j) (ε * frac (k j) (n j))) (hk j).le
    refine this.trans (le_of_eq ?_)
    rw [show ε * frac (k j) (n j) / 2 = ε / 2 * frac (k j) (n j) by ring]
    ring
  · refine squeeze_zero (fun j => div_nonneg (spectralSum_nonneg (hZ j) fun _ => sq_nonneg _)
      (hk j).le) (fun j => ?_) (by simpa using (hd.const_mul 4).add ((H.spec (ε / 2) (by linarith)).const_mul 4))
    refine (div_le_div_of_nonneg_right (spec_transfer (hZ j) (H.symm j) ε) (hk j).le).trans (le_of_eq ?_)
    ring

/-! ## Samples of close matrices -/

theorem incP_two_le {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) : incP k n 2 ≤ frac k n ^ 2 := by
  rw [incP_two, frac, div_pow]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  rcases eq_or_lt_of_le hn1 with h | h
  · rw [← h]; simp only [sub_self, mul_zero, div_zero]; positivity
  · rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    nlinarith [mul_nonneg (mul_nonneg hk0 (by linarith : (0 : ℝ) ≤ n)) (sub_nonneg.2 hkn)]

/-- The mean squared distance of two padded samples. -/
theorem sample_dist {n k : ℕ} (hk : k ≤ n) (hn : 0 < n) (B B' : Matrix (Fin n) (Fin n) ℝ)
    (hd : ∀ i, B i i = 0) (hd' : ∀ i, B' i i = 0) :
    sampleMean k (fun S => dist2 (pad S B) (pad S B')) ≤ frac k n ^ 2 * dist2 B B' := by
  have h1 : ∀ S : Finset (Fin n), dist2 (pad S B) (pad S B') =
      ∑ i ∈ S, ∑ l ∈ S, (B i l - B' i l) ^ 2 := by
    intro S
    rw [dist2, ← sum_subset (subset_univ S) fun i _ hi => sum_eq_zero fun l _ => by
      rw [pad_left _ hi, pad_left _ hi, sub_self, zero_pow two_ne_zero]]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_subset (subset_univ S) fun l _ hl => by
      rw [pad_right _ hl, pad_right _ hl, sub_self, zero_pow two_ne_zero]]
    exact sum_congr rfl fun l hl => by rw [pad_of_mem _ hi hl, pad_of_mem _ hi hl]
  simp only [h1]
  rw [sampleMean_sum_pair hk _ fun i => by rw [hd, hd', sub_self, zero_pow two_ne_zero]]
  exact mul_le_mul_of_nonneg_right (incP_two_le hk hn) (dist2_nonneg _ _)

/-- The scalar estimate for a bounded continuous function. -/
theorem bdd_cont_diff {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ} (hM : ∀ x, |f x| ≤ M) {ε : ℝ}
    (hε : 0 < ε) {η : ℝ} (hη : 0 < η) :
    ∃ C, 0 ≤ C ∧ ∀ x y, |f x - f y| ≤ ε + C * (x - y) ^ 2 + η * y ^ 2 := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set R : ℝ := √(2 * M / η) + 1 with hR
  have hR1 : 1 ≤ R := by have := Real.sqrt_nonneg (2 * M / η); linarith
  have hRs : 2 * M ≤ η * R ^ 2 := by
    have h1 : 2 * M / η ≤ R ^ 2 := by
      calc _ = √(2 * M / η) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
    rw [div_le_iff₀ hη] at h1; linarith
  have hu : UniformContinuousOn f (Set.Icc (-(R + 1)) (R + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, hδ'⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  set δ' := min δ 1 with hδ1
  have hδ'0 : 0 < δ' := lt_min hδ one_pos
  refine ⟨2 * M / δ' ^ 2, by positivity, fun x y => ?_⟩
  have h2M : |f x - f y| ≤ 2 * M := (abs_sub _ _).trans (by linarith [hM x, hM y])
  have hC : 0 ≤ 2 * M / δ' ^ 2 * (x - y) ^ 2 := by positivity
  have hY : 0 ≤ η * y ^ 2 := by positivity
  rcases le_or_gt R |y| with h | h
  · have := pow_le_pow_left₀ (by linarith) h 2
    rw [sq_abs] at this
    have := mul_le_mul_of_nonneg_left this hη.le
    linarith
  rcases lt_or_ge |x - y| δ' with h' | h'
  · have hy := abs_lt.1 h
    have hxy := abs_lt.1 (h'.trans_le (min_le_right _ _))
    have := hδ' x ⟨by linarith, by linarith⟩ y ⟨by linarith, by linarith⟩
      (by rw [Real.dist_eq]; exact h'.trans_le (min_le_left _ _))
    rw [Real.dist_eq] at this
    linarith
  · have := pow_le_pow_left₀ hδ'0.le h' 2
    rw [sq_abs] at this
    have h3 : 2 * M ≤ 2 * M / δ' ^ 2 * (x - y) ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left this (by linarith)
    linarith

theorem spec_diff {X Z : Matrix ι ι ℝ} (hX : X.IsSymm) (hZ : Z.IsSymm) {f : ℝ → ℝ} {ε C η : ℝ}
    (h : ∀ x y, |f x - f y| ≤ ε + C * (x - y) ^ 2 + η * y ^ 2) :
    |spectralSum X f - spectralSum Z f| ≤
      ε * Fintype.card ι + C * dist2 X Z + η * ∑ i, rowE Z i := by
  obtain ⟨x, y, w, hw, h1, h2, hx, hy, -, hF⟩ := exists_overlap hX hZ
  have e0 : ∑ i, rowE Z i = ∑ b, y b ^ 2 := by rw [← hy fun x => x ^ 2, spectralSum_sq hZ]; rfl
  rw [hx, hy, dist2, ← hF, e0]
  have e4 : ∑ a, f (x a) - ∑ b, f (y b) = ∑ a, ∑ b, w a b * (f (x a) - f (y b)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul]
    congr 1
    rw [sum_comm]
    simp only [← sum_mul, h2, one_mul]
  have e5 : ε * Fintype.card ι = ∑ a, ∑ b, w a b * ε := by
    simp only [← sum_mul, h1, one_mul, sum_const, card_univ, nsmul_eq_mul, mul_one]; ring
  have e6 : ∑ b, y b ^ 2 = ∑ a, ∑ b, w a b * y b ^ 2 := by
    rw [sum_comm]; simp only [← sum_mul, h2, one_mul]
  rw [e4, e5, e6]
  simp only [mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ => ?_))
  rw [abs_mul, abs_of_nonneg (hw a b)]
  nlinarith [mul_le_mul_of_nonneg_left (h (x a) (y b)) (hw a b)]

end SemicircleCriterionSparseRandomPrincipalSubmatrices
