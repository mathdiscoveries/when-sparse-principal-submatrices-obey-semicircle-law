/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.FrameTop

/-!
# The shared optimum of a frame

For frames under (E) the mean of the weighted top power is its semicircle value plus the mean pair loss, up to an error
that is small beside one plus the entry power. This gives the criterion for bounded shared loss and the expansion of the shared optimum.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

section one
variable {n d k m' : ℕ} {E : Matrix (Fin n) (Fin d) ℝ} {α : ℝ}

/-- The pair loss of one pair through the scaled entry. -/
theorem pairLoss_eq (hq : 0 < frac k n) (m : ℕ) {u v : Fin n} (huv : u ≠ v) :
    pairLoss k E α m u v = scaled k (frameArray E) u v ^ (2 * m) *
      (α ^ 2 + frac k n * scaled k (frameArray E) u v ^ 2) := by
  have h1 : frac k n * scaled k (frameArray E) u v ^ 2 = |(E * Eᵀ) u v| ^ 2 := by
    rw [sq_abs, ← frameArray_off huv, scaled, Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hq.le,
      mul_inv_cancel_left₀ hq.ne']
  rw [pairLoss, h1, pow_mul, sq_abs, pow_mul]

theorem pair_term (hq : 0 < frac k n) (hd : ∀ i, (E * Eᵀ) i i = (d : ℝ) / n) {m : ℕ} (hm : 1 ≤ m) (u v : Fin n) :
    (if u = v then 0 else pairLoss k E α m u v) = scaled k (frameArray E) u v ^ (2 * m) *
      (α ^ 2 + frac k n * scaled k (frameArray E) u v ^ 2) := by
  by_cases huv : u = v
  · subst huv
    rw [ite_eq_left rfl, scaled, Matrix.smul_apply, frameArray_diag hd, smul_zero, zero_pow (by omega), zero_mul]
  · rw [ite_eq_right huv, pairLoss_eq hq m huv]

theorem samplePairLoss_eq (hq : 0 < frac k n) (hd : ∀ i, (E * Eᵀ) i i = (d : ℝ) / n) {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin n)) : samplePairLoss k E α m S = qP α (frac k n) m (pad S (scaled k (frameArray E))) / k := by
  rw [samplePairLoss, qP]
  congr 1
  simp only [pair_term hq hd hm]
  symm
  rw [← sum_subset (subset_univ S) fun u _ hu => sum_eq_zero fun v _ => by
    rw [pad_left _ hu, zero_pow (by omega), zero_mul]]
  refine sum_congr rfl fun u hu => ?_
  rw [← sum_subset (subset_univ S) fun v _ hv => by rw [pad_right _ hv, zero_pow (by omega), zero_mul]]
  exact sum_congr rfl fun v hv => by rw [pad_of_mem _ hu hv]

theorem scaled_sq_le (hq : 0 < frac k n) (hE : Eᵀ * E = 1) (hd : ∀ i, (E * Eᵀ) i i = (d : ℝ) / n) (u v : Fin n) :
    frac k n * scaled k (frameArray E) u v ^ 2 ≤ 1 := by
  rw [scaled, Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hq.le, mul_inv_cancel_left₀ hq.ne']
  have h2 : frameArray E u v ^ 2 ≤ rowEnergy (frameArray E) u :=
    single_le_sum (f := fun l => frameArray E u l ^ 2) (fun _ _ => sq_nonneg _) (mem_univ v)
  rw [rowEnergy_frameArray hE hd] at h2
  nlinarith [sq_nonneg ((d : ℝ) / n - 1)]

/-- The pair loss is comparable to the power of the entry. -/
theorem pair_bounds (hq : 0 < frac k n) (hE : Eᵀ * E = 1) (hd : ∀ i, (E * Eᵀ) i i = (d : ℝ) / n) {m : ℕ} (hm : 1 ≤ m)
    (u v : Fin n) : α ^ 2 * |scaled k (frameArray E) u v| ^ ((2 * m : ℕ) : ℝ) ≤ (if u = v then 0 else pairLoss k E α m u v) ∧
      (if u = v then 0 else pairLoss k E α m u v) ≤ (α ^ 2 + 1) * |scaled k (frameArray E) u v| ^ ((2 * m : ℕ) : ℝ) := by
  rw [pair_term hq hd hm, even_abs]
  have h1 := scaled_sq_le hq hE hd u v
  have h2 : 0 ≤ frac k n * scaled k (frameArray E) u v ^ 2 := by positivity
  have h3 : 0 ≤ scaled k (frameArray E) u v ^ (2 * m) := by rw [pow_mul]; positivity
  constructor <;> nlinarith

theorem samplePair_bounds (hq : 0 < frac k n) (hE : Eᵀ * E = 1) (hd : ∀ i, (E * Eᵀ) i i = (d : ℝ) / n) {m : ℕ} (hm : 1 ≤ m)
    (S : Finset (Fin n)) : 0 ≤ samplePairLoss k E α m S ∧
      samplePairLoss k E α m S ≤ (α ^ 2 + 1) * sampleEntryPower k (frameArray E) ((2 * m : ℕ) : ℝ) S := by
  constructor
  · exact div_nonneg (sum_nonneg fun u _ => sum_nonneg fun v _ => le_trans (by positivity)
      (pair_bounds (α := α) hq hE hd hm u v).1) (Nat.cast_nonneg _)
  · rw [samplePairLoss, sampleEntryPower, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simp only [mul_sum]
    exact sum_le_sum fun u _ => sum_le_sum fun v _ => (pair_bounds hq hE hd hm u v).2

theorem meanPair_bounds (hq : 0 < frac k n) (hE : Eᵀ * E = 1) (hd : ∀ i, (E * Eᵀ) i i = (d : ℝ) / n) {m : ℕ} (hm : 1 ≤ m) :
    α ^ 2 * entryPower k (frameArray E) ((2 * m : ℕ) : ℝ) ≤ meanPairLoss k E α m ∧
      meanPairLoss k E α m ≤ (α ^ 2 + 1) * entryPower k (frameArray E) ((2 * m : ℕ) : ℝ) := by
  have h0 : 0 ≤ frac k n ^ 2 / k := by positivity
  rw [meanPairLoss, entryPower, mul_left_comm, mul_left_comm (α ^ 2 + 1)]
  constructor <;> refine mul_le_mul_of_nonneg_left ?_ h0 <;> simp only [mul_sum]
  · exact sum_le_sum fun u _ => sum_le_sum fun v _ => (pair_bounds hq hE hd hm u v).1
  · exact sum_le_sum fun u _ => sum_le_sum fun v _ => (pair_bounds hq hE hd hm u v).2

/-- The mean of the pair loss of a sample. -/
theorem mean_samplePair (hk : 1 ≤ k) (hn : k ≤ n) (hP : 0 ≤ meanPairLoss k E α m') :
    |sampleMean k (samplePairLoss k E α m') - meanPairLoss k E α m'| ≤ meanPairLoss k E α m' / k := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hn
  have n0 : (0 : ℝ) < n := k0.trans_le hkn
  have h1 : sampleMean k (samplePairLoss k E α m') = incP k n 2 / k * ∑ u, ∑ v, if u = v then 0 else pairLoss k E α m' u v := by
    have := sampleMean_sum_pair hn (fun u v : Fin n => if u = v then 0 else pairLoss k E α m' u v) fun i => ite_eq_left rfl
    show sampleMean k (fun S => _ / (k : ℝ)) = _
    rw [sampleMean_div, this]; ring
  have h2 := incP_two_le hn (by omega : 0 < n)
  have h3 : frac k n ^ 2 - incP k n 2 ≤ frac k n ^ 2 / k := by
    rw [incP_two, frac, div_pow]
    rcases (k1.trans hkn).eq_or_lt with h | h
    · have hk' : (k : ℝ) = 1 := le_antisymm (hkn.trans h.symm.le) k1
      rw [← h, hk']; norm_num
    · have h4 : (k : ℝ) * (k - 1) / n ^ 2 ≤ k * (k - 1) / (n * (n - 1)) :=
        div_le_div_of_nonneg_left (mul_nonneg k0.le (by linarith)) (mul_pos n0 (by linarith)) (by nlinarith)
      have h5 : (k : ℝ) ^ 2 / n ^ 2 - k * (k - 1) / n ^ 2 = k ^ 2 / n ^ 2 / k := by field_simp; ring
      linarith
  have h6 : 0 < frac k n := div_pos k0 n0
  rw [h1]
  rw [meanPairLoss] at hP ⊢
  set Q := ∑ u, ∑ v, if u = v then 0 else pairLoss k E α m' u v
  have hQ : 0 ≤ Q := by
    by_contra hneg
    exact absurd hP (not_le.2 (mul_neg_of_pos_of_neg (by positivity) (not_le.1 hneg)))
  have h7 : incP k n 2 / k * Q - frac k n ^ 2 / k * Q = -((frac k n ^ 2 - incP k n 2) * (Q / k)) := by ring
  rw [h7, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))]
  calc (frac k n ^ 2 - incP k n 2) * (Q / k) ≤ frac k n ^ 2 / k * (Q / k) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring
end one


variable {n k d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ} {α : ℝ} (h : IsSampling n k) (hF : IsFrame n d E α)
  (hE : EntryCondition n k fun j => frameArray (E j))
include h hF hE

theorem fC_top (j : ℕ) : low (topU (k := k) (fun j => shrunk (k j) (frameArray (E j))) j) (fC k E j) =
    scaled (k j) (frameArray (E j)) := by
  rw [fC, low_topU, scaled_eq]

/-- **The weighted top power of one sample**, with the mean error against the entry power. -/
theorem sample_err {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
    sampleMean (k j) (fun S => |(sD (k j) (E j) S).top m -
      (α ^ 2 * smom (α * (1 - α)) (2 * m) + samplePairLoss (k j) (E j) α m S)|) ≤
      ε * (1 + entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ)) := by
  filter_upwards [top_cut h hF hE (topU_lim (k := k) fun j => shrunk (k j) (frameArray (E j))) hm ε hε] with j hj
  have hk : (0 : ℝ) < k j := by exact_mod_cast h.one_le j
  have hq := h.frac_pos j
  have e0 := fC_top h hF hE j
  rw [fM, e0] at hj
  have e1 : (k j : ℝ) + frac (k j) (n j) ^ 2 * ∑ i, ∑ l, |scaled (k j) (frameArray (E j)) i l| ^ ((2 * m : ℕ) : ℝ) =
      (1 + entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ)) * k j := by
    rw [entryPower]; field_simp
  rw [e1, ← mul_assoc, ← div_le_iff₀ hk, ← sampleMean_div] at hj
  refine le_trans (le_of_eq (sampleMean_congr fun S _ => ?_)) hj
  rw [samplePairLoss_eq hq (hF.diag j) (by omega : 1 ≤ m)]
  have e2 : (sD (k j) (E j) S).top m = spectralSum (pad S (scaled (k j) (frameArray (E j))))
      (fun y => ((d j : ℝ) / n j + √(frac (k j) (n j)) * y) ^ 2 * y ^ (2 * m)) / k j := by
    have hs : (scaled (k j) (frameArray (E j))).IsSymm := (frameArray_symm (E j)).smul _
    show spectralSum ((scaled (k j) (frameArray (E j))).submatrix _ _) _ / (k j : ℝ) = _
    rw [spectralSum_submatrix hs S (by rw [zero_pow (by omega : 2 * m ≠ 0), mul_zero])]
    rfl
  rw [e2, ← abs_of_pos hk, ← abs_div, abs_of_pos hk]
  congr 1
  field_simp

/-- **The weighted top power of the mean functional.** -/
theorem mean_err {m : ℕ} (hm : 2 ≤ m) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop,
    |(mD (k j) (E j)).top m - (α ^ 2 * smom (α * (1 - α)) (2 * m) + meanPairLoss (k j) (E j) α m)| ≤
      ε * (1 + entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ)) := by
  have hk1 : Tendsto (fun j => (α ^ 2 + 1) / (k j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp h.size)
  filter_upwards [sample_err h hF hE hm (half_pos hε), hk1.eventually_le_const (half_pos hε)] with j h1 h2
  have hq := h.frac_pos j
  have h3 := meanPair_bounds (α := α) hq (hF.orthonormal j) (hF.diag j) (by omega : 1 ≤ m)
  have hD : 0 ≤ entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ) := by rw [entryPower]; positivity
  have h4 := mean_samplePair (h.one_le j) (h.le j) ((by positivity : (0 : ℝ) ≤ _).trans h3.1)
  have h5 := (abs_sampleMean_le _ _).trans h1
  rw [sampleMean_sub, sampleMean_add, sampleMean_const (h.le j)] at h5
  have h6 : meanPairLoss (k j) (E j) α m / k j ≤ ε / 2 * entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ) := by
    refine (div_le_div_of_nonneg_right h3.2 (Nat.cast_nonneg _)).trans ?_
    rw [mul_div_right_comm]; exact mul_le_mul_of_nonneg_right h2 hD
  change |(mD (k j) (E j)).top m - _| ≤ _ at h5
  have h7 := abs_le.1 h5
  have h8 := abs_le.1 (h4.trans h6)
  change -_ ≤ sampleMean (k j) (fun S => samplePairLoss (k j) (E j) α m S) - _ ∧
    sampleMean (k j) (fun S => samplePairLoss (k j) (E j) α m S) - _ ≤ _ at h8
  rw [abs_le]; constructor <;> linarith [h7.1, h7.2, h8.1, h8.2]

omit h hF hE in
theorem bounded_of_eventually {u : ℕ → ℝ} {K : ℝ} (hu : ∀ᶠ j in atTop, |u j| ≤ K) : IsBoundedSeq u := by
  obtain ⟨J, hJ⟩ := eventually_atTop.1 hu
  refine ⟨K + ∑ j ∈ range J, |u j|, fun j => ?_⟩
  have h0 : 0 ≤ ∑ j ∈ range J, |u j| := sum_nonneg fun _ _ => abs_nonneg _
  have hK : 0 ≤ K := (abs_nonneg _).trans (hJ J le_rfl)
  rcases lt_or_ge j J with h1 | h1
  · have := single_le_sum (f := fun j => |u j|) (fun _ _ => abs_nonneg _) (mem_range.2 h1)
    linarith
  · linarith [hJ j h1]

omit h hF hE in
theorem two_cast (m : ℕ) : (2 * m : ℝ) = ((2 * m : ℕ) : ℝ) := by push_cast; ring

variable {ν : ∀ j, Measure (Fin (d j) → ℝ)} (hν : ∀ j, IsWhite (ν j)) {m : ℕ} {w : ℕ → ℝ} (hw : IsWeight m w)
include hν hw

/-- **The shared optimum.** -/
theorem shared_expansion (hD : IsBoundedSeq fun j => entryPower (k j) (frameArray (E j)) (2 * m)) :
    Tendsto (fun j => sharedOptimum (k j) (E j) (ν j) m w -
      (limitOptimum α m w + topFactor α m w * meanPairLoss (k j) (E j) α m)) atTop (𝓝 0) := by
  have hm := hw.two_le
  obtain ⟨K, hK⟩ := hD
  rw [two_cast] at hK
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine Metric.tendsto_atTop'.2 fun ε hε => ?_
  obtain ⟨δ, hδ, H⟩ := near_opt hF.mem (by omega : 1 ≤ m) hw.nonneg hw.pos ((α ^ 2 + 1) * K) (half_pos hε)
  have h1 : ∀ᶠ j in atTop, |sharedOptimum (k j) (E j) (ν j) m w -
      (limitOptimum α m w + topFactor α m w * meanPairLoss (k j) (E j) α m)| ≤ ε / 2 := by
    filter_upwards [mean_near h hF hE hδ, mean_err h hF hE hm (by positivity : 0 < δ / (1 + K)), k_le_d h hF] with j h1 h2 h3
    rw [sharedOptimum_eq (hF.orthonormal j) (h.one_le j) h3 (hF.lt j) (hν j)]
    have hq := h.frac_pos j
    have h4 := meanPair_bounds (α := α) hq (hF.orthonormal j) (hF.diag j) (by omega : 1 ≤ m)
    have h5 : 0 ≤ entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ) := by rw [entryPower]; positivity
    have h6 := (le_abs_self _).trans (hK j)
    refine H _ h1 _ ?_ (h2.trans ?_)
    · rw [abs_of_nonneg ((by positivity : (0 : ℝ) ≤ _).trans h4.1)]
      exact h4.2.trans (mul_le_mul_of_nonneg_left h6 (by positivity))
    · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left (by linarith) hδ.le
  obtain ⟨J, hJ⟩ := eventually_atTop.1 h1
  refine ⟨J, fun j hj => ?_⟩
  rw [Real.dist_eq, sub_zero]
  exact (hJ j hj.le).trans_lt (half_lt_self hε)

/-- **Bounded shared loss.** -/
theorem shared_bounded : IsBoundedSeq (fun j => sharedOptimum (k j) (E j) (ν j) m w) ↔
    IsBoundedSeq (fun j => entryPower (k j) (frameArray (E j)) (2 * m)) := by
  have hm := hw.two_le
  have hα0 := hF.mem.1
  constructor
  · rintro ⟨K, hK⟩
    obtain ⟨δ, M, hδ, H⟩ := near_top hF.mem (by omega : 1 ≤ m) hw.nonneg hw.pos K
    have hs : 0 ≤ smom (α * (1 - α)) (2 * m) := by
      have := hF.isArray.pos
      rw [smom_even this]; positivity
    refine bounded_of_eventually (K := 2 / α ^ 2 * |M| + 1) ?_
    filter_upwards [mean_near h hF hE hδ, mean_err h hF hE hm (by positivity : 0 < α ^ 2 / 2), k_le_d h hF] with j h1 h2 h3
    have h4 := H _ h1 (by
      rw [← sharedOptimum_eq (hF.orthonormal j) (h.one_le j) h3 (hF.lt j) (hν j)]; exact (le_abs_self _).trans (hK j))
    have h5 := (meanPair_bounds (α := α) (h.frac_pos j) (hF.orthonormal j) (hF.diag j) (by omega : 1 ≤ m)).1
    have h6 : 0 ≤ entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ) := by rw [entryPower]; positivity
    rw [two_cast, abs_of_nonneg h6]
    have h7 := (abs_le.1 h2).1
    have h8 : 0 ≤ α ^ 2 * smom (α * (1 - α)) (2 * m) := by positivity
    have h9 : α ^ 2 / 2 * entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ) ≤ |M| + α ^ 2 / 2 := by
      linarith [le_abs_self M]
    have h10 : 2 / α ^ 2 * (α ^ 2 / 2 * entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ)) ≤ 2 / α ^ 2 * (|M| + α ^ 2 / 2) :=
      mul_le_mul_of_nonneg_left h9 (by positivity)
    have h11 : 2 / α ^ 2 * (α ^ 2 / 2 * entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ)) =
        entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ) := by field_simp
    have h12 : 2 / α ^ 2 * (|M| + α ^ 2 / 2) = 2 / α ^ 2 * |M| + 1 := by field_simp
    linarith
  · intro hD
    have h1 := shared_expansion h hF hE hν hw hD
    obtain ⟨K, hK⟩ := hD
    rw [two_cast] at hK
    refine bounded_of_eventually (K := 1 + |limitOptimum α m w| + |topFactor α m w| * ((α ^ 2 + 1) * K)) ?_
    filter_upwards [h1.eventually (Metric.closedBall_mem_nhds _ one_pos)] with j h2
    rw [Real.dist_eq, sub_zero] at h2
    have h4 := meanPair_bounds (α := α) (h.frac_pos j) (hF.orthonormal j) (hF.diag j) (by omega : 1 ≤ m)
    have h5 : 0 ≤ entryPower (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ) := by rw [entryPower]; positivity
    have h6 := h4.2.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hK j)) (by positivity : 0 ≤ α ^ 2 + 1))
    have h7 : |topFactor α m w * meanPairLoss (k j) (E j) α m| ≤ |topFactor α m w| * ((α ^ 2 + 1) * K) := by
      rw [abs_mul, abs_of_nonneg ((by positivity : (0 : ℝ) ≤ _).trans h4.1)]
      exact mul_le_mul_of_nonneg_left h6 (abs_nonneg _)
    have h8 := abs_add_three (sharedOptimum (k j) (E j) (ν j) m w -
      (limitOptimum α m w + topFactor α m w * meanPairLoss (k j) (E j) α m)) (limitOptimum α m w)
      (topFactor α m w * meanPairLoss (k j) (E j) α m)
    rw [show ∀ x y z : ℝ, x - (y + z) + y + z = x from fun x y z => by ring] at h8
    linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices
