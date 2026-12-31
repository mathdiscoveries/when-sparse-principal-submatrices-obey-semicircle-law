/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Examples
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Main

/-!
# Tests of the definitions and witnesses for the hypotheses

For every definition there is a test that holds and one that fails. For every theorem of
`Challenge.lean` with hypotheses there is an example that meets all of them.

The finite tests use the matrix `swap` with entries `0, 1; 1, 0`, and the frame `pairFrame` of two equal
vectors in dimension one. The witnesses use the frames `walshFrame`: `2^(j+1)` vectors in dimension
`2^j`, built from a Hadamard matrix, with samples of size `j + 1`.
-/

@[expose] public section

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices.Sanity

open SemicircleCriterionSparseRandomPrincipalSubmatrices
open MeasureTheory Filter Topology Matrix

/-! ## Averages over the uniform `k`-subset -/

theorem frac_value : frac 1 2 = 1 / 2 := frac_one_two

theorem frac_ne_one : frac 1 2 ≠ 1 := by rw [frac_one_two]; norm_num

/-- One of the two samples of size one contains the first index. -/
theorem sampleMean_value : sampleMean 1 (fun S : Finset (Fin 2) => if 0 ∈ S then 3 else 1) = 2 := by
  rw [sampleMean_one]; norm_num

theorem sampleMean_ne : sampleMean 1 (fun S : Finset (Fin 2) => if 0 ∈ S then 3 else 1) ≠ 3 := by
  rw [sampleMean_value]; norm_num

theorem sampleProb_value : sampleProb 1 {S : Finset (Fin 2) | 0 ∈ S} = 1 / 2 := by
  rw [sampleProb, sampleMean_one]; simp

theorem sampleProb_ne_one : sampleProb 1 {S : Finset (Fin 2) | 0 ∈ S} ≠ 1 := by
  rw [sampleProb_value]; norm_num

/-! ## The sampled matrix and its spectrum -/

theorem rowEnergy_value : rowEnergy !![0, 3; 3, 0] 0 = 9 := by norm_num [rowEnergy]

theorem rowEnergy_ne : rowEnergy !![0, 3; 3, 0] 0 ≠ 3 := by rw [rowEnergy_value]; norm_num

/-- With `q = 1/2` the square of an entry is doubled. -/
theorem scaled_value : scaled 1 swap 0 1 ^ 2 = 2 := by
  rw [scaled, frac_one_two, Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num [swap]

theorem scaled_ne : scaled 1 swap 0 1 ≠ 1 := by
  intro h
  have := scaled_value
  rw [h] at this
  norm_num at this

/-- With `q = 1/2` the square of an entry is halved. -/
theorem shrunk_value : shrunk 1 swap 0 1 ^ 2 = 1 / 2 := by
  rw [shrunk, frac_one_two, Matrix.smul_apply, smul_eq_mul, mul_pow, Real.sq_sqrt (by norm_num)]
  norm_num [swap]

theorem shrunk_ne : shrunk 1 swap 0 1 ≠ 1 := by
  intro h
  have := shrunk_value
  rw [h] at this
  norm_num at this

theorem sampleMatrix_value : sampleMatrix 2 swap Finset.univ ⟨0, Finset.mem_univ 0⟩
    ⟨1, Finset.mem_univ 1⟩ = 1 := by
  rw [sampleMatrix, scaled_swap]; simp [swap]

theorem sampleMatrix_ne : sampleMatrix 2 swap Finset.univ ⟨0, Finset.mem_univ 0⟩
    ⟨1, Finset.mem_univ 1⟩ ≠ 0 := by
  rw [sampleMatrix_value]; norm_num

/-- The eigenvalues of the swap matrix are `1` and `-1`. -/
theorem spectralSum_value : spectralSum swap (fun x => x + x ^ 2) = 2 := by
  rw [spectralSum_swap]; norm_num

theorem spectralSum_ne : spectralSum swap (fun x => x + x ^ 2) ≠ 0 := by
  rw [spectralSum_value]; norm_num

/-- For a symmetric matrix the spectral sum of `|x|^p` is `tr |T|^p` with `|T| = (Tᵀ T)^(1/2)`. -/
theorem spectralSum_trace {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ}
    (hT : T.IsHermitian) (p : ℝ) : spectralSum T (fun x => |x| ^ p) =
      (cfc (fun y : ℝ => y ^ p) (cfc (fun y : ℝ => √y) (Tᵀ * T))).trace :=
  spectralSum_eq_trace_abs hT p

/-- The full sample of the swap matrix has the eigenvalues `1` and `-1`, each with mass `1/2`. -/
theorem empirical_value (f : ℝ → ℝ) :
    ∫ x, f x ∂empirical 2 swap Finset.univ = (f 1 + f (-1)) / 2 := integral_empirical_swap f

theorem empirical_ne : empirical 2 swap Finset.univ ≠ Measure.dirac 0 := by
  intro h
  have h1 := integral_empirical_swap fun x => x ^ 2
  rw [h, integral_dirac] at h1
  norm_num at h1

/-- The semicircle law is a probability measure with mean `0` and variance `s`. -/
theorem semicircle_moments {s : ℝ} (hs : 0 < s) : IsProbabilityMeasure (semicircle s) ∧
    ∀ t, ∫ x, (x - t) ^ 2 ∂semicircle s = s + t ^ 2 :=
  ⟨isProbabilityMeasure_semicircle hs, integral_sq_sub hs⟩

theorem semicircle_ne_dirac : semicircle 1 ≠ Measure.dirac 0 := by
  intro h
  have h1 := integral_sq_sub one_pos 0
  rw [h, integral_dirac] at h1
  norm_num at h1

/-! ## Powers of order `p` -/

theorem sampleMoment_value (p : ℝ) : sampleMoment 2 swap p Finset.univ = 1 := by
  rw [sampleMoment, integral_empirical_swap]; norm_num

theorem sampleMoment_ne : sampleMoment 2 swap 3 Finset.univ ≠ 0 := by
  rw [sampleMoment_value]; norm_num

theorem bulkMoment_value : bulkMoment 3 2 = 3 := bulkMoment_two (by norm_num)

theorem bulkMoment_ne : bulkMoment 3 2 ≠ 9 := by rw [bulkMoment_value]; norm_num

theorem entryPower_value (p : ℝ) (hp : p ≠ 0) : entryPower 2 swap p = 1 := by
  rw [entryPower, scaled_swap, frac_self two_ne_zero]
  norm_num [swap, Fin.sum_univ_two, Real.zero_rpow hp]

theorem entryPower_ne : entryPower 2 swap 3 ≠ 2 := by
  rw [entryPower_value 3 (by norm_num)]; norm_num

theorem spectralPower_value (p : ℝ) : spectralPower 2 swap p = 1 := by
  rw [spectralPower, shrunk_swap, spectralSum_swap]; norm_num

theorem spectralPower_ne : spectralPower 2 swap 3 ≠ 0 := by rw [spectralPower_value]; norm_num

theorem sampleEntryPower_value (p : ℝ) (hp : p ≠ 0) :
    sampleEntryPower 2 swap p Finset.univ = 1 ∧ sampleEntryPower 2 swap p {0} = 0 := by
  constructor <;> rw [sampleEntryPower, scaled_swap] <;>
    norm_num [swap, Fin.sum_univ_two, Real.zero_rpow hp]

theorem sampleEntryPower_ne : sampleEntryPower 2 swap 3 Finset.univ ≠ 0 := by
  rw [(sampleEntryPower_value 3 (by norm_num)).1]; norm_num

/-- The one unordered pair has `2 t |C|^p / k = t`. -/
theorem jumpExponent_value (p t : ℝ) : jumpExponent 2 swap p t = 1 - Real.exp (-t) := by
  rw [jumpExponent, scaled_swap, frac_self two_ne_zero]
  norm_num [swap, Fin.sum_univ_two]
  ring_nf

theorem jumpExponent_ne : jumpExponent 2 swap 3 1 ≠ 0 := by
  rw [jumpExponent_value]
  exact (sub_pos.2 (Real.exp_lt_one_iff.2 (by norm_num))).ne'

theorem truncatedMass_value (p : ℝ) : truncatedMass 2 swap p = 1 / 2 := by
  rw [truncatedMass, scaled_swap, frac_self two_ne_zero]
  norm_num [swap, Fin.sum_univ_two]

/-- With large entries each pair counts at most `1`. -/
theorem truncatedMass_large : truncatedMass 2 (3 • swap) 2 = 1 := by
  rw [truncatedMass, scaled_self two_ne_zero, frac_self two_ne_zero]
  norm_num [swap, Fin.sum_univ_two]

theorem truncatedMass_ne : truncatedMass 2 swap 3 ≠ 1 := by rw [truncatedMass_value]; norm_num

/-! ## Sequences of matrices -/

theorem isSampling_walsh : IsSampling walshSize (fun j => j + 1) := walsh_isSampling

theorem not_isSampling_const : ¬ IsSampling (fun _ => 1) (fun _ => 1) := fun h => by
  obtain ⟨j, hj⟩ := (h.size.eventually_ge_atTop 2).exists
  omega

theorem isArray_walsh :
    IsArray walshSize (fun j => frameArray (walshFrame j)) (1 / 2 * (1 - 1 / 2)) :=
  walsh_isFrame.isArray

/-- The diagonal has to be zero. -/
theorem not_isArray_one : ¬ IsArray (fun _ => 2) (fun _ => 1) 1 := fun h => by
  have := h.diag 0 0
  simp at this

theorem rowCondition_walsh :
    RowCondition walshSize (fun j => frameArray (walshFrame j)) (1 / 2 * (1 - 1 / 2)) :=
  walsh_isFrame.rowCondition

theorem not_rowCondition_swap : ¬ RowCondition (fun _ => 2) (fun _ => swap) 2 := fun h => by
  have h1 := tendsto_nhds_unique h tendsto_const_nhds
  norm_num [rowEnergy, swap, Fin.sum_univ_two] at h1

theorem entryCondition_walsh :
    EntryCondition walshSize (fun j => j + 1) (fun j => frameArray (walshFrame j)) :=
  walsh_entryCondition

theorem not_entryCondition_swap :
    ¬ EntryCondition (fun _ => 2) (fun _ => 2) (fun _ => swap) := fun h => by
  have h1 := tendsto_nhds_unique (h (1 / 2) (by norm_num)) tendsto_const_nhds
  norm_num [swap, Fin.sum_univ_two, frac_self] at h1

theorem spectralCondition_walsh :
    SpectralCondition walshSize (fun j => j + 1) (fun j => frameArray (walshFrame j)) :=
  walsh_isFrame.spectralCondition walsh_isSampling

theorem not_spectralCondition_swap :
    ¬ SpectralCondition (fun _ => 2) (fun _ => 2) (fun _ => swap) := fun h => by
  have h1 := tendsto_nhds_unique (h (1 / 2) (by norm_num)) tendsto_const_nhds
  norm_num [spectralSum_swap, frac_self] at h1

theorem rowsBounded_walsh : RowsBounded walshSize (fun j => frameArray (walshFrame j)) :=
  walsh_isFrame.rowsBounded

theorem not_rowsBounded_smul : ¬ RowsBounded (fun _ => 2) (fun j => (j : ℝ) • swap) := by
  rintro ⟨K, hK⟩
  obtain ⟨j, hj⟩ := exists_nat_gt (max K 1)
  have h1 := hK j 0
  have h2 : rowEnergy ((j : ℝ) • swap) 0 = (j : ℝ) ^ 2 := by
    simp [rowEnergy, swap, Fin.sum_univ_two]
  rw [h2] at h1
  have h3 := (le_max_left K 1).trans_lt hj
  have h4 := (le_max_right K 1).trans_lt hj
  nlinarith

theorem isBoundedSeq_alternating : IsBoundedSeq (fun j => (-1) ^ j) := ⟨1, fun j => by simp⟩

theorem not_isBoundedSeq_id : ¬ IsBoundedSeq (fun j => (j : ℝ)) := by
  rintro ⟨K, hK⟩
  obtain ⟨j, hj⟩ := exists_nat_gt K
  exact (hj.trans_le ((le_abs_self _).trans (hK j))).false

/-- Here all `j + 1` indices are sampled, so `|S| / (j + 1) = 1`. -/
theorem convergesInProb_const : ConvergesInProb (n := fun j => j + 1) (fun j => j + 1)
    (fun j S => (S.card : ℝ) / ((j + 1 : ℕ) : ℝ)) 1 := by
  intro ε hε
  refine tendsto_const_nhds.congr fun j => ?_
  rw [sampleProb_full, Set.indicator_of_notMem]
  have : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [Set.mem_ofPred_eq, not_lt, Finset.card_univ, Fintype.card_fin, div_self this, sub_self,
    abs_zero]
  exact hε.le

theorem not_convergesInProb : ¬ ConvergesInProb (n := fun _ => 1) (fun _ => 1) (fun _ _ => 1) 0 :=
  fun h => by
    have h1 := tendsto_nhds_unique (h (1 / 2) (by norm_num)) tendsto_const_nhds
    rw [sampleProb_full, Set.indicator_of_mem (by norm_num [Set.mem_ofPred_eq])] at h1
    simp at h1

theorem isTight_walsh : IsTight (fun j => j + 1) (fun j S =>
    sampleEntryPower (j + 1) (frameArray (walshFrame j)) 4 S) := walsh_isTight (by norm_num)

theorem not_isTight_id : ¬ IsTight (n := fun _ => 1) (fun _ => 1) (fun j _ => (j : ℝ)) := fun h => by
  have h1 : ∀ R : ℝ, limsup (fun j : ℕ => sampleProb (n := 1) 1 {_S | R < (j : ℝ)}) atTop = 1 := by
    intro R
    refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop R] with j hj
    rw [sampleProb_full, Set.indicator_of_mem (by simpa using hj)]; rfl
  have h2 : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop (𝓝 0) := h.congr h1
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h2)

/-- Diagonal matrices with the quantiles of `σ_1` on the diagonal, sampled in full. -/
theorem weakLimit_quantile : WeakLimit (fun j => j + 1) (fun j => j + 1) quantileArray 1 :=
  SemicircleCriterionSparseRandomPrincipalSubmatrices.weakLimit_quantile

/-- A single eigenvalue `0` is not semicircular. -/
theorem not_weakLimit_zero : ¬ WeakLimit (fun _ => 1) (fun _ => 1) (fun _ => 0) 1 := fun h => by
  have h0 := integral_bump_pos
  have h1 := tendsto_nhds_unique (h bump _ (half_pos h0)) tendsto_const_nhds
  have h2 : bump 0 = 0 := by simp [bump]
  rw [sampleProb_full, Set.indicator_of_mem] at h1
  · simp at h1
  · rw [Set.mem_ofPred_eq, empirical_zero, integral_dirac, h2, zero_sub, abs_neg, abs_of_pos h0]
    linarith

theorem smallJumps_swap : SmallJumps (fun _ => 2) (fun _ => 2) (fun _ => swap) 4 := by
  simp only [SmallJumps, jumpExponent_value, limsup_const]
  have h1 : Tendsto (fun t : ℝ => ENNReal.ofReal (1 - Real.exp (-t))) (𝓝 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => ENNReal.ofReal (1 - Real.exp (-t)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using this.tendsto 0
  exact h1.mono_left nhdsWithin_le_nhds

/-- Entries that grow without bound violate the condition. -/
theorem not_smallJumps_smul :
    ¬ SmallJumps (fun _ => 2) (fun _ => 2) (fun j => (j : ℝ) • swap) 2 := fun h => by
  have h1 : ∀ (j : ℕ) (t : ℝ), jumpExponent 2 ((j : ℝ) • swap) 2 t =
      1 - Real.exp (-(t * (j : ℝ) ^ 2)) := fun j t => by
    rw [jumpExponent, scaled_self two_ne_zero, frac_self two_ne_zero]
    norm_num [swap, Fin.sum_univ_two]
    ring_nf
  have h2 : ∀ t : ℝ, 0 < t →
      limsup (fun j : ℕ => ENNReal.ofReal (jumpExponent 2 ((j : ℝ) • swap) 2 t)) atTop = 1 := by
    intro t ht
    refine Tendsto.limsup_eq ?_
    simp only [h1]
    have h3 : Tendsto (fun j : ℕ => t * (j : ℝ) ^ 2) atTop atTop :=
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop ht
    have h4 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h3).const_sub 1
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp h4
  have h5 : Tendsto (fun _ : ℝ => (1 : ENNReal)) (𝓝[>] 0) (𝓝 0) := by
    refine Tendsto.congr' ?_ h
    filter_upwards [self_mem_nhdsWithin] with t ht using h2 t ht
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h5)

/-! ## Erased frames -/

theorem isFrame_walsh : IsFrame walshSize (fun j => 2 ^ j) walshFrame (1 / 2) := walsh_isFrame

theorem not_isFrame_zero : ¬ IsFrame (fun _ => 2) (fun _ => 1) (fun _ => 0) (1 / 2) := fun h => by
  have := congrFun (congrFun (h.orthonormal 0) 0) 0
  simp at this

theorem frameArray_value : frameArray pairFrame = (1 / 2 : ℝ) • swap := frameArray_pair

theorem frameArray_ne : frameArray pairFrame ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 1
  rw [frameArray_pair] at this
  norm_num [swap] at this

theorem isWhite_gauss (d : ℕ) :
    IsWhite (Measure.pi fun _ : Fin d => ProbabilityTheory.gaussianReal 0 1) := isWhite_gaussian d

theorem not_isWhite_dirac : ¬ IsWhite (Measure.dirac (0 : Fin 1 → ℝ)) := fun h => by
  have := h.cov 0 0
  rw [integral_dirac] at this
  norm_num at this

theorem mask_value : mask {0} = !![0, 0; 0, 1] := by
  ext i l; fin_cases i <;> fin_cases l <;> simp [mask]

theorem mask_ne_one : mask ({0} : Finset (Fin 2)) ≠ 1 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [mask] at this

/-- With one of two coordinates erased and unit steps, each step halves the error. -/
theorem recovery_value : recovery pairFrame {0} 1 (fun _ => 4) 1 0 = 2 ∧
    recovery pairFrame {0} 1 (fun _ => 4) 2 0 = 3 := by
  have h1 := recovery_pair {0} 1 (fun _ => 4) 1
  have h2 := recovery_pair {0} 1 (fun _ => 4) 2
  rw [kept_zero] at h1 h2
  norm_num [Finset.prod_range_succ] at h1 h2
  constructor <;> linarith

theorem recovery_ne : recovery pairFrame {0} 1 (fun _ => 4) 1 0 ≠ 4 := by
  rw [recovery_value.1]; norm_num

theorem exitError_value : exitError pairFrame gauss {0} 1 2 = 1 / 16 := by
  rw [exitError_pair, kept_zero]; norm_num [Finset.prod_range_succ]

theorem exitError_ne : exitError pairFrame gauss {0} 1 2 ≠ 0 := by rw [exitError_value]; norm_num

/-- Here `k = 1` and `q = 1/2`, and the paid exit has the factor `1/q = 2`. -/
theorem sampleLoss_value : sampleLoss 1 pairFrame gauss 1 1 {0} 1 = 1 / 8 := by
  rw [sampleLoss_pair, kept_zero, frac_one_two]; norm_num

theorem sampleLoss_ne : sampleLoss 1 pairFrame gauss 1 1 {0} 1 ≠ 0 := by
  rw [sampleLoss_value]; norm_num

theorem sharedLoss_value : sharedLoss 1 pairFrame gauss 1 1 1 = 1 / 8 := by
  rw [sharedLoss_pair, sampleMean_one, kept_zero, kept_one, frac_one_two]; norm_num

theorem sharedLoss_ne : sharedLoss 1 pairFrame gauss 1 1 1 ≠ 0 := by
  rw [sharedLoss_value]; norm_num

/-- With one coordinate left, the step `2` recovers the input exactly. -/
theorem sampleOptimum_value : sampleOptimum 1 pairFrame gauss 1 1 {0} = 0 := by
  have h0 : ∀ θ, 0 ≤ sampleLoss 1 pairFrame gauss 1 1 {0} θ := fun θ => by
    rw [sampleLoss_pair, frac_one_two]; positivity
  refine le_antisymm ((ciInf_le ⟨0, ?_⟩ (fun _ => 2)).trans_eq ?_) (le_ciInf h0)
  · rintro _ ⟨θ, rfl⟩; exact h0 θ
  · rw [sampleLoss_pair, kept_zero]; norm_num

/-- With both coordinates erased, no step helps. -/
theorem sampleOptimum_all : sampleOptimum 2 pairFrame gauss 1 1 Finset.univ = 1 / 2 := by
  have h : ∀ θ, sampleLoss 2 pairFrame gauss 1 1 Finset.univ θ = 1 / 2 := fun θ => by
    rw [sampleLoss_pair, kept_univ, frac_self two_ne_zero]; norm_num
  rw [sampleOptimum]
  simp only [h, ciInf_const]

theorem sampleOptimum_ne : sampleOptimum 2 pairFrame gauss 1 1 Finset.univ ≠ 0 := by
  rw [sampleOptimum_all]; norm_num

theorem sharedOptimum_value : sharedOptimum 1 pairFrame gauss 1 1 = 0 := by
  have h0 : ∀ θ, 0 ≤ sharedLoss 1 pairFrame gauss 1 1 θ := fun θ => by
    rw [sharedLoss_pair, sampleMean_one, frac_one_two]; positivity
  refine le_antisymm ((ciInf_le ⟨0, ?_⟩ (fun _ => 2)).trans_eq ?_) (le_ciInf h0)
  · rintro _ ⟨θ, rfl⟩; exact h0 θ
  · rw [sharedLoss_pair, sampleMean_one, kept_zero, kept_one]; norm_num

theorem sharedOptimum_all : sharedOptimum 2 pairFrame gauss 1 1 = 1 / 2 := by
  have h : ∀ θ, sharedLoss 2 pairFrame gauss 1 1 θ = 1 / 2 := fun θ => by
    rw [sharedLoss_pair, sampleMean_full, kept_univ, frac_self two_ne_zero]; norm_num
  rw [sharedOptimum]
  simp only [h, ciInf_const]

theorem sharedOptimum_ne : sharedOptimum 2 pairFrame gauss 1 1 ≠ 0 := by
  rw [sharedOptimum_all]; norm_num

theorem rootProduct_value : rootProduct (fun b => b) 2 5 = 12 := by
  norm_num [rootProduct, show Finset.Icc 1 2 = {1, 2} by decide]

theorem rootProduct_ne : rootProduct (fun b => b) 2 5 ≠ 20 := by rw [rootProduct_value]; norm_num

/-- For `m = 1`, `α = 1/2` and `w_2 = 1` the loss is the second moment of `y - t_1` under `σ_{1/4}`. -/
theorem limitLoss_value (t : ℕ → ℝ) : limitLoss (1 / 2) 1 1 t = 1 / 4 + t 1 ^ 2 := by
  rw [limitLoss]
  simp only [Finset.Icc_self, Finset.sum_singleton, rootProduct, Finset.prod_singleton, Pi.one_apply]
  rw [integral_sq_sub (by norm_num)]
  norm_num

theorem limitLoss_ne : limitLoss (1 / 2) 1 1 1 ≠ 1 / 4 := by rw [limitLoss_value]; norm_num

theorem limitOptimum_value : limitOptimum (1 / 2) 1 1 = 1 / 4 := by
  have h0 : ∀ t, 1 / 4 ≤ limitLoss (1 / 2) 1 1 t := fun t => by
    rw [limitLoss_value]; linarith [sq_nonneg (t 1)]
  refine le_antisymm ((ciInf_le ⟨1 / 4, ?_⟩ 0).trans_eq ?_) (le_ciInf h0)
  · rintro _ ⟨t, rfl⟩; exact h0 t
  · rw [limitLoss_value]; norm_num

theorem limitOptimum_ne : limitOptimum (1 / 2) 1 1 ≠ 0 := by rw [limitOptimum_value]; norm_num

/-- `C² = 1/2`, `P = 1/2` and `α = 1/2`. -/
theorem pairLoss_value : pairLoss 1 pairFrame (1 / 2) 1 0 1 = 1 / 4 := pairLoss_pair.1

theorem pairLoss_ne : pairLoss 1 pairFrame (1 / 2) 1 0 1 ≠ 1 / 8 := by
  rw [pairLoss_value]; norm_num

theorem meanPairLoss_value : meanPairLoss 1 pairFrame (1 / 2) 1 = 1 / 8 := by
  rw [meanPairLoss, frac_one_two]
  norm_num [Fin.sum_univ_two, pairLoss_pair.1, pairLoss_pair.2]

theorem meanPairLoss_ne : meanPairLoss 1 pairFrame (1 / 2) 1 ≠ 0 := by
  rw [meanPairLoss_value]; norm_num

theorem samplePairLoss_value : samplePairLoss 1 pairFrame (1 / 2) 1 Finset.univ = 1 / 2 ∧
    samplePairLoss 1 pairFrame (1 / 2) 1 {0} = 0 := by
  constructor
  · norm_num [samplePairLoss, Fin.sum_univ_two, pairLoss_pair.1, pairLoss_pair.2]
  · simp [samplePairLoss]

theorem samplePairLoss_ne : samplePairLoss 1 pairFrame (1 / 2) 1 Finset.univ ≠ 0 := by
  rw [samplePairLoss_value.1]; norm_num

theorem isWeight_one : IsWeight 2 1 := ⟨le_rfl, fun _ _ => zero_le_one, one_pos⟩

/-- The last weight has to be positive. -/
theorem not_isWeight_zero : ¬ IsWeight 2 0 := fun h => lt_irrefl _ h.pos

theorem topFactor_value : topFactor (1 / 2) 2 3 = 48 := by norm_num [topFactor]

theorem topFactor_ne : topFactor (1 / 2) 2 3 ≠ 3 := by rw [topFactor_value]; norm_num

/-! ## Witnesses for the hypotheses -/

theorem semicircle_criterion_nonvacuous : ∃ (n k : ℕ → ℕ) (_ : IsSampling n k)
    (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) (_ : IsArray n A s), True :=
  ⟨_, _, walsh_isSampling, _, _, walsh_isFrame.isArray, trivial⟩

theorem moment_criterion_nonvacuous : ∃ (n k : ℕ → ℕ) (_ : IsSampling n k)
    (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) (_ : IsArray n A s) (p : ℝ) (_ : 2 < p),
    True :=
  ⟨_, _, walsh_isSampling, _, _, walsh_isFrame.isArray, 3, by norm_num, trivial⟩

theorem moment_decomposition_nonvacuous : ∃ (n k : ℕ → ℕ) (_ : IsSampling n k)
    (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) (_ : IsArray n A s)
    (_ : RowCondition n A s) (_ : EntryCondition n k A) (_ : SpectralCondition n k A)
    (_ : RowsBounded n A) (p : ℝ) (_ : 2 < p), True :=
  ⟨_, _, walsh_isSampling, _, _, walsh_isFrame.isArray, walsh_isFrame.rowCondition,
    walsh_entryCondition, walsh_isFrame.spectralCondition walsh_isSampling,
    walsh_isFrame.rowsBounded, 3, by norm_num, trivial⟩

theorem moment_laplace_nonvacuous : ∃ (n k : ℕ → ℕ) (_ : IsSampling n k)
    (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) (_ : IsArray n A s)
    (_ : RowCondition n A s) (_ : EntryCondition n k A) (_ : SpectralCondition n k A)
    (_ : RowsBounded n A) (p : ℝ) (_ : 2 < p) (t : ℝ) (_ : 0 < t), True :=
  ⟨_, _, walsh_isSampling, _, _, walsh_isFrame.isArray, walsh_isFrame.rowCondition,
    walsh_entryCondition, walsh_isFrame.spectralCondition walsh_isSampling,
    walsh_isFrame.rowsBounded, 3, by norm_num, 1, one_pos, trivial⟩

theorem moment_in_probability_nonvacuous : ∃ (n k : ℕ → ℕ) (_ : IsSampling n k)
    (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) (_ : IsArray n A s)
    (_ : RowCondition n A s) (_ : EntryCondition n k A) (_ : SpectralCondition n k A)
    (_ : RowsBounded n A) (p : ℝ) (_ : 2 < p), True := moment_decomposition_nonvacuous

theorem optima_attained_nonvacuous : ∃ (n d : ℕ) (_ : ℕ) (E : Matrix (Fin n) (Fin d) ℝ)
    (_ : Eᵀ * E = 1) (ν : Measure (Fin d → ℝ)) (_ : IsWhite ν) (m : ℕ) (w : ℕ → ℝ)
    (_ : ∀ i ∈ Finset.Icc 2 (m + 1), 0 ≤ w i), True :=
  ⟨_, _, 1, walshFrame 1, walshFrame_gram 1, _, isWhite_gaussian _, 2, 1, fun _ _ => zero_le_one,
    trivial⟩

theorem limitOptimum_attained_nonvacuous : ∃ (α : ℝ) (_ : α ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) (w : ℕ → ℝ)
    (_ : IsWeight m w), True := ⟨1 / 2, by norm_num, 2, 1, isWeight_one, trivial⟩

theorem sharedOptimum_bounded_iff_nonvacuous : ∃ (n k d : ℕ → ℕ) (_ : IsSampling n k)
    (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ) (_ : IsFrame n d E α)
    (ν : ∀ j, Measure (Fin (d j) → ℝ)) (_ : ∀ j, IsWhite (ν j)) (m : ℕ) (w : ℕ → ℝ)
    (_ : IsWeight m w) (_ : EntryCondition n k fun j => frameArray (E j)), True :=
  ⟨_, _, _, walsh_isSampling, _, _, walsh_isFrame, _, fun j => isWhite_gaussian (2 ^ j), 2, 1,
    isWeight_one, walsh_entryCondition, trivial⟩

theorem walsh_bounded : IsBoundedSeq fun j =>
    entryPower (j + 1) (frameArray (walshFrame j)) (2 * (2 : ℕ)) :=
  ⟨1, walsh_entryPower (by norm_num)⟩

theorem sharedOptimum_expansion_nonvacuous : ∃ (n k d : ℕ → ℕ) (_ : IsSampling n k)
    (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ) (_ : IsFrame n d E α)
    (ν : ∀ j, Measure (Fin (d j) → ℝ)) (_ : ∀ j, IsWhite (ν j)) (m : ℕ) (w : ℕ → ℝ)
    (_ : IsWeight m w) (_ : EntryCondition n k fun j => frameArray (E j))
    (_ : IsBoundedSeq fun j => entryPower (k j) (frameArray (E j)) (2 * m)), True :=
  ⟨_, _, _, walsh_isSampling, _, _, walsh_isFrame, _, fun j => isWhite_gaussian (2 ^ j), 2, 1,
    isWeight_one, walsh_entryCondition, walsh_bounded, trivial⟩

theorem sampleOptimum_expansion_nonvacuous : ∃ (n k d : ℕ → ℕ) (_ : IsSampling n k)
    (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ) (_ : IsFrame n d E α)
    (ν : ∀ j, Measure (Fin (d j) → ℝ)) (_ : ∀ j, IsWhite (ν j)) (m : ℕ) (w : ℕ → ℝ)
    (_ : IsWeight m w) (_ : EntryCondition n k fun j => frameArray (E j))
    (_ : IsBoundedSeq fun j => entryPower (k j) (frameArray (E j)) (2 * m)) (ε : ℝ) (_ : 0 < ε),
    True :=
  ⟨_, _, _, walsh_isSampling, _, _, walsh_isFrame, _, fun j => isWhite_gaussian (2 ^ j), 2, 1,
    isWeight_one, walsh_entryCondition, walsh_bounded, 1, one_pos, trivial⟩

theorem tightness_criterion_nonvacuous : ∃ (n k d : ℕ → ℕ) (_ : IsSampling n k)
    (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ) (_ : IsFrame n d E α)
    (ν : ∀ j, Measure (Fin (d j) → ℝ)) (_ : ∀ j, IsWhite (ν j)) (m : ℕ) (w : ℕ → ℝ)
    (_ : IsWeight m w) (_ : EntryCondition n k fun j => frameArray (E j)), True :=
  sharedOptimum_bounded_iff_nonvacuous

theorem sampleOptimum_expansion_of_tight_nonvacuous : ∃ (n k d : ℕ → ℕ) (_ : IsSampling n k)
    (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ) (_ : IsFrame n d E α)
    (ν : ∀ j, Measure (Fin (d j) → ℝ)) (_ : ∀ j, IsWhite (ν j)) (m : ℕ) (w : ℕ → ℝ)
    (_ : IsWeight m w) (_ : EntryCondition n k fun j => frameArray (E j))
    (_ : IsTight k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S) ∨
      IsTight k (fun j S => sampleEntryPower (k j) (frameArray (E j)) (2 * m) S) ∨
      SmallJumps n k (fun j => frameArray (E j)) (2 * m)) (ε : ℝ) (_ : 0 < ε), True :=
  ⟨_, _, _, walsh_isSampling, _, _, walsh_isFrame, _, fun j => isWhite_gaussian (2 ^ j), 2, 1,
    isWeight_one, walsh_entryCondition, Or.inr (Or.inl (walsh_isTight (by norm_num))),
    1, one_pos, trivial⟩

theorem sparse_restrictions_and_erased_frames_nonvacuous : ∃ (n k : ℕ → ℕ) (_ : IsSampling n k),
    True := ⟨_, _, walsh_isSampling, trivial⟩

end SemicircleCriterionSparseRandomPrincipalSubmatrices.Sanity
