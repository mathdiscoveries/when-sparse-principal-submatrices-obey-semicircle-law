/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.RareFrame
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.RareValue
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.FrameSample
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Inverse

/-!
# The example with a rare large pair

One sample rarely contains the pair, so its optimum tends to the limit constant. A sample with the pair has a residual
that no schedule can reduce, and its weight in the shared loss grows without bound.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

theorem res_one (θ : ℕ → ℝ) (i : ℕ) : res θ i 1 = 1 := by simp [res]

/-- If a sample contains two indices `u ≠ v` with `d / n + |A_uv| = 1`, their block of `E Eᵀ` has the eigenvalue one.
Then the squared residuals summed over the spectrum of the sample are at least one, for all steps. -/
theorem kept_error {n d k : ℕ} {E : Matrix (Fin n) (Fin d) ℝ} (hE : Eᵀ * E = 1) (hd : ∀ i, (E * Eᵀ) i i = (d : ℝ) / n)
    (hq : 0 < frac k n) {S : Finset (Fin n)} {u v : Fin n} (huv : u ≠ v) (hu : u ∈ S) (hv : v ∈ S)
    (h1 : (d : ℝ) / n + |frameArray E u v| = 1) (θ : ℕ → ℝ) (i : ℕ) :
    1 ≤ spectralSum (sampleMatrix k (frameArray E) S) fun y => res θ i ((d : ℝ) / n + √(frac k n) * y) ^ 2 := by
  have hr := Real.sqrt_pos.2 hq
  have hs := sampleMatrix_symm k (frameArray_symm E) S
  obtain ⟨e⟩ := exists_eig hs
  obtain ⟨x, hx1, hx2⟩ := exists_pair_vec hs (fun i => by
    rw [sampleMatrix, submatrix_apply, scaled, Matrix.smul_apply, frameArray_diag hd, smul_zero])
    (i := ⟨u, hu⟩) (l := ⟨v, hv⟩) fun h => huv (congrArg Subtype.val h)
  have h2 : √(frac k n) * |sampleMatrix k (frameArray E) S ⟨u, hu⟩ ⟨v, hv⟩| = |frameArray E u v| := by
    rw [sampleMatrix, submatrix_apply, scaled, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hr,
      mul_inv_cancel_left₀ hr.ne']
  have h3 : ∑ a, (e.u a ⬝ᵥ x) ^ 2 * (1 - ((d : ℝ) / n + √(frac k n) * e.lam a)) = 0 := by
    have a1 := e.parseval x
    have a2 := e.quad_eq x
    rw [hx1] at a1
    rw [hx2] at a2
    have a3 : ∀ a, (e.u a ⬝ᵥ x) ^ 2 * (1 - ((d : ℝ) / n + √(frac k n) * e.lam a)) =
        (1 - (d : ℝ) / n) * (e.u a ⬝ᵥ x) ^ 2 - √(frac k n) * ((e.u a ⬝ᵥ x) ^ 2 * e.lam a) := fun a => by ring
    simp only [a3]
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, a1, ← a2, h2]
    linarith
  have h4 := (sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (sq_nonneg _)
    (sub_nonneg.2 (sample_mem hE hq S e a).2)).1 h3
  obtain ⟨a, ha⟩ : ∃ a, (e.u a ⬝ᵥ x) ^ 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := e.parseval x
    rw [hx1, sum_eq_zero fun a _ => hcon a] at this
    exact zero_ne_one this
  have h5 : (d : ℝ) / n + √(frac k n) * e.lam a = 1 := by
    have := (mul_eq_zero.1 (h4 a (mem_univ a))).resolve_left ha
    linarith
  rw [e.sum]
  refine le_trans (le_of_eq ?_) (single_le_sum (fun a _ => sq_nonneg _) (mem_univ a))
  rw [h5, res_one, one_pow]

theorem rare_pair_prob (j : ℕ) (hj : 1 ≤ j) :
    incP (j + 1) (rareSize j) 2 = (j + 1) * j / ((2 * 2 ^ j + 2) * (2 * 2 ^ j + 1)) := by
  rw [incP_two, rare_size_real]; push_cast; ring

/-- **The shared loss is large.** -/
theorem rare_shared {ν : ∀ j, Measure (Fin (rareDim j) → ℝ)} (hν : ∀ j, IsWhite (ν j)) (j : ℕ) (hj : 1 ≤ j) :
    2 ^ j / (j + 1 : ℝ) ^ 2 ≤ sharedOptimum (j + 1) (rareFrame j) (ν j) 3 fun i => if i = 4 then 1 else 0 := by
  classical
  have hF := rare_isFrame
  have h := rare_isSampling
  have hkd : j + 1 ≤ rareDim j := by have := Nat.lt_two_pow_self (n := j); simp only [rareDim]; omega
  have hok := mD_ok (hF.orthonormal j) (h.one_le j) hkd (hF.lt j)
  have hq := h.frac_pos j
  rw [sharedOptimum_eq (hF.orthonormal j) (h.one_le j) hkd (hF.lt j) (hν j)]
  refine le_ciInf fun θ => ?_
  refine le_trans ?_ (hok.term_le (m := 3) (w := fun i => if i = 4 then 1 else 0) (fun i _ => by split_ifs <;> norm_num)
    (mem_Icc.2 ⟨by norm_num, le_rfl⟩ : 4 ∈ Icc 2 (3 + 1)))
  have h1 : incP (j + 1) (rareSize j) 2 / ((j + 1 : ℕ) : ℝ) ≤
      (mD (j + 1) (rareFrame j)).N fun y => res θ 4 ((mD (j + 1) (rareFrame j)).lam y) ^ 2 := by
    rw [← sampleMean_pair (h.le j) (rareU_ne j), ← sampleMean_div]
    refine sampleMean_mono fun S _ => ?_
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    split_ifs with hS
    · refine kept_error (hF.orthonormal j) (hF.diag j) hq (rareU_ne j) hS.1 hS.2 ?_ θ 4
      rw [rare_half, rare_pair]; norm_num
    · exact spectralSum_nonneg (sampleMatrix_symm _ (frameArray_symm _) S) fun _ => sq_nonneg _
  have h2 : 0 ≤ (mD (j + 1) (rareFrame j)).κ * res θ 4 0 ^ 2 := mul_nonneg hok.κ_nonneg (sq_nonneg _)
  have h3 : (mD (j + 1) (rareFrame j)).q ^ (1 - ((4 : ℕ) : ℤ)) = (((j : ℝ) + 1) / (2 * 2 ^ j + 2)) ^ (-3 : ℤ) := by
    show frac (j + 1) (rareSize j) ^ _ = _
    rw [rare_frac]; norm_num
  rw [h3, ite_eq_left rfl, one_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1.trans (le_add_of_nonneg_left h2)) (by positivity))
  rw [rare_pair_prob j hj]
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hN : (0 : ℝ) < 2 ^ j := by positivity
  push_cast
  generalize (2 : ℝ) ^ j = N at hN ⊢
  generalize (j : ℝ) = x at hj1 ⊢
  have e : ((x + 1) / (2 * N + 2)) ^ (-3 : ℤ) * ((x + 1) * x / ((2 * N + 2) * (2 * N + 1)) / (x + 1)) =
      (2 * N + 2) ^ 2 * x / ((x + 1) ^ 3 * (2 * N + 1)) := by
    rw [_root_.zpow_neg, ← _root_.inv_zpow, inv_div]
    norm_cast
    field_simp
  rw [e, div_le_div_iff₀ (by positivity) (by positivity)]
  have h4 : N * (2 * N + 1) ≤ (2 * N + 2) ^ 2 / 2 := by nlinarith
  have h5 : (x + 1) / 2 ≤ x := by linarith
  calc N * ((x + 1) ^ 3 * (2 * N + 1)) = N * (2 * N + 1) * (x + 1) ^ 3 := by ring
    _ ≤ (2 * N + 2) ^ 2 / 2 * (x + 1) ^ 3 := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = (2 * N + 2) ^ 2 * (x + 1) ^ 2 * ((x + 1) / 2) := by ring
    _ ≤ (2 * N + 2) ^ 2 * (x + 1) ^ 2 * x := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = _ := by ring

/-- The entry power of a sample is small with probability tending to one. -/
theorem rare_small {ε : ℝ} (hε : 0 < ε) : Likely (fun j => j + 1) fun j (S : Finset (Fin (rareSize j))) =>
    sampleEntryPower (j + 1) (frameArray (rareFrame j)) ((2 * 3 : ℕ) : ℝ) S ≤ ε := by
  classical
  have h := rare_isSampling
  have h1 : Likely (fun j => j + 1) fun j (S : Finset (Fin (rareSize j))) => ¬ (rareU j ∈ S ∧ rareV j ∈ S) := by
    have h2 := h.sparse.pow 2
    rw [zero_pow two_ne_zero] at h2
    refine squeeze_zero (fun j => sampleProb_nonneg _) (fun j => ?_) h2
    refine le_trans (le_of_eq ?_) (incP_two_le (h.le j) (h.n_pos j))
    rw [← sampleMean_pair (h.le j) (rareU_ne j), sampleProb]
    refine sampleMean_congr fun S _ => ?_
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq, not_not]
  refine h1.imp ?_
  have h3 : Tendsto (fun j : ℕ => 1 / ((j : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [h3.eventually_le_const hε] with j hj S hS hp
  exact (rare_power j hS hp).trans hj

theorem rare_weight : IsWeight 3 fun i => if i = 4 then 1 else 0 :=
  ⟨by norm_num, fun i _ => by split_ifs <;> norm_num, by norm_num⟩

/-- **The optimum of one sample tends to one quarter.** -/
theorem rare_sample {ν : ∀ j, Measure (Fin (rareDim j) → ℝ)} (hν : ∀ j, IsWhite (ν j)) :
    ConvergesInProb (fun j => j + 1) (fun j S =>
      sampleOptimum (j + 1) (rareFrame j) (ν j) 3 (fun i => if i = 4 then 1 else 0) S) (1 / 4) := by
  have hF := rare_isFrame
  have h := rare_isSampling
  have hE := rare_entryCondition
  have hT : Ti (fun j => j + 1) (Ze (fun j => j + 1) ((2 * 3 : ℕ) : ℝ)
      fun j => shrunk (j + 1) (frameArray (rareFrame j))) := fun η hη => ⟨1, by
    filter_upwards [(rare_small one_pos).small hη] with j hj
    refine (prob_mono fun S _ h1 => ?_).trans hj
    have h2 : 1 < Ze (fun j => j + 1) ((2 * 3 : ℕ) : ℝ) (fun j => shrunk (j + 1) (frameArray (rareFrame j))) j S := h1
    rw [← ze_eq (k := fun j => j + 1) (fun j => frameArray (rareFrame j))] at h2
    exact not_le.2 h2⟩
  have h1 := convergesInProb_iff.1 (sample_expansion h hF hE hν rare_weight hT)
  have hc := topFactor_nonneg hF.mem rare_weight
  refine convergesInProb_iff.2 fun ε hε => ?_
  set c := topFactor (1 / 2) 3 fun i => if i = 4 then (1 : ℝ) else 0 with hcd
  have hδ : 0 < ε / 2 / (c * ((1 / 2) ^ 2 + 1) + 1) := by positivity
  refine (h1 (ε / 2) (half_pos hε)).mono (rare_small hδ) (Eventually.of_forall fun j S _ a1 a2 => ?_)
  have a3 := samplePair_bounds (α := 1 / 2) (h.frac_pos j) (hF.orthonormal j) (hF.diag j) (by norm_num : 1 ≤ 3) S
  rw [limitOptimum_quarter, sub_zero] at a1
  have a4 : c * samplePairLoss (j + 1) (rareFrame j) (1 / 2) 3 S ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (a3.2.trans (mul_le_mul_of_nonneg_left a2 (by positivity))) hc).trans ?_
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have a5 := mul_nonneg hc a3.1
  have a6 := abs_le.1 a1
  rw [abs_le]; constructor <;> linarith [a6.1, a6.2]

/-- **The shared optimum tends to infinity.** -/
theorem rare_infinite {ν : ∀ j, Measure (Fin (rareDim j) → ℝ)} (hν : ∀ j, IsWhite (ν j)) :
    Tendsto (fun j => sharedOptimum (j + 1) (rareFrame j) (ν j) 3 (fun i => if i = 4 then 1 else 0)) atTop atTop := by
  have h1 : Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ 2 / 2 ^ j) atTop (𝓝 0) := by
    have h2 := ((tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)).const_mul 2
    rw [mul_zero] at h2
    refine h2.congr fun j => ?_
    simp only [Function.comp]
    push_cast; rw [pow_succ (2 : ℝ) j]; field_simp
  have h3 : Tendsto (fun j : ℕ => ((j : ℝ) + 1) ^ 2 / 2 ^ j) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h1, Eventually.of_forall fun j => by show (0 : ℝ) < _; positivity⟩
  refine tendsto_atTop_mono' _ ?_ h3.inv_tendsto_nhdsGT_zero
  filter_upwards [eventually_ge_atTop 1] with j hj
  refine le_trans (le_of_eq ?_) (rare_shared hν j hj)
  rw [Pi.inv_apply, inv_div]

end SemicircleCriterionSparseRandomPrincipalSubmatrices
