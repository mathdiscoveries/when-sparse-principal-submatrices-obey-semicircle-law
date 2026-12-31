/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Walsh
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Examples
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Tight
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Close

/-!
# Frames with one large pair

The frame is the direct sum of the block frame from `Walsh.lean` and the frame of two equal vectors from `Examples.lean`. The entries of the
block are small and the pair is rarely sampled.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

/-- The number of vectors. -/
def rareSize (j : ℕ) : ℕ := walshSize j + 2

/-- The dimension. -/
def rareDim (j : ℕ) : ℕ := 2 ^ j + 1

/-- The part and the place of an index. -/
def rareRow (j : ℕ) : Fin (rareSize j) ≃ Fin (walshSize j) ⊕ Fin 2 := finSumFinEquiv.symm

/-- The part and the place of a coordinate. -/
def rareCol (j : ℕ) : Fin (rareDim j) ≃ Fin (2 ^ j) ⊕ Fin 1 := finSumFinEquiv.symm

/-- The frame. -/
def rareFrame (j : ℕ) : Matrix (Fin (rareSize j)) (Fin (rareDim j)) ℝ :=
  Matrix.of fun i l => fromBlocks (walshFrame j) 0 0 pairFrame (rareRow j i) (rareCol j l)

theorem pairFrame_gram : pairFrameᵀ * pairFrame = 1 := by
  ext i l
  rw [Matrix.mul_apply, Fin.sum_univ_two, transpose_apply, transpose_apply, pairFrame_apply, pairFrame_apply,
    pairFrame_apply, pairFrame_apply, two_inv, Subsingleton.elim i l, Matrix.one_apply_eq]
  norm_num

theorem rareFrame_proj (j : ℕ) (i l : Fin (rareSize j)) : (rareFrame j * (rareFrame j)ᵀ) i l =
    fromBlocks (walshFrame j * (walshFrame j)ᵀ) 0 0 (pairFrame * pairFrameᵀ) (rareRow j i) (rareRow j l) := by
  have h1 : fromBlocks (walshFrame j) 0 0 pairFrame * (fromBlocks (walshFrame j) 0 0 pairFrame)ᵀ =
      fromBlocks (walshFrame j * (walshFrame j)ᵀ) 0 0 (pairFrame * pairFrameᵀ) := by
    rw [fromBlocks_transpose, fromBlocks_multiply]; simp
  rw [← h1]
  simp only [Matrix.mul_apply, transpose_apply, rareFrame, Matrix.of_apply]
  exact Equiv.sum_comp (rareCol j) fun a => fromBlocks (walshFrame j) 0 0 pairFrame (rareRow j i) a *
    fromBlocks (walshFrame j) 0 0 pairFrame (rareRow j l) a

theorem rareFrame_gram (j : ℕ) : (rareFrame j)ᵀ * rareFrame j = 1 := by
  have h1 : (fromBlocks (walshFrame j) 0 0 pairFrame)ᵀ * fromBlocks (walshFrame j) 0 0 pairFrame = 1 := by
    rw [fromBlocks_transpose, fromBlocks_multiply, walshFrame_gram, pairFrame_gram]; simp
  ext i l
  have h2 := congrFun (congrFun h1 (rareCol j i)) (rareCol j l)
  rw [Matrix.one_apply] at h2 ⊢
  simp only [EmbeddingLike.apply_eq_iff_eq] at h2
  rw [← h2]
  simp only [Matrix.mul_apply, transpose_apply, rareFrame, Matrix.of_apply]
  exact Equiv.sum_comp (rareRow j) fun a => fromBlocks (walshFrame j) 0 0 pairFrame a (rareCol j i) *
    fromBlocks (walshFrame j) 0 0 pairFrame a (rareCol j l)

theorem rare_size_real (j : ℕ) : (rareSize j : ℝ) = 2 * 2 ^ j + 2 := by
  rw [rareSize, walshSize]; push_cast; ring

theorem rare_half (j : ℕ) : (rareDim j : ℝ) / rareSize j = 1 / 2 := by
  have : (0 : ℝ) < 2 ^ j := by positivity
  rw [rare_size_real, rareDim]; push_cast; field_simp

theorem rare_isFrame : IsFrame rareSize rareDim rareFrame (1 / 2) where
  one_le j := Nat.le_add_left 1 _
  lt j := by have : 0 < 2 ^ j := by positivity
             simp only [rareSize, rareDim, walshSize]; omega
  orthonormal := rareFrame_gram
  diag j i := by
    rw [rare_half, rareFrame_proj]
    rcases rareRow j i with a | a
    · rw [fromBlocks_apply₁₁, walsh_isFrame.diag, half_eq]
    · rw [fromBlocks_apply₂₂, proj_pair]
  ratio := by simp only [rare_half]; exact tendsto_const_nhds
  mem := by norm_num

/-- The first index of the pair. -/
def rareU (j : ℕ) : Fin (rareSize j) := (rareRow j).symm (Sum.inr 0)

/-- The second index of the pair. -/
def rareV (j : ℕ) : Fin (rareSize j) := (rareRow j).symm (Sum.inr 1)

theorem rareU_ne (j : ℕ) : rareU j ≠ rareV j := fun h => by
  have := (rareRow j).symm.injective h
  simp at this

theorem rare_pair (j : ℕ) : frameArray (rareFrame j) (rareU j) (rareV j) = 1 / 2 := by
  have h := rareU_ne j
  rw [frameArray, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, sub_zero, rareFrame_proj,
    rareU, rareV, Equiv.apply_symm_apply, Equiv.apply_symm_apply, fromBlocks_apply₂₂, proj_pair]

/-- An entry is small unless its indices are the two of the pair. -/
theorem rare_entry (j : ℕ) (i l : Fin (rareSize j)) :
    frameArray (rareFrame j) i l ^ 2 ≤ 1 / (4 * 2 ^ j) ∨
      ((i = rareU j ∧ l = rareV j) ∨ (i = rareV j ∧ l = rareU j)) ∧ frameArray (rareFrame j) i l ^ 2 = 1 / 4 := by
  have h0 : (0 : ℝ) ≤ 1 / (4 * 2 ^ j) := by positivity
  by_cases hil : i = l
  · subst hil; rw [frameArray_diag (rare_isFrame.diag j)]; left; rwa [zero_pow two_ne_zero]
  have h2 : frameArray (rareFrame j) i l = (rareFrame j * (rareFrame j)ᵀ) i l := by simp [frameArray, hil]
  obtain ⟨a, rfl⟩ := (rareRow j).symm.surjective i
  obtain ⟨b, rfl⟩ := (rareRow j).symm.surjective l
  rw [h2, rareFrame_proj, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rcases a with a | a <;> rcases b with b | b
  · left
    have hab : a ≠ b := fun h => hil (by rw [h])
    have h3 : frameArray (walshFrame j) a b = (walshFrame j * (walshFrame j)ᵀ) a b := by simp [frameArray, hab]
    rw [fromBlocks_apply₁₁, ← h3]; exact walsh_entry j a b
  · left; rw [fromBlocks_apply₁₂, Matrix.zero_apply, zero_pow two_ne_zero]; exact h0
  · left; rw [fromBlocks_apply₂₁, Matrix.zero_apply, zero_pow two_ne_zero]; exact h0
  · right
    have hab : a ≠ b := fun h => hil (by rw [h])
    refine ⟨?_, by rw [fromBlocks_apply₂₂, proj_pair]; norm_num⟩
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · exact absurd rfl hab

theorem rare_frac (j : ℕ) : frac (j + 1) (rareSize j) = (j + 1) / (2 * 2 ^ j + 2) := by
  rw [frac, rare_size_real]; push_cast; ring

theorem rare_frac_ge (j : ℕ) : (j + 1) / (4 * 2 ^ j) ≤ frac (j + 1) (rareSize j) := by
  rw [rare_frac]
  have : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem rare_isSampling : IsSampling rareSize (fun j => j + 1) where
  one_le j := Nat.le_add_left 1 j
  le j := by have := walsh_isSampling.le j; simp only [rareSize]; omega
  size := tendsto_add_atTop_nat 1
  sparse := by
    refine squeeze_zero (fun j => by rw [rare_frac]; positivity) (fun j => ?_) walsh_isSampling.sparse
    rw [rare_frac, walsh_frac]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)

theorem rare_entryCondition : EntryCondition rareSize (fun j => j + 1) (fun j => frameArray (rareFrame j)) := by
  intro ε hε
  have h1 : Tendsto (fun j : ℕ => (1 / 2 : ℝ) / rareSize j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono rare_isSampling.le rare_isSampling.size))
  have h2 : Tendsto (fun j : ℕ => ε ^ 2 * ((j : ℝ) + 1)) atTop atTop :=
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  refine squeeze_zero' (Eventually.of_forall fun j => div_nonneg (sum_nonneg fun i _ => sum_nonneg fun l _ => by
    split_ifs <;> positivity) (Nat.cast_nonneg _)) ?_ h1
  filter_upwards [h2.eventually_ge_atTop 1] with j hj
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h3 : ∀ i l : Fin (rareSize j), (if ε * √(frac (j + 1) (rareSize j)) < |frameArray (rareFrame j) i l| then
      frameArray (rareFrame j) i l ^ 2 else 0) ≤
      (if i = rareU j then if l = rareV j then 1 / 4 else 0 else 0) + if i = rareV j then if l = rareU j then 1 / 4 else 0 else 0 := by
    intro i l
    have h0 : (0 : ℝ) ≤ (if i = rareU j then if l = rareV j then 1 / 4 else 0 else 0) := by split_ifs <;> norm_num
    have h0' : (0 : ℝ) ≤ (if i = rareV j then if l = rareU j then 1 / 4 else 0 else 0) := by split_ifs <;> norm_num
    by_cases h4 : ε * √(frac (j + 1) (rareSize j)) < |frameArray (rareFrame j) i l|
    · rw [ite_eq_left h4]
      rcases rare_entry j i l with h5 | ⟨h5, h6⟩
      · exfalso
        have h7 := pow_lt_pow_left₀ h4 (by positivity) two_ne_zero
        rw [sq_abs, mul_pow, Real.sq_sqrt (rare_isSampling.frac_pos j).le] at h7
        have h8 := mul_le_mul_of_nonneg_left (rare_frac_ge j) (sq_nonneg ε)
        have h9 : 1 / (4 * 2 ^ j) ≤ ε ^ 2 * ((j + 1) / (4 * 2 ^ j)) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right hj (by positivity)
        linarith
      · rw [h6]
        rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [ite_eq_left rfl, ite_eq_left rfl]; linarith
        · rw [add_comm, ite_eq_left rfl, ite_eq_left rfl]; linarith
    · rw [ite_eq_right h4]; exact add_nonneg h0 h0'
  refine (sum_le_sum fun i _ => sum_le_sum fun l _ => h3 i l).trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_ite_irrel, sum_ite_eq', mem_univ, ite_true, sum_const_zero]
  norm_num

theorem rare_scaled (j : ℕ) (i l : Fin (rareSize j)) (h : ¬ ((i = rareU j ∧ l = rareV j) ∨ (i = rareV j ∧ l = rareU j))) :
    scaled (j + 1) (frameArray (rareFrame j)) i l ^ 2 ≤ 1 / (j + 1) := by
  have hq := rare_isSampling.frac_pos j
  rw [scaled, Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hq.le, inv_mul_le_iff₀ hq]
  have h1 := (rare_entry j i l).resolve_right fun h' => h h'.1
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_right (rare_frac_ge j) (by positivity : (0 : ℝ) ≤ 1 / (j + 1))
  refine le_trans (le_of_eq ?_) h2
  field_simp

/-- The entry power of a sample that misses the pair. -/
theorem rare_power (j : ℕ) {S : Finset (Fin (rareSize j))} (hS : #S = j + 1) (h : ¬ (rareU j ∈ S ∧ rareV j ∈ S)) :
    sampleEntryPower (j + 1) (frameArray (rareFrame j)) ((2 * 3 : ℕ) : ℝ) S ≤ 1 / (j + 1) := by
  have h1 : ∀ i ∈ S, ∀ l ∈ S, |scaled (j + 1) (frameArray (rareFrame j)) i l| ^ ((2 * 3 : ℕ) : ℝ) ≤ (1 / (j + 1)) ^ 3 := fun i hi l hl => by
    rw [Real.rpow_natCast, pow_mul, sq_abs]
    refine pow_le_pow_left₀ (sq_nonneg _) (rare_scaled j i l fun h2 => h ?_) 3
    rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [⟨hi, hl⟩, ⟨hl, hi⟩]
  have h2 := sum_le_sum fun i hi => sum_le_sum fun l hl => h1 i hi l hl
  simp only [sum_const, hS, nsmul_eq_mul] at h2
  have hj : (0 : ℝ) < j + 1 := by positivity
  rw [sampleEntryPower, div_le_iff₀ (by positivity)]
  refine h2.trans ?_
  push_cast
  rw [show ((j : ℝ) + 1) * ((j + 1) * (1 / (j + 1)) ^ 3) = 1 / (j + 1) by field_simp]
  refine le_mul_of_one_le_right (by positivity) ?_
  linarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]

end SemicircleCriterionSparseRandomPrincipalSubmatrices
