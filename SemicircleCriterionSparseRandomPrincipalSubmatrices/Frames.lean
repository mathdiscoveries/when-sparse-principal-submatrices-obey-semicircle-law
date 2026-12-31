/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Defs
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# The matrix of a frame

For a frame the matrix `A = P - a I` has constant row energies `a - a²` and eigenvalues in `[-1, 1]`.
So (R), (F) and the bound on the row energies hold, and only (E) is a real condition.
-/

@[expose] public section

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Filter Topology Matrix

variable {n d : ℕ} {E : Matrix (Fin n) (Fin d) ℝ}

/-- `P = E Eᵀ` is a projection. -/
theorem proj_mul_self (hE : Eᵀ * E = 1) : (E * Eᵀ) * (E * Eᵀ) = E * Eᵀ := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc Eᵀ, hE, Matrix.one_mul]

theorem proj_symm (E : Matrix (Fin n) (Fin d) ℝ) : (E * Eᵀ)ᵀ = E * Eᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

theorem frameArray_symm (E : Matrix (Fin n) (Fin d) ℝ) : (frameArray E).IsSymm := by
  rw [Matrix.IsSymm, frameArray, Matrix.transpose_sub, proj_symm, Matrix.transpose_smul,
    Matrix.transpose_one]

theorem frameArray_diag (hd : ∀ i, (E * Eᵀ) i i = (d : ℝ) / n) (i : Fin n) :
    frameArray E i i = 0 := by simp [frameArray, hd]

theorem frameArray_mul_self (hE : Eᵀ * E = 1) :
    frameArray E * frameArray E =
      (1 - 2 * ((d : ℝ) / n)) • (E * Eᵀ) + ((d : ℝ) / n) ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [frameArray, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, proj_mul_self hE]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  ext i l
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- The first identity of Section 9 of the written proof. -/
theorem rowEnergy_frameArray (hE : Eᵀ * E = 1) (hd : ∀ i, (E * Eᵀ) i i = (d : ℝ) / n) (i : Fin n) :
    rowEnergy (frameArray E) i = (d : ℝ) / n - ((d : ℝ) / n) ^ 2 := by
  have h : rowEnergy (frameArray E) i = (frameArray E * frameArray E) i i := by
    rw [Matrix.mul_apply, rowEnergy]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pow_two, (frameArray_symm E).apply i l]
  rw [h, frameArray_mul_self hE]
  simp only [Matrix.add_apply, Matrix.smul_apply, hd, Matrix.one_apply_eq, smul_eq_mul]
  ring

/-- Every eigenvalue of `A = P - a I` lies in `[-1, 1]`. -/
theorem abs_le_one_of_mem_roots (hE : Eᵀ * E = 1) (hdn : d ≤ n) {x : ℝ}
    (hx : x ∈ (frameArray E).charpoly.roots) : |x| ≤ 1 := by
  have h1 : x ∈ spectrum ℝ (frameArray E) :=
    Matrix.mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots hx)
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at h1
  obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
  have h2 : frameArray E *ᵥ v = x • v := by simpa using hv.apply_eq_smul
  set a : ℝ := (d : ℝ) / n
  have h3 : (E * Eᵀ) *ᵥ v = (x + a) • v := by
    have : (E * Eᵀ) = frameArray E + a • (1 : Matrix (Fin n) (Fin n) ℝ) := by simp [frameArray, a]
    rw [this, Matrix.add_mulVec, h2, Matrix.smul_mulVec, Matrix.one_mulVec, add_smul]
  have h4 : ((x + a) * (x + a)) • v = (x + a) • v := by
    rw [← h3]
    conv_rhs => rw [← proj_mul_self hE, ← Matrix.mulVec_mulVec, h3, Matrix.mulVec_smul, h3]
    rw [smul_smul]
  have h5 : (x + a) * (x + a) = x + a := smul_left_injective ℝ hv.2 h4
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hdn) (by positivity)
  have h6 : (x + a) * (x + a - 1) = 0 := by linarith
  rcases mul_eq_zero.1 h6 with h | h <;> rw [abs_le] <;> constructor <;> linarith

variable {n k d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ} {α : ℝ}

theorem IsFrame.rowEnergy (h : IsFrame n d E α) (j : ℕ) (i : Fin (n j)) :
    rowEnergy (frameArray (E j)) i = (d j : ℝ) / n j - ((d j : ℝ) / n j) ^ 2 :=
  rowEnergy_frameArray (h.orthonormal j) (h.diag j) i

theorem IsFrame.pos_size (h : IsFrame n d E α) (j : ℕ) : 0 < (n j : ℝ) := by
  exact_mod_cast (Nat.zero_le _).trans_lt (h.lt j)

theorem IsFrame.tendsto_energy (h : IsFrame n d E α) :
    Tendsto (fun j => (d j : ℝ) / n j - ((d j : ℝ) / n j) ^ 2) atTop (𝓝 (α * (1 - α))) := by
  have := h.ratio.sub (h.ratio.pow 2)
  rwa [show α - α ^ 2 = α * (1 - α) by ring] at this

/-- The matrices of a frame family satisfy the standing assumptions with `s = α (1 - α)`. -/
theorem IsFrame.isArray (h : IsFrame n d E α) :
    IsArray n (fun j => frameArray (E j)) (α * (1 - α)) where
  symm j := frameArray_symm (E j)
  diag j := frameArray_diag (h.diag j)
  pos := mul_pos h.mem.1 (sub_pos.2 h.mem.2)
  trace := by
    refine h.tendsto_energy.congr fun j => ?_
    have h1 : (frameArray (E j) * frameArray (E j)).trace =
        ∑ i, SemicircleCriterionSparseRandomPrincipalSubmatrices.rowEnergy (frameArray (E j)) i := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply, SemicircleCriterionSparseRandomPrincipalSubmatrices.rowEnergy]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [pow_two, (frameArray_symm (E j)).apply i l]
    rw [h1, Finset.sum_congr rfl fun i _ => h.rowEnergy j i, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have := h.pos_size j
    field_simp

theorem IsFrame.rowCondition (h : IsFrame n d E α) :
    RowCondition n (fun j => frameArray (E j)) (α * (1 - α)) := by
  have h1 := (h.tendsto_energy.sub_const (α * (1 - α))).abs
  rw [sub_self, abs_zero] at h1
  refine h1.congr fun j => ?_
  rw [Finset.sum_congr rfl fun i _ => by rw [h.rowEnergy j i], Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have := h.pos_size j
  field_simp

theorem IsFrame.rowsBounded (h : IsFrame n d E α) : RowsBounded n (fun j => frameArray (E j)) :=
  ⟨1, fun j i => by
    rw [h.rowEnergy j i]
    nlinarith [sq_nonneg ((d j : ℝ) / n j - 1), sq_nonneg ((d j : ℝ) / n j)]⟩

/-- Condition (F) holds for every frame family, because the spectrum is bounded. -/
theorem IsFrame.spectralCondition (h : IsFrame n d E α) (hs : IsSampling n k) :
    SpectralCondition n k (fun j => frameArray (E j)) := by
  intro ε hε
  have h1 : Tendsto (fun j => √(frac (k j) (n j))) atTop (𝓝 0) := by
    simpa using hs.sparse.sqrt
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h1.eventually (gt_mem_nhds hε)] with j hj
  have h2 : 0 < √(frac (k j) (n j)) :=
    Real.sqrt_pos.2 (div_pos (by exact_mod_cast hs.one_le j) (h.pos_size j))
  rw [spectralSum, Multiset.sum_eq_zero, zero_div]
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 hy
  rw [ite_eq_right]
  have h3 := abs_le_one_of_mem_roots (h.orthonormal j) (h.lt j).le hx
  have h4 : 1 < ε / √(frac (k j) (n j)) := (one_lt_div h2).2 hj
  linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices
