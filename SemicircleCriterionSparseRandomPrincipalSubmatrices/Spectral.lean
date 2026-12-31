/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Defs
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/-!
# Spectral sums

For a real symmetric matrix, the sum over the roots of the characteristic polynomial is the sum over the
eigenvalues and the trace of the function of the matrix. Integrating any function `f : ℝ → ℝ` against
`empirical k A S` gives `spectralSum (sampleMatrix k A S) f / k` (the mean over the eigenvalues when `A` is
symmetric and `|S| = k ≥ 1`).
-/

@[expose] public section

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open MeasureTheory Matrix
open scoped ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem spectralSum_eq_sum {T : Matrix ι ι ℝ} (hT : T.IsHermitian) (f : ℝ → ℝ) :
    spectralSum T f = ∑ i, f (hT.eigenvalues i) := by
  rw [spectralSum, hT.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  rfl

/-- For a real symmetric matrix the spectral sum of `f` is the trace of `f(T)`. -/
theorem spectralSum_eq_trace_cfc {T : Matrix ι ι ℝ} (hT : T.IsHermitian) (f : ℝ → ℝ) :
    spectralSum T f = (cfc f T).trace := by
  rw [spectralSum_eq_sum hT, hT.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.trace_diagonal]
  rfl

/-- `tr |T|^p` with `|T| = (Tᵀ T)^(1/2)` is the spectral sum of `|x|^p`. -/
theorem spectralSum_eq_trace_abs {T : Matrix ι ι ℝ} (hT : T.IsHermitian) (p : ℝ) :
    spectralSum T (fun x => |x| ^ p) =
      (cfc (fun y : ℝ => y ^ p) (cfc (fun y : ℝ => √y) (Tᵀ * T))).trace := by
  have h1 : Tᵀ * T = cfc (fun x : ℝ => x ^ 2) T := by
    rw [cfc_pow_id (R := ℝ) T 2 hT.isSelfAdjoint, pow_two,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, hT.eq]
  have hc : ∀ (g : ℝ → ℝ) (M : Matrix ι ι ℝ), ContinuousOn g (spectrum ℝ M) :=
    fun g M => (Matrix.finite_real_spectrum (A := M)).continuousOn g
  have hc' : ∀ (g h : ℝ → ℝ) (M : Matrix ι ι ℝ), ContinuousOn g (h '' spectrum ℝ M) :=
    fun g h M => ((Matrix.finite_real_spectrum (A := M)).image h).continuousOn g
  rw [spectralSum_eq_trace_cfc hT, h1, ← cfc_comp' _ _ T (hc' _ _ _) (hc _ _) hT.isSelfAdjoint,
    ← cfc_comp' _ _ T (hc' _ _ _) (hc _ _) hT.isSelfAdjoint]
  simp only [Real.sqrt_sq_eq_abs]

theorem integral_multiset_dirac (R : Multiset ℝ) (f : ℝ → ℝ) :
    Integrable f (R.map Measure.dirac).sum ∧
      ∫ x, f x ∂(R.map Measure.dirac).sum = (R.map f).sum := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih =>
    have h : Integrable f (Measure.dirac a) := integrable_dirac (by simp)
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact ⟨h.add_measure ih.1, by rw [integral_add_measure h ih.1, integral_dirac, ih.2]⟩

/-- An integral against `empirical k A S` is `spectralSum (sampleMatrix k A S) f / k` (the mean over the
eigenvalues of `Y = C[S, S]` when `A` is symmetric and `|S| = k ≥ 1`). -/
theorem integral_empirical {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (S : Finset (Fin n))
    (f : ℝ → ℝ) :
    ∫ x, f x ∂empirical k A S = spectralSum (sampleMatrix k A S) f / k := by
  rw [empirical, integral_smul_measure, (integral_multiset_dirac _ f).2, spectralSum]
  simp [div_eq_inv_mul]

end SemicircleCriterionSparseRandomPrincipalSubmatrices
