/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Defs
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Integration

/-!
# A white input, and integrability of the squared error

The standard normal law on `ℝ^d` is centered with covariance `I_d`. For any input law with these two
moments, the squared error at each exit is integrable, so `exitError` is a true expectation.
-/

@[expose] public section

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open MeasureTheory ProbabilityTheory Matrix

theorem integral_sq_gaussian : ∫ x : ℝ, x * x ∂gaussianReal 0 1 = 1 := by
  have h := variance_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id.aemeasurable] at h
  simpa [integral_id_gaussianReal, pow_two] using h

/-- The standard normal law on `ℝ^d` is white. -/
theorem isWhite_gaussian (d : ℕ) :
    IsWhite (Measure.pi fun _ : Fin d => gaussianReal 0 1) where
  prob := inferInstance
  sq i := (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by simp)).comp_measurePreserving
    (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i)
  mean i := by
    rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (f := fun x : ℝ => x)
      aestronglyMeasurable_id, integral_id_gaussianReal]
  cov i l := by
    split_ifs with h
    · subst h
      rw [integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (f := fun x : ℝ => x * x)
        (by fun_prop), integral_sq_gaussian]
    · have h1 : iIndepFun (fun (i : Fin d) (x : Fin d → ℝ) => x i)
          (Measure.pi fun _ : Fin d => gaussianReal 0 1) :=
        iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id
      have h2 := (h1.indepFun h).integral_fun_mul_eq_mul_integral
        (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply l).aestronglyMeasurable
      rw [h2, integral_comp_eval (μ := fun _ : Fin d => gaussianReal 0 1) (f := fun x : ℝ => x)
        aestronglyMeasurable_id, integral_id_gaussianReal, zero_mul]

variable {n d : ℕ} {ν : Measure (Fin d → ℝ)}

theorem memLp_mulVec {ι κ Ω : Type} [Fintype κ] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    (B : Matrix ι κ ℝ) {f : Ω → κ → ℝ} (hf : ∀ l, MemLp (fun x => f x l) 2 P) (i : ι) :
    MemLp (fun x => (B *ᵥ f x) i) 2 P := by
  simp only [Matrix.mulVec, dotProduct]
  exact memLp_finsetSum _ fun l _ => (hf l).const_mul (B i l)

theorem memLp_recovery (hν : IsWhite ν) (E : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n))
    (θ : ℕ → ℝ) (i : ℕ) : ∀ l, MemLp (fun x => recovery E S θ x i l) 2 ν := by
  induction i with
  | zero => intro l; simp [recovery]
  | succ i ih =>
    intro l
    have h1 : ∀ a, MemLp (fun x => (mask S *ᵥ (E *ᵥ x) - E *ᵥ recovery E S θ x i) a) 2 ν :=
      fun a => (memLp_mulVec (mask S) (memLp_mulVec E hν.sq) a).sub (memLp_mulVec E ih a)
    exact (ih l).add ((memLp_mulVec Eᵀ (memLp_mulVec (mask S) h1) l).const_mul (θ i))

/-- The squared error at each exit is integrable. -/
theorem integrable_exit (hν : IsWhite ν) (E : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n))
    (θ : ℕ → ℝ) (i : ℕ) : Integrable (fun x => ∑ l, (recovery E S θ x i l - x l) ^ 2) ν :=
  integrable_finsetSum _ fun l _ => ((memLp_recovery hν E S θ i l).sub (hν.sq l)).integrable_sq

end SemicircleCriterionSparseRandomPrincipalSubmatrices
