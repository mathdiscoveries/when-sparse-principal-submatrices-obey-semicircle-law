/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Trace
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Quantiles
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# Traces of absolute powers

The sum of `|λ|^p` over the eigenvalues of a symmetric matrix, its perturbation bounds, functions of a
matrix given by an eigenbasis, and the monotonicity and superadditivity of the trace of a power of a
positive semidefinite matrix.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The sum of `|λ|^p` over the eigenvalues of `T`. -/
def Np (p : ℝ) (T : Matrix ι ι ℝ) : ℝ := spectralSum T (fun x => |x| ^ p)

theorem Np_nonneg {T : Matrix ι ι ℝ} (hT : T.IsSymm) (p : ℝ) : 0 ≤ Np p T :=
  spectralSum_nonneg hT fun x => Real.rpow_nonneg (abs_nonneg x) p

theorem convexOn_abs_rpow {p : ℝ} (hp : 1 ≤ p) : ConvexOn ℝ Set.univ (fun x : ℝ => |x| ^ p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  have h1 : |a • x + b • y| ≤ a • |x| + b • |y| := by
    simp only [smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  calc |a • x + b • y| ^ p ≤ (a • |x| + b • |y|) ^ p :=
        Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    _ ≤ _ := (convexOn_rpow hp).2 (abs_nonneg x) (abs_nonneg y) ha hb hab

theorem convexOn_cmul {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ (fun x => c * f x) := by
  simpa using hf.smul hc

theorem Np_neg {T : Matrix ι ι ℝ} (hT : T.IsSymm) (p : ℝ) : Np p (-T) = Np p T := by
  rw [Np, spectralSum_neg hT]
  exact spectralSum_congr fun x => by rw [abs_neg]

theorem abs_zero_rpow {p : ℝ} (hp : 0 < p) : |(0 : ℝ)| ^ p = 0 := by
  rw [abs_zero, Real.zero_rpow hp.ne']

theorem abs_add_rpow_le {p : ℝ} (hp : 1 ≤ p) (x y : ℝ) :
    |x + y| ^ p ≤ 2 ^ p * |x| ^ p + 2 ^ p * |y| ^ p := by
  have h0 : (0 : ℝ) ≤ 2 ^ p := by positivity
  have hx := Real.rpow_nonneg (abs_nonneg x) p
  have hy := Real.rpow_nonneg (abs_nonneg y) p
  rcases le_total |x| |y| with h | h
  · calc |x + y| ^ p ≤ (2 * |y|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans (by linarith)) (by linarith)
      _ = 2 ^ p * |y| ^ p := Real.mul_rpow (by norm_num) (abs_nonneg _)
      _ ≤ _ := by nlinarith
  · calc |x + y| ^ p ≤ (2 * |x|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans (by linarith)) (by linarith)
      _ = 2 ^ p * |x| ^ p := Real.mul_rpow (by norm_num) (abs_nonneg _)
      _ ≤ _ := by nlinarith

/-- The scalar perturbation bound behind every comparison of `p`th powers. -/
theorem abs_add_rpow_eps {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, |x + y| ^ p ≤ (1 + ε) * |x| ^ p + C * |y| ^ p := by
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ (1 + δ) ^ p ≤ 1 + ε := by
    refine ⟨(1 + ε) ^ p⁻¹ - 1, ?_, ?_⟩
    · have := Real.one_lt_rpow (by linarith : 1 < 1 + ε) (by positivity : 0 < p⁻¹)
      linarith
    · rw [add_sub_cancel, ← Real.rpow_mul (by linarith), inv_mul_cancel₀ (by linarith), Real.rpow_one]
  refine ⟨(1 + δ⁻¹) ^ p, by positivity, fun x y => ?_⟩
  have hx := Real.rpow_nonneg (abs_nonneg x) p
  have hy := Real.rpow_nonneg (abs_nonneg y) p
  have hC : 0 ≤ (1 + δ⁻¹) ^ p := by positivity
  rcases le_total |y| (δ * |x|) with h | h
  · calc |x + y| ^ p ≤ ((1 + δ) * |x|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans (by linarith)) (by linarith)
      _ = (1 + δ) ^ p * |x| ^ p := Real.mul_rpow (by linarith) (abs_nonneg _)
      _ ≤ (1 + ε) * |x| ^ p := mul_le_mul_of_nonneg_right hδ' hx
      _ ≤ _ := by linarith [mul_nonneg hC hy]
  · have h' : |x| ≤ δ⁻¹ * |y| := by rw [le_inv_mul_iff₀ hδ]; exact h
    calc |x + y| ^ p ≤ ((1 + δ⁻¹) * |y|) ^ p :=
          Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le _ _).trans (by linarith)) (by linarith)
      _ = (1 + δ⁻¹) ^ p * |y| ^ p := Real.mul_rpow (by positivity) (abs_nonneg _)
      _ ≤ _ := by nlinarith

theorem abs_add_rpow_sub {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : ℝ, |(|x + y| ^ p - |x| ^ p)| ≤ ε * |x| ^ p + C * |y| ^ p := by
  obtain ⟨C, hC, h⟩ := abs_add_rpow_eps hp (lt_min hε one_pos)
  have he : min ε 1 ≤ ε := min_le_left _ _
  have he1 : min ε 1 ≤ 1 := min_le_right _ _
  have he0 : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨C', hC', h'⟩ := abs_add_rpow_eps hp (ε := min ε 1 / 2) (by positivity)
  refine ⟨C + C', by positivity, fun x y => ?_⟩
  have hx := Real.rpow_nonneg (abs_nonneg x) p
  have hy := Real.rpow_nonneg (abs_nonneg y) p
  have hxy := Real.rpow_nonneg (abs_nonneg (x + y)) p
  have h1 := h x y
  have h2 := h' (x + y) (-y)
  rw [add_neg_cancel_right, abs_neg] at h2
  have m1 := mul_nonneg hC hy
  have m2 := mul_nonneg hC' hy
  rw [abs_le]
  constructor
  · by_cases hc : |x + y| ^ p ≤ |x| ^ p
    · nlinarith
    · nlinarith
  · nlinarith

theorem Np_add_eps {p : ℝ} (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℝ), A.IsSymm →
      B.IsSymm → |Np p (A + B) - Np p A| ≤ ε * Np p A + C * Np p B := by
  obtain ⟨C, hC, h⟩ := abs_add_rpow_eps hp (lt_min hε one_pos)
  have he : min ε 1 ≤ ε := min_le_left _ _
  have he1 : min ε 1 ≤ 1 := min_le_right _ _
  have he0 : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨C', hC', h'⟩ := abs_add_rpow_eps hp (ε := min ε 1 / 2) (by positivity)
  refine ⟨C + C', by positivity, fun ι _ _ A B hA hB => ?_⟩
  have hx := Np_nonneg hA p
  have hy := Np_nonneg hB p
  have hxy := Np_nonneg (hA.add hB) p
  have h1 := spectralSum_add_le hA hB (h := fun x => |x| ^ p) (convexOn_cmul (convexOn_abs_rpow hp) (by linarith : 0 ≤ 1 + min ε 1))
    (convexOn_cmul (convexOn_abs_rpow hp) hC) h
  have h2 := spectralSum_add_le (hA.add hB) hB.neg (h := fun x => |x| ^ p)
    (convexOn_cmul (convexOn_abs_rpow hp) (by linarith : 0 ≤ 1 + min ε 1 / 2))
    (convexOn_cmul (convexOn_abs_rpow hp) hC') h'
  rw [add_neg_cancel_right] at h2
  have h3 : Np p (-B) = Np p B := Np_neg hB p
  rw [spectralSum_fmul, spectralSum_fmul] at h1 h2
  change Np p (A + B) ≤ (1 + min ε 1) * Np p A + C * Np p B at h1
  change Np p A ≤ (1 + min ε 1 / 2) * Np p (A + B) + C' * Np p (-B) at h2
  rw [h3] at h2
  have m1 := mul_nonneg hC hy
  have m2 := mul_nonneg hC' hy
  rw [abs_le]
  constructor
  · by_cases hc : Np p (A + B) ≤ Np p A
    · nlinarith
    · nlinarith
  · nlinarith

theorem Np_smul {T : Matrix ι ι ℝ} (hT : T.IsSymm) (p c : ℝ) : Np p (c • T) = |c| ^ p * Np p T := by
  rw [Np, spectralSum_smul hT, Np, ← spectralSum_fmul]
  exact spectralSum_congr fun x => by rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

theorem Np_even {T : Matrix ι ι ℝ} (hT : T.IsSymm) (r : ℕ) :
    Np ((2 * r : ℕ) : ℝ) T = (T ^ (2 * r)).trace := by
  rw [Np, ← spectralSum_pow hT]
  refine spectralSum_congr fun x => ?_
  rw [Real.rpow_natCast, pow_mul, sq_abs, ← pow_mul]

theorem Np_two {T : Matrix ι ι ℝ} (hT : T.IsSymm) : Np 2 T = ∑ i, ∑ j, T i j ^ 2 := by
  rw [← spectralSum_sq hT, Np]
  exact spectralSum_congr fun x => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]

theorem Np_add_le {p : ℝ} (hp : 1 ≤ p) {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    Np p (A + B) ≤ 2 ^ p * Np p A + 2 ^ p * Np p B := by
  have := spectralSum_add_le hA hB (h := fun x => |x| ^ p) (convexOn_cmul (convexOn_abs_rpow hp) (by positivity : (0:ℝ) ≤ 2 ^ p))
    (convexOn_cmul (convexOn_abs_rpow hp) (by positivity : (0:ℝ) ≤ 2 ^ p)) (abs_add_rpow_le hp)
  rwa [spectralSum_fmul, spectralSum_fmul] at this

theorem Np_sub_le {p : ℝ} (hp : 1 ≤ p) {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    Np p (A - B) ≤ 2 ^ p * Np p A + 2 ^ p * Np p B := by
  rw [sub_eq_add_neg, ← Np_neg hB]
  exact Np_add_le hp hA hB.neg

/-- The two-sided perturbation bound for a function `f` with a `p`th power modulus, given the bound for
the `p`th power itself. -/
theorem spectralSum_perturb {p : ℝ} (hp : 1 ≤ p) {f : ℝ → ℝ} {M ε C : ℝ}
    (hf1 : ConvexOn ℝ Set.univ fun x => f x + M * |x| ^ p)
    (hf2 : ConvexOn ℝ Set.univ fun x => M * |x| ^ p - f x) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (h1 : ∀ x y, |f (x + y) - f x| ≤ ε * |x| ^ p + C * |y| ^ p)
    (h2 : ∀ x y : ℝ, |(|x + y| ^ p - |x| ^ p)| ≤ ε * |x| ^ p + C * |y| ^ p)
    {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (hN : |Np p (A + B) - Np p A| ≤ ε * Np p A + C * Np p B) :
    |spectralSum (A + B) f - spectralSum A f| ≤ (1 + 2 * M) * (ε * Np p A + C * Np p B) := by
  have hc := convexOn_abs_rpow hp
  have hc' : ConvexOn ℝ Set.univ fun x : ℝ => (1 + M) * C * |x| ^ p :=
    convexOn_cmul hc (by positivity)
  have k1 := spectralSum_add_le hA hB (h := fun x => f x + M * |x| ^ p)
    (g := fun x => (f x + M * |x| ^ p) + (1 + M) * ε * |x| ^ p) (g' := fun x => (1 + M) * C * |x| ^ p)
    (hf1.add (convexOn_cmul hc (by positivity))) hc' (fun x y => by
      have a1 := (abs_le.1 (h1 x y)).2
      have a2 := mul_le_mul_of_nonneg_left (abs_le.1 (h2 x y)).2 hM
      linarith)
  have k2 := spectralSum_add_le hA hB (h := fun x => M * |x| ^ p - f x)
    (g := fun x => (M * |x| ^ p - f x) + (1 + M) * ε * |x| ^ p) (g' := fun x => (1 + M) * C * |x| ^ p)
    (hf2.add (convexOn_cmul hc (by positivity))) hc' (fun x y => by
      have a1 := (abs_le.1 (h1 x y)).1
      have a2 := mul_le_mul_of_nonneg_left (abs_le.1 (h2 x y)).2 hM
      linarith)
  simp only [spectralSum_fadd, spectralSum_fsub, spectralSum_fmul] at k1 k2
  change _ + M * Np p (A + B) ≤ _ + M * Np p A + _ * Np p A + _ * Np p B at k1
  change M * Np p (A + B) - _ ≤ M * Np p A - _ + _ * Np p A + _ * Np p B at k2
  have a1 := mul_le_mul_of_nonneg_left (abs_le.1 hN).1 hM
  rw [abs_le]
  constructor <;> linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices
