/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Semimom

/-!
# Limits of polynomials through their coefficients

Polynomials whose coefficients converge, their products, and the limit of linear functionals that converge on powers.
The limit loss is continuous in the roots and attains its infimum, since roots can be moved into the support of the
semicircle law.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology Polynomial

/-- The coefficients converge. -/
def CL {β : Type*} (l : Filter β) (P : β → ℝ[X]) (P0 : ℝ[X]) : Prop :=
  ∀ n, Tendsto (fun b => (P b).coeff n) l (𝓝 (P0.coeff n))

variable {β : Type*} {l : Filter β}

theorem CL.const (P : ℝ[X]) : CL l (fun _ => P) P := fun _ => tendsto_const_nhds

theorem CL.mul {P Q : β → ℝ[X]} {P0 Q0 : ℝ[X]} (hP : CL l P P0) (hQ : CL l Q Q0) :
    CL l (fun b => P b * Q b) (P0 * Q0) := fun n => by
  simp only [coeff_mul]
  exact tendsto_finsetSum _ fun x _ => (hP _).mul (hQ _)

theorem CL.prod {γ : Type*} (s : Finset γ) {P : γ → β → ℝ[X]} {P0 : γ → ℝ[X]} (h : ∀ c ∈ s, CL l (P c) (P0 c)) :
    CL l (fun b => ∏ c ∈ s, P c b) (∏ c ∈ s, P0 c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CL.const (l := l) (1 : ℝ[X])
  | insert a s ha ih =>
    simp only [prod_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun c hc => h c (mem_insert_of_mem hc))

theorem CL.affine {u v : β → ℝ} {u0 v0 : ℝ} (hu : Tendsto u l (𝓝 u0)) (hv : Tendsto v l (𝓝 v0)) :
    CL l (fun b => C (u b) + C (v b) * X) (C u0 + C v0 * X) := fun n => by
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X]
  refine Tendsto.add ?_ (hv.mul_const _)
  split_ifs
  · exact hu
  · exact tendsto_const_nhds

/-- **Linear functionals that converge on powers converge on polynomials with converging coefficients.** -/
theorem CL.fun_lim {N : β → (ℝ → ℝ) →ₗ[ℝ] ℝ} {φ : β → ℝ → ℝ} {P : β → ℝ[X]} {P0 : ℝ[X]} (hP : CL l P P0) {D : ℕ}
    (hD : ∀ b, (P b).natDegree < D) {τ : ℕ → ℝ}
    (hN : ∀ u < D, Tendsto (fun b => N b fun y => φ b y * y ^ u) l (𝓝 (τ u))) :
    Tendsto (fun b => N b fun y => φ b y * (P b).eval y) l (𝓝 (∑ u ∈ range D, P0.coeff u * τ u)) := by
  have h1 : ∀ b, N b (fun y => φ b y * (P b).eval y) = ∑ u ∈ range D, (P b).coeff u * N b fun y => φ b y * y ^ u := by
    intro b
    have h2 : (fun y => φ b y * (P b).eval y) = ∑ u ∈ range D, (P b).coeff u • fun y => φ b y * y ^ u := by
      ext y
      rw [eval_eq_sum_range' (hD b), mul_sum, Finset.sum_apply]
      exact sum_congr rfl fun u _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h2, map_sum]
    exact sum_congr rfl fun u _ => by rw [map_smul, smul_eq_mul]
  simp only [h1]
  exact tendsto_finsetSum _ fun u hu => (hP u).mul (hN u (mem_range.1 hu))

theorem semi_poly' {s : ℝ} (hs : 0 < s) (P : ℝ[X]) {D : ℕ} (hD : P.natDegree < D) :
    ∫ x, P.eval x ∂semicircle s = ∑ i ∈ range D, P.coeff i * smom s i := by
  rw [semi_poly hs]
  refine sum_subset (range_subset_range.2 hD) fun i _ hi => ?_
  rw [coeff_eq_zero_of_natDegree_lt (by simpa using hi), zero_mul]

/-! ## The limit loss -/

/-- The monic polynomial with the first `i` roots. -/
def rootP (t : ℕ → ℝ) (i : ℕ) : ℝ[X] := ∏ b ∈ Icc 1 i, (X - C (t b))

theorem rootP_eval (t : ℕ → ℝ) (i : ℕ) (y : ℝ) : (rootP t i).eval y = rootProduct t i y := by
  rw [rootP, rootProduct, eval_prod]
  exact prod_congr rfl fun b _ => by simp

theorem rootP_monic (t : ℕ → ℝ) (i : ℕ) : (rootP t i).Monic := monic_prod_of_monic _ _ fun b _ => monic_X_sub_C _

theorem rootP_deg (t : ℕ → ℝ) (i : ℕ) : (rootP t i).natDegree = i := by
  rw [rootP, natDegree_prod_of_monic _ _ fun b _ => monic_X_sub_C _]; simp

theorem rootP_sq_deg (t : ℕ → ℝ) (i : ℕ) : (rootP t i ^ 2).natDegree = 2 * i := by
  rw [(rootP_monic t i).natDegree_pow, rootP_deg]

theorem rootP_sq_top (t : ℕ → ℝ) (i : ℕ) : (rootP t i ^ 2).coeff (2 * i) = 1 := by
  have := ((rootP_monic t i).pow 2).coeff_natDegree
  rwa [rootP_sq_deg] at this

theorem CL.root {t : β → ℕ → ℝ} {t0 : ℕ → ℝ} (h : ∀ b, 1 ≤ b → Tendsto (fun x => t x b) l (𝓝 (t0 b))) (i : ℕ) :
    CL l (fun x => rootP (t x) i ^ 2) (rootP t0 i ^ 2) := by
  have h1 : CL l (fun x => rootP (t x) i) (rootP t0 i) := by
    refine CL.prod (Icc 1 i) fun b hb => ?_
    have h2 := CL.affine (l := l) (h b (mem_Icc.1 hb).1).neg (tendsto_const_nhds (x := (1 : ℝ)))
    have h3 : ∀ x : ℝ, C (-x) + C 1 * X = X - C x := fun x => by rw [C_neg, C_1, one_mul]; ring
    simpa only [h3] using h2
  simp only [pow_two]
  exact h1.mul h1

/-- The limit integrals are continuous in the roots. -/
theorem root_int_lim {s : ℝ} (hs : 0 < s) {t : β → ℕ → ℝ} {t0 : ℕ → ℝ}
    (h : ∀ b, 1 ≤ b → Tendsto (fun x => t x b) l (𝓝 (t0 b))) (i : ℕ) :
    Tendsto (fun x => ∫ y, rootProduct (t x) i y ^ 2 ∂semicircle s) l (𝓝 (∫ y, rootProduct t0 i y ^ 2 ∂semicircle s)) := by
  have h1 : ∀ t : ℕ → ℝ, ∫ y, rootProduct t i y ^ 2 ∂semicircle s =
      ∑ u ∈ range (2 * i + 1), (rootP t i ^ 2).coeff u * smom s u := fun t => by
    rw [← semi_poly' hs _ (by rw [rootP_sq_deg]; omega)]
    simp only [eval_pow, rootP_eval]
  simp only [h1]
  exact tendsto_finsetSum _ fun u _ => (CL.root h i u).mul_const _

theorem rootProduct_cont (t : ℕ → ℝ) (i : ℕ) : Continuous fun y => rootProduct t i y ^ 2 := by
  unfold rootProduct; fun_prop

theorem limit_attained (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) : ∃ t₀, ∀ t, limitLoss α m w t₀ ≤ limitLoss α m w t := by
  have hs : 0 < α * (1 - α) := mul_pos hα.1 (by linarith [hα.2])
  set s := α * (1 - α) with hsd
  set c := 2 * √s with hc
  have hc0 : 0 ≤ c := by positivity
  have hK : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.Icc (-c) c) := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous (limitLoss α m w) := by
    refine continuous_iff_continuousAt.2 fun t0 => ?_
    refine tendsto_finsetSum _ fun i _ => ?_
    exact (root_int_lim hs (fun b _ => (continuous_apply b).tendsto t0) i).const_mul _
  obtain ⟨t₀, _, hmin⟩ := hK.exists_isMinOn ⟨fun _ => 0, fun _ _ => ⟨by linarith, hc0⟩⟩ hcont.continuousOn
  refine ⟨t₀, fun t => ?_⟩
  refine (hmin (show (fun b => max (-c) (min (t b) c)) ∈ _ from fun b _ =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)).trans ?_
  refine sum_le_sum fun i hi => ?_
  have hi' := mem_Icc.1 hi
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg (hw _ (mem_Icc.2 ⟨by omega, by omega⟩)) (sq_nonneg _))
    (pow_nonneg (by linarith [hα.2]) _))
  refine semi_mono hs (rootProduct_cont _ _) (rootProduct_cont _ _) fun y hy => ?_
  rw [← sq_abs, ← sq_abs (rootProduct t i y), rootProduct, rootProduct, abs_prod, abs_prod]
  refine pow_le_pow_left₀ (by positivity) (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun b _ => ?_) 2
  obtain ⟨h1, h2⟩ := abs_le.1 hy
  rcases le_total (t b) (-c) with a | a
  · rw [max_eq_left ((min_le_left _ _).trans a), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rcases le_total (t b) c with a' | a'
    · rw [min_eq_left a', max_eq_right a]
    · rw [min_eq_right a', max_eq_right (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices
