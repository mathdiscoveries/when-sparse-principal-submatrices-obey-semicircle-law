/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Examples
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Pad
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Psd

/-!
# The exit errors as spectral sums

The residual of the recovery after some steps is a polynomial in the Gram matrix of the erased rows. Under a white
input its mean square is a spectral sum over the eigenvalues of the Gram matrix. For an erased set `S` this is the sum
over the eigenvalues of the erased block of `E Eᵀ` plus `d - |S|` times the value of the function at `0`, also when
`d < |S|`. Both optima are attained because steps can be clipped to a compact box.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

/-- The residual factor after `i` steps at the eigenvalue `x`. -/
def res (θ : ℕ → ℝ) (i : ℕ) (x : ℝ) : ℝ := ∏ b ∈ range i, (1 - θ b * (1 - x))

section
variable {n d : ℕ} {E : Matrix (Fin n) (Fin d) ℝ} (hE : Eᵀ * E = 1)

/-- The Gram matrix of the erased rows. -/
def gramS (E : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n)) : Matrix (Fin d) (Fin d) ℝ := Eᵀ * dg S * E

theorem gramS_symm (S : Finset (Fin n)) : (gramS E S).IsSymm := by
  rw [Matrix.IsSymm, gramS, transpose_mul, transpose_mul, transpose_transpose, dg_transpose, Matrix.mul_assoc]

theorem mask_eq (S : Finset (Fin n)) : mask S = 1 - dg S := by
  ext i j
  rw [mask, dg, Matrix.sub_apply, diagonal_apply, diagonal_apply, Matrix.one_apply]
  split_ifs <;> simp

theorem mask_mul (S : Finset (Fin n)) : mask S * mask S = mask S := by
  rw [mask, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp

/-- An eigenbasis of the Gram matrix. -/
def gE (E : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n)) : Eig (gramS E S) := (exists_eig (gramS_symm S)).some

theorem fn_one {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} (e : Eig T) : e.fn (fun _ => 1) = 1 := by
  ext i j
  rw [(e.fnEig _).eq, Matrix.one_apply, ← e.compl i j]
  exact sum_congr rfl fun a _ => one_mul _

theorem fn_smul {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} (e : Eig T) (c : ℝ) (f : ℝ → ℝ) :
    c • e.fn f = e.fn fun x => c * f x := by
  ext i j
  rw [Matrix.smul_apply, (e.fnEig _).eq, (e.fnEig _).eq, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun a _ => (mul_assoc _ _ _).symm

include hE in
/-- The residual of the recovery. -/
theorem recovery_eq (S : Finset (Fin n)) (θ : ℕ → ℝ) (x : Fin d → ℝ) (i : ℕ) :
    x - recovery E S θ x i = (gE E S).fn (res θ i) *ᵥ x := by
  induction i with
  | zero =>
    have : res θ 0 = fun _ => 1 := by ext y; simp [res]
    rw [this, fn_one, one_mulVec, recovery, sub_zero]
  | succ i ih =>
    have h1 : Eᵀ *ᵥ (mask S *ᵥ (mask S *ᵥ (E *ᵥ x) - E *ᵥ recovery E S θ x i)) =
        (Eᵀ * mask S * E) *ᵥ (x - recovery E S θ x i) := by
      rw [mulVec_sub, mulVec_mulVec, mask_mul, mulVec_sub, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec,
        ← mulVec_mulVec, ← mulVec_mulVec]
    have h2 : Eᵀ * mask S * E = 1 - gramS E S := by
      rw [mask_eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hE, gramS]
    have h3 : (1 : Matrix (Fin d) (Fin d) ℝ) - θ i • (1 - gramS E S) = (gE E S).fn fun y => 1 - θ i * (1 - y) := by
      have h4 : (1 : Matrix (Fin d) (Fin d) ℝ) - gramS E S = (gE E S).fn fun y => 1 - y := by
        rw [← (gE E S).fn_sub (fun _ => 1) (fun y => y), fn_one, (gE E S).fn_id]
      rw [h4, fn_smul, ← (gE E S).fn_sub (fun _ => 1), fn_one]
    rw [recovery, h1, h2, ← sub_sub, ← smul_mulVec]
    nth_rewrite 1 [← one_mulVec (x - recovery E S θ x i)]
    rw [← sub_mulVec, h3, ih, mulVec_mulVec, (gE E S).fn_mul]
    congr 2; ext y; rw [res, res, prod_range_succ, mul_comm]

theorem white_quad {ν : Measure (Fin d → ℝ)} (hν : IsWhite ν) (P : Matrix (Fin d) (Fin d) ℝ) :
    ∫ x, ∑ l, ((P *ᵥ x) l) ^ 2 ∂ν = ∑ l, ∑ a, P l a ^ 2 := by
  have hi : ∀ a b, Integrable (fun x : Fin d → ℝ => x a * x b) ν := fun a b => (hν.sq a).integrable_mul (hν.sq b)
  have h1 : ∀ x : Fin d → ℝ, ∑ l, ((P *ᵥ x) l) ^ 2 = ∑ l, ∑ a, ∑ b, P l a * P l b * (x a * x b) := by
    intro x
    refine sum_congr rfl fun l _ => ?_
    rw [mulVec, dotProduct, sq, sum_mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  simp only [h1]
  rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
    (hi a b).const_mul _]
  refine sum_congr rfl fun l _ => ?_
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => (hi a b).const_mul _]
  refine sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => (hi a b).const_mul _, sum_eq_single a]
  · rw [integral_const_mul, hν.cov, ite_eq_left rfl]; ring
  · intro b _ hb
    rw [integral_const_mul, hν.cov, ite_eq_right (Ne.symm hb), mul_zero]
  · simp

include hE in
/-- **The exit error as a spectral sum of the Gram matrix.** -/
theorem exitError_eq {ν : Measure (Fin d → ℝ)} (hν : IsWhite ν) (S : Finset (Fin n)) (θ : ℕ → ℝ) (i : ℕ) :
    exitError E ν S θ i = spectralSum (gramS E S) fun x => res θ i x ^ 2 := by
  have h1 : exitError E ν S θ i = ∫ x, ∑ l, (((gE E S).fn (res θ i) *ᵥ x) l) ^ 2 ∂ν := by
    rw [exitError]
    congr 1; ext x
    refine sum_congr rfl fun l _ => ?_
    rw [← recovery_eq hE, Pi.sub_apply]; ring
  rw [h1, white_quad hν, ← spectralSum_sq ((gE E S).fn_symm _), (gE E S).spectralSum_fn]

theorem gramS_eq (S : Finset (Fin n)) : gramS E S = (dg S * E)ᵀ * (dg S * E) := by
  have hdd : dg S * dg S = dg S := by
    rw [dg, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
  rw [transpose_mul, dg_transpose, gramS, Matrix.mul_assoc Eᵀ (dg S) (dg S * E), ← Matrix.mul_assoc (dg S) (dg S) E,
    hdd, Matrix.mul_assoc]

theorem quad_gramS (S : Finset (Fin n)) (x : Fin d → ℝ) :
    quad (gramS E S) x = (dg S *ᵥ (E *ᵥ x)) ⬝ᵥ (dg S *ᵥ (E *ᵥ x)) := by
  have h := quad_mul_transpose (dg S * E)ᵀ x
  rw [transpose_transpose, ← gramS_eq] at h
  rw [h, mulVec_mulVec]

include hE in
theorem gE_mem (S : Finset (Fin n)) (a : Fin d) : 0 ≤ (gE E S).lam a ∧ (gE E S).lam a ≤ 1 := by
  have h1 : (gE E S).lam a = (dg S *ᵥ (E *ᵥ (gE E S).u a)) ⬝ᵥ (dg S *ᵥ (E *ᵥ (gE E S).u a)) := by
    rw [← quad_gramS, (gE E S).quad_u]
  have h2 : (E *ᵥ (gE E S).u a) ⬝ᵥ (E *ᵥ (gE E S).u a) = 1 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hE, one_mulVec, (gE E S).norm_u]
  constructor
  · rw [h1]; exact sum_nonneg fun i _ => mul_self_nonneg _
  · rw [h1, ← h2]; exact dg_contr S _

theorem spectralSum_shift {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} (hT : T.IsSymm) (f : ℝ → ℝ) :
    spectralSum T f = spectralSum T (fun x => f x - f 0) + Fintype.card ι * f 0 := by
  rw [spectralSum_fsub, spectralSum_const hT]; ring

/-- The erased block of the projection. -/
def block (E : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n)) : Matrix S S ℝ :=
  (E * Eᵀ).submatrix Subtype.val Subtype.val

/-- **The exit error through the erased block.** -/
theorem gram_block (S : Finset (Fin n)) (f : ℝ → ℝ) :
    spectralSum (gramS E S) f = ((d : ℝ) - #S) * f 0 + spectralSum (block E S) f := by
  have h0 : (fun x => f x - f 0) 0 = 0 := sub_self _
  have hP : (E * Eᵀ).IsSymm := isSymm_mul_tr E
  have e1 := gramS_eq (E := E) S
  have e2 : pad S (E * Eᵀ) = (dg S * E) * (dg S * E)ᵀ := by
    rw [pad_eq, transpose_mul]; simp only [Matrix.mul_assoc]
  rw [spectralSum_shift (gramS_symm S), spectralSum_shift (T := block E S) (hP.submatrix _), Fintype.card_fin,
    block, spectralSum_submatrix hP S (f := fun x => f x - f 0) h0, e1, e2, spectralSum_mul_transpose _ h0,
    Fintype.card_coe]
  ring
end

/-! ## Attained optima -/

/-- A weighted finite sum of squared residuals. -/
def fin (I : Finset ℕ) {κ : Type} [Fintype κ] (lam : κ → ℝ) (c : ℕ → κ → ℝ) (θ : ℕ → ℝ) : ℝ :=
  ∑ i ∈ I, ∑ x, c i x * res θ i (lam x) ^ 2

theorem clip_factor {C θ x : ℝ} (hC : 0 ≤ C) (h : x < 1 → 1 ≤ C * (1 - x)) (hx : x ≤ 1) :
    |1 - max 0 (min θ C) * (1 - x)| ≤ |1 - θ * (1 - x)| := by
  rcases hx.lt_or_eq with h1 | h1
  · have h2 := h h1
    have h3 : 0 < 1 - x := by linarith
    rcases le_total θ 0 with a | a
    · rw [max_eq_left ((min_le_left _ _).trans a), zero_mul, sub_zero, abs_one]
      exact le_trans (by nlinarith) (le_abs_self _)
    · rcases le_total θ C with b | b
      · rw [min_eq_left b, max_eq_right a]
      · rw [min_eq_right b, max_eq_right hC, abs_sub_comm, abs_of_nonneg (by linarith), abs_sub_comm (1 : ℝ)]
        exact le_trans (by nlinarith) (le_abs_self _)
  · rw [h1]; simp

theorem fin_attained (I : Finset ℕ) {κ : Type} [Fintype κ] {lam : κ → ℝ} (h1 : ∀ x, lam x ≤ 1) {c : ℕ → κ → ℝ}
    (hc : ∀ i ∈ I, ∀ x, 0 ≤ c i x) : ∃ θ₀, ∀ θ, fin I lam c θ₀ ≤ fin I lam c θ := by
  obtain ⟨C, hC, hC1⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, lam x < 1 → 1 ≤ C * (1 - lam x) := by
    refine ⟨∑ x, |(1 - lam x)⁻¹|, sum_nonneg fun x _ => abs_nonneg _, fun x hx => ?_⟩
    have h2 : 0 < 1 - lam x := by linarith
    have h3 := single_le_sum (f := fun x => |(1 - lam x)⁻¹|) (fun x _ => abs_nonneg _) (mem_univ x)
    rw [abs_of_pos (inv_pos.2 h2)] at h3
    have h4 := mul_le_mul_of_nonneg_right h3 h2.le
    rwa [inv_mul_cancel₀ h2.ne'] at h4
  have hK : IsCompact (Set.pi Set.univ fun _ : ℕ => Set.Icc (0 : ℝ) C) := isCompact_univ_pi fun _ => isCompact_Icc
  have hcont : Continuous (fin I lam c) := by
    unfold fin res
    fun_prop
  obtain ⟨θ₀, _, hmin⟩ := hK.exists_isMinOn ⟨fun _ => 0, fun _ _ => ⟨le_rfl, hC⟩⟩ hcont.continuousOn
  refine ⟨θ₀, fun θ => ?_⟩
  refine (hmin (show (fun b => max 0 (min (θ b) C)) ∈ _ from fun b _ =>
    ⟨le_max_left _ _, max_le hC (min_le_right _ _)⟩)).trans ?_
  refine sum_le_sum fun i hi => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hc i hi x)
  rw [← sq_abs, ← sq_abs (res θ i (lam x)), res, res, abs_prod, abs_prod]
  exact pow_le_pow_left₀ (by positivity) (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun b _ =>
    clip_factor hC (hC1 x) (h1 x)) 2

theorem isLeast_of_attained {f : (ℕ → ℝ) → ℝ} (h : ∃ θ₀, ∀ θ, f θ₀ ≤ f θ) : IsLeast (Set.range f) (⨅ θ, f θ) := by
  obtain ⟨θ₀, h⟩ := h
  have h1 : ⨅ θ, f θ = f θ₀ :=
    le_antisymm (ciInf_le ⟨f θ₀, by rintro _ ⟨θ, rfl⟩; exact h θ⟩ θ₀) (le_ciInf h)
  rw [h1]
  exact ⟨⟨θ₀, rfl⟩, by rintro _ ⟨θ, rfl⟩; exact h θ⟩

theorem attained {n d : ℕ} (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (hE : Eᵀ * E = 1) (ν : Measure (Fin d → ℝ))
    (hν : IsWhite ν) (m : ℕ) (w : ℕ → ℝ) (hw : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i) :
    IsLeast (Set.range (sharedLoss k E ν m w)) (sharedOptimum k E ν m w) ∧
    ∀ S, IsLeast (Set.range (sampleLoss k E ν m w S)) (sampleOptimum k E ν m w S) := by
  have hq : 0 ≤ frac k n := by rw [frac]; positivity
  have hc : ∀ i ∈ Icc 2 (m + 1), 0 ≤ w i * frac k n ^ (1 - (i : ℤ)) := fun i hi =>
    mul_nonneg (hw i hi) (zpow_nonneg hq _)
  constructor
  · refine isLeast_of_attained ?_
    obtain ⟨θ₀, h⟩ := fin_attained (Icc 2 (m + 1)) (lam := fun x : Finset (Fin n) × Fin d => (gE E x.1).lam x.2)
      (fun x => (gE_mem hE x.1 x.2).2) (c := fun i x => w i * frac k n ^ (1 - (i : ℤ)) *
        ((if x.1 ∈ (univ : Finset (Fin n)).powersetCard k then 1 else 0) / n.choose k / k)) fun i hi x =>
          mul_nonneg (hc i hi) (by split_ifs <;> positivity)
    refine ⟨θ₀, ?_⟩
    have e : ∀ θ, sharedLoss k E ν m w θ = fin (Icc 2 (m + 1))
        (fun x : Finset (Fin n) × Fin d => (gE E x.1).lam x.2) (fun i x => w i * frac k n ^ (1 - (i : ℤ)) *
          ((if x.1 ∈ (univ : Finset (Fin n)).powersetCard k then 1 else 0) / n.choose k / k)) θ := by
      intro θ
      rw [sharedLoss, fin]
      refine sum_congr rfl fun i _ => ?_
      rw [← univ_product_univ, sum_product, sampleMean, ← sum_filter_add_sum_filter_not univ
        (fun S => S ∈ (univ : Finset (Fin n)).powersetCard k)]
      rw [sum_eq_zero (s := univ.filter fun S => S ∉ (univ : Finset (Fin n)).powersetCard k) fun S hS =>
        sum_eq_zero fun a _ => by simp only [(mem_filter.1 hS).2, ite_false]; ring, add_zero, filter_mem_eq_inter, univ_inter,
        sum_div, sum_div, mul_sum]
      refine sum_congr rfl fun S hS => ?_
      rw [exitError_eq hE hν, (gE E S).sum, sum_div, sum_div, mul_sum]
      exact sum_congr rfl fun a _ => by simp only [hS, ite_true]; ring
    intro θ
    rw [e, e]; exact h θ
  · intro S
    refine isLeast_of_attained ?_
    obtain ⟨θ₀, h⟩ := fin_attained (Icc 2 (m + 1)) (lam := (gE E S).lam) (fun x => (gE_mem hE S x).2)
      (c := fun i _ => w i * frac k n ^ (1 - (i : ℤ)) / k) fun i hi x => div_nonneg (hc i hi) (Nat.cast_nonneg _)
    refine ⟨θ₀, ?_⟩
    have e : ∀ θ, sampleLoss k E ν m w S θ = fin (Icc 2 (m + 1)) (gE E S).lam
        (fun i _ => w i * frac k n ^ (1 - (i : ℤ)) / k) θ := by
      intro θ
      rw [sampleLoss, fin]
      refine sum_congr rfl fun i _ => ?_
      rw [exitError_eq hE hν, (gE E S).sum, sum_div, mul_sum]
      exact sum_congr rfl fun a _ => by ring
    intro θ
    rw [e, e]; exact h θ

end SemicircleCriterionSparseRandomPrincipalSubmatrices
