/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Frames
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Near
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.ProbMain

/-!
# Frames as arrays, and their losses as positive functionals

A frame gives an array with constant row energies and bounded spectrum, so that the conditions on rows and spectrum hold
by themselves. The loss of one sample and the shared loss are losses of positive functionals.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

/-! ## The array of a frame -/

section one
variable {n d : ℕ} {E : Matrix (Fin n) (Fin d) ℝ}

theorem frameArray_off {u v : Fin n} (h : u ≠ v) : frameArray E u v = (E * Eᵀ) u v := by
  rw [frameArray, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne h, smul_zero, sub_zero]

theorem quad_frame (E : Matrix (Fin n) (Fin d) ℝ) (x : Fin n → ℝ) :
    quad (frameArray E) x = (Eᵀ *ᵥ x) ⬝ᵥ (Eᵀ *ᵥ x) - (d : ℝ) / n * (x ⬝ᵥ x) := by
  rw [frameArray, quad_sub, quad_smul, quad_eq_dot, quad_eq_dot, one_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

theorem frame_opLe (hE : Eᵀ * E = 1) (hdn : (d : ℝ) / n ≤ 1) : OpLe (frameArray E) 1 := fun x => by
  rw [quad_frame, one_mul]
  have h0 : 0 ≤ (Eᵀ *ᵥ x) ⬝ᵥ (Eᵀ *ᵥ x) := sum_nonneg fun _ _ => mul_self_nonneg _
  have h1 : 0 ≤ (x - E *ᵥ (Eᵀ *ᵥ x)) ⬝ᵥ (x - E *ᵥ (Eᵀ *ᵥ x)) := sum_nonneg fun _ _ => mul_self_nonneg _
  have h2 : (E *ᵥ (Eᵀ *ᵥ x)) ⬝ᵥ (E *ᵥ (Eᵀ *ᵥ x)) = (Eᵀ *ᵥ x) ⬝ᵥ (Eᵀ *ᵥ x) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, hE, one_mulVec]
  have h3 : x ⬝ᵥ (E *ᵥ (Eᵀ *ᵥ x)) = (Eᵀ *ᵥ x) ⬝ᵥ (Eᵀ *ᵥ x) := by rw [dotProduct_mulVec, ← mulVec_transpose]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, dotProduct_comm (E *ᵥ (Eᵀ *ᵥ x)) x, h3] at h1
  have h4 : 0 ≤ x ⬝ᵥ x := sum_nonneg fun _ _ => mul_self_nonneg _
  have h5 : 0 ≤ (d : ℝ) / n := by positivity
  rw [abs_le]
  constructor <;> nlinarith
end one

section seq
variable {n d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ} {α : ℝ} (hF : IsFrame n d E α)
include hF

theorem IsFrame.a_pos (j : ℕ) : 0 < (d j : ℝ) / n j := by
  have h1 : 0 < d j := hF.one_le j
  have h2 : 0 < n j := h1.trans (hF.lt j)
  exact div_pos (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem IsFrame.a_lt (j : ℕ) : (d j : ℝ) / n j < 1 := by
  have h2 : 0 < n j := (Nat.zero_le _).trans_lt (hF.lt j)
  rw [div_lt_one (by exact_mod_cast h2)]; exact_mod_cast hF.lt j

end seq

/-! ## Functionals -/

theorem spectralSum_affine {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} (hT : T.IsSymm) (a r : ℝ) (f : ℝ → ℝ) :
    spectralSum (a • 1 + r • T) f = spectralSum T fun x => f (a + r * x) := by
  obtain ⟨e⟩ := exists_eig hT
  have h1 : a • (1 : Matrix ι ι ℝ) + r • T = e.fn fun x => a + r * x := by
    rw [← e.fn_add, ← fn_smul, e.fn_id, ← fn_one e, fn_smul, mul_one]
  rw [h1, e.spectralSum_fn]

section one
variable {n d : ℕ} {E : Matrix (Fin n) (Fin d) ℝ} {k : ℕ}

theorem sampleMatrix_symm (k : ℕ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (S : Finset (Fin n)) :
    (sampleMatrix k A S).IsSymm := submatrix_symm (hA.smul _) S

theorem block_affine (hq : 0 < frac k n) (S : Finset (Fin n)) :
    block E S = ((d : ℝ) / n) • 1 + √(frac k n) • sampleMatrix k (frameArray E) S := by
  have hr : √(frac k n) ≠ 0 := (Real.sqrt_pos.2 hq).ne'
  ext u v
  simp only [block, sampleMatrix, scaled, frameArray, submatrix_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, mul_inv_cancel_left₀ hr, Matrix.one_apply, Subtype.ext_iff]
  ring

theorem block_sum (hq : 0 < frac k n) (S : Finset (Fin n)) (f : ℝ → ℝ) :
    spectralSum (block E S) f =
      spectralSum (sampleMatrix k (frameArray E) S) fun y => f ((d : ℝ) / n + √(frac k n) * y) := by
  rw [block_affine hq, spectralSum_affine (sampleMatrix_symm k (frameArray_symm E) S)]

/-- The eigenvalues of the sampled block lie in `[0, 1]`. -/
theorem sample_mem (hE : Eᵀ * E = 1) (hq : 0 < frac k n) (S : Finset (Fin n))
    (e : Eig (sampleMatrix k (frameArray E) S)) (a : S) :
    0 ≤ (d : ℝ) / n + √(frac k n) * e.lam a ∧ (d : ℝ) / n + √(frac k n) * e.lam a ≤ 1 := by
  set f : ℝ → ℝ := fun x => if 0 ≤ x ∧ x ≤ 1 then 0 else 1 with hf
  have h0 : ∀ x, 0 ≤ f x := fun x => by simp only [hf]; split_ifs <;> norm_num
  have h1 := gram_block (E := E) S f
  rw [(gE E S).sum, sum_eq_zero fun a _ => ite_eq_left (gE_mem hE S a), block_sum hq, e.sum,
    show f 0 = 0 from ite_eq_left (by norm_num), mul_zero, zero_add] at h1
  have h2 := (sum_eq_zero_iff_of_nonneg fun a _ => h0 _).1 h1.symm a (mem_univ a)
  by_contra h3
  rw [hf] at h2
  simp only [ite_eq_right h3] at h2
  exact one_ne_zero h2

theorem sum_mono_mem (hE : Eᵀ * E = 1) (hq : 0 < frac k n) (S : Finset (Fin n)) {f g : ℝ → ℝ}
    (h : ∀ y, 0 ≤ (d : ℝ) / n + √(frac k n) * y → (d : ℝ) / n + √(frac k n) * y ≤ 1 → f y ≤ g y) :
    spectralSum (sampleMatrix k (frameArray E) S) f ≤ spectralSum (sampleMatrix k (frameArray E) S) g := by
  obtain ⟨e⟩ := exists_eig (sampleMatrix_symm k (frameArray_symm E) S)
  rw [e.sum, e.sum]
  exact sum_le_sum fun a _ => h _ (sample_mem hE hq S e a).1 (sample_mem hE hq S e a).2

/-- The functional of one sample. -/
def sN (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n)) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun g := spectralSum (sampleMatrix k (frameArray E) S) g / k
  map_add' f g := by rw [← add_div]; congr 1; exact spectralSum_fadd _ f g
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, ← mul_div_assoc]; congr 1; exact spectralSum_fmul _ c f

/-- The mean functional. -/
def mN (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun g := sampleMean k fun S => sN k E S g
  map_add' f g := by simp only [map_add, sampleMean_add]
  map_smul' c f := by simp only [map_smul, smul_eq_mul, sampleMean_mul_left, RingHom.id_apply]

/-- The data of the loss of one sample. -/
def sD (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (S : Finset (Fin n)) : Dat :=
  ⟨frac k n, (d : ℝ) / n, ((d : ℝ) - k) / k, sN k E S⟩

/-- The data of the shared loss. -/
def mD (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) : Dat :=
  ⟨frac k n, (d : ℝ) / n, ((d : ℝ) - k) / k, mN k E⟩

variable (hE : Eᵀ * E = 1) (hk : 1 ≤ k) (hkd : k ≤ d) (hdn : d < n)
include hE hk hkd hdn

theorem sD_ok {S : Finset (Fin n)} (hS : #S = k) : (sD k E S).OK := by
  have k0 : (0 : ℝ) < k := by exact_mod_cast hk
  have n0 : (0 : ℝ) < n := by exact_mod_cast (Nat.zero_le _).trans_lt hdn
  have d0 : (0 : ℝ) < d := by exact_mod_cast hk.trans hkd
  have hq : 0 < frac k n := div_pos k0 n0
  refine ⟨hq, ?_, div_pos d0 n0, ?_, div_nonneg (sub_nonneg.2 (by exact_mod_cast hkd)) k0.le, fun f g hfg => ?_, ?_⟩
  · show (k : ℝ) / n ≤ 1
    rw [div_le_one n0]; exact_mod_cast hkd.trans hdn.le
  · show (d : ℝ) / n < 1
    rw [div_lt_one n0]; exact_mod_cast hdn
  · exact div_le_div_of_nonneg_right (sum_mono_mem hE hq S hfg) k0.le
  · show spectralSum (sampleMatrix k (frameArray E) S) (fun _ => 1) / k = 1
    rw [spectralSum_const (sampleMatrix_symm k (frameArray_symm E) S), Fintype.card_coe, hS, mul_one, div_self k0.ne']

theorem mD_ok : (mD k E).OK := by
  have h1 := fun S hS => sD_ok hE hk hkd hdn (S := S) hS
  obtain ⟨S, hS⟩ := (powersetCard_nonempty (s := (univ : Finset (Fin n)))).2 (by simpa using hkd.trans hdn.le : k ≤ #univ)
  have h2 := h1 S (mem_powersetCard.1 hS).2
  refine ⟨h2.q_pos, h2.q_le, h2.a_pos, h2.a_lt, h2.κ_nonneg, fun f g hfg => sampleMean_mono fun S hS =>
    (h1 S hS).mono f g hfg, ?_⟩
  exact (sampleMean_congr fun S hS => (h1 S hS).one).trans (sampleMean_const (hkd.trans hdn.le) 1)

theorem exit_div {ν : Measure (Fin d → ℝ)} (hν : IsWhite ν) {S : Finset (Fin n)} (hS : #S = k) (θ : ℕ → ℝ) (i : ℕ) :
    exitError E ν S θ i / k = (sD k E S).κ * res θ i 0 ^ 2 + (sD k E S).N fun y => res θ i ((sD k E S).lam y) ^ 2 := by
  have hq := (sD_ok hE hk hkd hdn hS).q_pos
  rw [exitError_eq hE hν, gram_block, hS, block_sum hq, add_div]
  congr 1
  show _ = ((d : ℝ) - k) / k * _
  ring

theorem sampleLoss_eq {ν : Measure (Fin d → ℝ)} (hν : IsWhite ν) {S : Finset (Fin n)} (hS : #S = k) (m : ℕ) (w θ : ℕ → ℝ) :
    sampleLoss k E ν m w S θ = (sD k E S).loss m w θ :=
  sum_congr rfl fun i _ => by rw [exit_div hE hk hkd hdn hν hS]; rfl

theorem sharedLoss_eq {ν : Measure (Fin d → ℝ)} (hν : IsWhite ν) (m : ℕ) (w θ : ℕ → ℝ) :
    sharedLoss k E ν m w θ = (mD k E).loss m w θ :=
  sum_congr rfl fun i _ => by
    rw [← sampleMean_div, sampleMean_congr fun S hS => exit_div hE hk hkd hdn hν hS θ i, sampleMean_add]
    congr 2
    exact sampleMean_const (hkd.trans hdn.le) ((mD k E).κ * res θ i 0 ^ 2)

theorem sampleOptimum_eq {ν : Measure (Fin d → ℝ)} (hν : IsWhite ν) {S : Finset (Fin n)} (hS : #S = k) (m : ℕ) (w : ℕ → ℝ) :
    sampleOptimum k E ν m w S = (sD k E S).opt m w := by
  simp only [sampleOptimum, Dat.opt, sampleLoss_eq hE hk hkd hdn hν hS]

theorem sharedOptimum_eq {ν : Measure (Fin d → ℝ)} (hν : IsWhite ν) (m : ℕ) (w : ℕ → ℝ) :
    sharedOptimum k E ν m w = (mD k E).opt m w := by
  simp only [sharedOptimum, Dat.opt, sharedLoss_eq hE hk hkd hdn hν]
end one

end SemicircleCriterionSparseRandomPrincipalSubmatrices
