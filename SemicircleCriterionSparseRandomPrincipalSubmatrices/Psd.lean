/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Powers
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Positive semidefinite matrices, square roots and small ranks

Superadditivity and monotonicity of the trace of a power, the comparison of square roots, the bound for a
matrix whose quadratic form is dominated by two others, and the bound for matrices of small rank.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem Eig.lam_nonneg {T : Matrix ι ι ℝ} (e : Eig T) (h : ∀ x, 0 ≤ quad T x) (a : ι) :
    0 ≤ e.lam a := by rw [← e.quad_u]; exact h _

/-- For `0 ≤ A ≤ C`, the trace of `A C^(p-1)` in the eigenbasis of `C` is at least `tr A^p`. -/
theorem Np_le_weighted {A C : Matrix ι ι ℝ} (hA : A.IsSymm) (hA0 : ∀ x, 0 ≤ quad A x)
    (hAC : ∀ x, quad A x ≤ quad C x) (e : Eig C) {p : ℝ} (hp : 2 ≤ p) :
    Np p A ≤ ∑ a, e.lam a ^ (p - 1) * quad A (e.u a) := by
  obtain ⟨e'⟩ := exists_eig hA
  have hC : ∀ a, 0 ≤ e.lam a := e.lam_nonneg fun x => (hA0 x).trans (hAC x)
  have hl : ∀ b, 0 ≤ e'.lam b := e'.lam_nonneg hA0
  have key : ∀ b, |e'.lam b| ^ p ≤
      ∑ a, e'.lam b * ((e.u a ⬝ᵥ e'.u b) ^ 2 * e.lam a ^ (p - 1)) := by
    intro b
    have h1 : (∑ a, (e.u a ⬝ᵥ e'.u b) ^ 2 * e.lam a) ^ (p - 1) ≤
        ∑ a, (e.u a ⬝ᵥ e'.u b) ^ 2 * e.lam a ^ (p - 1) :=
      Real.rpow_arith_mean_le_arith_mean_rpow univ _ _ (fun a _ => sq_nonneg _)
        ((e.parseval _).trans (e'.norm_u b)) (fun a _ => hC a) (by linarith)
    rw [← e.quad_eq] at h1
    have h2 : e'.lam b ^ (p - 1) ≤ quad C (e'.u b) ^ (p - 1) := by
      rw [← e'.quad_u b]
      exact Real.rpow_le_rpow (hA0 _) (hAC _) (by linarith)
    rw [← mul_sum, abs_of_nonneg (hl b)]
    calc e'.lam b ^ p = e'.lam b * e'.lam b ^ (p - 1) := by
          rcases (hl b).eq_or_lt with h | h
          · rw [← h, Real.zero_rpow (by linarith), zero_mul]
          · rw [Real.rpow_sub_one h.ne']; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (h2.trans h1) (hl b)
  rw [Np, e'.sum]
  refine (sum_le_sum fun b _ => key b).trans_eq ?_
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [e'.quad_eq, mul_sum]
  exact sum_congr rfl fun b _ => by rw [dotProduct_comm]; ring

/-- Superadditivity of the trace of a power on positive semidefinite matrices. -/
theorem Np_add_ge {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (hA0 : ∀ x, 0 ≤ quad A x)
    (hB0 : ∀ x, 0 ≤ quad B x) {p : ℝ} (hp : 2 ≤ p) : Np p A + Np p B ≤ Np p (A + B) := by
  obtain ⟨e⟩ := exists_eig (hA.add hB)
  have h1 := Np_le_weighted hA hA0 (fun x => by rw [quad_add]; linarith [hB0 x]) e hp
  have h2 := Np_le_weighted hB hB0 (fun x => by rw [quad_add]; linarith [hA0 x]) e hp
  have hl : ∀ a, 0 ≤ e.lam a := e.lam_nonneg fun x => by
    rw [quad_add]; exact add_nonneg (hA0 x) (hB0 x)
  refine (add_le_add h1 h2).trans_eq ?_
  rw [← sum_add_distrib, Np, e.sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_add, ← quad_add, e.quad_u, abs_of_nonneg (hl a)]
  rcases (hl a).eq_or_lt with h | h
  · rw [← h, mul_zero, Real.zero_rpow (by linarith)]
  · rw [Real.rpow_sub_one h.ne']; field_simp

/-- Monotonicity of the trace of a power on positive semidefinite matrices. -/
theorem Np_mono {A C : Matrix ι ι ℝ} (hA : A.IsSymm) (hC : C.IsSymm) (hA0 : ∀ x, 0 ≤ quad A x)
    (hAC : ∀ x, quad A x ≤ quad C x) {p : ℝ} (hp : 2 ≤ p) : Np p A ≤ Np p C := by
  have hB : ∀ x, 0 ≤ quad (C - A) x := fun x => by rw [quad_sub]; linarith [hAC x]
  have := Np_add_ge hA (hC.sub hA) hA0 hB hp
  rw [add_sub_cancel] at this
  linarith [Np_nonneg (hC.sub hA) p]

/-- The step from a bound on quadratic forms to a bound on `p`th powers. -/
theorem Np_le_of_quad {W G G' : Matrix ι ι ℝ} (hW : W.IsSymm) (hG : G.IsSymm) (hG' : G'.IsSymm)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ x, |quad W x| ≤ δ⁻¹ * |quad G x| + δ * |quad G' x|) {p : ℝ}
    (hp : 1 ≤ p) : Np p W ≤ 2 ^ p * (δ⁻¹ ^ p * Np p G + δ ^ p * Np p G') := by
  obtain ⟨e⟩ := exists_eig hW
  have hc := convexOn_abs_rpow hp
  rw [Np, e.sum]
  calc ∑ a, |e.lam a| ^ p ≤
        ∑ a, 2 ^ p * (δ⁻¹ ^ p * |quad G (e.u a)| ^ p + δ ^ p * |quad G' (e.u a)| ^ p) := by
        refine sum_le_sum fun a _ => ?_
        rw [← e.quad_u a]
        have h1 : |quad W (e.u a)| ≤ |(δ⁻¹ * |quad G (e.u a)| + δ * |quad G' (e.u a)| )| :=
          (h _).trans (le_abs_self _)
        refine (Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)).trans
          ((abs_add_rpow_le hp _ _).trans_eq ?_)
        rw [abs_mul, abs_mul, abs_abs, abs_abs, abs_of_pos hδ, abs_of_pos (inv_pos.2 hδ),
          Real.mul_rpow (by positivity) (abs_nonneg _), Real.mul_rpow (by positivity) (abs_nonneg _)]
        ring
    _ = 2 ^ p * (δ⁻¹ ^ p * ∑ a, |quad G (e.u a)| ^ p + δ ^ p * ∑ a, |quad G' (e.u a)| ^ p) := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
    _ ≤ _ := by
        have h1 := sum_quad_basis_le hG e hc
        have h2 := sum_quad_basis_le hG' e hc
        have : (0 : ℝ) < δ⁻¹ := inv_pos.2 hδ
        gcongr
        · exact h1
        · exact h2

theorem dot_sq_le (x y : ι → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    |x ⬝ᵥ y| ≤ 1 / 2 * (δ⁻¹ * (x ⬝ᵥ x) + δ * (y ⬝ᵥ y)) := by
  simp only [dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum, mul_sum, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul]
  have h1 : 0 ≤ δ⁻¹ * (|x i| - δ * |y i|) ^ 2 := by positivity
  have h2 : δ⁻¹ * (|x i| - δ * |y i|) ^ 2 =
      δ⁻¹ * |x i| ^ 2 - 2 * |x i| * |y i| + δ * |y i| ^ 2 := by field_simp; ring
  rw [h2, sq_abs, sq_abs] at h1
  nlinarith

theorem isSymm_mul_tr (P : Matrix κ ι ℝ) : (P * Pᵀ).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_transpose]

theorem isSymm_tr_mul (P : Matrix κ ι ℝ) : (Pᵀ * P).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_transpose]

theorem quad_mul_transpose (P : Matrix κ ι ℝ) (x : κ → ℝ) :
    quad (P * Pᵀ) x = (Pᵀ *ᵥ x) ⬝ᵥ (Pᵀ *ᵥ x) := by
  rw [quad_eq_dot, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose]

theorem quad_mul_transpose_nonneg (P : Matrix κ ι ℝ) (x : κ → ℝ) : 0 ≤ quad (P * Pᵀ) x := by
  rw [quad_mul_transpose]; exact sum_nonneg fun i _ => mul_self_nonneg _

theorem trace_mul_pow_comm (P : Matrix κ ι ℝ) (R : Matrix ι κ ℝ) (m : ℕ) :
    ((P * R) ^ (m + 1)).trace = ((R * P) ^ (m + 1)).trace := by
  have : ∀ m : ℕ, (P * R) ^ (m + 1) = P * (R * P) ^ m * R := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, ih, pow_succ (R * P)]; simp only [Matrix.mul_assoc]
  rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

/-- `P Pᵀ` and `Pᵀ P` have the same nonzero spectrum. -/
theorem spectralSum_mul_transpose (P : Matrix κ ι ℝ) {f : ℝ → ℝ} (hf : f 0 = 0) :
    spectralSum (P * Pᵀ) f = spectralSum (Pᵀ * P) f :=
  spectralSum_eq_of_trace (isSymm_mul_tr P) (isSymm_tr_mul P)
    (trace_mul_pow_comm P Pᵀ) hf

/-- The difference of `P J Pᵀ` and `R J Rᵀ` for a contraction `J`. -/
theorem Np_conj_sub_le {J : Matrix ι ι ℝ} (hJ : J.IsSymm)
    (hJ1 : ∀ x, (J *ᵥ x) ⬝ᵥ (J *ᵥ x) ≤ x ⬝ᵥ x) (P R : Matrix κ ι ℝ) {δ : ℝ} (hδ : 0 < δ) {p : ℝ}
    (hp : 1 ≤ p) : Np p (P * J * Pᵀ - R * J * Rᵀ) ≤
      2 ^ p * (δ⁻¹ ^ p * Np p ((P - R)ᵀ * (P - R)) + δ ^ p * Np p ((P + R)ᵀ * (P + R))) := by
  have h0 : (fun x : ℝ => |x| ^ p) 0 = 0 := abs_zero_rpow (by linarith)
  rw [Np, Np, Np, ← spectralSum_mul_transpose _ h0, ← spectralSum_mul_transpose _ h0]
  refine Np_le_of_quad ((isSymm_mul_mul hJ P).sub (isSymm_mul_mul hJ R))
    (isSymm_mul_tr _) (isSymm_mul_tr _) hδ (fun x => ?_) hp
  have h1 : quad (P * J * Pᵀ - R * J * Rᵀ) x = ((P - R)ᵀ *ᵥ x) ⬝ᵥ (J *ᵥ ((P + R)ᵀ *ᵥ x)) := by
    rw [quad_sub, quad_mul_mul, quad_mul_mul, quad_eq_dot, quad_eq_dot, transpose_sub, transpose_add,
      sub_mulVec, add_mulVec, mulVec_add, sub_dotProduct, dotProduct_add, dotProduct_add]
    have : Pᵀ *ᵥ x ⬝ᵥ J *ᵥ Rᵀ *ᵥ x = Rᵀ *ᵥ x ⬝ᵥ J *ᵥ Pᵀ *ᵥ x := by
      rw [dotProduct_mulVec, ← mulVec_transpose, hJ.eq, dotProduct_comm]
    rw [this]; ring
  rw [h1, abs_of_nonneg (quad_mul_transpose_nonneg _ _), abs_of_nonneg (quad_mul_transpose_nonneg _ _),
    quad_mul_transpose, quad_mul_transpose]
  refine (dot_sq_le _ _ hδ).trans ?_
  have hx : 0 ≤ ((P - R)ᵀ *ᵥ x) ⬝ᵥ ((P - R)ᵀ *ᵥ x) := sum_nonneg fun i _ => mul_self_nonneg _
  have hy : 0 ≤ ((P + R)ᵀ *ᵥ x) ⬝ᵥ ((P + R)ᵀ *ᵥ x) := sum_nonneg fun i _ => mul_self_nonneg _
  have := hJ1 ((P + R)ᵀ *ᵥ x)
  have hi := inv_pos.2 hδ
  nlinarith [mul_nonneg hi.le hx, mul_nonneg hδ.le hy, mul_le_mul_of_nonneg_left this hδ.le]

/-- Comparison of the square roots of two positive semidefinite matrices. -/
theorem Np_sqrt_sub_le {a b : Matrix ι ι ℝ} (ha : a.IsSymm) (hb : b.IsSymm)
    (ha0 : ∀ x, 0 ≤ quad a x) (hb0 : ∀ x, 0 ≤ quad b x) {p : ℝ} (hp : 1 ≤ p) :
    Np p ((a - b) * (a - b)) ≤ Np p (a * a - b * b) := by
  obtain ⟨e⟩ := exists_eig (ha.sub hb)
  have hsq : ∀ {c : Matrix ι ι ℝ}, c.IsSymm → (c * c).IsSymm := fun {c} hc => by
    rw [Matrix.IsSymm, transpose_mul, hc.eq]
  have h1 : (a - b) * (a - b) = e.fn fun x => x * x := by
    rw [← e.fn_mul, e.fn_id]
  rw [h1, Np, e.spectralSum_fn, e.sum]
  refine (sum_le_sum fun c _ => ?_).trans
    (sum_quad_basis_le ((hsq ha).sub (hsq hb)) e (convexOn_abs_rpow hp))
  refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
  have hq : ∀ {d : Matrix ι ι ℝ}, d.IsSymm → ∀ x, quad (d * d) x = (d *ᵥ x) ⬝ᵥ (d *ᵥ x) := by
    intro d hd x
    rw [quad_eq_dot, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hd.eq]
  have hv : (a - b) *ᵥ e.u c = e.lam c • e.u c := by
    ext i
    simp only [mulVec, dotProduct, e.eq, Pi.smul_apply, smul_eq_mul, sum_mul]
    rw [sum_comm, sum_eq_single c]
    · have := e.orth c c
      simp only [ite_true] at this
      calc _ = e.lam c * e.u c i * ∑ j, e.u c j * e.u c j := by
            rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = _ := by rw [this, mul_one]
    · intro b' _ hb'
      have := e.orth b' c
      rw [ite_eq_right hb'] at this
      calc _ = e.lam b' * e.u b' i * ∑ j, e.u b' j * e.u c j := by
            rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
        _ = _ := by rw [this, mul_zero]
    · simp
  have hv' : a *ᵥ e.u c = b *ᵥ e.u c + e.lam c • e.u c := by rw [← hv, sub_mulVec]; abel
  have h2 : quad (a * a - b * b) (e.u c) = e.lam c * (quad a (e.u c) + quad b (e.u c)) := by
    rw [quad_sub, hq ha, hq hb, quad_eq_dot, quad_eq_dot, hv']
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [dotProduct_comm (b *ᵥ e.u c) (e.u c)]
    ring
  have h3 : e.lam c = quad a (e.u c) - quad b (e.u c) := by rw [← quad_sub, e.quad_u]
  have h4 := ha0 (e.u c)
  have h5 := hb0 (e.u c)
  rw [h2, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_of_nonneg (add_nonneg h4 h5), h3, abs_le]
  constructor <;> linarith

/-! ## Interpolation between powers and small ranks -/

theorem rpow_interp {p q : ℝ} (hp : 2 ≤ p) (hq : p ≤ q) (x : ℝ) : |x| ^ p ≤ |x| ^ (2 : ℝ) + |x| ^ q := by
  have hx := abs_nonneg x
  rcases le_total |x| 1 with h | h
  · rcases hx.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
      simp
    · linarith [Real.rpow_le_rpow_of_exponent_ge h0 h hp, Real.rpow_nonneg hx q]
  · linarith [Real.rpow_le_rpow_of_exponent_le h hq, Real.rpow_nonneg hx (2 : ℝ)]

theorem Np_interp {p q : ℝ} (hp : 2 ≤ p) (hq : p ≤ q) {T : Matrix ι ι ℝ} (hT : T.IsSymm) :
    Np p T ≤ Np 2 T + Np q T := by
  rw [Np, Np, Np, ← spectralSum_fadd]
  exact spectralSum_mono hT (rpow_interp hp hq)

theorem rank_eq_spectralSum {T : Matrix ι ι ℝ} (hT : T.IsSymm) :
    (T.rank : ℝ) = spectralSum T (fun x => if x = 0 then 0 else 1) := by
  have h : T.IsHermitian := isHermitian_iff_isSymm.2 hT
  rw [spectralSum_eq_sum h, h.rank_eq_card_non_zero_eigs, Fintype.card_subtype, card_filter]
  push_cast
  exact sum_congr rfl fun i _ => by simp only [ne_eq, ite_not]

/-- The `p`th power of a matrix of small rank, through a higher power. -/
theorem Np_le_rank {p q : ℝ} (hp : 0 < p) (hq : p < q) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ), T.IsSymm →
      Np p T ≤ ε * Np q T + C * T.rank := by
  set c : ℝ := ε⁻¹ ^ (q - p)⁻¹ with hc
  have hc0 : 0 < c := by positivity
  have hcp : ε * c ^ (q - p) = 1 := by
    rw [hc, ← Real.rpow_mul (by positivity), inv_mul_cancel₀ (by linarith), Real.rpow_one,
      mul_inv_cancel₀ hε.ne']
  refine ⟨c ^ p, by positivity, fun ι _ _ T hT => ?_⟩
  rw [rank_eq_spectralSum hT, Np, Np, ← spectralSum_fmul, ← spectralSum_fmul, ← spectralSum_fadd]
  refine spectralSum_mono hT fun x => ?_
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Real.zero_rpow hp.ne', Real.zero_rpow (hp.trans hq).ne']
  · have hx0 : 0 < |x| := abs_pos.2 hx
    simp only [hx, ite_false, mul_one]
    rcases le_total |x| c with h | h
    · have := Real.rpow_le_rpow hx0.le h hp.le
      have : 0 ≤ ε * |x| ^ q := by positivity
      linarith
    · have h1 : c ^ (q - p) ≤ |x| ^ (q - p) := Real.rpow_le_rpow hc0.le h (by linarith)
      have h2 : |x| ^ q = |x| ^ (q - p) * |x| ^ p := by rw [← Real.rpow_add hx0]; ring_nf
      have h3 : 0 < |x| ^ p := by positivity
      have h4 : 1 ≤ ε * |x| ^ (q - p) := by
        rw [← hcp]; exact mul_le_mul_of_nonneg_left h1 hε.le
      have h5 : 0 < c ^ p := by positivity
      rw [h2]
      nlinarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices
