/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.PertAdd
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Rosenthal
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Size
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Inverse

/-!
# The large part of the spectrum in a sample

The part `H` of a matrix with eigenvalues above a level is written as `D^(1/2) J D^(1/2)` with a sign matrix `J`.
The Gram matrix of the sampled columns of `D^(1/2)` is close to `D` in mean `p`-th power, and it stays close when
a rare set of indices is removed from each sample.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

/-- The data of the statement: a matrix with an eigenbasis, a sample size, and a set removed from each
sample. -/
structure SD (t : ℝ) where
  n : ℕ
  k : ℕ
  X : Matrix (Fin n) (Fin n) ℝ
  e : Eig X
  R : Finset (Fin n) → Finset (Fin n)
  one_le : 1 ≤ k
  le : k ≤ n
  diag : ∀ i, ∑ a, |cut t (e.lam a)| * e.u a i ^ 2 ≤ t * frac k n
  sub : ∀ S, R S ⊆ S

namespace SD
variable {t : ℝ} (d : SD t)

/-- The sampled fraction. -/
def q : ℝ := frac d.k d.n

theorem q_pos : 0 < d.q := frac_pos' d.one_le d.le

/-- The square root of `|H|`. -/
def rt : Matrix (Fin d.n) (Fin d.n) ℝ := d.e.fn fun x => √|cut t x|

/-- `|H|`. -/
def ab : Matrix (Fin d.n) (Fin d.n) ℝ := d.e.fn fun x => |cut t x|

/-- The large part `H` of the matrix. -/
def big : Matrix (Fin d.n) (Fin d.n) ℝ := d.e.fn (cut t)

/-- The sign of `H`. -/
def sg : Matrix (Fin d.n) (Fin d.n) ℝ := d.e.fn fun x => SignType.sign (cut t x)

/-- The columns of the square root, scaled by `q^(-1/2)`. -/
def col (i a : Fin d.n) : ℝ := (√d.q)⁻¹ * d.rt a i

/-- The Gram matrix of the columns in a set. -/
def gr (S : Finset (Fin d.n)) : Matrix (Fin d.n) (Fin d.n) ℝ := gramw (ind S) d.col

/-- The `p`-th power of `H`. -/
def pw (p : ℝ) : ℝ := Np p d.ab

/-- The trace of `|H|`. -/
def tr : ℝ := ∑ a, |cut t (d.e.lam a)|

theorem rt_symm : d.rt.IsSymm := d.e.fn_symm _
theorem ab_symm : d.ab.IsSymm := d.e.fn_symm _
theorem big_symm : d.big.IsSymm := d.e.fn_symm _
theorem sg_symm : d.sg.IsSymm := d.e.fn_symm _

theorem rt_mul_rt : d.rt * d.rt = d.ab := by
  rw [rt, d.e.fn_mul, ab]; congr 1; ext x; exact Real.mul_self_sqrt (abs_nonneg _)

theorem rt_sg_rt : d.rt * d.sg * d.rt = d.big := by
  rw [rt, sg, d.e.fn_mul, d.e.fn_mul, big]; congr 1; ext x
  rw [mul_right_comm, Real.mul_self_sqrt (abs_nonneg _), abs_mul_sign]

theorem sg_contr (x : Fin d.n → ℝ) : (d.sg *ᵥ x) ⬝ᵥ (d.sg *ᵥ x) ≤ x ⬝ᵥ x := by
  have := mulVec_sq_le d.sg_symm ((d.e.fnEig _).opLe (K := 1) fun a => by
    show |((SignType.sign (cut t (d.e.lam a)) : SignType) : ℝ)| ≤ 1
    rcases lt_trichotomy (cut t (d.e.lam a)) 0 with h | h | h
    · simp [sign_neg h]
    · simp [h]
    · simp [sign_pos h]) x
  simpa using this

theorem ab_nonneg (x : Fin d.n → ℝ) : 0 ≤ quad d.ab x := by
  rw [ab, d.e.quad_fn]; exact sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)

theorem rt_nonneg (x : Fin d.n → ℝ) : 0 ≤ quad d.rt x := by
  rw [rt, d.e.quad_fn]; exact sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

theorem tr_nonneg : 0 ≤ d.tr := sum_nonneg fun a _ => abs_nonneg _

theorem pw_nonneg (p : ℝ) : 0 ≤ d.pw p := Np_nonneg d.ab_symm p

theorem pw_eq (p : ℝ) : d.pw p = Np p d.big := by
  rw [pw, ab, big, Np, Np, d.e.spectralSum_fn, d.e.spectralSum_fn]
  exact spectralSum_congr fun x => by rw [abs_abs]

theorem col_dot (i : Fin d.n) : d.col i ⬝ᵥ d.col i = (∑ a, |cut t (d.e.lam a)| * d.e.u a i ^ 2) / d.q := by
  have h1 : ∑ a, d.rt a i ^ 2 = ∑ a, |cut t (d.e.lam a)| * d.e.u a i ^ 2 := by
    have h2 : (d.rt * d.rt) i i = ∑ a, d.rt i a ^ 2 := sq_diag d.rt_symm i
    rw [d.rt_mul_rt, show d.ab i i = _ from (d.e.fnEig _).eq i i] at h2
    calc _ = ∑ a, d.rt i a ^ 2 := sum_congr rfl fun a _ => by rw [d.rt_symm.apply]
      _ = _ := by rw [← h2]; exact sum_congr rfl fun a _ => by rw [sq]; rfl
  rw [← h1, dotProduct, div_eq_inv_mul, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [col, mul_mul_mul_comm, ← mul_inv, Real.mul_self_sqrt d.q_pos.le, sq]

theorem col_dot_nonneg (i : Fin d.n) : 0 ≤ d.col i ⬝ᵥ d.col i := sum_nonneg fun a _ => mul_self_nonneg _

theorem col_dot_le (i : Fin d.n) : d.col i ⬝ᵥ d.col i ≤ t := by
  rw [col_dot, div_le_iff₀ d.q_pos]; exact d.diag i

theorem sum_col_dot : d.q * ∑ i, d.col i ⬝ᵥ d.col i = d.tr := by
  simp only [col_dot, ← sum_div]
  rw [mul_div_cancel₀ _ d.q_pos.ne', sum_comm, tr]
  refine sum_congr rfl fun a _ => ?_
  have := d.e.orth a a
  rw [ite_eq_left rfl] at this
  rw [← mul_sum]
  simp only [sq, this, mul_one]

theorem gramw_col (c : Fin d.n → ℝ) (a b : Fin d.n) :
    gramw c d.col a b = d.q⁻¹ * ∑ i, d.rt a i * c i * d.rt i b := by
  rw [gramw, of_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [col, col, d.rt_symm.apply i b, show d.q⁻¹ = (√d.q)⁻¹ * (√d.q)⁻¹ by
    rw [← mul_inv, Real.mul_self_sqrt d.q_pos.le]]
  ring

theorem gramw_q : gramw (fun _ => d.q) d.col = d.ab := by
  ext a b
  rw [gramw_col, ← d.rt_mul_rt, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have := d.q_pos.ne'
  field_simp

theorem gr_symm (S : Finset (Fin d.n)) : (d.gr S).IsSymm := gramw_symm _ _

theorem gr_nonneg (S : Finset (Fin d.n)) (x : Fin d.n → ℝ) : 0 ≤ quad (d.gr S) x :=
  quad_gramw_nonneg (ind_nonneg S) _ x

/-- The Gram matrix as a product. -/
def am (S : Finset (Fin d.n)) : Matrix (Fin d.n) (Fin d.n) ℝ := (√d.q)⁻¹ • (dg S * d.rt)

theorem am_apply (S : Finset (Fin d.n)) (i j : Fin d.n) : d.am S i j = (√d.q)⁻¹ * (ind S i * d.rt i j) := by
  rw [am, Matrix.smul_apply, smul_eq_mul, dg, diagonal_mul]; rfl

theorem inv_sq : (√d.q)⁻¹ * (√d.q)⁻¹ = d.q⁻¹ := by rw [← mul_inv, Real.mul_self_sqrt d.q_pos.le]

theorem ind_sq {ι : Type} [DecidableEq ι] (S : Finset ι) (i : ι) : ind S i * ind S i = ind S i := by
  rw [ind]; split_ifs <;> simp

/-- `(a_S ± a_{S'})ᵀ (a_S ± a_{S'})` as a Gram matrix. -/
theorem am_gram (S S' : Finset (Fin d.n)) (ε : ℝ) :
    (d.am S + ε • d.am S')ᵀ * (d.am S + ε • d.am S') =
      gramw (fun i => (ind S i + ε * ind S' i) ^ 2) d.col := by
  ext a b
  rw [gramw_col, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [transpose_apply, Matrix.add_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, am_apply,
    am_apply, am_apply, am_apply, d.rt_symm.apply a i, ← d.inv_sq]
  simp only [smul_eq_mul]
  ring

theorem am_self (S : Finset (Fin d.n)) : (d.am S)ᵀ * d.am S = d.gr S := by
  have := d.am_gram S S 0
  rw [zero_smul, add_zero] at this
  rw [this, gr]; congr 1; ext i; rw [zero_mul, add_zero, sq, ind_sq]

theorem am_conj (S : Finset (Fin d.n)) : d.am S * d.sg * (d.am S)ᵀ = pad S (d.q⁻¹ • d.big) := by
  rw [pad_smul, pad_eq, ← d.rt_sg_rt, am, transpose_smul, transpose_mul, d.rt_symm.eq, smul_mul_assoc,
    smul_mul_assoc, mul_smul_comm, smul_smul, d.inv_sq]
  congr 1
  simp only [Matrix.mul_assoc]

/-- An eigenbasis of the Gram matrix. -/
def grEig (S : Finset (Fin d.n)) : Eig (d.gr S) := (exists_eig (d.gr_symm S)).some

/-- The square root of the Gram matrix. -/
def grt (S : Finset (Fin d.n)) : Matrix (Fin d.n) (Fin d.n) ℝ := (d.grEig S).fn fun x => √x

theorem grt_symm (S : Finset (Fin d.n)) : (d.grt S).IsSymm := (d.grEig S).fn_symm _

theorem grt_nonneg (S : Finset (Fin d.n)) (x : Fin d.n → ℝ) : 0 ≤ quad (d.grt S) x := by
  rw [grt, (d.grEig S).quad_fn]; exact sum_nonneg fun a _ => mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

theorem grt_mul (S : Finset (Fin d.n)) : d.grt S * d.grt S = d.gr S := by
  rw [grt, (d.grEig S).fn_mul]
  ext i j
  rw [((d.grEig S).fnEig _).eq, (d.grEig S).eq]
  refine sum_congr rfl fun a _ => ?_
  show √((d.grEig S).lam a) * √((d.grEig S).lam a) * _ = _
  rw [Real.mul_self_sqrt ((d.grEig S).lam_nonneg (d.gr_nonneg S) a)]; rfl

/-- The sampled part of `H` has the nonzero spectrum of `G^(1/2) J G^(1/2)`. -/
theorem spec_pad (S : Finset (Fin d.n)) {f : ℝ → ℝ} (hf : f 0 = 0) :
    spectralSum (pad S (d.q⁻¹ • d.big)) f = spectralSum (d.grt S * d.sg * (d.grt S)ᵀ) f := by
  refine spectralSum_eq_of_trace (pad_symm (d.big_symm.smul _) S) (isSymm_mul_mul d.sg_symm _) (fun m => ?_) hf
  rw [← am_conj, trace_mul_pow_comm, ← Matrix.mul_assoc, d.am_self, trace_mul_pow_comm (d.grt S * d.sg),
    (d.grt_symm S).eq, ← Matrix.mul_assoc, d.grt_mul]

/-! ## Smallness relative to the `p`-th power -/

/-- The conditions on the size, the fraction and the removed sets. -/
def Good (c : ℝ) (k0 : ℕ) : Prop := k0 ≤ d.k ∧ d.q ≤ 1 / 2 ∧
  ∀ i, sampleMean d.k (fun S => ind (d.R S) i) ≤ c * d.q

end SD

/-- A quantity that is at most `ε pw + C tr` for good data, for every `ε`. -/
def Sm (t p : ℝ) (Q : SD t → ℝ) : Prop := ∀ ε : ℝ, 0 < ε → ∃ (C c : ℝ) (k0 : ℕ), 0 ≤ C ∧ 0 < c ∧
  ∀ d : SD t, d.Good c k0 → Q d ≤ ε * d.pw p + C * d.tr

/-- A quantity that is at most a constant times `pw + tr` for good data. -/
def Bd (t p : ℝ) (Q : SD t → ℝ) : Prop := ∃ (A c : ℝ) (k0 : ℕ), 0 ≤ A ∧ 0 < c ∧
  ∀ d : SD t, d.Good c k0 → Q d ≤ A * (d.pw p + d.tr)

theorem SD.Good.mono {t : ℝ} {d : SD t} {c c' : ℝ} {k0 k1 : ℕ} (h : d.Good c k0) (hc : c ≤ c') (hk : k1 ≤ k0) :
    d.Good c' k1 :=
  ⟨hk.trans h.1, h.2.1, fun i => (h.2.2 i).trans (mul_le_mul_of_nonneg_right hc d.q_pos.le)⟩

variable {t p : ℝ}

theorem Sm.bd {Q : SD t → ℝ} (h : Sm t p Q) : Bd t p Q := by
  obtain ⟨C, c, k0, hC, hc, H⟩ := h 1 one_pos
  refine ⟨1 + C, c, k0, by positivity, hc, fun d hd => (H d hd).trans ?_⟩
  nlinarith [mul_nonneg hC (d.pw_nonneg p), d.tr_nonneg]

theorem Bd.mono {Q Q' : SD t → ℝ} (h : Bd t p Q) (hQ : ∀ d, Q' d ≤ Q d) : Bd t p Q' := by
  obtain ⟨A, c, k0, hA, hc, H⟩ := h
  exact ⟨A, c, k0, hA, hc, fun d hd => (hQ d).trans (H d hd)⟩

theorem Bd.add {Q Q' : SD t → ℝ} (h : Bd t p Q) (h' : Bd t p Q') : Bd t p fun d => Q d + Q' d := by
  obtain ⟨A, c, k0, hA, hc, H⟩ := h
  obtain ⟨A', c', k0', hA', hc', H'⟩ := h'
  refine ⟨A + A', min c c', max k0 k0', by positivity, lt_min hc hc', fun d hd => ?_⟩
  have h1 := H d (hd.mono (min_le_left _ _) (le_max_left _ _))
  have h2 := H' d (hd.mono (min_le_right _ _) (le_max_right _ _))
  linarith

theorem bd_pw : Bd t p fun d => d.pw p :=
  ⟨1, 1, 0, zero_le_one, one_pos, fun d _ => by linarith [d.tr_nonneg]⟩

/-- A quantity bounded by a large multiple of a small one plus a small multiple of a bounded one is small. -/
theorem sm_of {Q Q1 Q2 : SD t → ℝ} (h1 : Sm t p Q1) (h2 : Bd t p Q2)
    (H : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 0 ≤ A ∧ ∀ d, Q d ≤ A * Q1 d + δ * Q2 d) : Sm t p Q := by
  intro ε hε
  obtain ⟨A2, c2, k2, hA2, hc2, H2⟩ := h2
  obtain ⟨A, hA, HA⟩ := H (ε / (2 * (A2 + 1))) (by positivity)
  obtain ⟨C1, c1, k1, hC1, hc1, H1⟩ := h1 (ε / (2 * (A + 1))) (by positivity)
  refine ⟨A * C1 + ε / (2 * (A2 + 1)) * A2, min c1 c2, max k1 k2, by positivity, lt_min hc1 hc2,
    fun d hd => (HA d).trans ?_⟩
  have h3 := mul_le_mul_of_nonneg_left (H1 d (hd.mono (min_le_left _ _) (le_max_left _ _))) hA
  have h4 := mul_le_mul_of_nonneg_left (H2 d (hd.mono (min_le_right _ _) (le_max_right _ _)))
    (by positivity : 0 ≤ ε / (2 * (A2 + 1)))
  have h5 : A * (ε / (2 * (A + 1)) * d.pw p) ≤ ε / 2 * d.pw p := by
    have : A * (ε / (2 * (A + 1)) * d.pw p) = A / (A + 1) * (ε / 2 * d.pw p) := by field_simp
    rw [this]
    exact mul_le_of_le_one_left (mul_nonneg (by positivity) (d.pw_nonneg p))
      ((div_le_one (by linarith)).2 (by linarith))
  have h6 : ε / (2 * (A2 + 1)) * (A2 * d.pw p) ≤ ε / 2 * d.pw p := by
    have : ε / (2 * (A2 + 1)) * (A2 * d.pw p) = A2 / (A2 + 1) * (ε / 2 * d.pw p) := by field_simp
    rw [this]
    exact mul_le_of_le_one_left (mul_nonneg (by positivity) (d.pw_nonneg p))
      ((div_le_one (by linarith)).2 (by linarith))
  nlinarith

theorem Sm.mono {Q Q' : SD t → ℝ} (h : Sm t p Q) (hQ : ∀ d, Q' d ≤ Q d) : Sm t p Q' := fun ε hε => by
  obtain ⟨C, c, k0, hC, hc, H⟩ := h ε hε
  exact ⟨C, c, k0, hC, hc, fun d hd => (hQ d).trans (H d hd)⟩

theorem Sm.add {Q Q' : SD t → ℝ} (h : Sm t p Q) (h' : Sm t p Q') : Sm t p fun d => Q d + Q' d := fun ε hε => by
  obtain ⟨C, c, k0, hC, hc, H⟩ := h (ε / 2) (by linarith)
  obtain ⟨C', c', k0', hC', hc', H'⟩ := h' (ε / 2) (by linarith)
  refine ⟨C + C', min c c', max k0 k0', by positivity, lt_min hc hc', fun d hd => ?_⟩
  have h1 := H d (hd.mono (min_le_left _ _) (le_max_left _ _))
  have h2 := H' d (hd.mono (min_le_right _ _) (le_max_right _ _))
  linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices
