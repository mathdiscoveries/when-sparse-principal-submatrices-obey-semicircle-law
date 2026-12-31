/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Psd

/-!
# Principal submatrices with zero padding, entries and rows

A principal submatrix is replaced by the matrix of full order that vanishes off the chosen rows and columns.
Spectral sums of functions that vanish at `0` do not change. For a symmetric matrix and `p ≥ 2`, the sum of the
`p`-th powers of the absolute entries and that of the `p`-th powers of the lengths of the rows are at most the sum of
the `p`-th powers of the absolute eigenvalues. For symmetric `A` and `B` with `A B = 0` and `B A = 0` and a function
that vanishes at `0`, the spectral sum of `A + B` is the sum of those of `A` and `B`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `T` with all entries outside the rows and columns in `S` set to `0`. -/
def pad (S : Finset ι) (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if i ∈ S ∧ j ∈ S then T i j else 0

theorem pad_apply (S : Finset ι) (T : Matrix ι ι ℝ) (i j : ι) :
    pad S T i j = if i ∈ S ∧ j ∈ S then T i j else 0 := rfl

theorem pad_of_mem {S : Finset ι} (T : Matrix ι ι ℝ) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    pad S T i j = T i j := by simp [pad_apply, hi, hj]

theorem pad_left {S : Finset ι} (T : Matrix ι ι ℝ) {i j : ι} (hi : i ∉ S) : pad S T i j = 0 := by
  simp [pad_apply, hi]

theorem pad_right {S : Finset ι} (T : Matrix ι ι ℝ) {i j : ι} (hj : j ∉ S) : pad S T i j = 0 := by
  simp [pad_apply, hj]

theorem pad_symm {T : Matrix ι ι ℝ} (hT : T.IsSymm) (S : Finset ι) : (pad S T).IsSymm := by
  ext i j
  simp only [transpose_apply, pad_apply, and_comm (a := j ∈ S), hT.apply i j]

theorem pad_add (S : Finset ι) (A B : Matrix ι ι ℝ) : pad S (A + B) = pad S A + pad S B := by
  ext i j; simp only [pad_apply, Matrix.add_apply]; split_ifs <;> simp

theorem pad_sub (S : Finset ι) (A B : Matrix ι ι ℝ) : pad S (A - B) = pad S A - pad S B := by
  ext i j; simp only [pad_apply, Matrix.sub_apply]; split_ifs <;> simp

theorem pad_smul (S : Finset ι) (c : ℝ) (A : Matrix ι ι ℝ) : pad S (c • A) = c • pad S A := by
  ext i j; simp only [pad_apply, Matrix.smul_apply]; split_ifs <;> simp

theorem pad_pad (S S' : Finset ι) (T : Matrix ι ι ℝ) : pad S (pad S' T) = pad (S ∩ S') T := by
  ext i j
  simp only [pad_apply, mem_inter]
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> by_cases h3 : i ∈ S' <;> by_cases h4 : j ∈ S' <;>
    simp [h1, h2, h3, h4]

theorem pad_univ (T : Matrix ι ι ℝ) : pad univ T = T := by ext i j; simp [pad_apply]

/-- The diagonal projection on the coordinates in `S`. -/
def dg (S : Finset ι) : Matrix ι ι ℝ := diagonal fun i => if i ∈ S then 1 else 0

theorem dg_transpose (S : Finset ι) : (dg S)ᵀ = dg S := by simp [dg]

theorem pad_eq (S : Finset ι) (T : Matrix ι ι ℝ) : pad S T = dg S * T * (dg S)ᵀ := by
  ext i j
  rw [dg_transpose, dg, Matrix.mul_diagonal, Matrix.diagonal_mul, pad_apply]
  by_cases h1 : i ∈ S <;> by_cases h2 : j ∈ S <;> simp [h1, h2]

theorem dg_contr (S : Finset ι) (x : ι → ℝ) : (dg S *ᵥ x) ⬝ᵥ (dg S *ᵥ x) ≤ x ⬝ᵥ x := by
  simp only [dg, dotProduct, mulVec_diagonal]
  refine sum_le_sum fun i _ => ?_
  by_cases h : i ∈ S <;> simp [h, mul_self_nonneg]

theorem spectralSum_pad_le {T : Matrix ι ι ℝ} (hT : T.IsSymm) (S : Finset ι) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) (h0 : f 0 = 0) (hn : ∀ x, 0 ≤ f x) :
    spectralSum (pad S T) f ≤ spectralSum T f := by
  rw [pad_eq]
  exact spectralSum_compress_le hT _ (by rw [dg_transpose]; exact dg_contr S) (dg_contr S) hf h0 hn

theorem Np_pad_le {T : Matrix ι ι ℝ} (hT : T.IsSymm) (S : Finset ι) {p : ℝ} (hp : 1 ≤ p) :
    Np p (pad S T) ≤ Np p T :=
  spectralSum_pad_le hT S (convexOn_abs_rpow hp) (abs_zero_rpow (by linarith))
    fun x => Real.rpow_nonneg (abs_nonneg x) p

theorem Np_pad_mono {T : Matrix ι ι ℝ} (hT : T.IsSymm) {S S' : Finset ι} (h : S ⊆ S') {p : ℝ}
    (hp : 1 ≤ p) : Np p (pad S T) ≤ Np p (pad S' T) := by
  rw [← inter_eq_left.2 h, ← pad_pad]
  exact Np_pad_le (pad_symm hT S') S hp

/-- The inclusion of the coordinates in `S`. -/
def incl (S : Finset ι) : Matrix S ι ℝ := Matrix.of fun s i => if s.1 = i then 1 else 0

/-- The spectral sum of a principal submatrix, for a function that vanishes at `0`. -/
theorem spectralSum_submatrix {T : Matrix ι ι ℝ} (hT : T.IsSymm) (S : Finset ι) {f : ℝ → ℝ}
    (hf : f 0 = 0) :
    spectralSum (T.submatrix (Subtype.val : S → ι) Subtype.val) f = spectralSum (pad S T) f := by
  have h1 : incl S * (incl S)ᵀ = 1 := by
    ext s t
    simp only [incl, Matrix.mul_apply, transpose_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, Matrix.one_apply]
    by_cases h : s = t
    · simp [h]
    · have : ¬(t.1 = s.1) := fun h' => h (Subtype.ext h'.symm)
      simp [h, this]
  have h2 : (incl S)ᵀ * incl S = dg S := by
    ext i j
    simp only [incl, Matrix.mul_apply, transpose_apply, Matrix.of_apply, dg, diagonal_apply]
    by_cases hi : i ∈ S
    · rw [sum_eq_single ⟨i, hi⟩]
      · by_cases hij : i = j <;> simp [hij, hi]
        subst hij; exact hi
      · intro b _ hb
        have : b.1 ≠ i := fun h => hb (Subtype.ext h)
        simp [this]
      · simp
    · rw [sum_eq_zero fun b _ => ?_]
      · simp [hi]
      · have : b.1 ≠ i := fun h => hi (h ▸ b.2)
        simp [this]
  have h3 : T.submatrix (Subtype.val : S → ι) Subtype.val = incl S * T * (incl S)ᵀ := by
    ext s t
    simp only [incl, Matrix.mul_apply, transpose_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul,
      sum_ite_eq, mem_univ, ite_true, mul_ite, mul_one, mul_zero, submatrix_apply]
  refine spectralSum_eq_of_trace ?_ (pad_symm hT S) (fun m => ?_) hf
  · rw [h3]; exact isSymm_mul_mul hT _
  · have h4 : T.submatrix (Subtype.val : S → ι) Subtype.val = incl S * (pad S T * (incl S)ᵀ) := by
      rw [pad_eq, dg_transpose, ← h2, h3]
      simp only [Matrix.mul_assoc, h1, Matrix.mul_one]
      rw [← Matrix.mul_assoc (incl S) (incl S)ᵀ, h1, Matrix.one_mul]
    rw [h4, trace_mul_pow_comm, Matrix.mul_assoc, h2]
    congr 2
    rw [pad_eq, dg_transpose]
    have h5 : dg S * dg S = dg S := by
      rw [dg, diagonal_mul_diagonal]; congr 1; ext i; split_ifs <;> simp
    rw [Matrix.mul_assoc, h5]

/-! ## Entries and rows -/

theorem mul_self_symm {T : Matrix ι ι ℝ} (hT : T.IsSymm) : (T * T).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, hT.eq]

theorem sq_diag {T : Matrix ι ι ℝ} (hT : T.IsSymm) (i : ι) : (T * T) i i = ∑ j, T i j ^ 2 := by
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun j _ => by rw [hT.apply i j, sq]

theorem Np_mul_self {T : Matrix ι ι ℝ} (hT : T.IsSymm) (p : ℝ) : Np (p / 2) (T * T) = Np p T := by
  obtain ⟨e⟩ := exists_eig hT
  have : T * T = e.fn fun x => x * x := by rw [← e.fn_mul, e.fn_id]
  rw [this, Np, e.spectralSum_fn]
  refine spectralSum_congr fun x => ?_
  rw [abs_mul, ← sq, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
  congr 1; push_cast; ring

/-- The rows of a symmetric matrix. -/
theorem sum_row_le_Np {T : Matrix ι ι ℝ} (hT : T.IsSymm) {p : ℝ} (hp : 2 ≤ p) :
    ∑ i, (∑ j, T i j ^ 2) ^ (p / 2) ≤ Np p T := by
  rw [← Np_mul_self hT]
  refine (sum_congr rfl fun i _ => ?_).trans_le
    (sum_diag_le (mul_self_symm hT) (convexOn_abs_rpow (by linarith)))
  rw [sq_diag hT, abs_of_nonneg (sum_nonneg fun j _ => sq_nonneg _)]

theorem sum_rpow_le_rpow_sum (s : Finset κ) (f : κ → ℝ) (hf : ∀ i, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, f i ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (add_le_add le_rfl ih).trans
      (Real.add_rpow_le_rpow_add (hf a) (sum_nonneg fun i _ => hf i) hp)

theorem abs_rpow_eq_sq (x p : ℝ) : |x| ^ p = (x ^ 2) ^ (p / 2) := by
  rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg x)]
  congr 1; push_cast; ring

theorem sum_entry_row (x : ι → ℝ) {p : ℝ} (hp : 2 ≤ p) :
    ∑ j, |x j| ^ p ≤ (∑ j, x j ^ 2) ^ (p / 2) := by
  simp_rw [abs_rpow_eq_sq]
  exact sum_rpow_le_rpow_sum _ _ (fun j => sq_nonneg _) (by linarith)

/-- The entries of a symmetric matrix. -/
theorem sum_entry_le_Np {T : Matrix ι ι ℝ} (hT : T.IsSymm) {p : ℝ} (hp : 2 ≤ p) :
    ∑ i, ∑ j, |T i j| ^ p ≤ Np p T :=
  (sum_le_sum fun i _ => sum_entry_row (T i) hp).trans (sum_row_le_Np hT hp)

/-! ## Matrices with product zero -/

theorem exists_poly (s : Finset ℝ) (h0 : (0 : ℝ) ∈ s) {f : ℝ → ℝ} (hf : f 0 = 0) :
    ∃ (N : ℕ) (c : ℕ → ℝ), ∀ x ∈ s, f x = ∑ m ∈ range N, c m * x ^ (m + 1) := by
  let P : Polynomial ℝ := Lagrange.interpolate s id f
  have hP : ∀ x ∈ s, P.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) f Function.injective_id.injOn hx
  have h1 : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hP 0 h0, hf]
  refine ⟨P.natDegree, fun m => P.coeff (m + 1), fun x hx => ?_⟩
  rw [← hP x hx, Polynomial.eval_eq_sum_range, sum_range_succ', h1]
  simp

theorem Eig.spectralSum_poly {T : Matrix ι ι ℝ} (hT : T.IsSymm) (e : Eig T) {f : ℝ → ℝ} {N : ℕ}
    {c : ℕ → ℝ} (h : ∀ a, f (e.lam a) = ∑ m ∈ range N, c m * e.lam a ^ (m + 1)) :
    spectralSum T f = ∑ m ∈ range N, c m * (T ^ (m + 1)).trace := by
  rw [e.sum, sum_congr rfl fun a _ => h a, sum_comm]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum, ← e.sum fun x => x ^ (m + 1), spectralSum_pow hT]

theorem add_pow_of_mul_zero {A B : Matrix ι ι ℝ} (h1 : A * B = 0) (h2 : B * A = 0) (m : ℕ) :
    (A + B) ^ (m + 1) = A ^ (m + 1) + B ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ih, add_mul, mul_add, mul_add, pow_succ A (m + 1), pow_succ B (m + 1),
      pow_succ A m, pow_succ B m, Matrix.mul_assoc _ A B, Matrix.mul_assoc _ B A, h1, h2]
    simp

theorem spectralSum_direct {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) (h1 : A * B = 0)
    (h2 : B * A = 0) {f : ℝ → ℝ} (hf : f 0 = 0) :
    spectralSum (A + B) f = spectralSum A f + spectralSum B f := by
  obtain ⟨e⟩ := exists_eig hA
  obtain ⟨e'⟩ := exists_eig hB
  obtain ⟨e2⟩ := exists_eig (hA.add hB)
  obtain ⟨N, c, h⟩ := exists_poly
    (insert 0 (univ.image e.lam ∪ univ.image e'.lam ∪ univ.image e2.lam)) (mem_insert_self _ _) hf
  rw [e.spectralSum_poly hA fun a => h _ (by simp), e'.spectralSum_poly hB fun a => h _ (by simp),
    e2.spectralSum_poly (hA.add hB) fun a => h _ (by simp), ← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [add_pow_of_mul_zero h1 h2, Matrix.trace_add, mul_add]

/-! ## Operator bounds -/

/-- The quadratic form of `T` is at most `K` times the squared length in absolute value. -/
def OpLe (T : Matrix ι ι ℝ) (K : ℝ) : Prop := ∀ x, |quad T x| ≤ K * (x ⬝ᵥ x)

theorem Eig.abs_lam_le {T : Matrix ι ι ℝ} (e : Eig T) {K : ℝ} (h : OpLe T K) (a : ι) :
    |e.lam a| ≤ K := by
  have := h (e.u a)
  rwa [e.quad_u, e.norm_u, mul_one] at this

theorem Eig.opLe {T : Matrix ι ι ℝ} (e : Eig T) {K : ℝ} (h : ∀ a, |e.lam a| ≤ K) : OpLe T K := by
  intro x
  rw [e.quad_eq, ← e.parseval x, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (h a) (sq_nonneg _)

theorem OpLe.add {A B : Matrix ι ι ℝ} {K L : ℝ} (hA : OpLe A K) (hB : OpLe B L) :
    OpLe (A + B) (K + L) := fun x => by
  rw [quad_add, add_mul]; exact (abs_add_le _ _).trans (add_le_add (hA x) (hB x))

theorem OpLe.neg {A : Matrix ι ι ℝ} {K : ℝ} (hA : OpLe A K) : OpLe (-A) K := fun x => by
  have : quad (-A) x = -quad A x := by simp [quad]
  rw [this, abs_neg]; exact hA x

theorem OpLe.sub {A B : Matrix ι ι ℝ} {K L : ℝ} (hA : OpLe A K) (hB : OpLe B L) :
    OpLe (A - B) (K + L) := by rw [sub_eq_add_neg]; exact hA.add hB.neg

theorem OpLe.mono {A : Matrix ι ι ℝ} {K L : ℝ} (hA : OpLe A K) (h : K ≤ L) : OpLe A L := fun x =>
  (hA x).trans (mul_le_mul_of_nonneg_right h (sum_nonneg fun _ _ => mul_self_nonneg _))

/-- The bound by absolute row sums. -/
theorem opLe_of_rows {T : Matrix ι ι ℝ} (hT : T.IsSymm) {K : ℝ} (h : ∀ i, ∑ j, |T i j| ≤ K) :
    OpLe T K := by
  intro x
  have h1 : ∀ i j, |x i * T i j * x j| ≤ 1 / 2 * (x i ^ 2 * |T i j|) + 1 / 2 * (x j ^ 2 * |T i j|) := by
    intro i j
    rw [abs_mul, abs_mul]
    have := mul_nonneg (abs_nonneg (T i j)) (sq_nonneg (|x i| - |x j|))
    rw [sub_sq, sq_abs, sq_abs] at this
    linarith
  calc |quad T x| ≤ ∑ i, ∑ j, |x i * T i j * x j| :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, (1 / 2 * (x i ^ 2 * |T i j|) + 1 / 2 * (x j ^ 2 * |T i j|)) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => h1 i j
    _ = ∑ i, x i ^ 2 * ∑ j, |T i j| := by
        simp only [sum_add_distrib, ← mul_sum]
        have : ∑ i, ∑ j, x j ^ 2 * |T i j| = ∑ i, x i ^ 2 * ∑ j, |T i j| := by
          rw [sum_comm]
          refine sum_congr rfl fun i _ => ?_
          rw [mul_sum]
          exact sum_congr rfl fun j _ => by rw [hT.apply i j]
        rw [this]; ring
    _ ≤ ∑ i, x i ^ 2 * K := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (sq_nonneg _)
    _ = K * (x ⬝ᵥ x) := by rw [← sum_mul, mul_comm, dotProduct]; simp_rw [sq]

theorem mulVec_sq_le {T : Matrix ι ι ℝ} (hT : T.IsSymm) {K : ℝ} (h : OpLe T K) (x : ι → ℝ) :
    (T *ᵥ x) ⬝ᵥ (T *ᵥ x) ≤ K ^ 2 * (x ⬝ᵥ x) := by
  obtain ⟨e⟩ := exists_eig hT
  have h1 : (T *ᵥ x) ⬝ᵥ (T *ᵥ x) = quad (T * T) x := by
    rw [quad_eq_dot, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, hT.eq, dotProduct_comm]
  have h2 : T * T = e.fn fun y => y * y := by rw [← e.fn_mul, e.fn_id]
  rw [h1, h2, e.quad_fn, ← e.parseval x, mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have := e.abs_lam_le h a
  nlinarith [abs_mul_abs_self (e.lam a), abs_nonneg (e.lam a)]

/-- A power of higher order through one of lower order, for a matrix with operator bound `K`. -/
theorem Np_le_op {T : Matrix ι ι ℝ} (hT : T.IsSymm) {K : ℝ} (h : OpLe T K) {p q : ℝ} (hp : 0 < p)
    (hq : p ≤ q) : Np q T ≤ K ^ (q - p) * Np p T := by
  obtain ⟨e⟩ := exists_eig hT
  rw [Np, Np, e.sum, e.sum, mul_sum]
  refine sum_le_sum fun a _ => ?_
  have h1 := e.abs_lam_le h a
  rcases (abs_nonneg (e.lam a)).eq_or_lt with h0 | h0
  · rw [← h0, Real.zero_rpow hp.ne', Real.zero_rpow (by linarith), mul_zero]
  · have : |e.lam a| ^ q = |e.lam a| ^ (q - p) * |e.lam a| ^ p := by
      rw [← Real.rpow_add h0]; ring_nf
    rw [this]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow h0.le h1 (by linarith)) (by positivity)

end SemicircleCriterionSparseRandomPrincipalSubmatrices
