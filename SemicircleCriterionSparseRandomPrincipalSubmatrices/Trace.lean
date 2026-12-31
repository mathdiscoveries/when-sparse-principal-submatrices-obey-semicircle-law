/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Spectral
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Normed.Module.Convex

/-!
# Trace inequalities for spectral sums

An eigenbasis of a real symmetric matrix, the comparison of spectral sums through powers of traces, and
the inequalities that follow from Jensen's inequality in an eigenbasis: compression by a contraction, sums
of two matrices, diagonal entries, and the coupling of two spectra by squared overlaps.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- An orthonormal eigenbasis `u a` of a real symmetric matrix, with eigenvalues `lam a`. -/
structure Eig (T : Matrix ι ι ℝ) where
  lam : ι → ℝ
  u : ι → ι → ℝ
  orth : ∀ a b, ∑ i, u a i * u b i = if a = b then 1 else 0
  compl : ∀ i j, ∑ a, u a i * u a j = if i = j then 1 else 0
  eq : ∀ i j, T i j = ∑ a, lam a * (u a i * u a j)
  sum : ∀ f : ℝ → ℝ, spectralSum T f = ∑ a, f (lam a)

theorem exists_eig {T : Matrix ι ι ℝ} (hT : T.IsSymm) : Nonempty (Eig T) := by
  have h : T.IsHermitian := isHermitian_iff_isSymm.2 hT
  let U : Matrix ι ι ℝ := h.eigenvectorUnitary
  have h1 : U * Uᵀ = 1 := Unitary.coe_mul_star_self h.eigenvectorUnitary
  have h2 : Uᵀ * U = 1 := Unitary.coe_star_mul_self h.eigenvectorUnitary
  have h3 : T = U * diagonal h.eigenvalues * Uᵀ := by
    have := h.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    exact this
  refine ⟨⟨h.eigenvalues, fun a i => U i a, fun a b => ?_, fun i j => ?_, fun i j => ?_,
    spectralSum_eq_sum h⟩⟩
  · have := congrFun (congrFun h2 a) b
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · have := congrFun (congrFun h1 i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  · have := congrFun (congrFun h3 i) j
    rw [this, Matrix.mul_apply]
    refine sum_congr rfl fun a _ => ?_
    rw [Matrix.mul_diagonal, transpose_apply]
    ring

theorem spectralSum_congr {T : Matrix ι ι ℝ} {f g : ℝ → ℝ} (h : ∀ x, f x = g x) :
    spectralSum T f = spectralSum T g := by rw [funext h]

/-- A symmetric matrix written in an orthonormal basis has the given coefficients as eigenvalues. -/
def Eig.ofBasis {T : Matrix ι ι ℝ} (mu : ι → ℝ) (u : ι → ι → ℝ)
    (h1 : ∀ a b, ∑ i, u a i * u b i = if a = b then 1 else 0)
    (h2 : ∀ i j, ∑ a, u a i * u a j = if i = j then 1 else 0)
    (h3 : ∀ i j, T i j = ∑ a, mu a * (u a i * u a j)) : Eig T where
  lam := mu
  u := u
  orth := h1
  compl := h2
  eq := h3
  sum f := by
    let U : Matrix ι ι ℝ := Matrix.of fun i a => u a i
    have hU : Uᵀ * U = 1 := by
      ext a b
      simp only [Matrix.mul_apply, transpose_apply, U, Matrix.of_apply, h1, Matrix.one_apply]
    have hT : T = U * diagonal mu * Uᵀ := by
      ext i j
      rw [h3, Matrix.mul_apply]
      refine sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_diagonal, transpose_apply]
      simp only [U, Matrix.of_apply]
      ring
    rw [spectralSum, hT, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
    have : (∏ a, (Polynomial.X - Polynomial.C (mu a))).roots = univ.val.map mu := by
      rw [← Polynomial.roots_multiset_prod_X_sub_C (univ.val.map mu), Multiset.map_map]
      rfl
    rw [this, Multiset.map_map]
    rfl

/-- The matrix `f(T)` in the eigenbasis `e`. -/
def Eig.fn {T : Matrix ι ι ℝ} (e : Eig T) (f : ℝ → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => ∑ a, f (e.lam a) * (e.u a i * e.u a j)

/-- `f(T)` has the same eigenbasis, with eigenvalues `f λ`. -/
def Eig.fnEig {T : Matrix ι ι ℝ} (e : Eig T) (f : ℝ → ℝ) : Eig (e.fn f) :=
  Eig.ofBasis (fun a => f (e.lam a)) e.u e.orth e.compl fun _ _ => rfl

theorem Eig.fn_symm {T : Matrix ι ι ℝ} (e : Eig T) (f : ℝ → ℝ) : (e.fn f).IsSymm := by
  ext i j
  simp only [Eig.fn, transpose_apply, Matrix.of_apply]
  exact sum_congr rfl fun a _ => by ring

theorem Eig.fn_mul {T : Matrix ι ι ℝ} (e : Eig T) (f g : ℝ → ℝ) :
    e.fn f * e.fn g = e.fn fun x => f x * g x := by
  ext i j
  simp only [Eig.fn, Matrix.mul_apply, Matrix.of_apply, sum_mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  have : ∀ b, ∑ l, f (e.lam a) * (e.u a i * e.u a l) * (g (e.lam b) * (e.u b l * e.u b j)) =
      f (e.lam a) * e.u a i * g (e.lam b) * e.u b j * (if a = b then 1 else 0) := by
    intro b
    rw [← e.orth, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
  ring

theorem Eig.fn_id {T : Matrix ι ι ℝ} (e : Eig T) : e.fn (fun x => x) = T := by
  ext i j
  rw [e.eq]; rfl

theorem Eig.fn_add {T : Matrix ι ι ℝ} (e : Eig T) (f g : ℝ → ℝ) :
    e.fn f + e.fn g = e.fn fun x => f x + g x := by
  ext i j
  simp only [Eig.fn, Matrix.add_apply, Matrix.of_apply, ← sum_add_distrib, add_mul]

theorem Eig.fn_sub {T : Matrix ι ι ℝ} (e : Eig T) (f g : ℝ → ℝ) :
    e.fn f - e.fn g = e.fn fun x => f x - g x := by
  ext i j
  simp only [Eig.fn, Matrix.sub_apply, Matrix.of_apply, ← sum_sub_distrib, sub_mul]

theorem Eig.spectralSum_fn {T : Matrix ι ι ℝ} (e : Eig T) (f g : ℝ → ℝ) :
    spectralSum (e.fn f) g = spectralSum T fun x => g (f x) := by
  rw [(e.fnEig f).sum, e.sum]; rfl

theorem spectralSum_smul {T : Matrix ι ι ℝ} (hT : T.IsSymm) (c : ℝ) (f : ℝ → ℝ) :
    spectralSum (c • T) f = spectralSum T fun x => f (c * x) := by
  obtain ⟨e⟩ := exists_eig hT
  have : c • T = e.fn fun x => c * x := by
    ext i j
    simp only [Matrix.smul_apply, e.eq, Eig.fn, Matrix.of_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [this, e.spectralSum_fn]

theorem spectralSum_neg {T : Matrix ι ι ℝ} (hT : T.IsSymm) (f : ℝ → ℝ) :
    spectralSum (-T) f = spectralSum T fun x => f (-x) := by
  have : -T = (-1 : ℝ) • T := by simp
  rw [this, spectralSum_smul hT]
  exact spectralSum_congr fun x => by rw [neg_one_mul]

/-- The quadratic form of `T` at `x`. -/
def quad (T : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, x i * T i j * x j

theorem quad_add (A B : Matrix ι ι ℝ) (x : ι → ℝ) : quad (A + B) x = quad A x + quad B x := by
  simp only [quad, Matrix.add_apply, mul_add, add_mul, sum_add_distrib]

theorem quad_sub (A B : Matrix ι ι ℝ) (x : ι → ℝ) : quad (A - B) x = quad A x - quad B x := by
  simp only [quad, Matrix.sub_apply, mul_sub, sub_mul, sum_sub_distrib]

theorem quad_smul (c : ℝ) (A : Matrix ι ι ℝ) (x : ι → ℝ) : quad (c • A) x = c * quad A x := by
  simp only [quad, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem quad_sum {β : Type} (s : Finset β) (A : β → Matrix ι ι ℝ) (x : ι → ℝ) :
    quad (∑ b ∈ s, A b) x = ∑ b ∈ s, quad (A b) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quad]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, quad_add, ih]

theorem quad_eq_dot (A : Matrix ι ι ℝ) (x : ι → ℝ) : quad A x = x ⬝ᵥ A *ᵥ x := by
  simp only [quad, dotProduct, mulVec, mul_sum, mul_assoc]

/-- `(xᵀ y)²` summed over an eigenbasis. -/
theorem Eig.parseval {T : Matrix ι ι ℝ} (e : Eig T) (x : ι → ℝ) :
    ∑ a, (e.u a ⬝ᵥ x) ^ 2 = x ⬝ᵥ x := by
  have : ∀ a, (e.u a ⬝ᵥ x) ^ 2 = ∑ i, ∑ j, x i * x j * (e.u a i * e.u a j) := by
    intro a
    rw [sq, dotProduct, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp only [this]
  rw [sum_comm]
  simp_rw [sum_comm (s := univ) (t := univ) (f := fun a j => x _ * x j * (e.u a _ * e.u a j)),
    ← mul_sum, e.compl]
  simp [dotProduct]

theorem Eig.quad_eq {T : Matrix ι ι ℝ} (e : Eig T) (x : ι → ℝ) :
    quad T x = ∑ a, (e.u a ⬝ᵥ x) ^ 2 * e.lam a := by
  have : ∀ a, (e.u a ⬝ᵥ x) ^ 2 * e.lam a = ∑ i, ∑ j, x i * (e.lam a * (e.u a i * e.u a j)) * x j := by
    intro a
    rw [sq, dotProduct, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun j _ => by ring
  simp only [this, quad, e.eq]
  rw [sum_comm (s := univ) (t := univ) (f := fun a i => ∑ j, x i * (e.lam a * (e.u a i * e.u a j)) * x j)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm (s := univ) (t := univ) (f := fun a j => x i * (e.lam a * (e.u a i * e.u a j)) * x j)]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum, sum_mul]

theorem Eig.quad_fn {T : Matrix ι ι ℝ} (e : Eig T) (f : ℝ → ℝ) (x : ι → ℝ) :
    quad (e.fn f) x =
      ∑ a, (e.u a ⬝ᵥ x) ^ 2 * f (e.lam a) := (e.fnEig f).quad_eq x

theorem Eig.norm_u {T : Matrix ι ι ℝ} (e : Eig T) (a : ι) : e.u a ⬝ᵥ e.u a = 1 := by
  simpa [dotProduct] using e.orth a a

theorem Eig.quad_u {T : Matrix ι ι ℝ} (e : Eig T) (a : ι) :
    quad T (e.u a) = e.lam a := by
  rw [e.quad_eq, sum_eq_single a]
  · rw [e.norm_u]; simp
  · intro b _ hb
    have : e.u b ⬝ᵥ e.u a = 0 := by simpa [dotProduct, hb] using e.orth b a
    rw [this]; simp
  · simp

theorem Eig.pow {T : Matrix ι ι ℝ} (e : Eig T) (m : ℕ) (i j : ι) :
    (T ^ m) i j = ∑ a, e.lam a ^ m * (e.u a i * e.u a j) := by
  induction m generalizing i j with
  | zero => simp [Matrix.one_apply, e.compl]
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [ih, e.eq, sum_mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    have : ∀ b, ∑ l, e.lam a ^ m * (e.u a i * e.u a l) * (e.lam b * (e.u b l * e.u b j)) =
        e.lam a ^ m * e.u a i * e.lam b * e.u b j * (if a = b then 1 else 0) := by
      intro b
      rw [← e.orth, mul_sum]
      exact sum_congr rfl fun l _ => by ring
    simp only [this, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]
    ring

theorem spectralSum_pow {T : Matrix ι ι ℝ} (hT : T.IsSymm) (m : ℕ) :
    spectralSum T (fun x => x ^ m) = (T ^ m).trace := by
  obtain ⟨e⟩ := exists_eig hT
  simp only [e.sum, Matrix.trace, Matrix.diag, e.pow]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum]
  have := e.norm_u a
  rw [dotProduct] at this
  rw [this, mul_one]

theorem spectralSum_mono {T : Matrix ι ι ℝ} (hT : T.IsSymm) {f g : ℝ → ℝ} (h : ∀ x, f x ≤ g x) :
    spectralSum T f ≤ spectralSum T g := by
  obtain ⟨e⟩ := exists_eig hT
  simp only [e.sum]
  exact sum_le_sum fun a _ => h _

theorem spectralSum_nonneg {T : Matrix ι ι ℝ} (hT : T.IsSymm) {f : ℝ → ℝ} (h : ∀ x, 0 ≤ f x) :
    0 ≤ spectralSum T f := by
  obtain ⟨e⟩ := exists_eig hT
  rw [e.sum]
  exact sum_nonneg fun a _ => h _

theorem spectralSum_fadd (T : Matrix ι ι ℝ) (f g : ℝ → ℝ) :
    spectralSum T (fun x => f x + g x) = spectralSum T f + spectralSum T g :=
  Multiset.sum_map_add

theorem spectralSum_fsub (T : Matrix ι ι ℝ) (f g : ℝ → ℝ) :
    spectralSum T (fun x => f x - g x) = spectralSum T f - spectralSum T g :=
  Multiset.sum_map_sub

theorem spectralSum_fmul (T : Matrix ι ι ℝ) (c : ℝ) (f : ℝ → ℝ) :
    spectralSum T (fun x => c * f x) = c * spectralSum T f :=
  Multiset.sum_map_mul_left

/-- Two symmetric matrices whose powers have the same traces have the same spectral sums of every
function that vanishes at `0`. The sizes may differ. -/
theorem spectralSum_eq_of_trace {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    (h : ∀ m : ℕ, (A ^ (m + 1)).trace = (B ^ (m + 1)).trace) {f : ℝ → ℝ} (hf : f 0 = 0) :
    spectralSum A f = spectralSum B f := by
  obtain ⟨e⟩ := exists_eig hA
  obtain ⟨e'⟩ := exists_eig hB
  let s : Finset ℝ := insert 0 (univ.image e.lam ∪ univ.image e'.lam)
  let P : Polynomial ℝ := Lagrange.interpolate s id f
  have hP : ∀ x ∈ s, P.eval x = f x := fun x hx =>
    Lagrange.eval_interpolate_at_node (v := id) f Function.injective_id.injOn hx
  have h0 : P.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hP 0 (mem_insert_self _ _), hf]
  have key : ∀ x ∈ s, f x = ∑ m ∈ range P.natDegree, P.coeff (m + 1) * x ^ (m + 1) := by
    intro x hx
    rw [← hP x hx, Polynomial.eval_eq_sum_range, sum_range_succ', h0]
    simp
  rw [e.sum, e'.sum,
    sum_congr rfl fun a _ => key (e.lam a) (by simp [s]),
    sum_congr rfl fun a _ => key (e'.lam a) (by simp [s]), sum_comm,
    sum_comm (s := univ)]
  refine sum_congr rfl fun m _ => ?_
  rw [← mul_sum, ← mul_sum, ← e.sum (fun x => x ^ (m + 1)), ← e'.sum (fun x => x ^ (m + 1)),
    spectralSum_pow hA, spectralSum_pow hB, h]

/-! ## Jensen's inequality in an eigenbasis -/

theorem jensen_sub {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (h0 : f 0 = 0) {w x : ι → ℝ}
    (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a ≤ 1) : f (∑ a, w a * x a) ≤ ∑ a, w a * f (x a) := by
  have := hf.map_sum_le (t := univ) (w := fun o : Option ι => o.elim (1 - ∑ a, w a) w)
    (p := fun o : Option ι => o.elim 0 x) (by
      rintro (_ | a) _
      · simpa using h1
      · exact hw a) (by simp [Fintype.sum_option]) (fun _ _ => Set.mem_univ _)
  simpa [Fintype.sum_option, h0] using this

theorem jensen_full {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) {w x : ι → ℝ}
    (hw : ∀ a, 0 ≤ w a) (h1 : ∑ a, w a = 1) : f (∑ a, w a * x a) ≤ ∑ a, w a * f (x a) := by
  simpa using hf.map_sum_le (t := univ) (w := w) (p := x) (fun a _ => hw a) h1
    (fun _ _ => Set.mem_univ _)

/-- A family of vectors that is a contraction in both directions. -/
structure IsContr (o : κ → ι → ℝ) : Prop where
  row : ∀ b, o b ⬝ᵥ o b ≤ 1
  col : ∀ x : ι → ℝ, ∑ b, (x ⬝ᵥ o b) ^ 2 ≤ x ⬝ᵥ x

/-- Vector convexity: the quadratic forms at a contracted family are dominated by the spectral sum. -/
theorem sum_quad_le {T : Matrix ι ι ℝ} (hT : T.IsSymm) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (h0 : f 0 = 0) (hn : ∀ x, 0 ≤ f x) {o : κ → ι → ℝ} (ho : IsContr o) :
    ∑ b, f (quad T (o b)) ≤ spectralSum T f := by
  obtain ⟨e⟩ := exists_eig hT
  rw [e.sum]
  calc ∑ b, f (quad T (o b)) ≤ ∑ b, ∑ a, (e.u a ⬝ᵥ o b) ^ 2 * f (e.lam a) := by
        refine sum_le_sum fun b _ => ?_
        rw [e.quad_eq]
        exact jensen_sub hf h0 (fun a => sq_nonneg _) ((e.parseval _).trans_le (ho.row b))
    _ = ∑ a, (∑ b, (e.u a ⬝ᵥ o b) ^ 2) * f (e.lam a) := by
        rw [sum_comm]; exact sum_congr rfl fun a _ => (sum_mul _ _ _).symm
    _ ≤ ∑ a, 1 * f (e.lam a) := sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_right ((ho.col _).trans_eq (e.norm_u a)) (hn _)
    _ = _ := by simp

/-- Vector convexity at an orthonormal basis, for every convex function. -/
theorem sum_quad_basis_le {T W : Matrix ι ι ℝ} (hT : T.IsSymm) (e' : Eig W) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) : ∑ b, f (quad T (e'.u b)) ≤ spectralSum T f := by
  obtain ⟨e⟩ := exists_eig hT
  rw [e.sum]
  calc ∑ b, f (quad T (e'.u b)) ≤ ∑ b, ∑ a, (e.u a ⬝ᵥ e'.u b) ^ 2 * f (e.lam a) := by
        refine sum_le_sum fun b _ => ?_
        rw [e.quad_eq]
        exact jensen_full hf (fun a => sq_nonneg _) ((e.parseval _).trans (e'.norm_u b))
    _ = ∑ a, (∑ b, (e'.u b ⬝ᵥ e.u a) ^ 2) * f (e.lam a) := by
        rw [sum_comm]
        exact sum_congr rfl fun a _ => by simp_rw [sum_mul, dotProduct_comm]
    _ = _ := sum_congr rfl fun a _ => by rw [e'.parseval, e.norm_u, one_mul]

/-- Spectral sums of a sum of two matrices, from a scalar inequality. -/
theorem spectralSum_add_le {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) {h g g' : ℝ → ℝ}
    (hg : ConvexOn ℝ Set.univ g) (hg' : ConvexOn ℝ Set.univ g') (H : ∀ x y, h (x + y) ≤ g x + g' y) :
    spectralSum (A + B) h ≤ spectralSum A g + spectralSum B g' := by
  obtain ⟨e⟩ := exists_eig (hA.add hB)
  rw [e.sum]
  calc ∑ a, h (e.lam a) ≤ ∑ a, (g (quad A (e.u a)) + g' (quad B (e.u a))) := by
        refine sum_le_sum fun a _ => ?_
        rw [← e.quad_u, quad_add]
        exact H _ _
    _ ≤ _ := by
        rw [sum_add_distrib]
        exact add_le_add (sum_quad_basis_le hA e hg) (sum_quad_basis_le hB e hg')

/-- The spectral sum of a convex function of a finite average of symmetric matrices. -/
theorem spectralSum_avg_le {β : Type} (s : Finset β) (c : β → ℝ) (hc : ∀ b ∈ s, 0 ≤ c b)
    (h1 : ∑ b ∈ s, c b = 1) {A : β → Matrix ι ι ℝ} (hA : ∀ b ∈ s, (A b).IsSymm) {f : ℝ → ℝ}
    (hf : ConvexOn ℝ Set.univ f) :
    spectralSum (∑ b ∈ s, c b • A b) f ≤ ∑ b ∈ s, c b * spectralSum (A b) f := by
  have hs : (∑ b ∈ s, c b • A b).IsSymm := by
    rw [Matrix.IsSymm, transpose_sum]
    exact sum_congr rfl fun b hb => by rw [transpose_smul, (hA b hb).eq]
  obtain ⟨e⟩ := exists_eig hs
  rw [e.sum]
  calc ∑ a, f (e.lam a) ≤ ∑ a, ∑ b ∈ s, c b * f (quad (A b) (e.u a)) := by
        refine sum_le_sum fun a _ => ?_
        rw [← e.quad_u, quad_sum]
        simp only [quad_smul]
        simpa using hf.map_sum_le (t := s) (w := c) (p := fun b => quad (A b) (e.u a)) hc h1
          (fun _ _ => Set.mem_univ _)
    _ = ∑ b ∈ s, c b * ∑ a, f (quad (A b) (e.u a)) := by
        rw [sum_comm]; exact sum_congr rfl fun b _ => (mul_sum _ _ _).symm
    _ ≤ _ := sum_le_sum fun b hb =>
        mul_le_mul_of_nonneg_left (sum_quad_basis_le (hA b hb) e hf) (hc b hb)

/-- Diagonal entries. -/
theorem sum_diag_le {T : Matrix ι ι ℝ} (hT : T.IsSymm) {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    ∑ i, f (T i i) ≤ spectralSum T f := by
  obtain ⟨e⟩ := exists_eig hT
  rw [e.sum]
  calc ∑ i, f (T i i) ≤ ∑ i, ∑ a, e.u a i ^ 2 * f (e.lam a) := by
        refine sum_le_sum fun i _ => ?_
        have : T i i = ∑ a, e.u a i ^ 2 * e.lam a := by
          rw [e.eq]; exact sum_congr rfl fun a _ => by ring
        rw [this]
        refine jensen_full hf (fun a => sq_nonneg _) ?_
        have := e.compl i i
        simpa [sq] using this
    _ = ∑ a, (∑ i, e.u a i ^ 2) * f (e.lam a) := by
        rw [sum_comm]; exact sum_congr rfl fun a _ => (sum_mul _ _ _).symm
    _ = _ := sum_congr rfl fun a _ => by
        have := e.orth a a
        simp only [ite_true] at this
        rw [show ∑ i, e.u a i ^ 2 = 1 by simpa [sq] using this, one_mul]

theorem quad_mul_mul (O : Matrix κ ι ℝ) (T : Matrix ι ι ℝ) (x : κ → ℝ) :
    quad (O * T * Oᵀ) x = quad T (Oᵀ *ᵥ x) := by
  rw [quad_eq_dot, quad_eq_dot, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose]

theorem isSymm_mul_mul {T : Matrix ι ι ℝ} (hT : T.IsSymm) (O : Matrix κ ι ℝ) :
    (O * T * Oᵀ).IsSymm := by
  rw [Matrix.IsSymm, transpose_mul, transpose_mul, transpose_transpose, hT.eq, Matrix.mul_assoc]

/-- Compression by a contraction does not increase the spectral sum of a nonnegative convex function that
vanishes at `0`. -/
theorem spectralSum_compress_le {T : Matrix ι ι ℝ} (hT : T.IsSymm) (O : Matrix κ ι ℝ)
    (h1 : ∀ x : κ → ℝ, (Oᵀ *ᵥ x) ⬝ᵥ (Oᵀ *ᵥ x) ≤ x ⬝ᵥ x)
    (h2 : ∀ x : ι → ℝ, (O *ᵥ x) ⬝ᵥ (O *ᵥ x) ≤ x ⬝ᵥ x)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) (h0 : f 0 = 0) (hn : ∀ x, 0 ≤ f x) :
    spectralSum (O * T * Oᵀ) f ≤ spectralSum T f := by
  obtain ⟨e⟩ := exists_eig (isSymm_mul_mul hT O)
  rw [e.sum]
  simp_rw [← e.quad_u, quad_mul_mul]
  refine sum_quad_le hT hf h0 hn ⟨fun b => (h1 _).trans_eq (e.norm_u b), fun x => ?_⟩
  calc ∑ b, (x ⬝ᵥ Oᵀ *ᵥ e.u b) ^ 2 = ∑ b, (e.u b ⬝ᵥ O *ᵥ x) ^ 2 := by
        refine sum_congr rfl fun b _ => ?_
        rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
    _ = _ := e.parseval _
    _ ≤ _ := h2 x

/-! ## Overlaps -/

/-- The coupling of two spectra by the squared overlaps of their eigenbases. -/
theorem exists_overlap {A B : Matrix ι ι ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    ∃ (x y : ι → ℝ) (w : ι → ι → ℝ), (∀ a b, 0 ≤ w a b) ∧ (∀ a, ∑ b, w a b = 1) ∧
      (∀ b, ∑ a, w a b = 1) ∧ (∀ f, spectralSum A f = ∑ a, f (x a)) ∧
      (∀ f, spectralSum B f = ∑ b, f (y b)) ∧
      (∀ l m : ℕ, (A ^ l * B ^ m).trace = ∑ a, ∑ b, w a b * (x a ^ l * y b ^ m)) ∧
      ∑ a, ∑ b, w a b * (x a - y b) ^ 2 = ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
  obtain ⟨e⟩ := exists_eig hA
  obtain ⟨e'⟩ := exists_eig hB
  have hr : ∀ a, ∑ b, (e.u a ⬝ᵥ e'.u b) ^ 2 = 1 := fun a => by
    simp_rw [dotProduct_comm (e.u a)]; rw [e'.parseval, e.norm_u]
  have hc : ∀ b, ∑ a, (e.u a ⬝ᵥ e'.u b) ^ 2 = 1 := fun b => by rw [e.parseval, e'.norm_u]
  have ht : ∀ l m : ℕ, (A ^ l * B ^ m).trace =
      ∑ a, ∑ b, (e.u a ⬝ᵥ e'.u b) ^ 2 * (e.lam a ^ l * e'.lam b ^ m) := by
    intro l m
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, e.pow, e'.pow, sum_mul_sum]
    have : ∀ a b, (e.u a ⬝ᵥ e'.u b) ^ 2 * (e.lam a ^ l * e'.lam b ^ m) = ∑ i, ∑ j,
        e.lam a ^ l * (e.u a i * e.u a j) * (e'.lam b ^ m * (e'.u b j * e'.u b i)) := by
      intro a b
      rw [sq, dotProduct, sum_mul_sum, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun j _ => by ring
    simp only [this]
    calc _ = ∑ i, ∑ a, ∑ j, ∑ b, e.lam a ^ l * (e.u a i * e.u a j) *
          (e'.lam b ^ m * (e'.u b j * e'.u b i)) := sum_congr rfl fun i _ => sum_comm
      _ = ∑ a, ∑ i, ∑ j, ∑ b, e.lam a ^ l * (e.u a i * e.u a j) *
          (e'.lam b ^ m * (e'.u b j * e'.u b i)) := sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ j, e.lam a ^ l * (e.u a i * e.u a j) *
          (e'.lam b ^ m * (e'.u b j * e'.u b i)) :=
            sum_congr rfl fun a _ => sum_congr rfl fun i _ => sum_comm
      _ = _ := sum_congr rfl fun a _ => sum_comm
  refine ⟨e.lam, e'.lam, fun a b => (e.u a ⬝ᵥ e'.u b) ^ 2, fun a b => sq_nonneg _, hr, hc, e.sum,
    e'.sum, ht, ?_⟩
  have h1 : ∑ i, ∑ j, (A i j - B i j) ^ 2 =
      (A ^ 2 * B ^ 0).trace - 2 * (A ^ 1 * B ^ 1).trace + (A ^ 0 * B ^ 2).trace := by
    rw [pow_zero, pow_zero, Matrix.mul_one, Matrix.one_mul]
    simp only [pow_one, sq, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hA.apply i j, hB.apply i j]
    ring
  rw [h1, ht, ht, ht, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun b _ => by ring

theorem spectralSum_sq {T : Matrix ι ι ℝ} (hT : T.IsSymm) :
    spectralSum T (fun x => x ^ 2) = ∑ i, ∑ j, T i j ^ 2 := by
  rw [spectralSum_pow hT, sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hT.apply i j, sq]

theorem spectralSum_const {T : Matrix ι ι ℝ} (hT : T.IsSymm) (c : ℝ) :
    spectralSum T (fun _ => c) = Fintype.card ι * c := by
  obtain ⟨e⟩ := exists_eig hT
  rw [e.sum]; simp

end SemicircleCriterionSparseRandomPrincipalSubmatrices
