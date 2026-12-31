/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Close

/-!
# From the samples back to the matrix

A symmetric matrix attached to every sample is averaged over the samples and rescaled. This map undoes the
restriction to a sample, and it carries bounds on the samples to bounds in the original dimension.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

variable {n : ℕ}

/-- `π_2 / q²` inverted. -/
def rho (k n : ℕ) : ℝ := frac k n ^ 2 / incP k n 2

theorem incP_two_pos {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) : 0 < incP k n 2 := by
  have h1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) ≤ n := by exact_mod_cast hn
  rw [incP_two]
  exact div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))

theorem frac_pos' {k n : ℕ} (hk : 1 ≤ k) (hn : k ≤ n) : 0 < frac k n :=
  div_pos (by exact_mod_cast hk) (by exact_mod_cast (by omega : 0 < n))

theorem rho_le {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) : rho k n ≤ 2 := by
  have h1 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (k : ℝ) ≤ n := by exact_mod_cast hn
  rw [rho, div_le_iff₀ (incP_two_pos hk hn), incP_two, frac, div_pow, mul_div_assoc',
    div_le_div_iff₀ (pow_pos (by linarith) 2) (mul_pos (by linarith) (by linarith))]
  have h3 : (k : ℝ) ^ 2 ≤ 2 * (k * (k - 1)) := by nlinarith
  calc (k : ℝ) ^ 2 * (n * (n - 1)) ≤ 2 * (k * (k - 1)) * (n * (n - 1)) :=
        mul_le_mul_of_nonneg_right h3 (mul_nonneg (by linarith) (by linarith))
    _ ≤ 2 * (k * (k - 1)) * n ^ 2 :=
        mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg (by norm_num)
          (mul_nonneg (by linarith) (by linarith)))

theorem rho_pos {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) : 0 < rho k n :=
  div_pos (pow_pos (frac_pos' (by omega) hn) 2) (incP_two_pos hk hn)

/-- The sample matrices, one for each set, supported on that set. -/
structure IsSampleMat (W : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop where
  symm : ∀ S, (W S).IsSymm
  supp : ∀ S i l, ¬(i ∈ S ∧ l ∈ S) → W S i l = 0

/-- The inverse of the restriction: the mean over the samples, off the diagonal, times `q / π_2`. -/
def lift (k : ℕ) (W : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i l => if i = l then 0 else frac k n / incP k n 2 * sampleMean k fun S => W S i l

theorem lift_apply (k : ℕ) (W : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ) (i l : Fin n) :
    lift k W i l = if i = l then 0 else frac k n / incP k n 2 * sampleMean k fun S => W S i l := rfl

theorem sampleMean_pair {k : ℕ} (hk : k ≤ n) {i l : Fin n} (h : i ≠ l) :
    sampleMean k (fun S => if i ∈ S ∧ l ∈ S then 1 else 0) = incP k n 2 := by
  have := sampleMean_subset hk ({i, l} : Finset (Fin n))
  rw [card_pair h] at this
  rw [← this]
  congr 1; ext S; simp [insert_subset_iff]

theorem lift_pad {k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) {X : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, X i i = 0) :
    lift k (fun S => pad S ((frac k n)⁻¹ • X)) = X := by
  ext i l
  rw [lift_apply]
  split_ifs with h
  · rw [h, hd]
  · have h1 : (fun S : Finset (Fin n) => pad S ((frac k n)⁻¹ • X) i l) =
        fun S => ((frac k n)⁻¹ * X i l) * if i ∈ S ∧ l ∈ S then 1 else 0 := by
      ext S; rw [pad_apply]; split_ifs <;> simp
    rw [h1, sampleMean_mul_left, sampleMean_pair hn h]
    have h2 := (frac_pos' (by omega : 1 ≤ k) hn).ne'
    have h3 := (incP_two_pos hk hn).ne'
    field_simp

theorem lift_sub (k : ℕ) (W W' : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    lift k (fun S => W S - W' S) = lift k W - lift k W' := by
  ext i l
  rw [Matrix.sub_apply, lift_apply, lift_apply, lift_apply]
  split_ifs
  · simp
  · simp only [Matrix.sub_apply]; rw [sampleMean_sub]; ring

theorem lift_symm {k : ℕ} {W : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ} (hW : IsSampleMat W) :
    (lift k W).IsSymm := by
  ext i l
  rw [transpose_apply, lift_apply, lift_apply]
  simp only [(hW.symm _).apply, eq_comm]

theorem lift_diag (k : ℕ) (W : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    lift k W i i = 0 := by rw [lift_apply, ite_eq_left rfl]

theorem sampleMean_cs (k : ℕ) (f g : Finset (Fin n) → ℝ) :
    sampleMean k (fun S => f S * g S) ^ 2 ≤ sampleMean k (fun S => f S ^ 2) * sampleMean k fun S => g S ^ 2 := by
  rw [sampleMean, sampleMean, sampleMean, div_pow, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (sum_mul_sq_le_sq_mul_sq _ _ _) (sq_nonneg _)

section
variable {k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) {W : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  (hW : IsSampleMat W)
include hk hn hW

theorem abs_lift_le {K : ℝ} (h : ∀ S i l, |W S i l| ≤ K) (i l : Fin n) : |lift k W i l| ≤ K * frac k n := by
  have hq := frac_pos' (by omega : 1 ≤ k) hn
  have hp := incP_two_pos hk hn
  rw [lift_apply]
  split_ifs with hil
  · rw [abs_zero]
    exact mul_nonneg ((abs_nonneg _).trans (h ∅ i l)) hq.le
  · have h1 : |sampleMean k fun S => W S i l| ≤ K * incP k n 2 := by
      rw [← sampleMean_pair hn hil, ← sampleMean_mul_left]
      refine (abs_sampleMean_le _ _).trans (sampleMean_mono fun S _ => ?_)
      split_ifs with h'
      · rw [mul_one]; exact h S i l
      · rw [hW.supp S i l h', abs_zero, mul_zero]
    rw [abs_mul, abs_of_pos (div_pos hq hp)]
    calc _ ≤ frac k n / incP k n 2 * (K * incP k n 2) := mul_le_mul_of_nonneg_left h1 (div_pos hq hp).le
      _ = _ := by field_simp

theorem lift_sq_le (i l : Fin n) :
    lift k W i l ^ 2 ≤ if i = l then 0 else rho k n * sampleMean k fun S => W S i l ^ 2 := by
  have hq := frac_pos' (by omega : 1 ≤ k) hn
  have hp := incP_two_pos hk hn
  rw [lift_apply]
  split_ifs with hil
  · simp
  · have h1 := sampleMean_cs k (fun S : Finset (Fin n) => if i ∈ S ∧ l ∈ S then (1 : ℝ) else 0)
      fun S => W S i l
    have h2 : (fun S : Finset (Fin n) => (if i ∈ S ∧ l ∈ S then (1 : ℝ) else 0) * W S i l) =
        fun S => W S i l := by
      ext S; split_ifs with h'
      · rw [one_mul]
      · rw [hW.supp S i l h', mul_zero]
    have h3 : (fun S : Finset (Fin n) => (if i ∈ S ∧ l ∈ S then (1 : ℝ) else 0) ^ 2) =
        fun S => if i ∈ S ∧ l ∈ S then (1 : ℝ) else 0 := by
      ext S; split_ifs <;> simp
    rw [h2, h3, sampleMean_pair hn hil] at h1
    rw [mul_pow, div_pow, rho]
    calc _ ≤ frac k n ^ 2 / incP k n 2 ^ 2 * (incP k n 2 * sampleMean k fun S => W S i l ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by field_simp

theorem rowE_lift_le (i : Fin n) :
    rowE (lift k W) i ≤ rho k n * sampleMean k fun S => rowE (W S) i := by
  simp only [rowE]
  rw [sampleMean_sum, mul_sum]
  refine sum_le_sum fun l _ => (lift_sq_le hk hn hW i l).trans ?_
  split_ifs
  · exact mul_nonneg (rho_pos hk hn).le (sampleMean_nonneg fun S _ => sq_nonneg _)
  · exact le_rfl

theorem sum_rowE_lift_le :
    ∑ i, rowE (lift k W) i ≤ rho k n * sampleMean k fun S => ∑ i, rowE (W S) i := by
  rw [sampleMean_sum, mul_sum]
  exact sum_le_sum fun i _ => rowE_lift_le hk hn hW i

theorem rowE_lift_le_op {K : ℝ} (h : ∀ S, OpLe (W S) K) (i : Fin n) :
    rowE (lift k W) i ≤ 2 * K ^ 2 * frac k n := by
  have h1 : ∀ S, rowE (W S) i ≤ K ^ 2 * if i ∈ S then 1 else 0 := by
    intro S
    split_ifs with hi
    · have h2 := mulVec_sq_le (hW.symm S) (h S) (Pi.single i 1)
      have e1 : rowE (W S) i = (W S *ᵥ Pi.single i 1) ⬝ᵥ (W S *ᵥ Pi.single i 1) := by
        rw [rowE, dotProduct]
        refine sum_congr rfl fun l _ => ?_
        rw [mulVec_single_one, col_apply, (hW.symm S).apply, sq]
      rw [e1]
      refine h2.trans (le_of_eq ?_)
      simp
    · rw [mul_zero]
      refine le_of_eq (sum_eq_zero fun l _ => ?_)
      rw [hW.supp S i l fun h' => hi h'.1, zero_pow two_ne_zero]
  have h3 : sampleMean k (fun S : Finset (Fin n) => if i ∈ S then (1 : ℝ) else 0) = frac k n := by
    have := sampleMean_subset hn ({i} : Finset (Fin n))
    simp only [singleton_subset_iff, card_singleton] at this
    rw [this, incP, frac, Nat.descFactorial_one, Nat.descFactorial_one]
  refine (rowE_lift_le hk hn hW i).trans ?_
  have h4 := sampleMean_mono (k := k) fun S (_ : #S = k) => h1 S
  rw [sampleMean_mul_left, h3] at h4
  have hq := frac_pos' (by omega : 1 ≤ k) hn
  calc _ ≤ 2 * (K ^ 2 * frac k n) := mul_le_mul (rho_le hk hn) h4
        (sampleMean_nonneg fun S _ => rowE_nonneg _ _) (by norm_num)
    _ = _ := by ring

theorem quad_mean (x : Fin n → ℝ) :
    quad (Matrix.of fun i l => sampleMean k fun S => W S i l) x = sampleMean k fun S => quad (W S) x := by
  simp only [quad, of_apply]
  rw [sampleMean_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sampleMean_sum]
  refine sum_congr rfl fun l _ => ?_
  have : (fun S => x i * W S i l * x l) = fun S => (x i * x l) * W S i l := by ext S; ring
  rw [this, sampleMean_mul_left]; ring

theorem opLe_lift {K : ℝ} (hK : 0 ≤ K) (h : ∀ S, OpLe (W S) K) : OpLe (lift k W) (4 * K) := by
  have hq := frac_pos' (by omega : 1 ≤ k) hn
  have hp := incP_two_pos hk hn
  have hW2 : ∀ S x, quad (W S) x = quad (W S) (fun i => if i ∈ S then x i else 0) := by
    intro S x
    simp only [quad]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    by_cases hi : i ∈ S <;> by_cases hl : l ∈ S <;> simp [hi, hl, hW.supp S i l]
  set M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i l => sampleMean k fun S => W S i l with hM
  have h3 : ∀ i, sampleMean k (fun S : Finset (Fin n) => if i ∈ S then (1 : ℝ) else 0) = frac k n := by
    intro i
    have := sampleMean_subset hn ({i} : Finset (Fin n))
    simp only [singleton_subset_iff, card_singleton] at this
    rw [this, incP, frac, Nat.descFactorial_one, Nat.descFactorial_one]
  have hMop : OpLe M (K * frac k n) := by
    intro x
    rw [hM, quad_mean hk hn hW]
    refine (abs_sampleMean_le _ _).trans ?_
    have h1 : ∀ S : Finset (Fin n), |quad (W S) x| ≤ ∑ i, K * x i ^ 2 * if i ∈ S then 1 else 0 := by
      intro S
      rw [hW2]
      refine (h S _).trans (le_of_eq ?_)
      rw [dotProduct, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      split_ifs <;> ring
    refine (sampleMean_mono fun S _ => h1 S).trans (le_of_eq ?_)
    rw [sampleMean_sum, dotProduct, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [sampleMean_mul_left, h3]; ring
  have hMd : ∀ i, |M i i| ≤ K * frac k n := by
    intro i
    have := hMop (Pi.single i 1)
    have e1 : quad M (Pi.single i 1) = M i i := by simp [quad_eq_dot, mulVec_single_one]
    rw [e1] at this
    simpa using this
  have h4 : lift k W = (frac k n / incP k n 2) • offd M := by
    ext i l
    rw [Matrix.smul_apply, offd_apply, lift_apply, hM, of_apply]
    split_ifs <;> simp
  intro x
  have h5 := (hMop.sub (opLe_diagonal hMd)) x
  rw [h4, quad_smul, abs_mul, abs_of_pos (div_pos hq hp)]
  rw [offd]
  have hx : 0 ≤ x ⬝ᵥ x := sum_nonneg fun i _ => mul_self_nonneg _
  calc _ ≤ frac k n / incP k n 2 * ((K * frac k n + K * frac k n) * (x ⬝ᵥ x)) :=
        mul_le_mul_of_nonneg_left h5 (div_pos hq hp).le
    _ = rho k n * (2 * K * (x ⬝ᵥ x)) := by rw [rho]; ring
    _ ≤ 2 * (2 * K * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_right (rho_le hk hn) (by positivity)
    _ = _ := by ring

end

/-! ## Functions of a sample matrix -/

/-- A function that vanishes at `0` keeps the support of a padded sample. -/
theorem fn_supp {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset ι} {B : Matrix ι ι ℝ}
    (e : Eig (pad S B)) {f : ℝ → ℝ} (hf : f 0 = 0) (i l : ι) (h : ¬(i ∈ S ∧ l ∈ S)) : e.fn f i l = 0 := by
  have key : ∀ i ∉ S, ∀ a, f (e.lam a) * e.u a i = 0 := by
    intro i hi a
    have h1 : rowE (pad S B) i = 0 := sum_eq_zero fun l _ => by rw [pad_left _ hi, zero_pow two_ne_zero]
    rw [e.rowE_eq, sum_eq_zero_iff_of_nonneg fun a _ => by positivity] at h1
    have h2 := h1 a (mem_univ a)
    rcases mul_eq_zero.1 h2 with h3 | h3
    · rw [pow_eq_zero_iff two_ne_zero] at h3; rw [h3, hf, zero_mul]
    · rw [pow_eq_zero_iff two_ne_zero] at h3; rw [h3, mul_zero]
  have h0 : e.fn f i l = ∑ a, f (e.lam a) * (e.u a i * e.u a l) := (e.fnEig f).eq i l
  rw [h0]
  refine sum_eq_zero fun a _ => ?_
  by_cases hi : i ∈ S
  · rw [mul_comm (e.u a i), ← mul_assoc, key l (fun hl => h ⟨hi, hl⟩), zero_mul]
  · rw [← mul_assoc, key i hi, zero_mul]

/-- An eigenbasis of each padded sample. -/
def padEig {ι : Type} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.IsSymm) (S : Finset ι) :
    Eig (pad S B) := (exists_eig (pad_symm hB S)).some

/-- A function of each padded sample. -/
def fnSample {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (f : ℝ → ℝ) (S : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := (padEig hB S).fn f

theorem fnSample_mat {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) {f : ℝ → ℝ} (hf : f 0 = 0) :
    IsSampleMat (fnSample hB f) where
  symm S := (padEig hB S).fn_symm f
  supp S i l h := fn_supp _ hf i l h

theorem fnSample_sub {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (f : ℝ → ℝ)
    (S : Finset (Fin n)) : pad S B - fnSample hB f S = fnSample hB (fun x => x - f x) S := by
  have := (padEig hB S).fn_sub (fun x => x) f
  rwa [(padEig hB S).fn_id] at this

theorem fnSample_spec {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (f g : ℝ → ℝ)
    (S : Finset (Fin n)) : spectralSum (fnSample hB f S) g = spectralSum (pad S B) fun x => g (f x) :=
  (padEig hB S).spectralSum_fn f g

theorem fnSample_op {n : ℕ} {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) {f : ℝ → ℝ} {K : ℝ}
    (h : ∀ x, |f x| ≤ K) (S : Finset (Fin n)) : OpLe (fnSample hB f S) K :=
  ((padEig hB S).fnEig f).opLe fun a => h _

theorem abs_ent_le_op {ι : Type} [Fintype ι] [DecidableEq ι] {T : Matrix ι ι ℝ} (hT : T.IsSymm) {K : ℝ}
    (hK : 0 ≤ K) (h : OpLe T K) (i l : ι) : |T i l| ≤ K := by
  have h2 := mulVec_sq_le hT h (Pi.single l 1)
  have e1 : (T *ᵥ Pi.single l 1) ⬝ᵥ (T *ᵥ Pi.single l 1) = ∑ i, T i l ^ 2 := by
    rw [dotProduct]
    exact sum_congr rfl fun i _ => by rw [mulVec_single_one, col_apply, sq]
  rw [e1] at h2
  have h3 := single_le_sum (f := fun i => T i l ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
  have h4 : T i l ^ 2 ≤ K ^ 2 := h3.trans (by simpa using h2)
  exact abs_le_of_sq_le_sq h4 hK

end SemicircleCriterionSparseRandomPrincipalSubmatrices
