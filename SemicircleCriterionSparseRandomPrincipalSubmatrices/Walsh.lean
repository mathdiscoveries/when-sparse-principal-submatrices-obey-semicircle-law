/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Frames
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# A frame family with small entries

For a Hadamard matrix `H` of order `N = 2^j` the rows of `2^(-1/2) I` and `(2 N)^(-1/2) H` form a frame
of `2 N` vectors in `ℝ^N`. With samples of size `j + 1` it satisfies every condition of the theorems.
-/

@[expose] public section

noncomputable section

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Filter Topology Matrix

/-- There is a real Hadamard matrix of every order `2^j`. -/
theorem exists_hadamard (j : ℕ) : ∃ H : Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℝ, H.IsHadamard := by
  induction j with
  | zero =>
    refine ⟨Matrix.of fun _ _ => 1, fun i l => by simp, ?_, ?_⟩ <;>
    · ext i l
      have : i = l := Subsingleton.elim (α := Fin 1) i l
      subst this
      simp [Matrix.mul_apply]
  | succ j ih =>
    obtain ⟨H, hH⟩ := ih
    have h2 : (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℝ).IsHadamard := by
      refine ⟨fun i l => ?_, ?_, ?_⟩
      · fin_cases i <;> fin_cases l <;> simp [Unitary.mem_iff]
      · ext i l; fin_cases i <;> fin_cases l <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
      · ext i l; fin_cases i <;> fin_cases l <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
    exact ⟨_, (hH.kronecker h2).reindex finProdFinEquiv finProdFinEquiv⟩

/-- A Hadamard matrix of order `2^j`. -/
def walsh (j : ℕ) : Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℝ := (exists_hadamard j).choose

theorem walsh_isHadamard (j : ℕ) : (walsh j).IsHadamard := (exists_hadamard j).choose_spec

theorem walsh_sq (j : ℕ) (i l : Fin (2 ^ j)) : walsh j i l ^ 2 = 1 := by
  have := (Unitary.mem_iff.1 ((walsh_isHadamard j).apply_mem i l)).1
  rwa [star_trivial, ← pow_two] at this

/-- The two blocks of the frame, one above the other. -/
def walshRows (j : ℕ) : Matrix (Fin (2 ^ j) ⊕ Fin (2 ^ j)) (Fin (2 ^ j)) ℝ :=
  Matrix.fromRows ((√2)⁻¹ • 1) ((√2)⁻¹ • (√(2 ^ j))⁻¹ • walsh j)

/-- The number of vectors. -/
def walshSize (j : ℕ) : ℕ := 2 ^ j + 2 ^ j

/-- The block and the place of an index. -/
def walshIndex (j : ℕ) : Fin (walshSize j) ≃ Fin (2 ^ j) ⊕ Fin (2 ^ j) := finSumFinEquiv.symm

/-- The frame. -/
def walshFrame (j : ℕ) : Matrix (Fin (walshSize j)) (Fin (2 ^ j)) ℝ :=
  Matrix.of fun i l => walshRows j (walshIndex j i) l

theorem two_inv : (√2)⁻¹ * (√2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem pow_inv (j : ℕ) : (√(2 ^ j) : ℝ)⁻¹ * (√(2 ^ j))⁻¹ = (2 ^ j)⁻¹ := by
  rw [← mul_inv, Real.mul_self_sqrt (by positivity)]

theorem walshRows_gram (j : ℕ) : (walshRows j)ᵀ * walshRows j = 1 := by
  have h := (walsh_isHadamard j).conjTranspose_mul
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] at h
  rw [walshRows, Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, h, smul_smul]
  rw [← add_smul]
  have h1 : (√(2 ^ j) : ℝ)⁻¹ * (√(2 ^ j))⁻¹ * 2 ^ j = 1 := by
    rw [pow_inv, inv_mul_cancel₀ (by positivity)]
  have h2 : ((√2)⁻¹ * (√2)⁻¹ + (√2)⁻¹ * (√(2 ^ j))⁻¹ * ((√2)⁻¹ * (√(2 ^ j))⁻¹ * ((2 ^ j : ℕ) : ℝ))
      : ℝ) = 1 := by
    push_cast
    linear_combination (1 + (√(2 ^ j) : ℝ)⁻¹ * (√(2 ^ j))⁻¹ * 2 ^ j) * two_inv + 1 / 2 * h1
  rw [h2, one_smul]

/-- The projection `P = E Eᵀ` in blocks. -/
theorem walshRows_proj (j : ℕ) : walshRows j * (walshRows j)ᵀ =
    Matrix.fromBlocks ((1 / 2 : ℝ) • 1) ((1 / 2 * (√(2 ^ j))⁻¹ : ℝ) • (walsh j)ᵀ)
      ((1 / 2 * (√(2 ^ j))⁻¹ : ℝ) • walsh j) ((1 / 2 : ℝ) • 1) := by
  have h := (walsh_isHadamard j).mul_conjTranspose
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, Fintype.card_fin] at h
  rw [walshRows, Matrix.transpose_fromRows, Matrix.fromRows_mul_fromCols]
  simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, h, smul_smul]
  congr 2
  · exact two_inv
  · linear_combination (√(2 ^ j) : ℝ)⁻¹ * two_inv
  · linear_combination (√(2 ^ j) : ℝ)⁻¹ * two_inv
  · have h1 : (√(2 ^ j) : ℝ)⁻¹ * (√(2 ^ j))⁻¹ * 2 ^ j = 1 := by
      rw [pow_inv, inv_mul_cancel₀ (by positivity)]
    push_cast
    linear_combination ((√(2 ^ j) : ℝ)⁻¹ * (√(2 ^ j))⁻¹ * 2 ^ j) * two_inv + 1 / 2 * h1

theorem walshFrame_proj (j : ℕ) (i l : Fin (walshSize j)) : (walshFrame j * (walshFrame j)ᵀ) i l =
    (walshRows j * (walshRows j)ᵀ) (walshIndex j i) (walshIndex j l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, walshFrame, Matrix.of_apply]

theorem walshFrame_gram (j : ℕ) : (walshFrame j)ᵀ * walshFrame j = 1 := by
  rw [← walshRows_gram j]
  ext i l
  simp only [walshFrame, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  exact Equiv.sum_comp (walshIndex j) fun a => walshRows j a i * walshRows j a l

theorem half_eq (j : ℕ) : ((2 ^ j : ℕ) : ℝ) / walshSize j = 1 / 2 := by
  have : (0 : ℝ) < 2 ^ j := by positivity
  rw [walshSize]; push_cast; field_simp; norm_num

theorem walsh_isFrame : IsFrame walshSize (fun j => 2 ^ j) walshFrame (1 / 2) where
  one_le j := Nat.one_le_two_pow
  lt j := by have : 0 < 2 ^ j := by positivity
             simp only [walshSize]; omega
  orthonormal := walshFrame_gram
  diag j i := by
    rw [half_eq, walshFrame_proj, walshRows_proj]
    rcases walshIndex j i with a | a <;> simp
  ratio := by simp only [half_eq]; exact tendsto_const_nhds
  mem := by norm_num

/-- Every entry of `A = P - I / 2` is small. -/
theorem walsh_entry (j : ℕ) (i l : Fin (walshSize j)) :
    frameArray (walshFrame j) i l ^ 2 ≤ 1 / (4 * 2 ^ j) := by
  have h0 : (0 : ℝ) ≤ 1 / (4 * 2 ^ j) := by positivity
  have h1 : ∀ a b, (1 / 2 * (√(2 ^ j) : ℝ)⁻¹ * walsh j a b) ^ 2 = 1 / (4 * 2 ^ j) := fun a b => by
    rw [mul_pow, walsh_sq, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp; norm_num
  by_cases hil : i = l
  · subst hil
    rw [frameArray_diag (walsh_isFrame.diag j)]
    exact (zero_pow two_ne_zero).trans_le h0
  · have h2 : frameArray (walshFrame j) i l = (walshFrame j * (walshFrame j)ᵀ) i l := by
      simp [frameArray, hil]
    have h3 : walshIndex j i ≠ walshIndex j l := fun h => hil ((walshIndex j).injective h)
    rw [h2, walshFrame_proj, walshRows_proj]
    generalize walshIndex j i = a at h3 ⊢
    generalize walshIndex j l = b at h3 ⊢
    rcases a with a | a <;> rcases b with b | b
    · have : a ≠ b := fun h => h3 (by rw [h])
      simp [this]
    · simpa using (h1 b a).le
    · simpa using (h1 a b).le
    · have : a ≠ b := fun h => h3 (by rw [h])
      simp [this]

theorem walsh_frac (j : ℕ) : frac (j + 1) (walshSize j) = (j + 1) / (2 * 2 ^ j) := by
  rw [frac, walshSize]; push_cast; ring

theorem walsh_isSampling : IsSampling walshSize (fun j => j + 1) where
  one_le j := Nat.le_add_left 1 j
  le j := by
    have := Nat.lt_two_pow_self (n := j)
    simp only [walshSize]; omega
  size := tendsto_add_atTop_nat 1
  sparse := by
    have h1 := tendsto_pow_const_div_const_pow_of_one_lt 1 (one_lt_two (α := ℝ))
    have h2 := (h1.comp (tendsto_add_atTop_nat 1))
    refine h2.congr fun j => ?_
    simp only [Function.comp, walsh_frac]
    push_cast; rw [pow_one, pow_succ']

theorem walsh_scaled (j : ℕ) (i l : Fin (walshSize j)) :
    scaled (j + 1) (frameArray (walshFrame j)) i l ^ 2 ≤ 1 / (2 * (j + 1)) := by
  have hq : 0 < frac (j + 1) (walshSize j) := by rw [walsh_frac]; positivity
  rw [scaled, Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hq.le, walsh_frac]
  calc ((j + 1 : ℝ) / (2 * 2 ^ j))⁻¹ * frameArray (walshFrame j) i l ^ 2
      ≤ ((j + 1 : ℝ) / (2 * 2 ^ j))⁻¹ * (1 / (4 * 2 ^ j)) :=
        mul_le_mul_of_nonneg_left (walsh_entry j i l) (by positivity)
    _ = 1 / (2 * (j + 1)) := by field_simp; norm_num

theorem walsh_scaled_abs (j : ℕ) (i l : Fin (walshSize j)) :
    |scaled (j + 1) (frameArray (walshFrame j)) i l| ≤ 1 := by
  refine abs_le_one_iff_mul_self_le_one.2 ?_
  rw [← pow_two]
  refine (walsh_scaled j i l).trans ?_
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ j := by positivity
  linarith

theorem walsh_entryCondition :
    EntryCondition walshSize (fun j => j + 1) (fun j => frameArray (walshFrame j)) := by
  intro ε hε
  refine tendsto_const_nhds.congr' ?_
  have h1 : Tendsto (fun j : ℕ => ε ^ 2 * (j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)
  filter_upwards [h1.eventually_ge_atTop 1] with j hj
  rw [Finset.sum_eq_zero, zero_div]
  intro i _
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [ite_eq_right]
  intro h
  have hq : 0 < frac (j + 1) (walshSize j) := by rw [walsh_frac]; positivity
  have h2 := pow_lt_pow_left₀ h (by positivity) two_ne_zero
  rw [mul_pow, Real.sq_sqrt hq.le, sq_abs] at h2
  have h3 := h2.trans_le (walsh_entry j i l)
  rw [walsh_frac, ← mul_div_assoc, div_lt_div_iff₀ (by positivity) (by positivity)] at h3
  have h4 : (0 : ℝ) < 2 ^ j := by positivity
  nlinarith

/-- A power of order at least two of a number in `[0, 1]` is at most its square. -/
theorem rpow_le_sq {x p : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1) (hp : 2 ≤ p) : x ^ p ≤ x ^ 2 := by
  rcases hx0.eq_or_lt with rfl | h
  · rw [Real.zero_rpow (by linarith)]; norm_num
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge h hx (by exact_mod_cast hp)

theorem walsh_entryPower {p : ℝ} (hp : 2 ≤ p) (j : ℕ) :
    |entryPower (j + 1) (frameArray (walshFrame j)) p| ≤ 1 := by
  have hq : 0 < frac (j + 1) (walshSize j) := by rw [walsh_frac]; positivity
  have hn := walsh_isFrame.pos_size j
  have h1 : ∑ i, ∑ l, |scaled (j + 1) (frameArray (walshFrame j)) i l| ^ p ≤
      (frac (j + 1) (walshSize j))⁻¹ * (walshSize j * (1 / 4)) := by
    calc ∑ i, ∑ l, |scaled (j + 1) (frameArray (walshFrame j)) i l| ^ p
        ≤ ∑ i, ∑ l, (frac (j + 1) (walshSize j))⁻¹ * frameArray (walshFrame j) i l ^ 2 := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
          refine (rpow_le_sq (abs_nonneg _) (walsh_scaled_abs j i l) hp).trans ?_
          rw [sq_abs, scaled, Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hq.le]
      _ = (frac (j + 1) (walshSize j))⁻¹ * ∑ i, rowEnergy (frameArray (walshFrame j)) i := by
          simp only [rowEnergy, Finset.mul_sum]
      _ = _ := by
          rw [Finset.sum_congr rfl fun i _ => walsh_isFrame.rowEnergy j i, half_eq]
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_num
  have h0 : 0 ≤ entryPower (j + 1) (frameArray (walshFrame j)) p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => by positivity)
  rw [abs_of_nonneg h0, entryPower]
  calc _ ≤ frac (j + 1) (walshSize j) ^ 2 / ((j + 1 : ℕ) : ℝ) *
        ((frac (j + 1) (walshSize j))⁻¹ * (walshSize j * (1 / 4))) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 1 / 4 := by
        have hk : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [frac]; field_simp
    _ ≤ 1 := by norm_num

theorem walsh_sampleEntryPower {p : ℝ} (hp : 2 ≤ p) (j : ℕ) (S : Finset (Fin (walshSize j)))
    (hS : S.card = j + 1) : sampleEntryPower (j + 1) (frameArray (walshFrame j)) p S ≤ 1 := by
  have h1 : ∑ i ∈ S, ∑ l ∈ S, |scaled (j + 1) (frameArray (walshFrame j)) i l| ^ p ≤
      ∑ i ∈ S, ∑ l ∈ S, 1 / (2 * ((j : ℝ) + 1)) := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun l _ => ?_
    refine (rpow_le_sq (abs_nonneg _) (walsh_scaled_abs j i l) hp).trans ?_
    rw [sq_abs]
    exact walsh_scaled j i l
  rw [sampleEntryPower, div_le_one (by positivity)]
  refine h1.trans ?_
  simp only [Finset.sum_const, hS, nsmul_eq_mul]
  push_cast
  have : (0 : ℝ) ≤ j := by positivity
  field_simp
  linarith

/-- A quantity that is at most `1` on every sample is tight. -/
theorem isTight_of_le_one {n k : ℕ → ℕ} {W : ∀ j, Finset (Fin (n j)) → ℝ}
    (h : ∀ j S, S.card = k j → W j S ≤ 1) : IsTight k W := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with R hR
  have h1 : ∀ j, sampleProb (k j) {S | R < W j S} = 0 := fun j => by
    rw [sampleProb, sampleMean, Finset.sum_eq_zero, zero_div]
    intro S hS
    refine Set.indicator_of_notMem ?_ _
    simpa using (h j S (Finset.mem_powersetCard.1 hS).2).trans hR
  simp [h1]

theorem walsh_isTight {p : ℝ} (hp : 2 ≤ p) : IsTight (fun j => j + 1) (fun j S =>
    sampleEntryPower (j + 1) (frameArray (walshFrame j)) p S) :=
  isTight_of_le_one fun j S hS => walsh_sampleEntryPower hp j S hS

end SemicircleCriterionSparseRandomPrincipalSubmatrices
