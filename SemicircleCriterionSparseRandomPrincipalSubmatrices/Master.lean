/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Rosenthal
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Fixed

/-!
# Trace powers of a random principal submatrix

The expected trace of an even power of the restriction of a symmetric matrix with zero diagonal to a random
index set is bounded by the spectral, row and entry powers of the matrix. A diagonal entry of a power is
expanded by the first return to its index.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-! ## First return to an index -/

/-- The scalar bound for the renewal recursion of the first return. -/
theorem return_bound {β y : ℕ → ℝ} {a ρ : ℝ} (ha : 0 ≤ a) (hρ : 0 ≤ ρ) {L : ℕ}
    (hβ : ∀ s ≤ L, |β s| ≤ a ^ 2 * ρ ^ s) (y0 : y 0 = 1)
    (hy : ∀ N, y (N + 1) = ∑ s ∈ range N, y (N - 1 - s) * β s) :
    ∀ N ≤ L + 1, |y (N + 1)| ≤ a * ((ρ + a) ^ N - ρ ^ N) := by
  have key : ∀ N ≤ L + 1, (∀ m < N, |y m| ≤ (ρ + a) ^ m) →
      |y (N + 1)| ≤ a * ((ρ + a) ^ N - ρ ^ N) := by
    intro N hN ih
    rw [hy, ← geom_step, ← sum_range_reflect (fun s => y (N - 1 - s) * β s)]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    have hj' := mem_range.1 hj
    rw [show N - 1 - (N - 1 - j) = j by omega, abs_mul]
    calc _ ≤ (ρ + a) ^ j * (a ^ 2 * ρ ^ (N - 1 - j)) :=
          mul_le_mul (ih j hj') (hβ _ (by omega)) (abs_nonneg _) (pow_nonneg (add_nonneg hρ ha) _)
      _ = _ := by ring
  have all : ∀ N ≤ L + 1, |y N| ≤ (ρ + a) ^ N := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro hN
      rcases N with _ | N
      · simp [y0]
      · refine (key N (by omega) fun m hm => ih m (by omega) (by omega)).trans ?_
        have h1 : 0 ≤ ρ ^ N := pow_nonneg hρ _
        have h2 : 0 ≤ (ρ + a) ^ N := pow_nonneg (add_nonneg hρ ha) _
        rw [pow_succ]
        nlinarith [mul_nonneg ha h1, mul_nonneg hρ h2]
  exact fun N hN => key N hN fun m hm => all m (by omega)

/-- The row `i` of `B`, restricted to the columns in `T`. -/
def rowOn (B : Matrix ι ι ℝ) (T : Finset ι) (i l : ι) : ℝ := if l ∈ T then B i l else 0

theorem rowOn_dot (B : Matrix ι ι ℝ) (T : Finset ι) (i : ι) :
    rowOn B T i ⬝ᵥ rowOn B T i = ∑ l ∈ T, B i l ^ 2 := by
  simp only [dotProduct, rowOn]
  rw [← sum_filter_add_sum_filter_not univ (fun l => l ∈ T),
    sum_eq_zero (s := univ.filter fun l => l ∉ T) fun l hl => by simp [(mem_filter.1 hl).2]]
  rw [filter_mem_eq_inter, univ_inter, add_zero]
  exact sum_congr rfl fun l hl => by simp [hl, sq]

theorem pad_mulVec_left (S : Finset ι) (B : Matrix ι ι ℝ) (z : ι → ℝ) {i : ι} (hi : i ∉ S) :
    (pad S B *ᵥ z) i = 0 := by
  simp only [mulVec, dotProduct]
  exact sum_eq_zero fun j _ => by rw [pad_left _ hi, zero_mul]

theorem pad_mulVec_split (B : Matrix ι ι ℝ) (S : Finset ι) {i : ι} (hi : i ∈ S)
    {z : ι → ℝ} (hz : z i = 0) :
    pad S B *ᵥ z = pad (S.erase i) B *ᵥ z + (rowOn B (S.erase i) i ⬝ᵥ z) • Pi.single i 1 := by
  ext l
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct]
  by_cases hl : l = i
  · subst hl
    have h0 : ∑ m, pad (S.erase l) B l m * z m = 0 :=
      sum_eq_zero fun m _ => by rw [pad_left _ (notMem_erase _ _), zero_mul]
    rw [Pi.single_eq_same, mul_one, h0, zero_add]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m = l
    · subst hm; simp [hz]
    · simp [pad_apply, rowOn, hi, hm]
  · rw [Pi.single_eq_of_ne hl, mul_zero, add_zero]
    refine sum_congr rfl fun m _ => ?_
    by_cases hm : m = i
    · subst hm; simp [hz]
    · simp [pad_apply, hl, hm]

theorem pad_mulVec_single {B : Matrix ι ι ℝ} (hB : B.IsSymm) (h0 : ∀ i, B i i = 0) (S : Finset ι)
    {i : ι} (hi : i ∈ S) : pad S B *ᵥ Pi.single i 1 = rowOn B (S.erase i) i := by
  ext l
  rw [mulVec_single_one, col_apply]
  by_cases hl : l = i
  · subst hl; simp [pad_apply, rowOn, h0]
  · simp [pad_apply, rowOn, hl, hi, hB.apply i l]

/-- The first-return recursion for the diagonal entry of the powers of a principal submatrix. -/
theorem return_rec {B : Matrix ι ι ℝ} (hB : B.IsSymm) (h0 : ∀ i, B i i = 0) (S : Finset ι) {i : ι}
    (hi : i ∈ S) (N : ℕ) :
    (pad S B ^ (N + 1)) i i = ∑ s ∈ range N, (pad S B ^ (N - 1 - s)) i i *
      quad (pad (S.erase i) B ^ s) (rowOn B (S.erase i) i) := by
  set V := pad S B
  set V' := pad (S.erase i) B
  set b := rowOn B (S.erase i) i
  have hbi : b i = 0 := by simp [b, rowOn]
  have hV' : ∀ z : ι → ℝ, (V' *ᵥ z) i = 0 := fun z => pad_mulVec_left _ _ _ (notMem_erase _ _)
  have hent : ∀ N, (V ^ N) i i = (V ^ N *ᵥ Pi.single i 1) i := fun N => by
    rw [mulVec_single_one, col_apply]
  have hp : ∀ s, (V' ^ s *ᵥ b) i = 0 := by
    intro s
    rcases s with _ | s
    · simpa using hbi
    · rw [pow_succ', ← mulVec_mulVec]; exact hV' _
  have hz : ∀ N, V ^ N *ᵥ Pi.single i 1 = (V ^ N) i i • Pi.single i 1 +
      ∑ s ∈ range N, (V ^ (N - 1 - s)) i i • (V' ^ s *ᵥ b) := by
    intro N
    induction N with
    | zero => ext l; simp [Pi.single_apply, Matrix.one_apply]
    | succ N ih =>
      set z := ∑ s ∈ range N, (V ^ (N - 1 - s)) i i • (V' ^ s *ᵥ b) with hzd
      have hzi : z i = 0 := by
        rw [hzd, Finset.sum_apply]
        exact sum_eq_zero fun s _ => by rw [Pi.smul_apply, hp, smul_zero]
      have h1 : V ^ (N + 1) *ᵥ Pi.single i 1 =
          (V ^ N) i i • b + (V' *ᵥ z + (b ⬝ᵥ z) • Pi.single i 1) := by
        rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, mulVec_smul, pad_mulVec_single hB h0 S hi,
          pad_mulVec_split B S hi hzi]
      have h2 : (V ^ (N + 1)) i i = b ⬝ᵥ z := by
        rw [hent, h1]
        simp [hbi, hV']
      rw [h1, h2, sum_range_succ', add_comm ((b ⬝ᵥ z) • Pi.single i 1)]
      have h3 : V' *ᵥ z = ∑ s ∈ range N, (V ^ (N + 1 - 1 - (s + 1))) i i • (V' ^ (s + 1) *ᵥ b) := by
        rw [hzd, mulVec_sum]
        refine sum_congr rfl fun s hs => ?_
        rw [mulVec_smul, pow_succ' V' s, ← mulVec_mulVec, show N + 1 - 1 - (s + 1) = N - 1 - s by omega]
      rw [← h3, pow_zero, one_mulVec, Nat.add_sub_cancel, Nat.sub_zero]
      abel
  have h4 : (V ^ (N + 1)) i i = b ⬝ᵥ ∑ s ∈ range N, (V ^ (N - 1 - s)) i i • (V' ^ s *ᵥ b) := by
    have hzi : (∑ s ∈ range N, (V ^ (N - 1 - s)) i i • (V' ^ s *ᵥ b)) i = 0 := by
      rw [Finset.sum_apply]
      exact sum_eq_zero fun s _ => by rw [Pi.smul_apply, hp, smul_zero]
    rw [hent, pow_succ', ← mulVec_mulVec, hz N, mulVec_add, mulVec_smul,
      pad_mulVec_single hB h0 S hi, pad_mulVec_split B S hi hzi]
    simp [b, rowOn, pad_mulVec_left _ _ _ (notMem_erase i S)]
  rw [h4, dotProduct_sum]
  exact sum_congr rfl fun s _ => by rw [dotProduct_smul, smul_eq_mul, quad_eq_dot]

theorem return_le {B : Matrix ι ι ℝ} (hB : B.IsSymm) (h0 : ∀ i, B i i = 0) (S : Finset ι) {i : ι}
    (hi : i ∈ S) (r : ℕ) :
    (pad S B ^ (2 * r + 2)) i i ≤ (2 * r + 1) * 2 ^ (2 * r) *
      (quad (pad (S.erase i) B ^ (2 * r)) (rowOn B (S.erase i) i) +
        (∑ l ∈ S.erase i, B i l ^ 2) ^ (r + 1)) := by
  set b := rowOn B (S.erase i) i
  have hc : 0 ≤ b ⬝ᵥ b := sum_nonneg fun _ _ => mul_self_nonneg _
  obtain ⟨ρ, hρ, h1, h2⟩ := quad_radius (pad_symm hB (S.erase i)) b (2 * r) (Or.inl (even_two_mul r))
  have hs := Real.sq_sqrt hc
  have h3 := return_bound (β := fun s => quad (pad (S.erase i) B ^ s) b)
    (y := fun N => (pad S B ^ N) i i) (Real.sqrt_nonneg _) hρ (L := 2 * r)
    (by rw [hs]; exact h2) (by simp) (return_rec hB h0 S hi) (2 * r + 1) le_rfl
  have h4 := pow_sub_pow_le ρ _ hρ (Real.sqrt_nonneg (b ⬝ᵥ b)) (2 * r)
  have h5 := add_pow_le_two _ _ hρ (Real.sqrt_nonneg (b ⬝ᵥ b)) (2 * r)
  have h6 := (le_abs_self _).trans h3
  push_cast at h4
  rw [← rowOn_dot, ← h1]
  have h7 : √(b ⬝ᵥ b) ^ (2 * r) = (b ⬝ᵥ b) ^ r := by rw [pow_mul, hs]
  calc _ ≤ √(b ⬝ᵥ b) * ((2 * r + 1) * √(b ⬝ᵥ b) *
        (2 ^ (2 * r) * (ρ ^ (2 * r) + √(b ⬝ᵥ b) ^ (2 * r)))) :=
        h6.trans (mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity)))
          (Real.sqrt_nonneg _))
    _ = (2 * r + 1) * 2 ^ (2 * r) * (√(b ⬝ᵥ b) ^ 2 * ρ ^ (2 * r) +
        √(b ⬝ᵥ b) ^ 2 * √(b ⬝ᵥ b) ^ (2 * r)) := by ring
    _ = _ := by rw [hs, h7]; ring

/-! ## The bound for independent selectors -/

theorem trace_pad_pow (S : Finset ι) (B : Matrix ι ι ℝ) (N : ℕ) :
    (pad S B ^ (N + 1)).trace = ∑ i ∈ S, (pad S B ^ (N + 1)) i i := by
  simp only [Matrix.trace, Matrix.diag]
  refine (sum_subset (subset_univ S) fun i _ hi => ?_).symm
  rw [pow_succ', Matrix.mul_apply]
  exact sum_eq_zero fun j _ => by rw [pad_left _ hi, zero_mul]

theorem sum_sq_symm {B : Matrix ι ι ℝ} (hB : B.IsSymm) (u : ℝ) (hu : 0 ≤ u) :
    gramw (fun _ => u) (fun l i => √u * B l i) = (u • B) * (u • B) := by
  ext a b
  simp only [gramw, Matrix.of_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [hB.apply a i]
  linear_combination (u * B a i * B i b) * Real.mul_self_sqrt hu

theorem trace_unit_pow (M : Matrix Unit Unit ℝ) (m : ℕ) : (M ^ m).trace = M () () ^ m := by
  have : ∀ m : ℕ, (M ^ m) () () = M () () ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [pow_succ, Matrix.mul_apply, pow_succ]; simp [ih]
  simp [Matrix.trace, this]

/-- The expected trace of the power `2r+2` of the restriction to independently selected labels. -/
theorem master_bern (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (u : ℝ),
    0 ≤ u → u ≤ 1 / 2 → ∀ B : Matrix ι ι ℝ, B.IsSymm → (∀ i, B i i = 0) →
    bern u (fun S => (pad S B ^ (2 * r + 2)).trace) ≤
      C * (((u • B) ^ (2 * r + 2)).trace + u * ∑ i, (u * ∑ l, B i l ^ 2) ^ (r + 1) +
        u ^ 2 * ∑ i, ∑ l, (B i l ^ 2) ^ (r + 1)) := by
  obtain ⟨C₁, hC₁, H₁⟩ := rosenthal_psd r
  set K : ℝ := 2 * ((2 * r + 1) * 2 ^ (2 * r)) with hK
  have hK0 : 0 < K := by positivity
  set ε : ℝ := (2 * K)⁻¹ with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨2 * K * ε⁻¹ ^ r * C₁ + 2 * K * C₁, by positivity, fun ι _ _ u h0 h1 B hB hd => ?_⟩
  have h1' : u ≤ 1 := by linarith
  have hVs : ∀ S, (pad S B).IsSymm := pad_symm hB
  -- the two contributions of one label
  set q : ι → Finset ι → ℝ := fun i T => quad (pad T B ^ (2 * r)) (rowOn B T i) with hq
  set c : ι → Finset ι → ℝ := fun i T => (∑ l ∈ T, B i l ^ 2) ^ (r + 1) with hc
  have hq0 : ∀ i T, 0 ≤ q i T := fun i T => quad_pow_even_nonneg (hVs T) r _
  have hc0 : ∀ i T, 0 ≤ c i T := fun i T => pow_nonneg (sum_nonneg fun _ _ => sq_nonneg _) _
  have e1 : bern u (fun S => (pad S B ^ (2 * r + 2)).trace) ≤
      K * (∑ i, u * bern u (q i) + ∑ i, u * bern u (c i)) := by
    have a1 : bern u (fun S => (pad S B ^ (2 * r + 2)).trace) ≤ bern u fun S => ∑ i ∈ S,
        (2 * r + 1) * 2 ^ (2 * r) * (q i (S.erase i) + c i (S.erase i)) := by
      refine bern_mono h0 h1' fun S => ?_
      rw [trace_pad_pow]
      exact sum_le_sum fun i hi => return_le hB hd S hi r
    refine a1.trans ?_
    rw [bern_sum_mem u fun i S => (2 * r + 1) * 2 ^ (2 * r) * (q i (S.erase i) + c i (S.erase i))]
    simp only [erase_insert_eq_erase, bern_mul_left]
    have a2 : ∀ i, bern u (fun S => q i (S.erase i) + c i (S.erase i)) ≤
        2 * (bern u (q i) + bern u (c i)) := by
      intro i
      rw [bern_add]
      have b1 := bern_erase_le h0 h1 i (hq0 i)
      have b2 := bern_erase_le h0 h1 i (hc0 i)
      linarith
    calc _ ≤ u * ∑ i, (2 * r + 1) * 2 ^ (2 * r) * (2 * (bern u (q i) + bern u (c i))) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (a2 i) (by positivity)) h0
      _ = _ := by
          rw [← mul_sum, ← mul_sum, ← mul_sum, ← mul_sum, ← mul_add, ← sum_add_distrib, hK]; ring
  -- the first contribution, by Young's inequality
  have hsq : ∀ S, pad S B ^ (2 * r) = (pad S B * pad S B) ^ r := fun S => by rw [pow_mul, sq]
  have hsq' : ∀ S, pad S B ^ (2 * r + 2) = (pad S B * pad S B) ^ (r + 1) := fun S => by
    rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul, sq]
  have hpp : ∀ S x, 0 ≤ quad (pad S B * pad S B) x := fun S x => by
    have := quad_pow_even_nonneg (hVs S) 1 x
    rwa [mul_one, sq] at this
  set v : ι → ι → ℝ := fun l i => √u * B l i with hv
  have hflip : ∀ S, (gramw (fun _ => u) (rowOn B S) ^ (r + 1)).trace =
      (gramw (ind S) v ^ (r + 1)).trace := by
    intro S
    let R : Matrix ι ι ℝ := Matrix.of fun i l => √u * (ind S l * B i l)
    have r1 : gramw (fun _ => u) (rowOn B S) = Rᵀ * R := by
      ext a b
      simp only [gramw, R, Matrix.of_apply, Matrix.mul_apply, transpose_apply, rowOn, ind]
      refine sum_congr rfl fun i _ => ?_
      have := Real.mul_self_sqrt h0
      split_ifs <;> simp <;> linear_combination (-(B i a * B i b)) * this
    have r2 : gramw (ind S) v = R * Rᵀ := by
      ext a b
      simp only [gramw, R, Matrix.of_apply, Matrix.mul_apply, transpose_apply, hv, ind]
      refine sum_congr rfl fun i _ => ?_
      rw [hB.apply a i, hB.apply b i]
      split_ifs <;> simp
    rw [r1, r2, trace_mul_pow_comm]
  have e2 : ∀ S, ∑ i, u * q i S ≤ ε * (pad S B ^ (2 * r + 2)).trace +
      ε⁻¹ ^ r * (gramw (ind S) v ^ (r + 1)).trace := by
    intro S
    rw [← hflip, hsq']
    simp only [hq]
    rw [← trace_gramw_mul, hsq]
    exact trace_young (gramw_symm _ _) (mul_self_symm (hVs S)) (quad_gramw_nonneg (fun _ => h0) _)
      (hpp S) hε0 r
  have e3 := bern_mono h0 h1' e2
  rw [bern_add, bern_mul_left, bern_mul_left, bern_sum] at e3
  simp only [bern_mul_left] at e3
  have e4 := H₁ ι ι u h0 h1 v
  have hvv : ∀ i, v i ⬝ᵥ v i = u * ∑ l, B i l ^ 2 := by
    intro i
    simp only [dotProduct, hv, mul_sum]
    exact sum_congr rfl fun l _ => by linear_combination (B i l ^ 2) * Real.mul_self_sqrt h0
  simp only [hvv] at e4
  rw [sum_sq_symm hB u h0, ← sq, ← pow_mul, show 2 * (r + 1) = 2 * r + 2 by ring] at e4
  -- the second contribution, a scalar sum
  have e5 : ∀ i, bern u (c i) ≤
      C₁ * ((u * ∑ l, B i l ^ 2) ^ (r + 1) + u * ∑ l, (B i l ^ 2) ^ (r + 1)) := by
    intro i
    have := H₁ ι Unit u h0 h1 fun l _ => B i l
    simp only [trace_unit_pow, gramw, Matrix.of_apply, dotProduct, univ_unique, sum_singleton] at this
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
    · congr 1; ext S
      simp only [hc, ind, ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, sq]
    · simp only [mul_sum, sq]
  set X := bern u (fun S => (pad S B ^ (2 * r + 2)).trace) with hX
  set Y₁ := ((u • B) ^ (2 * r + 2)).trace with hY₁
  set Y₂ := u * ∑ i, (u * ∑ l, B i l ^ 2) ^ (r + 1) with hY₂
  set Y₃ := u ^ 2 * ∑ i, ∑ l, (B i l ^ 2) ^ (r + 1) with hY₃
  have p1 : 0 ≤ Y₁ := by
    rw [hY₁, ← spectralSum_pow (hB.smul u)]
    exact spectralSum_nonneg (hB.smul u) fun x => by
      rw [show 2 * r + 2 = 2 * (r + 1) by ring, pow_mul]; positivity
  have p2 : 0 ≤ Y₂ := mul_nonneg h0 (sum_nonneg fun i _ =>
    pow_nonneg (mul_nonneg h0 (sum_nonneg fun _ _ => sq_nonneg _)) _)
  have p3 : 0 ≤ Y₃ := mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun l _ => by positivity)
  have e6 : ∑ i, u * bern u (c i) ≤ C₁ * (Y₂ + Y₃) := by
    calc _ ≤ ∑ i, u * (C₁ * ((u * ∑ l, B i l ^ 2) ^ (r + 1) + u * ∑ l, (B i l ^ 2) ^ (r + 1))) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (e5 i) h0
      _ = _ := by
          rw [hY₂, hY₃, mul_sum (s := univ) (f := fun i => ∑ l, (B i l ^ 2) ^ (r + 1)),
            mul_sum (s := univ) (f := fun i => (u * ∑ l, B i l ^ 2) ^ (r + 1)), ← sum_add_distrib,
            mul_sum]
          exact sum_congr rfl fun i _ => by ring
  have e7 : K * ε = 1 / 2 := by rw [hε]; field_simp
  have e8 := mul_le_mul_of_nonneg_left e3 hK0.le
  have e9 := mul_le_mul_of_nonneg_left e4 (by positivity : 0 ≤ K * ε⁻¹ ^ r)
  have e10 := mul_le_mul_of_nonneg_left e6 hK0.le
  have e11 : K * (ε * X) = 1 / 2 * X := by rw [← mul_assoc, e7]
  rw [mul_add] at e1 e8
  rw [e11] at e8
  have g1 : 0 ≤ K * ε⁻¹ ^ r * C₁ := by positivity
  have g2 : 0 ≤ K * C₁ := by positivity
  have := mul_nonneg g1 p3
  have := mul_nonneg g2 p1
  nlinarith

/-- The same bound for the uniform subset of `k` out of `n` labels, with `q = k / n`. -/
theorem master_fixed (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (n k : ℕ), 0 < n → k ≤ n →
    ∀ B : Matrix (Fin n) (Fin n) ℝ, B.IsSymm → (∀ i, B i i = 0) →
    sampleMean k (fun S => (pad S B ^ (2 * r + 2)).trace) ≤
      C * (((frac k n • B) ^ (2 * r + 2)).trace +
        frac k n * ∑ i, (frac k n * ∑ l, B i l ^ 2) ^ (r + 1) +
        frac k n ^ 2 * ∑ i, ∑ l, (B i l ^ 2) ^ (r + 1)) := by
  obtain ⟨C, hC, H⟩ := master_bern r
  refine ⟨2 * C * 4 ^ (2 * r + 2) + 8 ^ (2 * r + 2), by positivity, fun n k hn hk B hB hd => ?_⟩
  have hq0 : 0 ≤ frac k n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set q := frac k n with hq
  have heven : ∀ T : Matrix (Fin n) (Fin n) ℝ, T.IsSymm →
      (T ^ (2 * r + 2)).trace = Np ((2 * (r + 1) : ℕ) : ℝ) T := fun T hT => by
    rw [Np_even hT]; congr 2
  have hp : (1 : ℝ) ≤ ((2 * (r + 1) : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg r : (0:ℝ) ≤ r)]
  set Y₁ := ((q • B) ^ (2 * r + 2)).trace with hY₁
  set Y₂ := q * ∑ i, (q * ∑ l, B i l ^ 2) ^ (r + 1) with hY₂
  set Y₃ := q ^ 2 * ∑ i, ∑ l, (B i l ^ 2) ^ (r + 1) with hY₃
  have p1 : 0 ≤ Y₁ := by rw [hY₁, heven _ (hB.smul q)]; exact Np_nonneg (hB.smul q) _
  have hs : ∀ i, 0 ≤ ∑ l, B i l ^ 2 := fun i => sum_nonneg fun _ _ => sq_nonneg _
  have p2 : 0 ≤ Y₂ := mul_nonneg hq0 (sum_nonneg fun i _ => pow_nonneg (mul_nonneg hq0 (hs i)) _)
  have p3 : 0 ≤ Y₃ := mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun l _ => by positivity)
  have hscale : ∀ t : ℝ, ((t • (q • B)) ^ (2 * r + 2)).trace = t ^ (2 * r + 2) * Y₁ := fun t => by
    rw [smul_pow, trace_smul, smul_eq_mul]
  rcases le_total (4 * q) (1 / 2) with h | h
  · have h1 := sampleMean_le_bern (f := fun S => (pad S B ^ (2 * r + 2)).trace) hk hn
      (fun S => by rw [heven _ (pad_symm hB S)]; exact Np_nonneg (pad_symm hB S) _)
      (fun S S' hSS => by
        simp only [heven _ (pad_symm hB _)]; exact Np_pad_mono hB hSS hp)
    rw [show (4 : ℝ) * (k / n) = 4 * q from rfl, min_eq_right (by linarith)] at h1
    have h2 := H (Fin n) (4 * q) (by linarith) h B hB hd
    have h3 : (((4 * q) • B) ^ (2 * r + 2)).trace = 4 ^ (2 * r + 2) * Y₁ := by
      rw [← hscale, smul_smul]
    have h4 : 4 * q * ∑ i, (4 * q * ∑ l, B i l ^ 2) ^ (r + 1) = 4 ^ (r + 2) * Y₂ := by
      have : ∀ i, (4 * q * ∑ l, B i l ^ 2) ^ (r + 1) = 4 ^ (r + 1) * (q * ∑ l, B i l ^ 2) ^ (r + 1) :=
        fun i => by rw [← mul_pow, mul_assoc]
      simp only [this, ← mul_sum]; rw [hY₂, pow_succ 4 (r + 1)]; ring
    have h5 : (4 * q) ^ 2 * ∑ i, ∑ l, (B i l ^ 2) ^ (r + 1) = 4 ^ 2 * Y₃ := by rw [hY₃]; ring
    rw [h3, h4, h5] at h2
    have k1 : (4 : ℝ) ^ (r + 2) ≤ 4 ^ (2 * r + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have k2 : (4 : ℝ) ^ 2 ≤ 4 ^ (2 * r + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h6 : 4 ^ (2 * r + 2) * Y₁ + 4 ^ (r + 2) * Y₂ + 4 ^ 2 * Y₃ ≤ 4 ^ (2 * r + 2) * (Y₁ + Y₂ + Y₃) := by
      nlinarith [mul_le_mul_of_nonneg_right k1 p2, mul_le_mul_of_nonneg_right k2 p3]
    have h7 : 0 ≤ (8 : ℝ) ^ (2 * r + 2) * (Y₁ + Y₂ + Y₃) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h6 hC]
  · have h1 : sampleMean k (fun S => (pad S B ^ (2 * r + 2)).trace) ≤ (B ^ (2 * r + 2)).trace := by
      rw [← sampleMean_const (n := n) hk ((B ^ (2 * r + 2)).trace)]
      refine sampleMean_mono fun S _ => ?_
      rw [heven _ (pad_symm hB S), heven _ hB]
      exact Np_pad_le hB S hp
    have hq1 : 0 < q := by linarith
    have h2 : (B ^ (2 * r + 2)).trace = q⁻¹ ^ (2 * r + 2) * Y₁ := by
      rw [← hscale, smul_smul, inv_mul_cancel₀ hq1.ne', one_smul]
    have h3 : q⁻¹ ≤ 8 := by rw [inv_le_comm₀ hq1 (by norm_num)]; linarith
    have h4 : q⁻¹ ^ (2 * r + 2) ≤ 8 ^ (2 * r + 2) := pow_le_pow_left₀ (inv_nonneg.2 hq0) h3 _
    rw [h2] at h1
    have h5 := mul_le_mul_of_nonneg_right h4 p1
    have h6 : 0 ≤ 2 * C * 4 ^ (2 * r + 2) * (Y₁ + Y₂ + Y₃) := by positivity
    have h7 : 0 ≤ (8 : ℝ) ^ (2 * r + 2) * (Y₂ + Y₃) := by positivity
    nlinarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices
