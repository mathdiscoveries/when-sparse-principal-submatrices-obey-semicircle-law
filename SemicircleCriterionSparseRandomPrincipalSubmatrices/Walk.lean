/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Master

/-!
# Deleting one sampled vertex

The entries of a power of a principal submatrix are written through the walks that leave a vertex for the
last time. This gives the exact change of an entry when a vertex is deleted, and a bound for its square by
the entries of lower powers at that vertex.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The sum over the walks of length `b + 1` in `S` that start at `l`, never return to `l` and end
at `j`. -/
def phi (B : Matrix ι ι ℝ) (S : Finset ι) (l j : ι) (b : ℕ) : ℝ :=
  rowOn B (S.erase l) l ⬝ᵥ (pad (S.erase l) B ^ b *ᵥ Pi.single j 1)

theorem pow_erase_left (B : Matrix ι ι ℝ) (S : Finset ι) {l j : ι} (hj : j ≠ l) (b : ℕ) :
    (pad (S.erase l) B ^ b *ᵥ Pi.single j 1) l = 0 := by
  rcases b with _ | b
  · simp [Ne.symm hj]
  · rw [pow_succ', ← mulVec_mulVec]; exact pad_mulVec_left _ _ _ (notMem_erase _ _)

/-- The last visit to `l`. -/
theorem visit_vec (B : Matrix ι ι ℝ) (S : Finset ι) {l j : ι} (hl : l ∈ S) (hj : j ≠ l) (h : ℕ) :
    pad S B ^ h *ᵥ Pi.single j 1 = pad (S.erase l) B ^ h *ᵥ Pi.single j 1 +
      ∑ a ∈ range h, phi B S l j (h - 1 - a) • (pad S B ^ a *ᵥ Pi.single l 1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [pow_succ', ← mulVec_mulVec, ih, mulVec_add, pad_mulVec_split B S hl (pow_erase_left B S hj h),
      mulVec_mulVec, ← pow_succ', add_assoc, sum_range_succ', mulVec_sum, add_comm (_ • Pi.single l 1)]
    congr 2
    · refine sum_congr rfl fun a _ => ?_
      rw [mulVec_smul, mulVec_mulVec, ← pow_succ', show h + 1 - 1 - (a + 1) = h - 1 - a by omega]
    · rw [Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mulVec]; rfl

theorem visit (B : Matrix ι ι ℝ) (S : Finset ι) {l j : ι} (hl : l ∈ S) (hj : j ≠ l) (h : ℕ) (i : ι) :
    (pad S B ^ h) i j = (pad (S.erase l) B ^ h) i j +
      ∑ a ∈ range h, phi B S l j (h - 1 - a) * (pad S B ^ a) i l := by
  have := congrFun (visit_vec B S hl hj h) i
  simpa [mulVec_single_one, col_apply, Finset.sum_apply] using this

/-- The entry at `l` itself, through the returns to `l`. -/
theorem visit_self (B : Matrix ι ι ℝ) (S : Finset ι) {l j : ι} (hl : l ∈ S) (hj : j ≠ l) (h : ℕ) :
    (pad S B ^ h) l j = ∑ a ∈ range h, (pad S B ^ a) l l * phi B S l j (h - 1 - a) := by
  have h1 := pow_erase_left B S hj h
  rw [mulVec_single_one, col_apply] at h1
  rw [visit B S hl hj h l, h1, zero_add]
  exact sum_congr rfl fun a _ => mul_comm _ _

/-- The kernel `∑_{a=1}^{h-1} ((V^a)_il)²`. -/
def KK (B : Matrix ι ι ℝ) (h : ℕ) (S : Finset ι) (i l : ι) : ℝ :=
  ∑ a ∈ Icc 1 (h - 1), (pad S B ^ a) i l ^ 2

/-- The vertex factor that comes with a deletion. -/
def QQ (B : Matrix ι ι ℝ) (h : ℕ) (S : Finset ι) (l : ι) : ℝ :=
  h * (h * (1 + ∑ a ∈ range h, (pad S B ^ a) l l ^ 2)) ^ h

theorem KK_nonneg (B : Matrix ι ι ℝ) (h : ℕ) (S : Finset ι) (i l : ι) : 0 ≤ KK B h S i l :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem KK_symm {B : Matrix ι ι ℝ} (hB : B.IsSymm) (h : ℕ) (S : Finset ι) (i l : ι) :
    KK B h S i l = KK B h S l i :=
  sum_congr rfl fun a _ => by rw [(isSymm_pow (pad_symm hB S) a).apply]

theorem QQ_nonneg (B : Matrix ι ι ℝ) (h : ℕ) (S : Finset ι) (l : ι) : 0 ≤ QQ B h S l := by
  have : 0 ≤ ∑ a ∈ range h, (pad S B ^ a) l l ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  unfold QQ; positivity

theorem sq_sum_le (s : Finset ℕ) (f : ℕ → ℝ) : (∑ a ∈ s, f a) ^ 2 ≤ #s * ∑ a ∈ s, f a ^ 2 := by
  have := sum_mul_sq_le_sq_mul_sq s (fun _ => 1) f
  simpa using this

theorem phi_sq_le (B : Matrix ι ι ℝ) (S : Finset ι) {l j : ι} (hl : l ∈ S) (hj : j ≠ l) {h : ℕ} :
    ∀ b, b + 2 ≤ h → phi B S l j b ^ 2 ≤
      (h * (1 + ∑ a ∈ range h, (pad S B ^ a) l l ^ 2)) ^ (b + 1) * KK B h S l j := by
  set Θ := 1 + ∑ a ∈ range h, (pad S B ^ a) l l ^ 2 with hΘ
  have hΘ1 : 1 ≤ Θ := by linarith [sum_nonneg fun a (_ : a ∈ range h) => sq_nonneg ((pad S B ^ a) l l)]
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro hb
    have hh : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
    have hK := KK_nonneg B h S l j
    have hT : 1 ≤ h * Θ := by nlinarith
    have h1 : phi B S l j b = (pad S B ^ (b + 1)) l j -
        ∑ a ∈ range b, (pad S B ^ (a + 1)) l l * phi B S l j (b - 1 - a) := by
      rw [visit_self B S hl hj (b + 1), sum_range_succ']
      simp only [pow_zero, Matrix.one_apply_eq, one_mul, Nat.add_sub_cancel, Nat.sub_zero]
      rw [sum_congr rfl fun a _ => by rw [show b - (a + 1) = b - 1 - a by omega]]
      ring
    have h2 : (pad S B ^ (b + 1)) l j ^ 2 ≤ (h * Θ) ^ b * KK B h S l j := by
      have h3 : (pad S B ^ (b + 1)) l j ^ 2 ≤ KK B h S l j :=
        single_le_sum (f := fun a => (pad S B ^ a) l j ^ 2) (fun _ _ => sq_nonneg _)
          (mem_Icc.2 ⟨by omega, by omega⟩)
      nlinarith [one_le_pow₀ hT (n := b)]
    have h3 : (∑ a ∈ range b, (pad S B ^ (a + 1)) l l * phi B S l j (b - 1 - a)) ^ 2 ≤
        b * ((Θ - 1) * ((h * Θ) ^ b * KK B h S l j)) := by
      refine (sq_sum_le _ _).trans ?_
      rw [card_range]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc _ ≤ ∑ a ∈ range b, (pad S B ^ (a + 1)) l l ^ 2 * ((h * Θ) ^ b * KK B h S l j) := by
            refine sum_le_sum fun a ha => ?_
            have ha' := mem_range.1 ha
            rw [mul_pow]
            refine mul_le_mul_of_nonneg_left ((ih _ (by omega) (by omega)).trans ?_) (sq_nonneg _)
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by omega)) hK
        _ ≤ _ := by
            rw [← sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            rw [hΘ, add_sub_cancel_left, ← sum_image (s := range b) (g := fun a => a + 1)
              (f := fun a => (pad S B ^ a) l l ^ 2) fun x _ y _ hxy => by simpa using hxy]
            refine sum_le_sum_of_subset_of_nonneg (fun a ha => ?_) fun _ _ _ => sq_nonneg _
            obtain ⟨c, hc, rfl⟩ := mem_image.1 ha
            have := mem_range.1 hc
            exact mem_range.2 (by omega)
    set A := (h * Θ) ^ b * KK B h S l j with hA
    have hA0 : 0 ≤ A := by positivity
    have hb' : (b : ℝ) + 2 ≤ h := by exact_mod_cast hb
    set x := (pad S B ^ (b + 1)) l j
    set y := ∑ a ∈ range b, (pad S B ^ (a + 1)) l l * phi B S l j (b - 1 - a)
    have h4 : (x - y) ^ 2 ≤ (b + 1) * (x ^ 2 + (Θ - 1) * A) := by
      rcases Nat.eq_zero_or_pos b with hb0 | hb0
      · have : y ^ 2 ≤ 0 := by simpa [hb0] using h3
        have hy : y = 0 := by nlinarith [sq_nonneg y]
        have hb1 : (b : ℝ) = 0 := by exact_mod_cast hb0
        rw [hy, hb1]
        nlinarith [mul_nonneg (sub_nonneg.2 hΘ1) hA0]
      · have hb1 : (0 : ℝ) < b := by exact_mod_cast hb0
        have h5 : (x - y) ^ 2 ≤ (b + 1) * x ^ 2 + (b + 1) / b * y ^ 2 := by
          have : (b + 1) * x ^ 2 + (b + 1) / b * y ^ 2 - (x - y) ^ 2 = (b * x + y) ^ 2 / b := by
            field_simp; ring
          nlinarith [div_nonneg (sq_nonneg (b * x + y)) hb1.le]
        have h6 : (b + 1) / b * y ^ 2 ≤ (b + 1) * ((Θ - 1) * A) := by
          calc _ ≤ (b + 1) / b * (b * ((Θ - 1) * A)) := mul_le_mul_of_nonneg_left h3 (by positivity)
            _ = _ := by field_simp
        linarith
    rw [h1]
    calc _ ≤ (b + 1) * (x ^ 2 + (Θ - 1) * A) := h4
      _ ≤ (b + 1) * (A + (Θ - 1) * A) := by
          exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (b + 1) * (Θ * A) := by ring
      _ ≤ h * (Θ * A) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by rw [hA, pow_succ]; ring

theorem phi_sq_le' (B : Matrix ι ι ℝ) (S : Finset ι) {l j : ι} (hl : l ∈ S) (hj : j ≠ l) {h b : ℕ}
    (hb : b + 2 ≤ h) : h * phi B S l j b ^ 2 ≤ QQ B h S l * KK B h S l j := by
  have h1 := phi_sq_le B S hl hj b hb
  have hh : (1 : ℝ) ≤ h := by exact_mod_cast (by omega : 1 ≤ h)
  have hT : 1 ≤ h * (1 + ∑ a ∈ range h, (pad S B ^ a) l l ^ 2) := by
    nlinarith [sum_nonneg fun a (_ : a ∈ range h) => sq_nonneg ((pad S B ^ a) l l)]
  rw [QQ, mul_assoc]
  refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by linarith)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hT (by omega)) (KK_nonneg _ _ _ _ _)

/-- The squared change of an entry when a vertex off its two ends is deleted. -/
theorem del_sq_le (B : Matrix ι ι ℝ) (S : Finset ι) {i j l : ι} (hl : l ∈ S) (hi : i ≠ l)
    (hj : j ≠ l) (h : ℕ) : ((pad S B ^ h) i j - (pad (S.erase l) B ^ h) i j) ^ 2 ≤
      QQ B h S l * KK B h S i l * KK B h S l j := by
  rw [visit B S hl hj h i, add_sub_cancel_left]
  have h1 : ∑ a ∈ range h, phi B S l j (h - 1 - a) * (pad S B ^ a) i l =
      ∑ a ∈ Icc 1 (h - 1), phi B S l j (h - 1 - a) * (pad S B ^ a) i l := by
    refine (sum_subset (fun a ha => ?_) fun a ha ha' => ?_).symm
    · have := mem_Icc.1 ha; exact mem_range.2 (by omega)
    · have h2 := mem_range.1 ha
      have : a = 0 := by
        by_contra h0; exact ha' (mem_Icc.2 ⟨by omega, by omega⟩)
      subst this; simp [hi]
  rw [h1]
  refine (sq_sum_le _ _).trans ?_
  rw [Nat.card_Icc, KK, mul_right_comm, mul_sum, mul_sum]
  refine sum_le_sum fun a ha => ?_
  have ha' := mem_Icc.1 ha
  rw [mul_pow, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  refine le_trans ?_ (phi_sq_le' B S hl hj (h := h) (b := h - 1 - a) (by omega))
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast (by omega : h - 1 + 1 - 1 ≤ h)

end SemicircleCriterionSparseRandomPrincipalSubmatrices
