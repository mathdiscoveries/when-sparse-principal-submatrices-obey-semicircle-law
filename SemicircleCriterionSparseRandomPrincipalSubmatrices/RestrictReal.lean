/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Layer
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Fourth
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Master

/-!
# Restriction to a sample in real orders

For every real `p > 2` the mean `p`-th power of a uniform `k`-sample, `1 ≤ k ≤ n`, of a symmetric matrix with zero
diagonal is bounded by the `p`-th powers of the spectrum, of the rows and of the entries. This file has the estimates
at one level, and `RestrictMain.lean` puts them together. At each level the matrix is truncated, the bounded
part is controlled by an even power and the rest by its square.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset

/-- The weights of the uniform `k`-subset on all sets. -/
def wt (n k : ℕ) (S : Finset (Fin n)) : ℝ := if #S = k then (n.choose k : ℝ)⁻¹ else 0

theorem wt_nonneg (n k : ℕ) (S : Finset (Fin n)) : 0 ≤ wt n k S := by
  rw [wt]; split_ifs <;> positivity

theorem sampleMean_eq_wt {n : ℕ} (k : ℕ) (f : Finset (Fin n) → ℝ) :
    sampleMean k f = ∑ S, wt n k S * f S := by
  rw [sampleMean, sum_div, ← sum_filter_add_sum_filter_not univ (fun S : Finset (Fin n) => #S = k),
    sum_eq_zero (s := univ.filter fun S : Finset (Fin n) => ¬#S = k), add_zero]
  · refine sum_congr ?_ fun S hS => ?_
    · ext S; simp [mem_powersetCard]
    · rw [wt, ite_eq_left (mem_filter.1 hS).2]; ring
  · intro S hS; rw [wt, ite_eq_right (mem_filter.1 hS).2, zero_mul]

/-- The mean spectral sum as one weighted sum. -/
theorem mean_spectral {n : ℕ} (k : ℕ) {M : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (e : ∀ S, Eig (M S)) (g : ℝ → ℝ) : sampleMean k (fun S => spectralSum (M S) g) =
      ∑ a : Finset (Fin n) × Fin n, wt n k a.1 * g ((e a.1).lam a.2) := by
  rw [sampleMean_eq_wt, Fintype.sum_prod_type]
  refine sum_congr rfl fun S _ => ?_
  rw [(e S).sum, mul_sum]

theorem psi_add_le {t : ℝ} (ht : 0 < t) (r : ℕ) (x y : ℝ) :
    psi t (x + y) ≤ 2 * t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * x ^ (2 * r + 2) + 2 * y ^ 2 := by
  have h1 : max (|x + y| - 2 * t) 0 ≤ max (|x| - t) 0 + |y| := by
    refine max_le ?_ (by positivity)
    have := abs_add_le x y
    have := le_max_left (|x| - t) 0
    linarith
  have h2 : max (|x| - t) 0 ^ 2 ≤ t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * x ^ (2 * r + 2) := by
    have e1 : t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) = (t ^ (2 * r))⁻¹ := by
      rw [show 2 - ((2 * r + 2 : ℕ) : ℝ) = -((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg ht.le,
        Real.rpow_natCast]
    rw [e1, ← div_eq_inv_mul, le_div_iff₀ (by positivity), ← (by exact ⟨r + 1, by ring⟩ : Even (2 * r + 2)).pow_abs]
    rcases le_total |x| t with h | h
    · rw [max_eq_right (by linarith)]; rw [zero_pow two_ne_zero, zero_mul]; positivity
    · rw [max_eq_left (by linarith)]
      calc _ ≤ |x| ^ 2 * |x| ^ (2 * r) := mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
            (pow_le_pow_left₀ ht.le h _) (by positivity) (by positivity)
        _ = _ := by ring
  have h3 := pow_le_pow_left₀ (le_max_right _ _) h1 2
  rw [psi]
  have h4 : (max (|x| - t) 0 + |y|) ^ 2 ≤ 2 * max (|x| - t) 0 ^ 2 + 2 * y ^ 2 := by
    rw [← sq_abs y]; nlinarith [sq_nonneg (max (|x| - t) 0 - |y|)]
  linarith

theorem convexOn_even {r : ℕ} {c : ℝ} (hc : 0 ≤ c) :
    ConvexOn ℝ Set.univ fun x : ℝ => c * x ^ (2 * r + 2) :=
  convexOn_cmul (Even.convexOn_pow ⟨r + 1, by ring⟩) hc

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem t_pow {t : ℝ} (ht : 0 < t) (r : ℕ) : t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) = (t ^ (2 * r))⁻¹ := by
  rw [show 2 - ((2 * r + 2 : ℕ) : ℝ) = -((2 * r : ℕ) : ℝ) by push_cast; ring, Real.rpow_neg ht.le,
    Real.rpow_natCast]

/-- The three families of numbers attached to a matrix, evaluated at one level. -/
def levelSum {X : Matrix ι ι ℝ} (e : Eig X) (q : ℝ) (N : ℕ) (t : ℝ) : ℝ :=
  ∑ a, lay N t |e.lam a| + q * ∑ i, lay N t (√(rowE X i / q)) + q ^ 2 * ∑ i, ∑ l, lay N t |X i l / q|

theorem cut_le_lay {t x : ℝ} {N : ℕ} (ht : 0 < t) : cut t x ^ 2 ≤ lay N t |x| := by
  rw [cut, lay]
  split_ifs
  · rw [sq_abs]
  · rw [zero_pow two_ne_zero]; positivity

theorem low_le_lay {t x : ℝ} {r : ℕ} (ht : 0 < t) :
    t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * (x - cut t x) ^ (2 * r + 2) ≤ lay (2 * r + 2) t |x| := by
  rw [cut, lay]
  split_ifs
  · rw [sub_self, zero_pow (by omega), mul_zero]; positivity
  · rw [sub_zero, (by exact ⟨r + 1, by ring⟩ : Even (2 * r + 2)).pow_abs]

theorem cut_q {q t x : ℝ} (hq : 0 < q) : cut (t * q) x ^ 2 = q ^ 2 * cut t (x / q) ^ 2 := by
  have : t * q < |x| ↔ t < |x / q| := by rw [abs_div, abs_of_pos hq, lt_div_iff₀ hq]
  rw [cut, cut]
  simp only [this]
  split_ifs
  · field_simp
  · simp

section
variable {X : Matrix ι ι ℝ} (e : Eig X) {q t : ℝ}

/-- The three squared tails at the level `t`. -/
theorem trunc_dist_level (hX : X.IsSymm) (hq : 0 < q) (ht : 0 < t) (N : ℕ) :
    dist2 X (trunc e t q) ≤ 2 * levelSum e q N t := by
  refine (trunc_dist e hX).trans ?_
  have h1 : ∑ i, (if i ∈ keep X t q then 0 else rowE X i) ≤ q * ∑ i, lay N t (√(rowE X i / q)) := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h0 : 0 ≤ rowE X i / q := div_nonneg (rowE_nonneg _ _) hq.le
    split_ifs with hi
    · exact mul_nonneg hq.le (lay_nonneg ht (Real.sqrt_nonneg _))
    · have h2 : t < √(rowE X i / q) := by
        rw [Real.lt_sqrt ht.le, lt_div_iff₀ hq]
        exact not_le.1 fun h => hi (mem_keep.2 h)
      rw [lay, ite_eq_left h2, Real.sq_sqrt h0]
      exact le_of_eq (by field_simp)
  have h2 : spectralSum X (fun x => cut t x ^ 2) ≤ ∑ a, lay N t |e.lam a| := by
    rw [e.sum]; exact sum_le_sum fun a _ => cut_le_lay ht
  have h3 : ∑ i, ∑ l, cut (t * q) (X i l) ^ 2 ≤ q ^ 2 * ∑ i, ∑ l, lay N t |X i l / q| := by
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
    rw [cut_q hq]
    exact mul_le_mul_of_nonneg_left (cut_le_lay ht) (sq_nonneg _)
  rw [levelSum]; linarith

/-- The high even power of the spectrum of the truncated matrix. -/
theorem trunc_spec_level (hX : X.IsSymm) (hq : 0 < q) (hq1 : q ≤ 1) (ht : 0 < t) (r : ℕ) :
    t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * (trunc e t q ^ (2 * r + 2)).trace ≤
      (4 : ℝ) ^ (2 * r + 2) * (4 * levelSum e q (2 * r + 2) t) := by
  have htr : 0 < t ^ (2 * r) := by positivity
  have h2p : (1 : ℝ) ≤ ((2 * r + 2 : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
  have hev : ∀ T : Matrix ι ι ℝ, T.IsSymm → (T ^ (2 * r + 2)).trace = Np ((2 * r + 2 : ℕ) : ℝ) T :=
    fun T hT => by rw [show 2 * r + 2 = 2 * (r + 1) by ring, Np_even hT]
  have hs1 := pad_symm (e.fn_symm fun x => x - cut t x) (keep X t q)
  have hs2 : (pad (keep X t q) (diagonal fun i => e.fn (cut t) i i)).IsSymm := pad_symm (isSymm_diagonal _) _
  have hs3 := pad_symm (bigEnt_symm (t := t) (q := q) hX) (keep X t q)
  have hop : ∀ T : Matrix ι ι ℝ, T.IsSymm → OpLe T t →
      t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * Np ((2 * r + 2 : ℕ) : ℝ) T ≤ ∑ i, ∑ l, T i l ^ 2 := by
    intro T hT h
    have h1 := Np_le_op hT h (p := 2) (q := ((2 * r + 2 : ℕ) : ℝ)) (by norm_num)
      (by push_cast; linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
    rw [Np_two hT, show ((2 * r + 2 : ℕ) : ℝ) - 2 = ((2 * r : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast] at h1
    rw [t_pow ht, inv_mul_le_iff₀ htr]; exact h1
  have b1 : t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * Np ((2 * r + 2 : ℕ) : ℝ) (pad (keep X t q) (e.fn fun x => x - cut t x)) ≤
      levelSum e q (2 * r + 2) t := by
    have h1 := Np_pad_le (e.fn_symm fun x => x - cut t x) (keep X t q) h2p
    have h2 : Np ((2 * r + 2 : ℕ) : ℝ) (e.fn fun x => x - cut t x) =
        ∑ a, (e.lam a - cut t (e.lam a)) ^ (2 * r + 2) := by
      rw [← hev _ (e.fn_symm _), ← spectralSum_pow (e.fn_symm _), e.spectralSum_fn, e.sum]
    have h3 : ∑ a, lay (2 * r + 2) t |e.lam a| ≤ levelSum e q (2 * r + 2) t := by
      rw [levelSum]
      have h4 : 0 ≤ q * ∑ i, lay (2 * r + 2) t (√(rowE X i / q)) :=
        mul_nonneg hq.le (sum_nonneg fun i _ => lay_nonneg ht (Real.sqrt_nonneg _))
      have h5 : 0 ≤ q ^ 2 * ∑ i, ∑ l, lay (2 * r + 2) t |X i l / q| :=
        mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun l _ => lay_nonneg ht (abs_nonneg _))
      linarith
    refine le_trans ?_ h3
    refine (mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by positivity)).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun a _ => low_le_lay ht
  have hspec : ∑ a, cut t (e.lam a) ^ 2 ≤ levelSum e q (2 * r + 2) t := by
    rw [levelSum]
    have h3 : ∑ a, cut t (e.lam a) ^ 2 ≤ ∑ a, lay (2 * r + 2) t |e.lam a| :=
      sum_le_sum fun a _ => cut_le_lay ht
    have h4 : 0 ≤ q * ∑ i, lay (2 * r + 2) t (√(rowE X i / q)) :=
      mul_nonneg hq.le (sum_nonneg fun i _ => lay_nonneg ht (Real.sqrt_nonneg _))
    have h5 : 0 ≤ q ^ 2 * ∑ i, ∑ l, lay (2 * r + 2) t |X i l / q| :=
      mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => sum_nonneg fun l _ => lay_nonneg ht (abs_nonneg _))
    linarith
  have b2 : t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * Np ((2 * r + 2 : ℕ) : ℝ)
      (pad (keep X t q) (diagonal fun i => e.fn (cut t) i i)) ≤ levelSum e q (2 * r + 2) t := by
    refine (hop _ hs2 ?_).trans (le_trans ?_ hspec)
    · rw [pad_diagonal]
      refine opLe_diagonal fun i => ?_
      split_ifs with hi
      · exact (abs_cut_entry_le e ht hi hi).trans (mul_le_of_le_one_right ht.le hq1)
      · simpa using ht.le
    · have h1 : ∑ a, cut t (e.lam a) ^ 2 = ∑ i, ∑ l, e.fn (cut t) i l ^ 2 := by
        rw [← spectralSum_sq (e.fn_symm _), e.spectralSum_fn, e.sum]
      rw [h1]
      refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
      rw [pad_apply]
      split_ifs
      · rw [diagonal_apply]
        split_ifs with h
        · subst h; exact le_rfl
        · rw [zero_pow two_ne_zero]; positivity
      · rw [zero_pow two_ne_zero]; positivity
  have b3 : t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) * Np ((2 * r + 2 : ℕ) : ℝ) (pad (keep X t q) (bigEnt X t q)) ≤
      levelSum e q (2 * r + 2) t := by
    refine (hop _ hs3 (opLe_pad_bigEnt hX ht hq)).trans ?_
    have h3 : ∑ i, ∑ l, pad (keep X t q) (bigEnt X t q) i l ^ 2 ≤
        q ^ 2 * ∑ i, ∑ l, lay (2 * r + 2) t |X i l / q| := by
      simp only [mul_sum]
      refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (cut_le_lay ht) (sq_nonneg q))
      rw [← cut_q hq, pad_apply]
      split_ifs
      · exact le_rfl
      · rw [zero_pow two_ne_zero]; positivity
    refine h3.trans ?_
    rw [levelSum]
    have h4 : 0 ≤ q * ∑ i, lay (2 * r + 2) t (√(rowE X i / q)) :=
      mul_nonneg hq.le (sum_nonneg fun i _ => lay_nonneg ht (Real.sqrt_nonneg _))
    have h5 : 0 ≤ ∑ a, lay (2 * r + 2) t |e.lam a| := sum_nonneg fun a _ => lay_nonneg ht (abs_nonneg _)
    linarith
  rw [hev _ (trunc_symm e hX), trunc_eq]
  have h6 := Np_sub_le h2p (hs1.add hs2) hs3
  have h7 := Np_add_le h2p hs1 hs2
  rw [Real.rpow_natCast] at h6 h7
  set P : ℝ := 2 ^ (2 * r + 2) with hP
  have hP1 : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hP4 : (4 : ℝ) ^ (2 * r + 2) = P * P := by rw [hP, ← mul_pow]; norm_num
  set τ := t ^ (2 - ((2 * r + 2 : ℕ) : ℝ)) with hτ
  have hτ0 : 0 ≤ τ := by positivity
  have hL : 0 ≤ levelSum e q (2 * r + 2) t := le_trans (mul_nonneg hτ0 (Np_nonneg hs3 _)) b3
  calc _ ≤ τ * (P * (P * Np ((2 * r + 2 : ℕ) : ℝ) (pad (keep X t q) (e.fn fun x => x - cut t x)) +
        P * Np ((2 * r + 2 : ℕ) : ℝ) (pad (keep X t q) (diagonal fun i => e.fn (cut t) i i))) +
        P * Np ((2 * r + 2 : ℕ) : ℝ) (pad (keep X t q) (bigEnt X t q))) :=
        mul_le_mul_of_nonneg_left (h6.trans (add_le_add (mul_le_mul_of_nonneg_left h7 (by linarith)) le_rfl)) hτ0
    _ = P * P * (τ * Np ((2 * r + 2 : ℕ) : ℝ) (pad (keep X t q) (e.fn fun x => x - cut t x)) +
        τ * Np ((2 * r + 2 : ℕ) : ℝ) (pad (keep X t q) (diagonal fun i => e.fn (cut t) i i))) +
        P * (τ * Np ((2 * r + 2 : ℕ) : ℝ) (pad (keep X t q) (bigEnt X t q))) := by ring
    _ ≤ P * P * (levelSum e q (2 * r + 2) t + levelSum e q (2 * r + 2) t) +
        P * levelSum e q (2 * r + 2) t := by gcongr
    _ ≤ 4 * (P * P * levelSum e q (2 * r + 2) t) := by
        have h8 : P * levelSum e q (2 * r + 2) t ≤ P * P * levelSum e q (2 * r + 2) t :=
          mul_le_mul_of_nonneg_right (by nlinarith) hL
        have h9 : 0 ≤ P * P * levelSum e q (2 * r + 2) t := by positivity
        linarith
    _ = _ := by rw [hP4]; ring

end

end SemicircleCriterionSparseRandomPrincipalSubmatrices
