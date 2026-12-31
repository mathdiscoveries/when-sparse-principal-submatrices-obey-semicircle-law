/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.FrameMain

/-!
# The weighted top power of a frame

The weighted top power `λ² y^(2m)` with `λ = a + √q y` is a combination of three consecutive powers. The powers above the
first one carry a factor `√q` for each additional degree, which absorbs the additional size of the entries.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

theorem pert_even (m : ℕ) (hm : 1 ≤ m) : Pert ((2 * m : ℕ) : ℝ) fun (_ : Unit) x => x ^ (2 * m) := by
  have h := pert_rpow (p := ((2 * m : ℕ) : ℝ)) (by exact_mod_cast (by omega : 1 ≤ 2 * m))
  simpa only [Real.rpow_natCast, pow_mul, sq_abs] using h

theorem two_even (m : ℕ) (x : ℝ) : two (fun x => x ^ (2 * m)) x = x ^ (2 * m) := by
  rw [two, pow_mul, pow_mul, pow_mul, neg_sq, sq_abs]; ring

theorem even_abs (m : ℕ) (x : ℝ) : |x| ^ ((2 * m : ℕ) : ℝ) = x ^ (2 * m) := by
  rw [Real.rpow_natCast, pow_mul, sq_abs, pow_mul]

/-- The weighted sum over the entries of a matrix. -/
def qP {ι : Type} [Fintype ι] (α q : ℝ) (m : ℕ) (M : Matrix ι ι ℝ) : ℝ :=
  ∑ i, ∑ l, M i l ^ (2 * m) * (α ^ 2 + q * M i l ^ 2)

variable {n k d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ} {α : ℝ} (h : IsSampling n k) (hF : IsFrame n d E α)
  (hE : EntryCondition n k fun j => frameArray (E j))

theorem low_sq_le {ι : Type} (U : ℝ) (C : Matrix ι ι ℝ) (i l : ι) : low U C i l ^ 2 ≤ C i l ^ 2 := by
  rw [low, of_apply]; split_ifs
  · exact le_rfl
  · rw [zero_pow two_ne_zero]; exact sq_nonneg _

include h hF

/-- The entries of the array of a frame are at most one. -/
theorem fC_le (U : ℕ → ℝ) (j : ℕ) (i l : Fin (n j)) : frac (k j) (n j) * low (U j) (fC k E j) i l ^ 2 ≤ 1 := by
  have hq := h.frac_pos j
  have h1 : fC k E j i l ^ 2 = (frac (k j) (n j))⁻¹ * frameArray (E j) i l ^ 2 := by
    rw [fC_eq, scaled, Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hq.le]
  have h2 : frameArray (E j) i l ^ 2 ≤ rowEnergy (frameArray (E j)) i :=
    single_le_sum (f := fun l => frameArray (E j) i l ^ 2) (fun _ _ => sq_nonneg _) (mem_univ l)
  have h3 : rowEnergy (frameArray (E j)) i ≤ 1 := by
    rw [hF.rowEnergy]; nlinarith [hF.a_lt j, sq_nonneg ((d j : ℝ) / n j)]
  calc frac (k j) (n j) * low (U j) (fC k E j) i l ^ 2 ≤ frac (k j) (n j) * fC k E j i l ^ 2 :=
        mul_le_mul_of_nonneg_left (low_sq_le _ _ _ _) hq.le
    _ = frameArray (E j) i l ^ 2 := by rw [h1, mul_inv_cancel_left₀ hq.ne']
    _ ≤ 1 := h2.trans h3

theorem fC_abs_le (U : ℕ → ℝ) (j : ℕ) (i l : Fin (n j)) : √(frac (k j) (n j)) * |low (U j) (fC k E j) i l| ≤ 1 := by
  have h1 := fC_le (k := k) h hF U j i l
  rw [← Real.sq_sqrt (h.frac_pos j).le, ← sq_abs (low _ _ _ _), ← mul_pow] at h1
  exact (sq_le_one_iff₀ (by positivity)).1 h1

theorem fM_step (U : ℕ → ℝ) (m j : ℕ) : √(frac (k j) (n j)) * fM k E U ((m + 1 : ℕ) : ℝ) j ≤ fM k E U (m : ℝ) j := by
  rw [fM, fM, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [Real.rpow_natCast, Real.rpow_natCast, pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (fC_abs_le h hF U j i l)

omit hF in
theorem mean_pad_pow (hd : ∀ j i, frameArray (E j) i i = 0) (U : ℕ → ℝ) (m : ℕ) (hm : 1 ≤ m) (j : ℕ) :
    sampleMean (k j) (fun S => ∑ i, ∑ l, pad S (low (U j) (fC k E j)) i l ^ (2 * m)) ≤ fM k E U ((2 * m : ℕ) : ℝ) j := by
  have h1 := mean_pad_sum (h.one_le j) (h.le j) (M := low (U j) (fC k E j)) (fun i => by
    rw [low, of_apply, fC_eq, scaled, Matrix.smul_apply, hd, smul_zero, ite_self])
    (p := ((2 * m : ℕ) : ℝ)) (by exact_mod_cast (by omega : 0 < 2 * m))
  rw [fM]
  simpa only [even_abs] using h1

include hE

theorem part_even {U : ℕ → ℝ} (hU : Tendsto U atTop atTop) {m : ℕ} (hm : 2 ≤ m) :
    Lo (fun j => sampleMean (k j) fun S => |spectralSum (pad S (low (U j) (fC k E j))) (fun x => x ^ (2 * m)) -
      smom (α * (1 - α)) (2 * m) * k j - ∑ i, ∑ l, pad S (low (U j) (fC k E j)) i l ^ (2 * m)|)
      fun j => k j + fM k E U ((2 * m : ℕ) : ℝ) j := by
  have h1 := frame_sum h hF hE (p := ((2 * m : ℕ) : ℝ)) (by exact_mod_cast (by omega : 2 < 2 * m)) hU (pert_even m (by omega))
    (zero_pow (by omega)) (continuous_pow _) zero_le_one fun x => by
      rw [one_mul, even_abs, abs_of_nonneg (by rw [pow_mul]; positivity)]
  simp only [two_even] at h1
  exact h1

theorem part_odd {U : ℕ → ℝ} (hU : Tendsto U atTop atTop) {m : ℕ} (hm : 1 ≤ m) :
    Lo (fun j => sampleMean (k j) fun S => |spectralSum (pad S (low (U j) (fC k E j))) (fun x => x ^ (2 * m + 1))|)
      fun j => k j + fM k E U ((2 * m + 1 : ℕ) : ℝ) j := by
  have h1 := frame_sum h hF hE (p := ((2 * m + 1 : ℕ) : ℝ)) (by exact_mod_cast (by omega : 2 < 2 * m + 1)) hU (pert_odd_pow m)
    (zero_pow (by omega)) (continuous_pow _) zero_le_one fun x => by
      rw [one_mul, Real.rpow_natCast, abs_pow]
  have h2 : ∫ x, x ^ (2 * m + 1) ∂semicircle (α * (1 - α)) = 0 := smom_odd hF.isArray.pos m
  simpa only [two_odd, h2, zero_mul, sub_zero, sum_const_zero] using h1

/-- **The weighted top power of one sample with cut entries.** -/
theorem top_cut {U : ℕ → ℝ} (hU : Tendsto U atTop atTop) {m : ℕ} (hm : 2 ≤ m) :
    Lo (fun j => sampleMean (k j) fun S => |spectralSum (pad S (low (U j) (fC k E j)))
      (fun y => ((d j : ℝ) / n j + √(frac (k j) (n j)) * y) ^ 2 * y ^ (2 * m)) -
        (α ^ 2 * smom (α * (1 - α)) (2 * m) * k j + qP α (frac (k j) (n j)) m (pad S (low (U j) (fC k E j))))|)
      fun j => k j + fM k E U ((2 * m : ℕ) : ℝ) j := by
  set s := α * (1 - α) with hs
  have hs0 : 0 < s := hF.isArray.pos
  have hsm : ∀ l, 0 ≤ smom s (2 * l) := fun l => by rw [smom_even hs0]; positivity
  have hg : ∀ j, 0 ≤ (k j : ℝ) + fM k E U ((2 * m : ℕ) : ℝ) j := fun j => add_nonneg (Nat.cast_nonneg _) (fM_nonneg _ _ _ _)
  have hr1 : ∀ j, √(frac (k j) (n j)) ≤ 1 := fun j => Real.sqrt_le_one.2 (frac_le_one h j)
  have hr0 : ∀ j, 0 ≤ √(frac (k j) (n j)) := fun j => Real.sqrt_nonneg _
  have hr2 : ∀ j, √(frac (k j) (n j)) ^ 2 = frac (k j) (n j) := fun j => Real.sq_sqrt (h.frac_pos j).le
  have g1 : ∀ j, √(frac (k j) (n j)) * (k j + fM k E U ((2 * m + 1 : ℕ) : ℝ) j) ≤ k j + fM k E U ((2 * m : ℕ) : ℝ) j := fun j => by
    rw [mul_add]
    exact add_le_add (mul_le_of_le_one_left (Nat.cast_nonneg _) (hr1 j)) (fM_step h hF U (2 * m) j)
  have g2 : ∀ j, frac (k j) (n j) * (k j + fM k E U ((2 * (m + 1) : ℕ) : ℝ) j) ≤ k j + fM k E U ((2 * m : ℕ) : ℝ) j := fun j => by
    rw [mul_add]
    refine add_le_add (mul_le_of_le_one_left (Nat.cast_nonneg _) (frac_le_one h j)) ?_
    refine le_trans ?_ (fM_step h hF U (2 * m) j)
    have e : ∀ x, frac (k j) (n j) * x = √(frac (k j) (n j)) * (√(frac (k j) (n j)) * x) := fun x => by
      rw [← mul_assoc, ← pow_two, hr2]
    rw [e]
    exact mul_le_mul_of_nonneg_left (fM_step h hF U (2 * m + 1) j) (hr0 j)
  have p0 := part_even h hF hE hU hm
  have p1 : Lo (fun j => √(frac (k j) (n j)) * sampleMean (k j) fun S =>
      |spectralSum (pad S (low (U j) (fC k E j))) (fun x => x ^ (2 * m + 1))|) fun j => k j + fM k E U ((2 * m : ℕ) : ℝ) j :=
    fun ε hε => (part_odd h hF hE hU (by omega : 1 ≤ m) ε hε).mono fun j hj => by
      refine (mul_le_mul_of_nonneg_left hj (hr0 j)).trans ?_
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (g1 j) hε.le
  have p2 : Lo (fun j => frac (k j) (n j) * sampleMean (k j) fun S =>
      |spectralSum (pad S (low (U j) (fC k E j))) (fun x => x ^ (2 * (m + 1))) - smom s (2 * (m + 1)) * k j -
        ∑ i, ∑ l, pad S (low (U j) (fC k E j)) i l ^ (2 * (m + 1))|) fun j => k j + fM k E U ((2 * m : ℕ) : ℝ) j :=
    fun ε hε => (part_even h hF hE hU (by omega : 2 ≤ m + 1) ε hε).mono fun j hj => by
      refine (mul_le_mul_of_nonneg_left hj (h.frac_pos j).le).trans ?_
      rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (g2 j) hε.le
  have hlim : Tendsto (fun j => |((d j : ℝ) / n j) ^ 2 - α ^ 2| * (smom s (2 * m) + 1) + frac (k j) (n j) * smom s (2 * (m + 1)))
      atTop (𝓝 0) := by
    have h1 := ((((hF.ratio.pow 2).sub_const (α ^ 2)).abs).mul_const (smom s (2 * m) + 1)).add
      (h.sparse.mul_const (smom s (2 * (m + 1))))
    rwa [sub_self, abs_zero, zero_mul, zero_mul, add_zero] at h1
  have p3 : Lo (fun j => (|((d j : ℝ) / n j) ^ 2 - α ^ 2| * (smom s (2 * m) + 1) + frac (k j) (n j) * smom s (2 * (m + 1))) *
      (k j + fM k E U ((2 * m : ℕ) : ℝ) j)) fun j => k j + fM k E U ((2 * m : ℕ) : ℝ) j := fun ε hε =>
    (hlim.eventually_le_const hε).mono fun j hj => mul_le_mul_of_nonneg_right hj (hg j)
  refine ((p0.add ((p1.smul 2 zero_le_two hg).add p2)).add p3).mono (Eventually.of_forall fun j => ?_)
  set a := (d j : ℝ) / n j with ha
  set q := frac (k j) (n j) with hq
  set g := (k j : ℝ) + fM k E U ((2 * m : ℕ) : ℝ) j with hgd
  have ha0 : 0 ≤ a := (hF.a_pos j).le
  have ha1 : a ≤ 1 := (hF.a_lt j).le
  have hq0 : 0 ≤ q := (h.frac_pos j).le
  have hk0 : (0 : ℝ) ≤ k j := Nat.cast_nonneg _
  set P0 : Finset (Fin (n j)) → ℝ := fun S => ∑ i, ∑ l, pad S (low (U j) (fC k E j)) i l ^ (2 * m) with hP0
  have hP0n : ∀ S, 0 ≤ P0 S := fun S => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by rw [pow_mul]; positivity
  have m1 : sampleMean (k j) P0 ≤ fM k E U ((2 * m : ℕ) : ℝ) j := mean_pad_pow h hF.isArray.diag U m (by omega) j
  have m2 : sampleMean (k j) (fun S => |a ^ 2 - α ^ 2| * (smom s (2 * m) * k j + P0 S) + q * (smom s (2 * (m + 1)) * k j)) ≤
      (|a ^ 2 - α ^ 2| * (smom s (2 * m) + 1) + q * smom s (2 * (m + 1))) * g := by
    rw [sampleMean_add, sampleMean_const (h.le j), sampleMean_mul_left, sampleMean_add, sampleMean_const (h.le j)]
    have hf0 := fM_nonneg (k := k) E U ((2 * m : ℕ) : ℝ) j
    have h3 : smom s (2 * m) * k j + sampleMean (k j) P0 ≤ (smom s (2 * m) + 1) * g := by
      have : smom s (2 * m) * k j ≤ smom s (2 * m) * g := mul_le_mul_of_nonneg_left (by linarith) (hsm m)
      linarith
    have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (a ^ 2 - α ^ 2))
    have h5 : q * (smom s (2 * (m + 1)) * k j) ≤ q * (smom s (2 * (m + 1)) * g) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) (hsm _)) hq0
    linarith
  refine le_trans ?_ (add_le_add_right m2 _)
  rw [← sampleMean_mul_left, ← sampleMean_mul_left, ← sampleMean_mul_left, ← sampleMean_add, ← sampleMean_add, ← sampleMean_add]
  refine sampleMean_mono fun S _ => ?_
  set M := pad S (low (U j) (fC k E j)) with hM
  have e1 : spectralSum M (fun y => (a + √q * y) ^ 2 * y ^ (2 * m)) = a ^ 2 * spectralSum M (fun x => x ^ (2 * m)) +
      (2 * a * √q * spectralSum M (fun x => x ^ (2 * m + 1)) + q * spectralSum M (fun x => x ^ (2 * (m + 1)))) := by
    rw [← spectralSum_fmul, ← spectralSum_fmul, ← spectralSum_fmul, ← spectralSum_fadd, ← spectralSum_fadd]
    refine spectralSum_congr fun y => ?_
    have hq2 : √q ^ 2 = q := hr2 j
    linear_combination y ^ 2 * y ^ (2 * m) * hq2
  have e2 : qP α q m M = α ^ 2 * P0 S + q * ∑ i, ∑ l, M i l ^ (2 * (m + 1)) := by
    simp only [qP, hP0, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => by ring
  rw [e1, e2]
  show _ ≤ |spectralSum M (fun x => x ^ (2 * m)) - smom s (2 * m) * k j - P0 S| + _ + _
  generalize spectralSum M (fun x => x ^ (2 * m)) = x0
  generalize spectralSum M (fun x => x ^ (2 * m + 1)) = x1
  generalize spectralSum M (fun x => x ^ (2 * (m + 1))) = x2
  generalize ∑ i, ∑ l, M i l ^ (2 * (m + 1)) = P2
  have hP := hP0n S
  generalize P0 S = P at hP ⊢
  have hb := hsm m
  have hb' := hsm (m + 1)
  generalize smom s (2 * m) = b at hb ⊢
  generalize smom s (2 * (m + 1)) = b' at hb' ⊢
  have f1 : a ^ 2 * x0 + (2 * a * √q * x1 + q * x2) - (α ^ 2 * b * k j + (α ^ 2 * P + q * P2)) =
      a ^ 2 * (x0 - b * k j - P) + 2 * a * √q * x1 + (q * (x2 - b' * k j - P2) +
        ((a ^ 2 - α ^ 2) * (b * k j + P) + q * (b' * k j))) := by ring
  rw [f1]
  have f2 := abs_add_three (a ^ 2 * (x0 - b * k j - P)) (2 * a * √q * x1) (q * (x2 - b' * k j - P2) +
        ((a ^ 2 - α ^ 2) * (b * k j + P) + q * (b' * k j)))
  have f3 := abs_add_three (q * (x2 - b' * k j - P2)) ((a ^ 2 - α ^ 2) * (b * k j + P)) (q * (b' * k j))
  rw [add_assoc] at f3
  have f4 : |a ^ 2 * (x0 - b * k j - P)| ≤ |x0 - b * k j - P| := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg a)]
    exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ha0 ha1)
  have f5 : |2 * a * √q * x1| ≤ 2 * (√q * |x1|) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    have : a * (√q * |x1|) ≤ √q * |x1| := mul_le_of_le_one_left (by positivity) ha1
    linarith
  have f6 : |q * (x2 - b' * k j - P2)| = q * |x2 - b' * k j - P2| := by rw [abs_mul, abs_of_nonneg hq0]
  have f7 : |(a ^ 2 - α ^ 2) * (b * k j + P)| = |a ^ 2 - α ^ 2| * (b * k j + P) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ b * k j + P)]
  have f8 : |q * (b' * k j)| = q * (b' * k j) := abs_of_nonneg (by positivity)
  rw [f6, f7, f8] at f3
  linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices
