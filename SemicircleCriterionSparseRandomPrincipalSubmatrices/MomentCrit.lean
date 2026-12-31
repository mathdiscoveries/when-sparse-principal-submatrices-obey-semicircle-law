/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.MomentFwd

/-!
# The criterion for the expected moment

Both directions of the criterion: the expected absolute moment of order `p > 2` converges together with the weak
limit exactly when the row energies converge in mean `p/2`-th power and the entry and spectral powers vanish.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

variable {n k : ℕ → ℕ}

theorem row_transfer {ι : Type} [Fintype ι] (X Z : Matrix ι ι ℝ) (i : ι) {η : ℝ} (hη : 0 < η) :
    |rowE X i - rowE Z i| ≤ (1 + η⁻¹) * rowE (X - Z) i + η * rowE Z i := by
  rw [rowE, rowE, rowE, ← sum_sub_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
  rw [Matrix.sub_apply]
  generalize X i l = x
  generalize Z i l = z
  have h1 : x ^ 2 - z ^ 2 = (x - z) ^ 2 + 2 * ((x - z) * z) := by ring
  have h2 : 2 * |(x - z) * z| ≤ η⁻¹ * (x - z) ^ 2 + η * z ^ 2 := by
    rw [abs_mul]
    have h3 : 0 ≤ η⁻¹ * (|x - z| - η * |z|) ^ 2 := by positivity
    have h4 : η⁻¹ * (|x - z| - η * |z|) ^ 2 = η⁻¹ * |x - z| ^ 2 + η * |z| ^ 2 - 2 * (|x - z| * |z|) := by
      field_simp; ring
    rw [sq_abs, sq_abs] at h4
    linarith
  rw [h1]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_two]
  linarith

theorem add_three_rpow {a x y w : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) :
    (x + y + w) ^ a ≤ 3 ^ a * (x ^ a + y ^ a + w ^ a) := by
  set m := max x (max y w) with hm
  have h1 : x ≤ m := le_max_left _ _
  have h2 : y ≤ m := (le_max_left _ _).trans (le_max_right _ _)
  have h3 : w ≤ m := (le_max_right _ _).trans (le_max_right _ _)
  have hm0 : 0 ≤ m := hx.trans h1
  have h4 : (x + y + w) ^ a ≤ (3 * m) ^ a := Real.rpow_le_rpow (by positivity) (by linarith) ha
  rw [Real.mul_rpow (by norm_num) hm0] at h4
  refine h4.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have p1 : 0 ≤ x ^ a := by positivity
  have p2 : 0 ≤ y ^ a := by positivity
  have p3 : 0 ≤ w ^ a := by positivity
  rcases max_choice x (max y w) with h | h
  · rw [hm, h]; linarith
  · rcases max_choice y w with h' | h' <;> rw [hm, h, h'] <;> linarith

theorem rpow_le_lin {x M a : ℝ} (hx : 0 ≤ x) (hM : x ≤ M) (ha : 1 ≤ a) : x ^ a ≤ M ^ (a - 1) * x := by
  rcases eq_or_lt_of_le hx with h | h
  · rw [← h, Real.zero_rpow (by linarith), mul_zero]
  · have : x ^ a = x ^ (a - 1) * x := by rw [← Real.rpow_add_one h.ne']; congr 1; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx hM (by linarith)) hx

/-- **The expected moment gives the moment conditions.** -/
theorem moment_forward (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s p : ℝ}
    (hA : IsArray n A s) (H : WeakLimit n k A s) (hp : 2 < p)
    (HM : Tendsto (fun j => sampleMean (k j) (sampleMoment (k j) (A j) p)) atTop (𝓝 (bulkMoment s p))) :
    Tendsto (fun j => (∑ i, |rowEnergy (A j) i - s| ^ (p / 2)) / n j) atTop (𝓝 0) ∧
      Tendsto (fun j => entryPower (k j) (A j) p + spectralPower (k j) (A j) p) atTop (𝓝 0) := by
  have hs' := Real.sqrt_nonneg s
  have hs := hA.pos
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast h.n_pos j
  have hq := h.frac_pos
  set K : ℝ := 1 + 2 * √s with hKd
  have hK1 : 1 ≤ K := by linarith
  have hK : 2 * √s ≤ K := by linarith
  obtain ⟨P1, P2, P3⟩ := back_powers h hA H hp HM hK
  have hbd := back_bounds (k := k) h hA.symm hK1
  have hZ : Conds n k (backSeq k hA.symm K) s := by
    have h1 := (weakLimit_back h hA H hK1 hK).conds
    have e : (fun j => frac (k j) (n j) • (frac (k j) (n j))⁻¹ • backSeq k hA.symm K j) =
        backSeq k hA.symm K := by
      ext1 j; rw [smul_smul, mul_inv_cancel₀ (hq j).ne', one_smul]
    rwa [e] at h1
  obtain ⟨Q1, Q2⟩ := hZ.pow_zero h (fun j => (hbd j).2.2.1) (fun j => (hbd j).2.2.2.1) hp
  have hsX : ∀ j, (shrunk (k j) (A j)).IsSymm := fun j => shrunk_symm (hA.symm j)
  have hsD : ∀ j, (shrunk (k j) (A j) - backSeq k hA.symm K j).IsSymm := fun j => (hsX j).sub (hbd j).1
  constructor
  · set K' := 4 * K ^ 2 with hK'
    have hK'0 : 0 < K' := by positivity
    have hz0 : ∀ j i, 0 ≤ rowE (backSeq k hA.symm K j) i / frac (k j) (n j) := fun j i =>
      div_nonneg (rowE_nonneg _ _) (hq j).le
    have hz1 : ∀ j i, rowE (backSeq k hA.symm K j) i / frac (k j) (n j) ≤ K' := fun j i => by
      rw [div_le_iff₀ (hq j)]; exact (hbd j).2.2.2.2 i
    have R1 : Tendsto (fun j => (∑ i, |rowE (backSeq k hA.symm K j) i / frac (k j) (n j) - s| ^ (p / 2)) / n j)
        atTop (𝓝 0) := by
      refine squeeze_zero (fun j => div_nonneg (sum_nonneg fun _ _ => by positivity) (hn j).le) (fun j => ?_)
        (by simpa using hZ.row.const_mul ((K' + s) ^ (p / 2 - 1)))
      rw [mul_div_assoc', mul_sum]
      refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (hn j).le
      exact rpow_le_lin (abs_nonneg _) (abs_le.2 ⟨by linarith [hz0 j i], by linarith [hz1 j i]⟩) (by linarith)
    refine tendsto_zero_of_le (fun j => div_nonneg (sum_nonneg fun _ _ => by positivity) (hn j).le)
      fun ε hε => ?_
    obtain ⟨δ, hδ, hδ'⟩ := exists_small_rpow (a := p / 2) (δ := ε / 3 ^ (p / 2)) (by linarith) (by positivity)
    set η := δ / K' with hη
    have hη0 : 0 < η := by positivity
    have hηK : η * K' = δ := by rw [hη]; field_simp
    refine ⟨fun j => 3 ^ (p / 2) * ((1 + η⁻¹) ^ (p / 2) * RR (k j) p (shrunk (k j) (A j) - backSeq k hA.symm K j) +
      δ ^ (p / 2) +
      (∑ i, |rowE (backSeq k hA.symm K j) i / frac (k j) (n j) - s| ^ (p / 2)) / n j), _, ?_,
      (((P3.const_mul _).add_const _).add R1).const_mul _, Eventually.of_forall fun j => ?_⟩
    · rw [mul_zero, zero_add, add_zero, mul_comm]
      exact (mul_le_mul_of_nonneg_right hδ' (by positivity)).trans_eq (by field_simp)
    · have h1 : ∀ i, |rowEnergy (A j) i - s| ^ (p / 2) ≤ 3 ^ (p / 2) *
          ((1 + η⁻¹) ^ (p / 2) * (rowE (shrunk (k j) (A j) - backSeq k hA.symm K j) i / frac (k j) (n j)) ^ (p / 2) +
            δ ^ (p / 2) + |rowE (backSeq k hA.symm K j) i / frac (k j) (n j) - s| ^ (p / 2)) := by
        intro i
        have e1 : rowEnergy (A j) i = rowE (shrunk (k j) (A j)) i / frac (k j) (n j) := by
          rw [rowE_shrunk, mul_div_cancel_left₀ _ (hq j).ne']
        have h2 := div_le_div_of_nonneg_right (row_transfer (shrunk (k j) (A j)) (backSeq k hA.symm K j) i hη0)
          (hq j).le
        rw [← abs_of_pos (hq j), ← abs_div, abs_of_pos (hq j), sub_div, add_div, mul_div_assoc,
          mul_div_assoc] at h2
        have h3 := mul_le_mul_of_nonneg_left (hz1 j i) hη0.le
        rw [hηK] at h3
        have h4 : 0 ≤ (1 + η⁻¹) * (rowE (shrunk (k j) (A j) - backSeq k hA.symm K j) i / frac (k j) (n j)) :=
          mul_nonneg (by positivity) (div_nonneg (rowE_nonneg _ _) (hq j).le)
        have h5 : |rowEnergy (A j) i - s| ≤ (1 + η⁻¹) *
            (rowE (shrunk (k j) (A j) - backSeq k hA.symm K j) i / frac (k j) (n j)) + δ +
            |rowE (backSeq k hA.symm K j) i / frac (k j) (n j) - s| := by
          rw [e1]
          have := abs_sub_le (rowE (shrunk (k j) (A j)) i / frac (k j) (n j))
            (rowE (backSeq k hA.symm K j) i / frac (k j) (n j)) s
          linarith
        refine (Real.rpow_le_rpow (abs_nonneg _) h5 (by linarith)).trans ?_
        refine (add_three_rpow (by linarith) h4 hδ.le (abs_nonneg _)).trans ?_
        rw [Real.mul_rpow (by positivity) (div_nonneg (rowE_nonneg _ _) (hq j).le)]
      refine (div_le_div_of_nonneg_right (sum_le_sum fun i _ => h1 i) (hn j).le).trans (le_of_eq ?_)
      beta_reduce
      rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, RR]
      have := (hn j).ne'
      field_simp
  · have e : ∀ j, shrunk (k j) (A j) = (shrunk (k j) (A j) - backSeq k hA.symm K j) + backSeq k hA.symm K j :=
      fun j => by rw [sub_add_cancel]
    simp only [entryPower_eq, spectralPower_eq]
    have hL := ((P2.const_mul (2 ^ p)).add (Q2.const_mul (2 ^ p))).add ((P1.const_mul (2 ^ p)).add (Q1.const_mul (2 ^ p)))
    simp only [mul_zero, add_zero] at hL
    refine squeeze_zero (fun j => add_nonneg (DD_nonneg _ _ _) (HH_nonneg _ _ (hsX j))) (fun j => ?_) hL
    have h1 := DD_add_le (k j) (by linarith : 1 ≤ p) (shrunk (k j) (A j) - backSeq k hA.symm K j)
      (backSeq k hA.symm K j)
    have h2 := HH_add_le (k j) (by linarith : 1 ≤ p) (hsD j) (hbd j).1
    rw [← e j] at h1 h2
    exact add_le_add h1 h2

theorem lin_le_rpow {x ε a : ℝ} (hx : 0 ≤ x) (hε : 0 < ε) (ha : 1 ≤ a) : x ≤ ε + ε ^ (1 - a) * x ^ a := by
  rcases le_or_gt x ε with h | h
  · have : 0 ≤ ε ^ (1 - a) * x ^ a := by positivity
    linarith
  · have hx0 : 0 < x := hε.trans h
    have h1 : x ^ a = x ^ (a - 1) * x := by rw [← Real.rpow_add_one hx0.ne']; congr 1; ring
    have h2 : 1 ≤ ε ^ (1 - a) * x ^ (a - 1) := by
      rw [show 1 - a = -(a - 1) by ring, Real.rpow_neg hε.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity),
        one_mul]
      exact Real.rpow_le_rpow hε.le h.le (by linarith)
    rw [h1]
    nlinarith

theorem cut_le_rpow {x ε p : ℝ} (hε : 0 < ε) (hp : 2 < p) : cut ε x ^ 2 ≤ ε ^ (2 - p) * |x| ^ p := by
  rw [cut]
  split_ifs with h
  · have hx0 : 0 < |x| := hε.trans h
    have h1 : |x| ^ p = |x| ^ (p - 2) * x ^ 2 := by
      rw [← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_add hx0]; congr 1; push_cast; ring
    have h2 : 1 ≤ ε ^ (2 - p) * |x| ^ (p - 2) := by
      rw [show 2 - p = -(p - 2) by ring, Real.rpow_neg hε.le, ← div_eq_inv_mul, le_div_iff₀ (by positivity),
        one_mul]
      exact Real.rpow_le_rpow hε.le h.le (by linarith)
    rw [h1]
    nlinarith [sq_nonneg x]
  · rw [zero_pow two_ne_zero]; positivity

/-- The moment conditions give the three conditions. -/
theorem conds_of_moment (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s p : ℝ}
    (hA : IsArray n A s) (hp : 2 < p)
    (H1 : Tendsto (fun j => (∑ i, |rowEnergy (A j) i - s| ^ (p / 2)) / n j) atTop (𝓝 0))
    (HD : Tendsto (fun j => DD (k j) p (shrunk (k j) (A j))) atTop (𝓝 0))
    (HH' : Tendsto (fun j => HH (k j) p (shrunk (k j) (A j))) atTop (𝓝 0)) :
    Conds n k (fun j => shrunk (k j) (A j)) s := by
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast h.n_pos j
  have hq := h.frac_pos
  have hsX : ∀ j, (shrunk (k j) (A j)).IsSymm := fun j => shrunk_symm (hA.symm j)
  refine ⟨hsX, ?_, fun ε hε => ?_, fun ε hε => ?_⟩
  · refine tendsto_zero_of_le (fun j => div_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (hn j).le)
      fun ε hε => ⟨_, _, ?_, (H1.const_mul (ε ^ (1 - p / 2))).const_add ε, Eventually.of_forall fun j => ?_⟩
    · simp
    · rw [div_le_iff₀ (hn j), add_mul, mul_assoc, div_mul_cancel₀ _ (hn j).ne', mul_sum]
      have : ε * (n j : ℝ) = ∑ _i : Fin (n j), ε := by simp [mul_comm]
      rw [this, ← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      rw [rowE_shrunk, mul_div_cancel_left₀ _ (hq j).ne']
      exact lin_le_rpow (abs_nonneg _) hε (by linarith)
  · refine squeeze_zero (fun j => div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
      (hk j).le) (fun j => ?_) (by simpa using HD.const_mul (ε ^ (2 - p)))
    rw [DD, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (hk j).le
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
    rw [cut_q (hq j)]
    calc _ ≤ frac (k j) (n j) ^ 2 * (ε ^ (2 - p) * |shrunk (k j) (A j) i l / frac (k j) (n j)| ^ p) :=
          mul_le_mul_of_nonneg_left (cut_le_rpow hε hp) (sq_nonneg _)
      _ = _ := by ring
  · refine squeeze_zero (fun j => div_nonneg (spectralSum_nonneg (hsX j) fun _ => sq_nonneg _)
      (hk j).le) (fun j => ?_) (by simpa using HH'.const_mul (ε ^ (2 - p)))
    rw [HH, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ (hk j).le
    rw [Np, ← spectralSum_fmul]
    exact spectralSum_mono (hsX j) fun x => cut_le_rpow hε hp

theorem abs_rpow_le_poly {p : ℝ} (hp : 0 ≤ p) (x : ℝ) : |(|x| ^ p)| ≤ 1 * (1 + |x| ^ (⌈p⌉₊)) := by
  rw [abs_of_nonneg (by positivity), one_mul]
  rcases le_total |x| 1 with h | h
  · have := Real.rpow_le_one (abs_nonneg x) h hp
    have : 0 ≤ |x| ^ (⌈p⌉₊) := by positivity
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le h (Nat.le_ceil p)
    rw [Real.rpow_natCast] at this
    linarith

/-- The expected moment of the samples of a reduced matrix. -/
theorem IsRedF.moment_lim {B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {K s p : ℝ} (H : IsRedF n k B K s)
    (hs : 0 < s) (hp : 0 < p) : Tendsto (fun j => sampleMean (k j) fun S =>
      |Np p (pad S (B j)) / k j - bulkMoment s p|) atTop (𝓝 0) := by
  have h1 := H.fun_lim hs (f := fun x => |x| ^ p) (continuous_abs.rpow_const fun _ => Or.inr hp.le)
    (A := 1) (D := ⌈p⌉₊) (abs_rpow_le_poly hp.le)
  refine h1.congr fun j => sampleMean_congr fun S _ => ?_
  rw [spectralSum_submatrix (f := fun x => |x| ^ p) (H.symm j) S (abs_zero_rpow hp)]
  rfl

theorem mean_of_abs (h : IsSampling n k) {W : ∀ j, Finset (Fin (n j)) → ℝ} {c : ℝ}
    (H : Tendsto (fun j => sampleMean (k j) fun S => |W j S - c|) atTop (𝓝 0)) :
    Tendsto (fun j => sampleMean (k j) (W j)) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) H
  rw [← sampleMean_const (n := n j) (h.le j) c, ← sampleMean_sub, sampleMean_const (h.le j)]
  exact abs_sampleMean_le _ _

/-- The difference of a matrix and its truncation, in the three `p`-th powers. -/
theorem trunc_powers (h : IsSampling n k) {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s p : ℝ}
    (H : Conds n k X s) (hd : ∀ j i, X j i i = 0) (hs : 0 < s) (hp : 2 < p) {t : ℝ} (ht : 1 ≤ t)
    (hts : 2 * s ≤ t ^ 2)
    (H1 : Tendsto (fun j => (∑ i, |rowE (X j) i / frac (k j) (n j) - s| ^ (p / 2)) / n j) atTop (𝓝 0)) :
    Tendsto (fun j => RR (k j) p (X j - truncSeq k H.symm t j)) atTop (𝓝 0) := by
  have ht0 : 0 < t := by linarith
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast h.n_pos j
  have hq := h.frac_pos
  have L := H.trunc_close h hs ht0 hts
  have hL := (H1.const_mul (2 ^ (p / 2))).add (L.const_mul ((20 * t ^ 2) ^ (p / 2 - 1)))
  simp only [mul_zero, add_zero] at hL
  refine squeeze_zero (fun j => RR_nonneg _ _ _) (fun j => ?_) hL
  have e1 : dist2 (truncSeq k H.symm t j) (X j) / k j =
      (∑ i, rowE (X j - truncSeq k H.symm t j) i / frac (k j) (n j)) / n j := by
    rw [← sum_div, div_div, h.frac_mul, dist2_comm]; rfl
  rw [e1, RR, mul_div_assoc', mul_div_assoc', ← add_div, mul_sum, mul_sum, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) (hn j).le
  have h0 : 0 ≤ rowE (X j - truncSeq k H.symm t j) i / frac (k j) (n j) :=
    div_nonneg (rowE_nonneg _ _) (hq j).le
  have hr := rowE_trunc_le (eigSeq H.symm j) (q := frac (k j) (n j)) ht0 i
  by_cases hi : i ∈ keep (X j) t (frac (k j) (n j))
  · rw [ite_eq_left hi] at hr
    have h2 : rowE (X j - truncSeq k H.symm t j) i ≤ 2 * rowE (X j) i + 2 * rowE (truncSeq k H.symm t j) i := by
      simp only [rowE, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun l _ => ?_
      rw [Matrix.sub_apply]; nlinarith [sq_nonneg (X j i l + truncSeq k H.symm t j i l)]
    have h3 : rowE (X j - truncSeq k H.symm t j) i / frac (k j) (n j) ≤ 20 * t ^ 2 := by
      rw [div_le_iff₀ (hq j)]
      have := mem_keep.1 hi
      have h4 : rowE (truncSeq k H.symm t j) i ≤ 9 * rowE (X j) i := hr
      linarith
    have := rpow_le_lin h0 h3 (by linarith : 1 ≤ p / 2)
    have h5 : 0 ≤ 2 ^ (p / 2) * |rowE (X j) i / frac (k j) (n j) - s| ^ (p / 2) := by positivity
    linarith
  · have h2 : rowE (X j - truncSeq k H.symm t j) i = rowE (X j) i := by
      refine sum_congr rfl fun l _ => ?_
      rw [Matrix.sub_apply, show truncSeq k H.symm t j i l = 0 from pad_left _ hi, sub_zero]
    have h3 : 2 * s < rowE (X j) i / frac (k j) (n j) := by
      rw [lt_div_iff₀ (hq j)]
      have := not_le.1 fun h' => hi (mem_keep.2 h')
      exact (mul_le_mul_of_nonneg_right hts (hq j).le).trans_lt this
    have h4 : rowE (X j) i / frac (k j) (n j) ≤ 2 * |rowE (X j) i / frac (k j) (n j) - s| := by
      linarith [le_abs_self (rowE (X j) i / frac (k j) (n j) - s)]
    have h5 : 0 ≤ (20 * t ^ 2) ^ (p / 2 - 1) * (rowE (X j - truncSeq k H.symm t j) i / frac (k j) (n j)) :=
      mul_nonneg (by positivity) h0
    have h6 := Real.rpow_le_rpow (by rw [h2] at h0; exact h0) h4 (by linarith : 0 ≤ p / 2)
    rw [Real.mul_rpow zero_le_two (abs_nonneg _)] at h6
    rw [h2] at h5 ⊢
    linarith

/-- **The moment conditions give the expected moment.** -/
theorem moment_backward (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s p : ℝ}
    (hA : IsArray n A s) (hp : 2 < p)
    (H1 : Tendsto (fun j => (∑ i, |rowEnergy (A j) i - s| ^ (p / 2)) / n j) atTop (𝓝 0))
    (H2 : Tendsto (fun j => entryPower (k j) (A j) p + spectralPower (k j) (A j) p) atTop (𝓝 0)) :
    WeakLimit n k A s ∧
      Tendsto (fun j => sampleMean (k j) (sampleMoment (k j) (A j) p)) atTop (𝓝 (bulkMoment s p)) := by
  have hs := hA.pos
  have hp1 : 1 ≤ p := by linarith
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hn : ∀ j, (0 : ℝ) < n j := fun j => by exact_mod_cast h.n_pos j
  have hq := h.frac_pos
  have hsX : ∀ j, (shrunk (k j) (A j)).IsSymm := fun j => shrunk_symm (hA.symm j)
  simp only [entryPower_eq, spectralPower_eq] at H2
  have HD : Tendsto (fun j => DD (k j) p (shrunk (k j) (A j))) atTop (𝓝 0) :=
    squeeze_zero (fun j => DD_nonneg _ _ _) (fun j => le_add_of_nonneg_right (HH_nonneg _ _ (hsX j))) H2
  have HH' : Tendsto (fun j => HH (k j) p (shrunk (k j) (A j))) atTop (𝓝 0) :=
    squeeze_zero (fun j => HH_nonneg _ _ (hsX j)) (fun j => le_add_of_nonneg_left (DD_nonneg _ _ _)) H2
  have HC := conds_of_moment h hA hp H1 HD HH'
  refine ⟨weakLimit_of_conds h hA HC, ?_⟩
  set t : ℝ := 1 + 2 * s with htd
  have ht : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have hts : 2 * s ≤ t ^ 2 := by nlinarith
  have hd' : ∀ j i, shrunk (k j) (A j) i i = 0 := fun j => shrunk_diag (hA.diag j)
  obtain ⟨C1, C2⟩ := HC.trunc_isRedF h hd' hs ht hts
  set Z := truncSeq k HC.symm t with hZd
  have hZs : ∀ j, (Z j).IsSymm := C1.symm
  have hZop : ∀ j, OpLe (Z j) (3 * t) := fun j =>
    opLe_trunc _ (hsX j) ht0 (hq j) (frac_le_one h j)
  obtain ⟨Q1, Q2⟩ := C1.pow_zero h hZop (fun j i l => (trunc_ent_le _ ht0 (hq j).le i l).trans
    (mul_le_mul_of_nonneg_right (by linarith) (hq j).le)) hp
  have R3 := trunc_powers h HC hd' hs hp ht hts (H1.congr fun j => by
    simp only [rowE_shrunk, mul_div_cancel_left₀ _ (hq j).ne'])
  have hZn : ∀ j, (-Z j).IsSymm := fun j => (hZs j).neg
  have R1 : Tendsto (fun j => HH (k j) p (shrunk (k j) (A j) - Z j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => HH_nonneg _ _ ((hsX j).sub (hZs j))) (fun j => ?_)
      (by simpa using (HH'.const_mul (2 ^ p)).add (Q1.const_mul (2 ^ p)))
    rw [sub_eq_add_neg]
    refine (HH_add_le _ hp1 (hsX j) (hZn j)).trans (le_of_eq ?_)
    rw [HH, HH, HH, Np_neg (hZs j)]
  have R2 : Tendsto (fun j => DD (k j) p (shrunk (k j) (A j) - Z j)) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => DD_nonneg _ _ _) (fun j => ?_)
      (by simpa using (HD.const_mul (2 ^ p)).add (Q2.const_mul (2 ^ p)))
    rw [sub_eq_add_neg]
    refine (DD_add_le _ hp1 _ _).trans (le_of_eq ?_)
    simp only [DD, Matrix.neg_apply, neg_div, abs_neg]
  obtain ⟨C, hC0, hC⟩ := restrict_real hp
  have S1 : Tendsto (fun j => sampleMean (k j) (fun S => Np p (pad S ((frac (k j) (n j))⁻¹ •
      (shrunk (k j) (A j) - Z j)))) / k j) atTop (𝓝 0) := by
    refine squeeze_zero (fun j => div_nonneg (sampleMean_nonneg fun S _ => Np_nonneg
      (pad_symm (((hsX j).sub (hZs j)).smul _) _) _) (hk j).le) (fun j => ?_)
      (by simpa using ((R1.add R3).add R2).const_mul C)
    refine (div_le_div_of_nonneg_right (hC _ _ (h.one_le j) (h.le j) _ ((hsX j).sub (hZs j)) fun i => by
      rw [Matrix.sub_apply, hd', show Z j i i = 0 from trunc_diag _ (hd' j) i, sub_zero]) (hk j).le).trans
      (le_of_eq ?_)
    rw [HH, RR, DD, ← q_div h j]; ring
  have S2 := C2.moment_lim hs (p := p) (by linarith)
  have S3 := mean_of_abs h S2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hb0 : 0 ≤ bulkMoment s p := by
    have := semi_mono hs (f := fun _ => 0) (g := fun x => |x| ^ p) continuous_const
      (continuous_abs.rpow_const fun _ => Or.inr (by linarith)) fun x _ => by positivity
    rwa [semi_const hs] at this
  refine tendsto_zero_of_le (fun j => norm_nonneg _) fun ε hε => ?_
  set b := bulkMoment s p with hbd
  obtain ⟨c, hc0, hc⟩ := Np_add_eps hp1 (ε := ε / (b + 1)) (by positivity)
  refine ⟨_, _, ?_, ((S3.const_mul (ε / (b + 1))).add (S1.const_mul c)).add S2,
    Eventually.of_forall fun j => ?_⟩
  · rw [mul_zero, add_zero, add_zero, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
  rw [Real.norm_eq_abs, ← sampleMean_const (n := n j) (h.le j) b, ← sampleMean_sub]
  refine (abs_sampleMean_le _ _).trans ?_
  rw [← sampleMean_div, ← sampleMean_mul_left, ← sampleMean_mul_left, ← sampleMean_add, ← sampleMean_add]
  refine sampleMean_mono fun S _ => ?_
  rw [sampleMean_const (h.le j), sampleMoment_eq _ (hA.symm j) (by linarith)]
  have s1 := pad_symm ((hZs j).smul (frac (k j) (n j))⁻¹) S
  have s2 := pad_symm (((hsX j).sub (hZs j)).smul (frac (k j) (n j))⁻¹) S
  have h1 := hc _ _ _ s1 s2
  rw [← pad_add, ← smul_add, add_sub_cancel] at h1
  have h2 := div_le_div_of_nonneg_right h1 (hk j).le
  rw [← abs_of_pos (hk j), ← abs_div, abs_of_pos (hk j), sub_div, add_div, mul_div_assoc, mul_div_assoc] at h2
  have h3 := abs_sub_le (Np p (pad S ((frac (k j) (n j))⁻¹ • shrunk (k j) (A j))) / k j)
    (Np p (pad S ((frac (k j) (n j))⁻¹ • Z j)) / k j) b
  linarith

/-- **The criterion for the expected moment.** -/
theorem moment_iff (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s p : ℝ}
    (hA : IsArray n A s) (hp : 2 < p) :
    (WeakLimit n k A s ∧
      Tendsto (fun j => sampleMean (k j) (sampleMoment (k j) (A j) p)) atTop (𝓝 (bulkMoment s p))) ↔
    (Tendsto (fun j => (∑ i, |rowEnergy (A j) i - s| ^ (p / 2)) / n j) atTop (𝓝 0) ∧
      Tendsto (fun j => entryPower (k j) (A j) p + spectralPower (k j) (A j) p) atTop (𝓝 0)) :=
  ⟨fun H => moment_forward h hA H.1 hp H.2, fun H => moment_backward h hA hp H.1 H.2⟩

end SemicircleCriterionSparseRandomPrincipalSubmatrices
