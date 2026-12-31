/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.RestrictMain

/-!
# Convergence of the expected moment gives the moment conditions

If the expected moment of order `p > 2` converges together with the weak limit, the discarded part of the clipped
samples vanishes in mean `p`-th power. The averages of the samples then transfer this to the spectrum, the rows
and the entries of the matrix.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

/-- Jensen's inequality for the mean over the samples that contain a given set. -/
theorem jensen_cond {n k : ℕ} {T : Finset (Fin n) → Prop} [DecidablePred T] {π : ℝ} (hπ : 0 < π)
    (hT : sampleMean k (fun S => if T S then 1 else 0) = π) {g : Finset (Fin n) → ℝ} (hg : ∀ S, 0 ≤ g S)
    (hs : ∀ S, ¬T S → g S = 0) {a : ℝ} (ha : 1 ≤ a) :
    (sampleMean k g / π) ^ a ≤ sampleMean k (fun S => g S ^ a) / π := by
  have h := Real.rpow_arith_mean_le_arith_mean_rpow univ
    (fun S : Finset (Fin n) => wt n k S * (if T S then 1 else 0) / π) g
    (fun S _ => div_nonneg (mul_nonneg (wt_nonneg _ _ _) (by split_ifs <;> norm_num)) hπ.le)
    (by rw [← sum_div, ← sampleMean_eq_wt, hT, div_self hπ.ne']) (fun S _ => hg S) ha
  have e1 : ∀ f : Finset (Fin n) → ℝ, (∀ S, ¬T S → f S = 0) →
      ∑ S, wt n k S * (if T S then 1 else 0) / π * f S = sampleMean k f / π := by
    intro f hf
    rw [sampleMean_eq_wt, sum_div]
    refine sum_congr rfl fun S _ => ?_
    split_ifs with h'
    · ring
    · rw [hf S h']; simp
  rwa [e1 g hs, e1 _ fun S hS => by rw [hs S hS, Real.zero_rpow (by linarith)]] at h

section
variable {n k : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) {W : Finset (Fin n) → Matrix (Fin n) (Fin n) ℝ}
  (hW : IsSampleMat W)
include hk hn hW

/-- The entries of a matrix averaged back from its samples, in a real order. -/
theorem lift_entries {p : ℝ} (hp : 2 ≤ p) : frac k n ^ 2 * ∑ i, ∑ l, |lift k W i l / frac k n| ^ p ≤
    2 * sampleMean k fun S => Np p (W S) := by
  have hq := frac_pos' (by omega : 1 ≤ k) hn
  have hp2 := incP_two_pos hk hn
  have h1 : ∀ i l, frac k n ^ 2 * |lift k W i l / frac k n| ^ p ≤ rho k n * sampleMean k fun S => |W S i l| ^ p := by
    intro i l
    rw [lift_apply]
    split_ifs with hil
    · rw [zero_div, abs_zero, Real.zero_rpow (by linarith), mul_zero]
      exact mul_nonneg (rho_pos hk hn).le (sampleMean_nonneg fun S _ => by positivity)
    · have h2 := jensen_cond (k := k) (T := fun S => i ∈ S ∧ l ∈ S) hp2 (sampleMean_pair hn hil)
        (g := fun S => |W S i l|) (fun S => abs_nonneg _) (fun S hS => by rw [hW.supp S i l hS, abs_zero])
        (a := p) (by linarith)
      have h3 : |frac k n / incP k n 2 * (sampleMean k fun S => W S i l) / frac k n| ≤
          (sampleMean k fun S => |W S i l|) / incP k n 2 := by
        rw [show frac k n / incP k n 2 * (sampleMean k fun S => W S i l) / frac k n =
          (sampleMean k fun S => W S i l) / incP k n 2 by field_simp, abs_div, abs_of_pos hp2]
        exact div_le_div_of_nonneg_right (abs_sampleMean_le _ _) hp2.le
      have e1 : rho k n * (sampleMean k fun S => |W S i l| ^ p) =
          frac k n ^ 2 * ((sampleMean k fun S => |W S i l| ^ p) / incP k n 2) := by rw [rho]; ring
      rw [e1]
      exact mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (abs_nonneg _) h3 (by linarith)).trans h2)
        (sq_nonneg _)
  simp only [mul_sum]
  refine (sum_le_sum fun i _ => sum_le_sum fun l _ => h1 i l).trans ?_
  simp only [← mul_sum, ← sampleMean_sum]
  refine mul_le_mul (rho_le hk hn) (sampleMean_mono fun S _ => sum_entry_le_Np (hW.symm S) hp)
    (sampleMean_nonneg fun S _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by norm_num)

theorem frac_eq_mem (i : Fin n) :
    sampleMean k (fun S : Finset (Fin n) => if i ∈ S then (1 : ℝ) else 0) = frac k n := by
  have := sampleMean_subset hn ({i} : Finset (Fin n))
  simp only [singleton_subset_iff, card_singleton] at this
  rw [this, incP, frac, Nat.descFactorial_one, Nat.descFactorial_one]

/-- The rows of a matrix averaged back from its samples, in a real order. -/
theorem lift_rows {p : ℝ} (hp : 2 ≤ p) : frac k n * ∑ i, (rowE (lift k W) i / frac k n) ^ (p / 2) ≤
    2 ^ (p / 2) * sampleMean k fun S => Np p (W S) := by
  have hq := frac_pos' (by omega : 1 ≤ k) hn
  have h1 : ∀ i, frac k n * (rowE (lift k W) i / frac k n) ^ (p / 2) ≤
      2 ^ (p / 2) * sampleMean k fun S => rowE (W S) i ^ (p / 2) := by
    intro i
    have h2 := jensen_cond (k := k) (T := fun S => i ∈ S) hq (frac_eq_mem hk hn hW i)
      (g := fun S => rowE (W S) i) (fun S => rowE_nonneg _ _)
      (fun S hS => sum_eq_zero fun l _ => by rw [hW.supp S i l fun h => hS h.1, zero_pow two_ne_zero])
      (a := p / 2) (by linarith)
    have hm : 0 ≤ sampleMean k fun S => rowE (W S) i := sampleMean_nonneg fun S _ => rowE_nonneg _ _
    have h3 : rowE (lift k W) i / frac k n ≤ 2 * ((sampleMean k fun S => rowE (W S) i) / frac k n) := by
      rw [mul_div_assoc']
      exact div_le_div_of_nonneg_right ((rowE_lift_le hk hn hW i).trans
        (mul_le_mul_of_nonneg_right (rho_le hk hn) hm)) hq.le
    have h4 := Real.rpow_le_rpow (div_nonneg (rowE_nonneg _ _) hq.le) h3 (by linarith : 0 ≤ p / 2)
    rw [Real.mul_rpow zero_le_two (div_nonneg hm hq.le)] at h4
    calc _ ≤ frac k n * (2 ^ (p / 2) * ((sampleMean k fun S => rowE (W S) i ^ (p / 2)) / frac k n)) :=
          mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hq.le
      _ = _ := by field_simp
  rw [mul_sum]
  refine (sum_le_sum fun i _ => h1 i).trans ?_
  rw [← mul_sum, ← sampleMean_sum]
  exact mul_le_mul_of_nonneg_left (sampleMean_mono fun S _ => sum_row_le_Np (hW.symm S) hp) (by positivity)

end

/-! ## Sequences -/

variable {n k : ℕ → ℕ}

/-- The three normalized `p`-th powers of a matrix in the units of `X`. -/
def HH {n : ℕ} (k : ℕ) (p : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ := Np p X / k

def DD {n : ℕ} (k : ℕ) (p : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  frac k n ^ 2 * (∑ i, ∑ l, |X i l / frac k n| ^ p) / k

def RR {n : ℕ} (k : ℕ) (p : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i, (rowE X i / frac k n) ^ (p / 2)) / n

theorem rpow_split {p ε K x : ℝ} (hp : 2 < p) (hε : 0 < ε) (hx : |x| ≤ K) :
    |x| ^ p ≤ ε ^ (p - 2) * x ^ 2 + K ^ (p - 2) * cut ε x ^ 2 := by
  have hK : 0 ≤ K := (abs_nonneg _).trans hx
  have h1 : |x| ^ p = |x| ^ (p - 2) * x ^ 2 := by
    rcases eq_or_lt_of_le (abs_nonneg x) with h | h
    · rw [← h, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul]
    · rw [← sq_abs x, ← Real.rpow_natCast |x| 2, ← Real.rpow_add h]; congr 1; push_cast; ring
  rw [h1, cut]
  split_ifs with h
  · have := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) hx (by linarith : 0 ≤ p - 2)) (sq_nonneg x)
    have h2 : 0 ≤ ε ^ (p - 2) * x ^ 2 := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _) (not_lt.1 h) (by linarith : 0 ≤ p - 2)) (sq_nonneg x)
    rw [zero_pow two_ne_zero, mul_zero, add_zero]; exact this

theorem exists_small_rpow {a δ : ℝ} (ha : 0 < a) (hδ : 0 < δ) : ∃ ε : ℝ, 0 < ε ∧ ε ^ a ≤ δ :=
  ⟨δ ^ (1 / a), by positivity, by
    rw [← Real.rpow_mul hδ.le, one_div_mul_cancel ha.ne', Real.rpow_one]⟩

/-- For a bounded matrix under the conditions, the spectral and the entry powers vanish. -/
theorem Conds.pow_zero (h : IsSampling n k) {Z : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K : ℝ}
    (H : Conds n k Z s) (hop : ∀ j, OpLe (Z j) K)
    (hent : ∀ j i l, |Z j i l| ≤ K * frac (k j) (n j)) {p : ℝ} (hp : 2 < p) :
    Tendsto (fun j => HH (k j) p (Z j)) atTop (𝓝 0) ∧ Tendsto (fun j => DD (k j) p (Z j)) atTop (𝓝 0) := by
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hq := h.frac_pos
  obtain ⟨C, hC0, hC⟩ := H.bdd h
  constructor
  · refine tendsto_zero_of_le (fun j => div_nonneg (Np_nonneg (H.symm j) _) (hk j).le) fun ε hε => ?_
    obtain ⟨η, hη, hη'⟩ := exists_small_rpow (a := p - 2) (δ := ε / (C + 1)) (by linarith) (by positivity)
    refine ⟨fun j => ε / (C + 1) * C + K ^ (p - 2) * (spectralSum (Z j) (fun x => cut η x ^ 2) / k j), _, ?_,
      ((H.spec η hη).const_mul _).const_add _, Eventually.of_forall fun j => ?_⟩
    · rw [mul_zero, add_zero, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    · obtain ⟨e⟩ := exists_eig (H.symm j)
      have h5 : ∑ i, rowE (Z j) i = spectralSum (Z j) fun x => x ^ 2 := (spectralSum_sq (H.symm j)).symm
      have h6 : Np p (Z j) ≤ η ^ (p - 2) * ∑ i, rowE (Z j) i +
          K ^ (p - 2) * spectralSum (Z j) (fun x => cut η x ^ 2) := by
        rw [Np, h5, e.sum, e.sum, e.sum, mul_sum, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun a _ => rpow_split hp hη (e.abs_lam_le (hop j) a)
      rw [HH]
      refine (div_le_div_of_nonneg_right h6 (hk j).le).trans ?_
      rw [add_div, mul_div_assoc, mul_div_assoc]
      exact add_le_add (mul_le_mul hη' (hC j) (div_nonneg (sum_nonneg fun i _ => rowE_nonneg _ _) (hk j).le)
        (by positivity)) le_rfl
  · refine tendsto_zero_of_le (fun j => div_nonneg (mul_nonneg (sq_nonneg _)
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity)) (hk j).le) fun ε hε => ?_
    obtain ⟨η, hη, hη'⟩ := exists_small_rpow (a := p - 2) (δ := ε / (C + 1)) (by linarith) (by positivity)
    refine ⟨fun j => ε / (C + 1) * C + K ^ (p - 2) *
      ((∑ i, ∑ l, cut (η * frac (k j) (n j)) (Z j i l) ^ 2) / k j), _, ?_,
      ((H.ent η hη).const_mul _).const_add _, Eventually.of_forall fun j => ?_⟩
    · rw [mul_zero, add_zero, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]; nlinarith
    · have h6 : frac (k j) (n j) ^ 2 * (∑ i, ∑ l, |Z j i l / frac (k j) (n j)| ^ p) ≤
          η ^ (p - 2) * ∑ i, rowE (Z j) i +
          K ^ (p - 2) * ∑ i, ∑ l, cut (η * frac (k j) (n j)) (Z j i l) ^ 2 := by
        simp only [rowE, mul_sum, ← sum_add_distrib]
        refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
        have h7 := rpow_split hp hη (x := Z j i l / frac (k j) (n j)) (K := K) (by
          rw [abs_div, abs_of_pos (hq j), div_le_iff₀ (hq j)]; exact hent j i l)
        rw [cut_q (hq j)]
        calc _ ≤ frac (k j) (n j) ^ 2 * _ := mul_le_mul_of_nonneg_left h7 (sq_nonneg _)
          _ = _ := by have := (hq j).ne'; field_simp
      rw [DD]
      refine (div_le_div_of_nonneg_right h6 (hk j).le).trans ?_
      rw [add_div, mul_div_assoc, mul_div_assoc]
      exact add_le_add (mul_le_mul hη' (hC j) (div_nonneg (sum_nonneg fun i _ => rowE_nonneg _ _) (hk j).le)
        (by positivity)) le_rfl

theorem HH_add_le {n : ℕ} (k : ℕ) {p : ℝ} (hp : 1 ≤ p) {X Z : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm)
    (hZ : Z.IsSymm) : HH k p (X + Z) ≤ 2 ^ p * HH k p X + 2 ^ p * HH k p Z := by
  rw [HH, HH, HH, mul_div_assoc', mul_div_assoc', ← add_div]
  exact div_le_div_of_nonneg_right (Np_add_le hp hX hZ) (Nat.cast_nonneg _)

theorem DD_add_le {n : ℕ} (k : ℕ) {p : ℝ} (hp : 1 ≤ p) (X Z : Matrix (Fin n) (Fin n) ℝ) :
    DD k p (X + Z) ≤ 2 ^ p * DD k p X + 2 ^ p * DD k p Z := by
  rw [DD, DD, DD, mul_div_assoc', mul_div_assoc', ← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
  have := abs_add_rpow_le hp (X i l / frac k n) (Z i l / frac k n)
  rw [Matrix.add_apply, add_div]
  calc _ ≤ frac k n ^ 2 * _ := mul_le_mul_of_nonneg_left this (sq_nonneg _)
    _ = _ := by ring

theorem HH_nonneg {n : ℕ} (k : ℕ) (p : ℝ) {X : Matrix (Fin n) (Fin n) ℝ} (hX : X.IsSymm) : 0 ≤ HH k p X :=
  div_nonneg (Np_nonneg hX _) (Nat.cast_nonneg _)

theorem DD_nonneg {n : ℕ} (k : ℕ) (p : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ DD k p X :=
  div_nonneg (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity))
    (Nat.cast_nonneg _)

theorem RR_nonneg {n : ℕ} (k : ℕ) (p : ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ RR k p X :=
  div_nonneg (sum_nonneg fun _ _ => Real.rpow_nonneg (div_nonneg (rowE_nonneg _ _)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) _) (Nat.cast_nonneg _)

theorem spectralPower_eq {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) :
    spectralPower k A p = HH k p (shrunk k A) := rfl

theorem entryPower_eq {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (p : ℝ) :
    entryPower k A p = DD k p (shrunk k A) := by
  rw [entryPower, DD, scaled_eq, mul_div_right_comm]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, inv_mul_eq_div]

theorem sampleMoment_eq {n : ℕ} (k : ℕ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {p : ℝ} (hp : 0 < p)
    (S : Finset (Fin n)) :
    sampleMoment k A p S = Np p (pad S ((frac k n)⁻¹ • shrunk k A)) / k := by
  rw [sampleMoment, integral_empirical', spectralSum_submatrix (f := fun x => |x| ^ p) ((shrunk_symm hA).smul _) S
    (abs_zero_rpow hp)]
  rfl

theorem clip_rpow {K p : ℝ} (hK : 0 ≤ K) (hp : 1 ≤ p) (x : ℝ) :
    |x - clip K x| ^ p ≤ |x| ^ p - min (|x| ^ p) (K ^ p) := by
  have h1 : |x - clip K x| = max (|x| - K) 0 := by
    rw [clip]
    rcases le_total K x with h | h
    · rw [min_eq_left h, max_eq_right (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (hK.trans h),
        max_eq_left (by linarith)]
    · rw [min_eq_right h]
      rcases le_total (-K) x with h' | h'
      · rw [max_eq_right h', sub_self, abs_zero, max_eq_right (by linarith [abs_le.2 ⟨h', h⟩])]
      · rw [max_eq_left h', abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : x ≤ 0),
          max_eq_left (by linarith)]; ring
  rw [h1]
  rcases le_total |x| K with h | h
  · rw [max_eq_right (by linarith), min_eq_left (Real.rpow_le_rpow (abs_nonneg _) h (by linarith)),
      Real.zero_rpow (by linarith), sub_self]
  · rw [max_eq_left (by linarith), min_eq_right (Real.rpow_le_rpow hK h (by linarith))]
    have := Real.add_rpow_le_rpow_add (sub_nonneg.2 h) hK hp
    rw [sub_add_cancel] at this
    linarith

/-- The part of the samples outside `[-K, K]` vanishes in mean `p`-th power. -/
theorem clip_mean_rpow (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s p : ℝ}
    (hA : IsArray n A s) (H : WeakLimit n k A s) (hp : 2 < p)
    (HM : Tendsto (fun j => sampleMean (k j) (sampleMoment (k j) (A j) p)) atTop (𝓝 (bulkMoment s p)))
    {K : ℝ} (hK : 2 * √s ≤ K) :
    Tendsto (fun j => sampleMean (k j) (fun S => Np p (fnSample
      ((shrunk_symm (k := k j) (hA.symm j)).smul (frac (k j) (n j))⁻¹) (fun x => x - clip K x) S)) / k j)
      atTop (𝓝 0) := by
  have hp0 : 0 ≤ p := by linarith
  have hK0 : 0 ≤ K := by linarith [Real.sqrt_nonneg s]
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have hc : Continuous fun x : ℝ => |x| ^ p := continuous_abs.rpow_const fun _ => Or.inr hp0
  have L1 := weakLimit_mean h hA H (f := fun x => min (|x| ^ p) (K ^ p)) (hc.min continuous_const)
    (M := K ^ p) fun x => by
      rw [abs_of_nonneg (le_min (by positivity) (by positivity))]; exact min_le_right _ _
  have e1 : ∫ x, min (|x| ^ p) (K ^ p) ∂semicircle s = bulkMoment s p := by
    refine le_antisymm (semi_mono hA.pos (hc.min continuous_const) hc fun x _ => min_le_left _ _)
      (semi_mono hA.pos hc (hc.min continuous_const) fun x hx => le_min le_rfl
        (Real.rpow_le_rpow (abs_nonneg _) (hx.trans hK) hp0))
  rw [e1] at L1
  have L2 : Tendsto (fun j => sampleMean (k j) fun S => ∫ x, min (|x| ^ p) (K ^ p) ∂empirical (k j) (A j) S)
      atTop (𝓝 (bulkMoment s p)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) L1
    rw [← sampleMean_const (n := n j) (h.le j) (bulkMoment s p), ← sampleMean_sub,
      sampleMean_const (h.le j)]
    exact abs_sampleMean_le _ _
  have := HM.sub L2
  rw [sub_self] at this
  refine squeeze_zero (fun j => div_nonneg (sampleMean_nonneg fun S _ => Np_nonneg
    ((padEig _ S).fn_symm _) _) (hk j).le) (fun j => ?_) this
  rw [← sampleMean_div, ← sampleMean_sub]
  refine sampleMean_mono fun S _ => ?_
  have hB : ((frac (k j) (n j))⁻¹ • shrunk (k j) (A j)).IsSymm := (shrunk_symm (hA.symm j)).smul _
  rw [sampleMoment_eq _ (hA.symm j) (by linarith), integral_empirical', spectralSum_submatrix hB S (by
    rw [abs_zero_rpow (by linarith), min_eq_left (by positivity)]), ← sub_div, Np, Np, ← spectralSum_fsub]
  refine div_le_div_of_nonneg_right ?_ (hk j).le
  rw [fnSample_spec]
  exact spectralSum_mono (pad_symm hB S) fun x => clip_rpow hK0 (by linarith) x

/-- The difference of the matrix and the averaged clipped samples, in the three `p`-th powers. -/
theorem back_powers (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s p : ℝ}
    (hA : IsArray n A s) (H : WeakLimit n k A s) (hp : 2 < p)
    (HM : Tendsto (fun j => sampleMean (k j) (sampleMoment (k j) (A j) p)) atTop (𝓝 (bulkMoment s p)))
    {K : ℝ} (hK : 2 * √s ≤ K) :
    Tendsto (fun j => HH (k j) p (shrunk (k j) (A j) - backSeq k hA.symm K j)) atTop (𝓝 0) ∧
    Tendsto (fun j => DD (k j) p (shrunk (k j) (A j) - backSeq k hA.symm K j)) atTop (𝓝 0) ∧
    Tendsto (fun j => RR (k j) p (shrunk (k j) (A j) - backSeq k hA.symm K j)) atTop (𝓝 0) := by
  have hK0 : 0 ≤ K := by linarith [Real.sqrt_nonneg s]
  have hk : ∀ j, (0 : ℝ) < k j := fun j => by exact_mod_cast h.one_le j
  have L := clip_mean_rpow h hA H hp HM hK
  have hB : ∀ j, ((frac (k j) (n j))⁻¹ • shrunk (k j) (A j)).IsSymm := fun j =>
    (shrunk_symm (hA.symm j)).smul _
  have e0 : ∀ j, 2 ≤ k j → shrunk (k j) (A j) - backSeq k hA.symm K j =
      lift (k j) (fnSample (hB j) fun x => x - clip K x) := by
    intro j hj
    have e1 : (fnSample (hB j) fun x => x - clip K x) =
        fun S => pad S ((frac (k j) (n j))⁻¹ • shrunk (k j) (A j)) - fnSample (hB j) (clip K) S := by
      ext1 S; rw [fnSample_sub]
    have e2 : (lift (k j) fun S => pad S ((frac (k j) (n j))⁻¹ • shrunk (k j) (A j))) = shrunk (k j) (A j) :=
      lift_pad hj (h.le j) (shrunk_diag (hA.diag j))
    rw [e1, lift_sub, e2, backSeq, ite_eq_left hj]
    rfl
  have hW : ∀ j, IsSampleMat (fnSample (hB j) fun x => x - clip K x) := fun j =>
    fnSample_mat (hB j) (f := fun x => x - clip K x) (by simp [clip_zero hK0])
  have hsy : ∀ j, (shrunk (k j) (A j) - backSeq k hA.symm K j).IsSymm := fun j => by
    rw [backSeq]
    split_ifs
    · exact (shrunk_symm (hA.symm j)).sub (lift_symm (fnSample_mat (hB j) (clip_zero hK0)))
    · rw [sub_zero]; exact shrunk_symm (hA.symm j)
  obtain ⟨C, hC0, hC⟩ := lift_spec hp
  have h2 := h.size.eventually_ge_atTop 2
  refine ⟨?_, ?_, ?_⟩
  · refine squeeze_zero' (Eventually.of_forall fun j => HH_nonneg _ _ (hsy j)) (h2.mono fun j hj => ?_)
      (by simpa using L.const_mul C)
    rw [e0 j hj, HH, mul_div_assoc']
    exact div_le_div_of_nonneg_right (hC _ _ hj (h.le j) _ (hB j) _ (by simp [clip_zero hK0])) (hk j).le
  · refine squeeze_zero' (Eventually.of_forall fun j => DD_nonneg _ _ _) (h2.mono fun j hj => ?_)
      (by simpa using L.const_mul 2)
    rw [e0 j hj, DD, mul_div_assoc']
    exact div_le_div_of_nonneg_right (lift_entries hj (h.le j) (hW j) hp.le) (hk j).le
  · refine squeeze_zero' (Eventually.of_forall fun j => RR_nonneg _ _ _) (h2.mono fun j hj => ?_)
      (by simpa using L.const_mul (2 ^ (p / 2)))
    rw [e0 j hj, RR, ← q_div h j, mul_div_assoc']
    exact div_le_div_of_nonneg_right (lift_rows hj (h.le j) (hW j) hp.le) (hk j).le

end SemicircleCriterionSparseRandomPrincipalSubmatrices
