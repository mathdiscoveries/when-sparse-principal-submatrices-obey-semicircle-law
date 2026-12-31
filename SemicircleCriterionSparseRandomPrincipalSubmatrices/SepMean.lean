/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.SepMain

/-!
# The separation in the mean

The mean of the error of one sample is small relative to the sample size plus the spectral power plus the entry
power. The decomposition of the moment follows with the function `|x|^p`.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

namespace Sep
variable {n k : ℕ → ℕ} {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K t p : ℝ} {T U : ℕ → ℝ}
variable (H : Sep n k X s K t p T U)
include H

/-- The size that errors are compared with. -/
def G (j : ℕ) : ℝ := k j + Np p (X j) + frac (k j) (n j) ^ 2 * ∑ i, ∑ l, |low (U j) (H.C j) i l| ^ p

theorem G_ent_nonneg (j : ℕ) : 0 ≤ frac (k j) (n j) ^ 2 * ∑ i, ∑ l, |low (U j) (H.C j) i l| ^ p := by positivity

theorem le_G (j : ℕ) : (k j : ℝ) ≤ H.G j := by
  have h1 := Np_nonneg (H.conds.symm j) p
  have h2 := H.G_ent_nonneg j
  rw [G]; linarith

theorem G_nonneg (j : ℕ) : 0 ≤ H.G j := (Nat.cast_nonneg _).trans (H.le_G j)

/-- The `p`-th power of the kept large spectral part is close to that of the matrix. -/
theorem lo_B0 : Lo (fun j => sampleMean (k j) fun S => |Np p (H.B0 j S) - Np p (X j)|)
    (fun j => k j + Np p (X j)) := by
  have hp := H.two_lt
  have ht : 0 < t := by linarith [H.one_le]
  have h1 := H.lo_sm (sm_power ht hp) (g := fun j => k j + Np p (X j)) fun j => le_rfl
  have h2 := lo_of_tendsto H.samp.one_le (g := fun j => k j + Np p (X j))
    (fun j => by linarith [Np_nonneg (H.conds.symm j) p]) H.pw_lim
  refine (h1.add h2).mono (Eventually.of_forall fun j => ?_)
  have h3 : ∀ S : Finset (Fin (n j)), |Np p (H.B0 j S) - Np p (X j)| ≤
      |Np p (H.B0 j S) - (H.sd j).pw p| + (Np p (X j) - (H.sd j).pw p) := fun S => by
    have h4 := abs_sub_le (Np p (H.B0 j S)) ((H.sd j).pw p) (Np p (X j))
    have h5 : |(H.sd j).pw p - Np p (X j)| = Np p (X j) - (H.sd j).pw p := by
      rw [abs_sub_comm, abs_of_nonneg (by linarith [H.pw_le j])]
    linarith
  refine (sampleMean_mono fun S _ => h3 S).trans ?_
  rw [sampleMean_add, sampleMean_const (H.samp.le j)]
  exact le_rfl

theorem lo_R1 (m : ℕ) : Lo (fun j => sampleMean (k j) (H.R1 m j)) H.G := by
  have hp := H.two_lt
  have ht : 0 < t := by linarith [H.one_le]
  have hk := H.samp.one_le
  have h1 : Lo (fun j => sampleMean (k j) fun S => Np p (pad S (H.bg j) - H.B0 j S)) H.G :=
    H.lo_sm (sm_drop ht hp) (g := H.G) fun j => by rw [G]; linarith [H.G_ent_nonneg j]
  have h2 := lo_of_tendsto hk H.le_G H.dgn_lim
  have h3 := lo_of_tendsto hk H.le_G H.mid_lim
  have h4 := H.lo_niso m (g := H.G) fun j => by
    rw [G]; linarith [Np_nonneg (H.conds.symm j) p, H.k_pos j]
  have h5 := lo_of_tendsto hk H.le_G H.hub_lim
  have h6 := (lo_of_tendsto hk H.le_G H.tail_spec_lim).mono (Eventually.of_forall H.rank_le)
  have h7 := lo_of_tendsto hk H.le_G H.low_lim
  refine ((((((h1.add h2).add h3).add h4).add h5).add h6).add h7).mono (Eventually.of_forall fun j => ?_)
  have h8 := mean_pad_sum (hk j) (H.samp.le j) (M := low (T j) (H.C j))
    (fun i => by rw [low, of_apply, H.C_diag, ite_self]) (by linarith : 0 < p)
  have h9 : sampleMean (k j) (H.R1 m j) = sampleMean (k j) (fun S => Np p (pad S (H.bg j) - H.B0 j S)) +
      sampleMean (k j) (fun S => Np p (pad S (H.dgn j))) +
      sampleMean (k j) (fun S => Np p (pad S (band t (T j) (H.C j)))) +
      sampleMean (k j) (niso m p (T j) (U j) (H.C j)) +
      sampleMean (k j) (fun S => (#(hub (T j) (H.C j) S) : ℝ)) + ((H.sd j).big.rank : ℝ) +
      sampleMean (k j) (fun S => ∑ i, ∑ l, |pad S (low (T j) (H.C j)) i l| ^ p) := by
    unfold R1
    rw [sampleMean_add, sampleMean_add, sampleMean_add, sampleMean_add, sampleMean_add, sampleMean_add,
      sampleMean_const (H.samp.le j)]
  rw [h9]
  linarith

theorem bo_Br {r : ℝ} (hr : 0 < r) : Bo (fun j => sampleMean (k j) fun S => Np r (pad S (H.Br j))) H.G := by
  have h1 := mean_of_abs H.samp (H.Br_red.moment_lim H.pos hr)
  exact bo_of_tendsto H.samp.one_le H.le_G (h1.congr fun j => sampleMean_div _ _ _)

theorem bo_R2 : Bo (fun j => sampleMean (k j) (H.R2 j)) H.G := by
  have hp := H.two_lt
  have h1 := H.bo_Br (by linarith : 0 < p)
  have h2 := H.bo_Br (by linarith : 0 < p + 1)
  have h3 : Bo (fun j => sampleMean (k j) fun S => Np p (H.B0 j S)) H.G := by
    obtain ⟨M, hM, h4⟩ := H.lo_B0.bo
    refine ⟨M + 1, by positivity, h4.mono fun j h5 => ?_⟩
    have h6 : ∀ S : Finset (Fin (n j)), Np p (H.B0 j S) ≤ |Np p (H.B0 j S) - Np p (X j)| + Np p (X j) := fun S => by
      linarith [le_abs_self (Np p (H.B0 j S) - Np p (X j))]
    refine (sampleMean_mono fun S _ => h6 S).trans ?_
    rw [sampleMean_add, sampleMean_const (H.samp.le j)]
    have h7 := H.G_ent_nonneg j
    have h8 := H.k_pos j
    have h9 := mul_nonneg hM h7
    rw [G]; linarith
  have h4 : Bo (fun j => sampleMean (k j) fun S => ∑ i, ∑ l, |pad S (low (U j) (H.C j)) i l| ^ p) H.G :=
    ⟨1, zero_le_one, Eventually.of_forall fun j => by
      refine (mean_pad_sum (H.samp.one_le j) (H.samp.le j) (fun i => by
        rw [low, of_apply, H.C_diag, ite_self]) (by linarith : 0 < p)).trans ?_
      rw [G]; linarith [Np_nonneg (H.conds.symm j) p, H.k_pos j]⟩
  refine (((h1.add h2).add h3).add h4).mono (Eventually.of_forall fun j => ?_)
  unfold R2
  rw [sampleMean_add, sampleMean_add, sampleMean_add]

/-- **Separation.** The spectral sum of the sample is the sum of the spectral sums of the bounded part and the kept
large spectral part and of the entry sum, up to an error that is small in mean. -/
theorem main {β : Type} {F : β → ℝ → ℝ} (hF : Pert p F) (hF0 : ∀ b, F b 0 = 0) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ b x, |F b x| ≤ A * |x| ^ p) (b : ℕ → β) :
    Lo (fun j => sampleMean (k j) fun S =>
      |spectralSum (pad S (low (U j) (H.C j))) (F (b j)) - spectralSum (pad S (H.Br j)) (F (b j)) -
        spectralSum (H.B0 j S) (F (b j)) - ∑ i, ∑ l, two (F (b j)) (pad S (low (U j) (H.C j)) i l)|) H.G := by
  have hm : p ≤ (⌈p⌉₊ : ℕ) + 2 := by linarith [Nat.le_ceil p]
  refine lo_of H.G_nonneg (H.lo_R1 ⌈p⌉₊) H.bo_R2 fun δ hδ => ?_
  obtain ⟨M, hM, h1⟩ := H.point hF hF0 hA0 hA hm hδ
  refine ⟨M, hM, ?_⟩
  filter_upwards [H.Tlim.eventually_ge_atTop t, H.TU] with j h2 h3
  exact mean_le_two _ _ fun S _ => h1 (b j) j S h2 h3

end Sep

/-- The assumptions hold for some levels, for any cutoff that tends to infinity. -/
theorem exists_sep {n k : ℕ → ℕ} (h : IsSampling n k) {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K p : ℝ}
    (hX : Conds n k X s) (hd : ∀ j i, X j i i = 0) (hs : 0 < s)
    (hK : ∀ j i, rowE (X j) i ≤ K * frac (k j) (n j)) (hp : 2 < p) {U : ℕ → ℝ} (hU : Tendsto U atTop atTop) :
    ∃ (t : ℝ) (T : ℕ → ℝ), Sep n k X s K t p T U := by
  set t := 1 + |K| + 2 * s with ht
  have hK0 := abs_nonneg K
  have ht1 : 1 ≤ t := by linarith
  obtain ⟨T, h1, h2, h3, h4⟩ := exists_level (r := p - 2) (by linarith) (U := U)
    (tail := fun j => (∑ i, ∑ l, cut (t * frac (k j) (n j)) (X j i l) ^ 2) / k j)
    (fun j => by positivity) (hX.ent t (by linarith)) hU
  exact ⟨t, T, ⟨h, hX, hd, hs, hK, ht1, by nlinarith [le_abs_self K], by nlinarith, hp, h1, h2, h3, h4⟩⟩

/-! ## The decomposition of the moment -/

/-- A cutoff above all entries. -/
def topU {n k : ℕ → ℕ} (X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (j : ℕ) : ℝ :=
  j + ∑ i, ∑ l, |(frac (k j) (n j))⁻¹ * X j i l|

theorem topU_lim {n k : ℕ → ℕ} (X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) :
    Tendsto (topU (k := k) X) atTop atTop :=
  tendsto_atTop_mono (fun j => by rw [topU]; have : 0 ≤ ∑ i, ∑ l, |(frac (k j) (n j))⁻¹ * X j i l| := by positivity
                                  linarith) tendsto_natCast_atTop_atTop

theorem low_topU {n k : ℕ → ℕ} (X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (j : ℕ) :
    low (topU (k := k) X j) ((frac (k j) (n j))⁻¹ • X j) = (frac (k j) (n j))⁻¹ • X j := by
  ext i l
  rw [low, of_apply, ite_eq_left]
  rw [Matrix.smul_apply, smul_eq_mul, topU]
  have h1 : |(frac (k j) (n j))⁻¹ * X j i l| ≤ ∑ l, |(frac (k j) (n j))⁻¹ * X j i l| :=
    single_le_sum (f := fun l => |(frac (k j) (n j))⁻¹ * X j i l|) (fun _ _ => abs_nonneg _) (mem_univ l)
  have h2 : ∑ l, |(frac (k j) (n j))⁻¹ * X j i l| ≤ ∑ i, ∑ l, |(frac (k j) (n j))⁻¹ * X j i l| :=
    single_le_sum (f := fun i => ∑ l, |(frac (k j) (n j))⁻¹ * X j i l|) (fun _ _ => by positivity) (mem_univ i)
  have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  linarith

theorem sum_pad_entry {n : ℕ} (S : Finset (Fin n)) (M : Matrix (Fin n) (Fin n) ℝ) {p : ℝ} (hp : 0 < p) :
    ∑ i, ∑ l, |pad S M i l| ^ p = ∑ i ∈ S, ∑ l ∈ S, |M i l| ^ p := by
  rw [← sum_subset (subset_univ S) fun i _ hi => sum_eq_zero fun l _ => by rw [pad_left _ hi, abs_zero_rpow hp]]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_subset (subset_univ S) fun l _ hl => by rw [pad_right _ hl, abs_zero_rpow hp]]
  exact sum_congr rfl fun l hl => by rw [pad_of_mem _ hi hl]

/-- The moment of a sample with the entries above a cutoff removed, along the sequence. -/
theorem Sep.power {n k : ℕ → ℕ} {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K t p : ℝ} {T U : ℕ → ℝ}
    (H : Sep n k X s K t p T U) : Lo (fun j => sampleMean (k j) fun S =>
      |Np p (pad S (low (U j) (H.C j))) - bulkMoment s p * k j - Np p (X j) -
        ∑ i ∈ S, ∑ l ∈ S, |low (U j) (H.C j) i l| ^ p|) H.G := by
  have hp := H.two_lt
  have hp0 : 0 < p := by linarith
  have h1 := H.main (pert_rpow (by linarith : 1 ≤ p)) (fun _ => abs_zero_rpow hp0) zero_le_one
    (fun _ x => by rw [one_mul, abs_of_nonneg (by positivity)]) fun _ => ()
  have h2 : Lo (fun j => sampleMean (k j) fun S => |Np p (H.B0 j S) - Np p (X j)|) H.G := fun ε hε =>
    (H.lo_B0 ε hε).mono fun j h3 => h3.trans (mul_le_mul_of_nonneg_left (by
      rw [Sep.G]; linarith [H.G_ent_nonneg j]) hε.le)
  have h3 : Lo (fun j => sampleMean (k j) fun S => |Np p (pad S (H.Br j)) - bulkMoment s p * k j|) H.G := by
    refine lo_of_tendsto H.samp.one_le H.le_G ((H.Br_red.moment_lim H.pos hp0).congr fun j => ?_)
    have hk := H.k_pos j
    rw [← sampleMean_div]
    refine sampleMean_congr fun S _ => ?_
    rw [← abs_of_pos hk, ← abs_div, abs_of_pos hk, sub_div, mul_div_cancel_right₀ _ hk.ne']
  refine ((h1.add h2).add h3).mono (Eventually.of_forall fun j => ?_)
  rw [← sampleMean_add, ← sampleMean_add]
  refine sampleMean_mono fun S _ => ?_
  have e : ∑ i, ∑ l, two (fun x => |x| ^ p) (pad S (low (U j) (H.C j)) i l) =
      ∑ i ∈ S, ∑ l ∈ S, |low (U j) (H.C j) i l| ^ p := by
    rw [← sum_pad_entry S _ hp0]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => two_rpow p _
  rw [e]
  show _ ≤ |Np p (pad S (low (U j) (H.C j))) - Np p (pad S (H.Br j)) - Np p (H.B0 j S) - _| + _ + _
  generalize Np p (pad S (low (U j) (H.C j))) = a
  generalize Np p (pad S (H.Br j)) = b
  generalize Np p (H.B0 j S) = c
  generalize ∑ i ∈ S, ∑ l ∈ S, |low (U j) (H.C j) i l| ^ p = d
  have h4 := abs_add_three (a - b - c - d) (c - Np p (X j)) (b - bulkMoment s p * k j)
  rwa [show a - b - c - d + (c - Np p (X j)) + (b - bulkMoment s p * k j) =
    a - bulkMoment s p * k j - Np p (X j) - d by ring] at h4

end SemicircleCriterionSparseRandomPrincipalSubmatrices
