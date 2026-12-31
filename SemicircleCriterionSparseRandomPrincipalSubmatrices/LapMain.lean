/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Laplace

/-!
# The Laplace transform and convergence in probability

The three cases are put together, and the criterion for convergence of the moment in probability is read off.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Finset Filter Topology Matrix

variable {n k : ℕ → ℕ} {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K p : ℝ}

/-- The assumptions on the matrix sequence, in the units `√q A`. -/
structure Seq (n k : ℕ → ℕ) (X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s K p : ℝ) : Prop where
  samp : IsSampling n k
  conds : Conds n k X s
  diag : ∀ j i, X j i i = 0
  pos : 0 < s
  rows : ∀ j i, rowE (X j) i ≤ K * frac (k j) (n j)
  two_lt : 2 < p

/-- The jump exponent. -/
def Je (k : ℕ → ℕ) (p : ℝ) (X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (r : ℝ) (j : ℕ) : ℝ :=
  frac (k j) (n j) ^ 2 *
    ∑ i, ∑ l, if i < l then 1 - Real.exp (-(2 * r * |((frac (k j) (n j))⁻¹ • X j) i l| ^ p / k j)) else 0

namespace Seq
variable (Q : Seq n k X s K p)
include Q

theorem sep {U : ℕ → ℝ} (hU : Tendsto U atTop atTop) : ∃ (t : ℝ) (T : ℕ → ℝ), Sep n k X s K t p T U :=
  exists_sep Q.samp Q.conds Q.diag Q.pos Q.rows Q.two_lt hU

/-- The Laplace transform of the entry power. -/
theorem entry {r : ℝ} (hr : 0 < r) : Tendsto (fun j => sampleMean (k j) (fun S => Real.exp (-(r * Ze k p X j S))) -
    Real.exp (-Je k p X r j)) atTop (𝓝 0) := by
  obtain ⟨t, T, H⟩ := Q.sep (topU_lim (k := k) X)
  exact H.entry_lim hr

/-- The jump exponent controls the truncated mass. -/
theorem je_ge {r : ℝ} (hr : 0 < r) (j : ℕ) : (1 - Real.exp (-(2 * r))) * La k p X j ≤ Je k p X r j := by
  rw [Je, La, ← sum_upper fun i l => 1 - Real.exp (-(2 * r * |((frac (k j) (n j))⁻¹ • X j) i l| ^ p / k j)),
    mul_left_comm, mul_sum]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => ?_) (sq_nonneg _)
  have hx : 0 ≤ |((frac (k j) (n j))⁻¹ • X j) e.1 e.2| ^ p / k j := by positivity
  rw [mul_div_assoc]
  generalize |((frac (k j) (n j))⁻¹ • X j) e.1 e.2| ^ p / k j = x at hx ⊢
  have h1 : Real.exp (-(2 * r)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, mul_one]
    have : Real.exp (-(2 * r * x)) ≤ Real.exp (-(2 * r)) := Real.exp_le_exp.2 (by nlinarith)
    linarith
  · rw [min_eq_right h]
    have h2 := convexOn_exp.2 (Set.mem_univ (-(2 * r))) (Set.mem_univ 0) hx (by linarith : 0 ≤ 1 - x) (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at h2
    rw [show -(2 * r * x) = x * -(2 * r) by ring]
    linarith

/-- The pointwise comparison with deleted entries. -/
theorem compare {r b h L : ℝ} (hr : 0 < r) (hb : 0 ≤ b) (hh : 0 ≤ h) (hL : 0 ≤ L) (j : ℕ) (S : Finset (Fin (n j)))
    {m z : ℝ} (H : (m = Mo k p X j S ∧ z = Ze k p X j S) ∨ L ≤ Ze k p X j S) :
    |Real.exp (-(r * (Mo k p X j S - b))) - Real.exp (-(r * h)) * Real.exp (-(r * Ze k p X j S))| ≤
      Real.exp (r * b) * r * |m - b - h - z| + (Real.exp (r * b) + 1) * Real.exp (-(r * L)) := by
  have m0 := Mo_nonneg (k := k) (p := p) Q.conds.symm j S
  have z0 := Ze_nonneg (k := k) (p := p) (X := X) j S
  have zm := Ze_le_Mo (k := k) Q.conds.symm Q.two_lt.le j S
  have e1 : Real.exp (-(r * (Mo k p X j S - b))) = Real.exp (r * b) * Real.exp (-(r * Mo k p X j S)) := by
    rw [← Real.exp_add]; congr 1; ring
  have n1 : 0 ≤ (Real.exp (r * b) + 1) * Real.exp (-(r * L)) := by positivity
  have n2 : 0 ≤ Real.exp (r * b) * r * |m - b - h - z| := by positivity
  rcases H with ⟨rfl, rfl⟩ | H
  · have e2 : Real.exp (-(r * h)) * Real.exp (-(r * Ze k p X j S)) =
        Real.exp (r * b) * Real.exp (-(r * (b + h + Ze k p X j S))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e1, e2, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
    have h1 := abs_exp_neg_sub_le (x := r * Mo k p X j S) (y := r * (b + h + Ze k p X j S)) (by positivity) (by positivity)
    rw [← mul_sub, abs_mul, abs_of_pos hr] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (r * b)).le
    rw [show Mo k p X j S - (b + h + Ze k p X j S) = Mo k p X j S - b - h - Ze k p X j S by ring] at h2
    linarith
  · have h1 : Real.exp (-(r * Ze k p X j S)) ≤ Real.exp (-(r * L)) :=
      Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left H hr.le])
    have h2 : Real.exp (-(r * Mo k p X j S)) ≤ Real.exp (-(r * L)) :=
      Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left (H.trans zm) hr.le])
    have h3 : Real.exp (-(r * h)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mul_nonneg hr.le hh])
    have h4 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (r * b)).le
    have h5 := mul_le_mul h3 h1 (Real.exp_pos _).le zero_le_one
    have h6 : 0 ≤ Real.exp (r * b) * Real.exp (-(r * Mo k p X j S)) := by positivity
    have h7 : 0 ≤ Real.exp (-(r * h)) * Real.exp (-(r * Ze k p X j S)) := by positivity
    rw [e1, abs_le]
    constructor <;> linarith

/-- The separation with the entries of power at most `L k` retained. -/
theorem cut_power {L : ℝ} (hL : 1 ≤ L) {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ j in atTop, ∃ M Z : Finset (Fin (n j)) → ℝ,
    (∀ S, (M S = Mo k p X j S ∧ Z S = Ze k p X j S) ∨
      ∃ i ∈ S, ∃ l ∈ S, L < |((frac (k j) (n j))⁻¹ • X j) i l| ^ p / k j) ∧ (∀ S, 0 ≤ Z S) ∧
    sampleMean (k j) Z ≤ 2 * L * La k p X j ∧
    sampleMean (k j) (fun S => |M S - bulkMoment s p - Np p (X j) / k j - Z S|) ≤
      δ * (1 + Np p (X j) / k j + 2 * L * La k p X j) := by
  have hp : 0 < p := by linarith [Q.two_lt]
  obtain ⟨t, T, H⟩ := Q.sep (cutoff_lim Q.conds.symm hp Q.samp (by linarith : 0 < L))
  filter_upwards [H.power δ hδ] with j j1
  have hk := H.k_pos j
  set lo := low ((L * k j) ^ (1 / p)) ((frac (k j) (n j))⁻¹ • X j) with hlo
  have hm := low_mass Q.conds.symm Q.diag hp Q.samp.one_le hL j (k := k)
  refine ⟨fun S => Np p (pad S lo) / k j, fun S => (∑ i ∈ S, ∑ l ∈ S, |lo i l| ^ p) / k j, fun S => ?_,
    fun S => by positivity, ?_, ?_⟩
  · refine (low_or (X := X) Q.conds.symm hp Q.samp.one_le (by linarith : 0 ≤ L) j S).imp (fun h1 => ?_) id
    refine ⟨by rw [Mo, ← h1], ?_⟩
    dsimp only
    rw [Ze, ← sum_pad_entry S _ hp, ← sum_pad_entry S _ hp, ← h1]
  · rw [sampleMean_div, div_le_iff₀ hk]
    refine le_trans ?_ hm
    rw [sampleMean_congr fun S _ => (sum_pad_entry S lo hp).symm]
    exact mean_pad_sum (Q.samp.one_le j) (Q.samp.le j) (fun i => by
      rw [hlo, low, of_apply, Matrix.smul_apply, Q.diag, smul_zero, ite_self]) hp
  · have h2 : ∀ S : Finset (Fin (n j)), |Np p (pad S lo) / k j - bulkMoment s p - Np p (X j) / k j -
        (∑ i ∈ S, ∑ l ∈ S, |lo i l| ^ p) / k j| = |Np p (pad S lo) - bulkMoment s p * k j - Np p (X j) -
        ∑ i ∈ S, ∑ l ∈ S, |lo i l| ^ p| / k j := fun S => by
      rw [← abs_of_pos hk, ← abs_div, abs_of_pos hk]
      congr 1; field_simp
    simp only [h2]
    rw [sampleMean_div, div_le_iff₀ hk]
    refine le_trans (le_of_eq rfl) (j1.trans ?_)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hδ.le
    have h3 : Np p (X j) = Np p (X j) / k j * k j := (div_mul_cancel₀ _ hk.ne').symm
    rw [Sep.G, add_mul, add_mul, ← h3, one_mul]
    exact add_le_add le_rfl hm

theorem bulk_nonneg : 0 ≤ bulkMoment s p := MeasureTheory.integral_nonneg fun x => by positivity

/-- **The moment against the entry power.** -/
theorem moment {r : ℝ} (hr : 0 < r) : Tendsto (fun j =>
    sampleMean (k j) (fun S => Real.exp (-(r * (Mo k p X j S - bulkMoment s p)))) -
      Real.exp (-(r * (Np p (X j) / k j))) * sampleMean (k j) (fun S => Real.exp (-(r * Ze k p X j S))))
    atTop (𝓝 0) := by
  set b := bulkMoment s p with hbd
  have hb : 0 ≤ b := Q.bulk_nonneg
  obtain ⟨t, T, H⟩ := Q.sep (topU_lim (k := k) X)
  rw [Metric.tendsto_atTop]
  intro ε hε
  rw [← eventually_atTop]
  set E := Real.exp (r * b) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  have hz0 : Tendsto (fun y : ℝ => Real.exp (-y)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  -- large spectral power
  obtain ⟨R1, hR1⟩ := H.spectral_large (low_topU X) hr b (by linarith : 0 < ε / 2)
  obtain ⟨R2, hR2, hR2'⟩ : ∃ R2 : ℝ, 0 < R2 ∧ ∀ y, R2 ≤ y → Real.exp (-(r * y)) ≤ ε / 2 := by
    have h1 := (hz0.comp (tendsto_id.const_mul_atTop hr)).eventually_le_const (by linarith : (0 : ℝ) < ε / 2)
    obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.and (eventually_gt_atTop 0))
    exact ⟨R, (hR R le_rfl).2, fun y hy => (hR y hy).1⟩
  set c := 1 - Real.exp (-(2 * r)) with hc
  have hc0 : 0 < c := by
    have : Real.exp (-(2 * r)) < 1 := Real.exp_zero ▸ Real.exp_lt_exp.2 (by linarith)
    linarith
  -- large entry part
  obtain ⟨R3, hR3, hR3'⟩ : ∃ R3 : ℝ, 0 < R3 ∧ ∀ y, R3 ≤ y → Real.exp (-(c * y)) ≤ ε / (4 * E) := by
    have h1 := (hz0.comp (tendsto_id.const_mul_atTop hc0)).eventually_le_const (by positivity : (0 : ℝ) < ε / (4 * E))
    obtain ⟨R, hR⟩ := eventually_atTop.1 (h1.and (eventually_gt_atTop 0))
    exact ⟨R, (hR R le_rfl).2, fun y hy => (hR y hy).1⟩
  set R := max (max R1 R2) R3 with hR
  have hRp : 0 < R := hR3.trans_le (le_max_right _ _)
  obtain ⟨L, hL, hL'⟩ : ∃ L : ℝ, 1 ≤ L ∧ (E + 1) * Real.exp (-(r * L)) ≤ ε / 4 := by
    have h1 := (hz0.comp (tendsto_id.const_mul_atTop hr)).const_mul (E + 1)
    rw [mul_zero] at h1
    obtain ⟨L, h2, h3⟩ := ((h1.eventually_le_const (by linarith : (0 : ℝ) < ε / 4)).and (eventually_ge_atTop 1)).exists
    exact ⟨L, h3, h2⟩
  set δ := ε / (4 * (E * r * (1 + R + 2 * L * R))) with hδ
  have hδ0 : 0 < δ := by positivity
  have h3 := (Q.entry hr).eventually_le_const (show (0 : ℝ) < ε / (4 * E) by positivity)
  filter_upwards [hR1, h3, Q.cut_power hL hδ0] with j j1 j2 ⟨M, Z, j3, _, _, j4⟩
  have hk := H.k_pos j
  have hh0 : 0 ≤ Np p (X j) / k j := div_nonneg (Np_nonneg (Q.conds.symm j) p) hk.le
  have hl0 := La_nonneg (k := k) (p := p) (X := X) j
  have p1 : 0 ≤ sampleMean (k j) (fun S => Real.exp (-(r * (Mo k p X j S - b)))) :=
    sampleMean_nonneg fun S _ => (Real.exp_pos _).le
  have p2 : 0 ≤ sampleMean (k j) (fun S => Real.exp (-(r * Ze k p X j S))) :=
    sampleMean_nonneg fun S _ => (Real.exp_pos _).le
  have p3 : sampleMean (k j) (fun S => Real.exp (-(r * Ze k p X j S))) ≤ 1 := by
    rw [← sampleMean_const (n := n j) (H.samp.le j) 1]
    exact sampleMean_mono fun S _ => Real.exp_le_one_iff.2 (by
      linarith [mul_nonneg hr.le (Ze_nonneg (k := k) (p := p) (X := X) j S)])
  have p4 := Real.exp_pos (-(r * (Np p (X j) / k j)))
  have p5 : Real.exp (-(r * (Np p (X j) / k j))) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [mul_nonneg hr.le hh0])
  rw [Real.dist_eq, sub_zero]
  rcases lt_or_ge R (Np p (X j) / k j) with c1 | c1
  · have a1 := j1 (((le_max_left _ _).trans (le_max_left _ _)).trans_lt c1)
    have a2 := hR2' _ (((le_max_right _ _).trans (le_max_left _ _)).trans c1.le)
    have a3 := mul_le_mul a2 p3 p2 (by linarith)
    have a4 := mul_nonneg p4.le p2
    rw [abs_lt]
    constructor <;> linarith
  rcases lt_or_ge R (La k p X j) with c2 | c2
  · have a1 : sampleMean (k j) (fun S => Real.exp (-(r * (Mo k p X j S - b)))) ≤
        E * sampleMean (k j) (fun S => Real.exp (-(r * Ze k p X j S))) := by
      rw [← sampleMean_mul_left]
      refine sampleMean_mono fun S _ => ?_
      rw [hE, ← Real.exp_add]
      have := mul_le_mul_of_nonneg_left (Ze_le_Mo (k := k) Q.conds.symm Q.two_lt.le j S) hr.le
      exact Real.exp_le_exp.2 (by linarith)
    have a2 := Q.je_ge hr j
    have a3 : Real.exp (-Je k p X r j) ≤ ε / (4 * E) :=
      (Real.exp_le_exp.2 (by linarith)).trans (hR3' _ ((le_max_right _ _).trans c2.le))
    have a4 : sampleMean (k j) (fun S => Real.exp (-(r * Ze k p X j S))) ≤ ε / (2 * E) := by
      have : ε / (2 * E) = ε / (4 * E) + ε / (4 * E) := by field_simp; norm_num
      linarith
    have a5 := mul_le_mul_of_nonneg_left a4 hE0.le
    have a6 : E * (ε / (2 * E)) = ε / 2 := by field_simp
    have a7 := mul_le_mul p5 le_rfl p2 zero_le_one
    have a8 := mul_nonneg p4.le p2
    have a9 := mul_le_mul_of_nonneg_right hE1 p2
    rw [abs_lt]
    constructor <;> linarith
  · rw [← sampleMean_mul_left, ← sampleMean_sub]
    refine ((abs_sampleMean_le _ _).trans (sampleMean_mono fun S _ =>
      Q.compare hr hb hh0 (by linarith : 0 ≤ L) j S (m := M S) (z := Z S) ((j3 S).imp id ?_))).trans_lt ?_
    · rintro ⟨i, hi, l, hl, h⟩
      refine h.le.trans ?_
      rw [Ze]
      refine div_le_div_of_nonneg_right ?_ hk.le
      refine le_trans ?_ (single_le_sum (f := fun i => ∑ l ∈ S, |((frac (k j) (n j))⁻¹ • X j) i l| ^ p)
        (fun _ _ => by positivity) hi)
      exact single_le_sum (f := fun l => |((frac (k j) (n j))⁻¹ • X j) i l| ^ p) (fun _ _ => by positivity) hl
    · rw [sampleMean_add, sampleMean_mul_left, sampleMean_const (H.samp.le j)]
      have a1 : δ * (1 + Np p (X j) / k j + 2 * L * La k p X j) ≤ δ * (1 + R + 2 * L * R) :=
        mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left c2 (by linarith : 0 ≤ 2 * L)]) hδ0.le
      have a2 := mul_le_mul_of_nonneg_left (j4.trans a1) (by positivity : 0 ≤ E * r)
      have a3 : E * r * (δ * (1 + R + 2 * L * R)) = ε / 4 := by rw [hδ]; field_simp
      linarith

/-- **The Laplace transform of the moment.** -/
theorem laplace {r : ℝ} (hr : 0 < r) : Tendsto (fun j =>
    sampleMean (k j) (fun S => Real.exp (-(r * (Mo k p X j S - bulkMoment s p)))) -
      Real.exp (-(r * (Np p (X j) / k j)) - Je k p X r j)) atTop (𝓝 0) := by
  have h1 := Q.moment hr
  have h2 := squeeze_zero_norm (a := fun j => ‖sampleMean (k j) (fun S => Real.exp (-(r * Ze k p X j S))) -
    Real.exp (-Je k p X r j)‖) (f := fun j => Real.exp (-(r * (Np p (X j) / k j))) *
      (sampleMean (k j) (fun S => Real.exp (-(r * Ze k p X j S))) - Real.exp (-Je k p X r j))) (fun j => by
        rw [norm_mul]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have : 0 ≤ Np p (X j) / k j := div_nonneg (Np_nonneg (Q.conds.symm j) p) (Nat.cast_nonneg _)
        exact Real.exp_le_one_iff.2 (by linarith [mul_nonneg hr.le this]))
    (by simpa using (Q.entry hr).norm)
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun j => ?_
  rw [sub_eq_add_neg (-(r * (Np p (X j) / k j))), Real.exp_add]
  ring

/-- **Convergence of the moment in probability.** -/
theorem inProb : ConvergesInProb k (Mo k p X) (bulkMoment s p) ↔
    (Tendsto (fun j => Np p (X j) / k j) atTop (𝓝 0) ∧ Tendsto (La k p X) atTop (𝓝 0)) := by
  set b := bulkMoment s p with hbd
  have hb : 0 ≤ b := Q.bulk_nonneg
  have hh0 : ∀ j, 0 ≤ Np p (X j) / k j := fun j =>
    div_nonneg (Np_nonneg (Q.conds.symm j) p) (Nat.cast_nonneg _)
  have hl0 := fun j => La_nonneg (k := k) (p := p) (X := X) j
  constructor
  · intro H
    have h1 : Tendsto (fun j => sampleMean (k j) (fun S => Real.exp (-(1 * (Mo k p X j S - b)))) - 1) atTop (𝓝 0) := by
      have key : Tendsto (fun j => |sampleMean (k j) (fun S => Real.exp (-(1 * (Mo k p X j S - b)))) - 1|) atTop (𝓝 0) := by
        refine tendsto_zero_of_le (fun j => abs_nonneg _) fun ε hε => ?_
        set δ := ε / Real.exp b with hδ
        have hδ0 : 0 < δ := by positivity
        refine ⟨fun j => ε + (Real.exp b + 1) * sampleProb (k j) {S | δ < |Mo k p X j S - b|}, ε, le_rfl,
          by simpa using tendsto_const_nhds.add ((H δ hδ0).const_mul (Real.exp b + 1)), Eventually.of_forall fun j => ?_⟩
        have e1 : sampleMean (k j) (fun S => Real.exp (-(1 * (Mo k p X j S - b)))) - 1 =
            sampleMean (k j) (fun S => Real.exp (-(1 * (Mo k p X j S - b))) - 1) := by
          rw [sampleMean_sub, sampleMean_const (Q.samp.le j)]
        rw [e1]
        refine (abs_sampleMean_le _ _).trans ?_
        beta_reduce
        rw [sampleProb, ← sampleMean_mul_left, ← sampleMean_const (n := n j) (Q.samp.le j) ε, ← sampleMean_add]
        refine sampleMean_mono fun S _ => ?_
        have m0 := Mo_nonneg (k := k) (p := p) Q.conds.symm j S
        have e2 : Real.exp (-(1 * (Mo k p X j S - b))) - 1 =
            Real.exp b * (Real.exp (-Mo k p X j S) - Real.exp (-b)) := by
          have g1 : Real.exp (-(1 * (Mo k p X j S - b))) = Real.exp b * Real.exp (-Mo k p X j S) := by
            rw [← Real.exp_add]; congr 1; ring
          have g2 : Real.exp b * Real.exp (-b) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          rw [g1, mul_sub, g2]
        have e3 := abs_exp_neg_sub_le m0 hb
        by_cases hS : δ < |Mo k p X j S - b|
        · rw [Set.indicator_of_mem (by exact hS)]
          have h4 : Real.exp (-(1 * (Mo k p X j S - b))) ≤ Real.exp b := Real.exp_le_exp.2 (by linarith)
          have h5 := Real.exp_pos (-(1 * (Mo k p X j S - b)))
          have h6 := Real.exp_pos b
          show _ ≤ ε + (Real.exp b + 1) * 1
          rw [abs_le]; constructor <;> linarith
        · rw [Set.indicator_of_notMem (by exact hS), mul_zero, add_zero, e2, abs_mul, abs_of_pos (Real.exp_pos _)]
          have h4 := mul_le_mul_of_nonneg_left (e3.trans (not_lt.1 hS)) (Real.exp_pos b).le
          refine h4.trans (le_of_eq ?_)
          rw [hδ]; field_simp
      exact (tendsto_zero_iff_abs_tendsto_zero _).2 key
    have h2 := (h1.sub (Q.laplace one_pos)).add_const 1
    simp only [sub_zero, zero_add] at h2
    have h3 : Tendsto (fun j => Real.exp (-(1 * (Np p (X j) / k j)) - Je k p X 1 j)) atTop (𝓝 1) :=
      h2.congr fun j => by ring
    have h4 := (Real.continuousAt_log one_ne_zero).tendsto.comp h3
    rw [Real.log_one] at h4
    have h5 : Tendsto (fun j => Np p (X j) / k j + Je k p X 1 j) atTop (𝓝 0) := by
      have := h4.neg
      rw [neg_zero] at this
      refine this.congr fun j => ?_
      simp only [Function.comp, Real.log_exp]; ring
    have hc0 : 0 < 1 - Real.exp (-(2 * 1)) := by
      have : Real.exp (-(2 * 1) : ℝ) < 1 := Real.exp_zero ▸ Real.exp_lt_exp.2 (by norm_num)
      linarith
    have hj0 : ∀ j, 0 ≤ Je k p X 1 j := fun j => (mul_nonneg hc0.le (hl0 j)).trans (Q.je_ge one_pos j)
    refine ⟨squeeze_zero hh0 (fun j => by linarith [hj0 j]) h5, ?_⟩
    have h6 := h5.const_mul (1 - Real.exp (-(2 * 1)))⁻¹
    rw [mul_zero] at h6
    refine squeeze_zero hl0 (fun j => ?_) h6
    rw [← div_eq_inv_mul, le_div_iff₀ hc0, mul_comm]
    exact (Q.je_ge one_pos j).trans (le_add_of_nonneg_left (hh0 j))
  · rintro ⟨h1, h2⟩ ε hε
    have hp : 0 < p := by linarith [Q.two_lt]
    refine tendsto_zero_of_le (fun j => sampleProb_nonneg _) fun η hη => ?_
    refine ⟨fun j => 2 * La k p X j + ε⁻¹ * (η * ε / 3 * (1 + Np p (X j) / k j + 2 * 1 * La k p X j) + Np p (X j) / k j +
      2 * 1 * La k p X j), 2 * 0 + ε⁻¹ * (η * ε / 3 * (1 + 0 + 2 * 1 * 0) + 0 + 2 * 1 * 0), ?_, ?_, ?_⟩
    · have : 2 * 0 + ε⁻¹ * (η * ε / 3 * (1 + 0 + 2 * 1 * 0) + 0 + 2 * 1 * 0) = η / 3 := by field_simp; ring
      rw [this]; linarith
    · exact (h2.const_mul 2).add ((((((tendsto_const_nhds.add h1).add (h2.const_mul (2 * 1))).const_mul _).add h1).add
        (h2.const_mul (2 * 1))).const_mul _)
    · filter_upwards [Q.cut_power le_rfl (by positivity : 0 < η * ε / 3)] with j ⟨M, Z, j1, j2, j3, j4⟩
      have hk : (0 : ℝ) < k j := by exact_mod_cast Q.samp.one_le j
      set D : Matrix (Fin (n j)) (Fin (n j)) ℝ := (frac (k j) (n j))⁻¹ • X j with hD
      have hDs : D.IsSymm := (Q.conds.symm j).smul _
      set f : Fin (n j) → Fin (n j) → ℝ := fun i l => min 1 (|D i l| ^ p / k j) with hf
      have hf0 : ∀ i l, 0 ≤ f i l := fun i l => le_min zero_le_one (by positivity)
      have hfd : ∀ i, f i i = 0 := fun i => by
        have : D i i = 0 := by rw [hD, Matrix.smul_apply, Q.diag, smul_zero]
        rw [hf]; simp only [this, abs_zero_rpow hp, zero_div]; norm_num
      have hpt : ∀ S : Finset (Fin (n j)), Set.indicator {S | ε < |Mo k p X j S - b|} 1 S ≤
          ∑ i ∈ S, ∑ l ∈ S, f i l + ε⁻¹ * (|M S - b - Np p (X j) / k j - Z S| + Np p (X j) / k j + Z S) := by
        intro S
        have n1 : 0 ≤ ∑ i ∈ S, ∑ l ∈ S, f i l := sum_nonneg fun i _ => sum_nonneg fun l _ => hf0 i l
        have n2 : 0 ≤ ε⁻¹ * (|M S - b - Np p (X j) / k j - Z S| + Np p (X j) / k j + Z S) :=
          mul_nonneg (inv_pos.2 hε).le (add_nonneg (add_nonneg (abs_nonneg _) (hh0 j)) (j2 S))
        by_cases hS : ε < |Mo k p X j S - b|
        · rw [Set.indicator_of_mem (by exact hS)]
          show (1 : ℝ) ≤ _
          rcases j1 S with ⟨a1, a2⟩ | ⟨i, hi, l, hl, a1⟩
          · have a3 : ε ≤ |M S - b - Np p (X j) / k j - Z S| + Np p (X j) / k j + Z S := by
              rw [← a1] at hS
              refine hS.le.trans ?_
              have := abs_add_three (M S - b - Np p (X j) / k j - Z S) (Np p (X j) / k j) (Z S)
              rw [abs_of_nonneg (hh0 j), abs_of_nonneg (j2 S)] at this
              refine le_trans (le_of_eq ?_) this
              congr 1; ring
            have a4 := mul_le_mul_of_nonneg_left a3 (inv_pos.2 hε).le
            rw [inv_mul_cancel₀ hε.ne'] at a4
            linarith
          · have a2 : f i l = 1 := min_eq_left a1.le
            have a3 := single_le_sum (f := fun l => f i l) (fun l _ => hf0 i l) hl
            have a4 := single_le_sum (f := fun i => ∑ l ∈ S, f i l) (fun i _ => sum_nonneg fun l _ => hf0 i l) hi
            linarith
        · rw [Set.indicator_of_notMem (by exact hS)]; linarith
      refine (sampleMean_mono fun S _ => hpt S).trans ?_
      rw [sampleMean_add, sampleMean_mul_left, sampleMean_add, sampleMean_add, sampleMean_const (Q.samp.le j),
        sampleMean_sum_pair (Q.samp.le j) f hfd]
      have a1 : incP (k j) (n j) 2 * ∑ i, ∑ l, f i l ≤ 2 * La k p X j := by
        have a2 := mul_le_mul_of_nonneg_right (incP_two_le (Q.samp.le j) (Q.samp.n_pos j))
          (sum_nonneg fun i _ => sum_nonneg fun l _ => hf0 i l : 0 ≤ ∑ i, ∑ l, f i l)
        refine a2.trans (le_of_eq ?_)
        rw [sum_symm_upper (fun i l => by show min 1 _ = min 1 _; rw [hDs.apply]) hfd, La]; ring
      have a3 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add j4 (le_refl (Np p (X j) / k j))) j3) (inv_pos.2 hε).le
      exact add_le_add a1 a3

end Seq

end SemicircleCriterionSparseRandomPrincipalSubmatrices
