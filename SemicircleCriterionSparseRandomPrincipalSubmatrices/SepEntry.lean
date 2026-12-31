/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.SepSpec

/-!
# The entries along a sequence

In the limit the entries up to the slow level `T j` add nothing to the entry sum, and those above the fixed level
`t` and up to `T j` add nothing to the mean `p`-th power of the sample. Indices with a sampled entry above `T j` are
rare, and the entries above `T j` that do not stand alone are a vanishing share of the entry sum.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

theorem cut_inv_mul {q : ℝ} (hq : 0 < q) (ε y : ℝ) : cut ε (q⁻¹ * y) = q⁻¹ * cut (ε * q) y := by
  have h1 : |q⁻¹ * y| = |y| / q := by rw [abs_mul, abs_of_pos (inv_pos.2 hq), div_eq_inv_mul]
  have h2 : ε < |q⁻¹ * y| ↔ ε * q < |y| := by rw [h1, lt_div_iff₀ hq]
  rw [cut, cut]
  by_cases h : ε * q < |y|
  · rw [ite_eq_left h, ite_eq_left (h2.2 h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (h2.1 h')), mul_zero]

theorem sum_diagonal_sq {ι : Type} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) (i : ι) :
    ∑ l, (diagonal d i l) ^ 2 = d i ^ 2 := by
  rw [sum_eq_single i (fun l _ hl => by rw [diagonal_apply_ne' _ hl]; norm_num) (by simp), diagonal_apply_eq]

/-- The mean of the indicator of one index. -/
theorem mean_ite {n k : ℕ} (hn : k ≤ n) (i : Fin n) :
    sampleMean k (fun S : Finset (Fin n) => if i ∈ S then (1 : ℝ) else 0) = frac k n := by
  have h6 := sampleMean_sum_mem (n := n) hn fun j => if j = i then (1 : ℝ) else 0
  rw [sum_ite_eq' univ i, ite_eq_left (mem_univ i), mul_one] at h6
  rw [frac, show ((k : ℝ) / n) = incP k n 1 by simp [incP], ← h6]
  exact sampleMean_congr fun S _ => by rw [sum_ite_eq']

namespace Sep
variable {n k : ℕ → ℕ} {X : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s K t p : ℝ} {T U : ℕ → ℝ}
variable (H : Sep n k X s K t p T U)
include H

theorem C_apply (j : ℕ) (i l : Fin (n j)) : H.C j i l = (frac (k j) (n j))⁻¹ * X j i l := rfl

/-- Weighted sums of cut squares in the two units. -/
theorem cut_units (j : ℕ) (ε : ℝ) (i l : Fin (n j)) :
    frac (k j) (n j) ^ 2 * cut ε (H.C j i l) ^ 2 = cut (ε * frac (k j) (n j)) (X j i l) ^ 2 := by
  have h0 := H.q_pos j
  rw [H.C_apply, cut_inv_mul h0]; field_simp

theorem sq_units (j : ℕ) (i l : Fin (n j)) : frac (k j) (n j) ^ 2 * H.C j i l ^ 2 = X j i l ^ 2 := by
  have h0 := H.q_pos j
  rw [H.C_apply]; field_simp

theorem ent_lim {ε : ℝ} (hε : 0 < ε) : Tendsto (fun j => frac (k j) (n j) ^ 2 *
    (∑ i, ∑ l, cut ε (H.C j i l) ^ 2) / k j) atTop (𝓝 0) := by
  refine (H.conds.ent ε hε).congr fun j => ?_
  simp only [mul_sum, H.cut_units]

/-- **The entries up to the level `T j` add nothing to the entry sum.** -/
theorem low_lim : Tendsto (fun j => frac (k j) (n j) ^ 2 *
    (∑ i, ∑ l, |low (T j) (H.C j) i l| ^ p) / k j) atTop (𝓝 0) := by
  have hp := H.two_lt
  have ht : 0 < t := by linarith [H.one_le]
  obtain ⟨M, hM, HM⟩ := H.conds.bdd H.samp
  refine tendsto_zero_of_le (fun j => by positivity) fun ε hε => ?_
  obtain ⟨δ, hδ, hδ'⟩ := exists_small_rpow (a := p - 2) (δ := ε / (M + 1)) (by linarith) (by positivity)
  refine ⟨fun j => ε + t ^ (p - 2) * (frac (k j) (n j) ^ 2 * (∑ i, ∑ l, cut δ (H.C j i l) ^ 2) / k j) +
    T j ^ (p - 2) * ((∑ i, ∑ l, cut (t * frac (k j) (n j)) (X j i l) ^ 2) / k j), ε, le_rfl, ?_,
    Eventually.of_forall fun j => ?_⟩
  · simpa using (tendsto_const_nhds.add ((H.ent_lim hδ).const_mul (t ^ (p - 2)))).add H.tail
  have hk := H.k_pos j
  have hq := H.q_pos j
  have hT := H.Tpos j
  have h1 : ∀ i l, |low (T j) (H.C j) i l| ^ p ≤ δ ^ (p - 2) * H.C j i l ^ 2 +
      t ^ (p - 2) * cut δ (H.C j i l) ^ 2 + T j ^ (p - 2) * cut t (H.C j i l) ^ 2 := by
    intro i l
    rw [low, of_apply]
    generalize H.C j i l = x
    split_ifs with h
    · rcases le_or_gt |x| t with h1 | h1
      · have := rpow_split hp hδ h1
        have h2 : 0 ≤ T j ^ (p - 2) * cut t x ^ 2 := by positivity
        linarith
      · have h2 := rpow_split hp ht h
        have h3 : |x| ^ p ≤ T j ^ (p - 2) * cut t x ^ 2 := by
          rw [cut, ite_eq_left h1, ← sq_abs, ← Real.rpow_natCast |x| 2]
          have hx : 0 < |x| := ht.trans h1
          calc |x| ^ p = |x| ^ (p - 2) * |x| ^ ((2 : ℕ) : ℝ) := by
                rw [← Real.rpow_add hx]; congr 1; push_cast; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le h (by linarith)) (by positivity)
        have h4 : 0 ≤ δ ^ (p - 2) * x ^ 2 + t ^ (p - 2) * cut δ x ^ 2 := by positivity
        linarith
    · rw [abs_zero_rpow (by linarith)]; positivity
  have h2 : frac (k j) (n j) ^ 2 * (∑ i, ∑ l, |low (T j) (H.C j) i l| ^ p) ≤
      δ ^ (p - 2) * ∑ i, rowE (X j) i +
        t ^ (p - 2) * (frac (k j) (n j) ^ 2 * ∑ i, ∑ l, cut δ (H.C j i l) ^ 2) +
        T j ^ (p - 2) * ∑ i, ∑ l, cut (t * frac (k j) (n j)) (X j i l) ^ 2 := by
    refine (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun l _ => h1 i l) (sq_nonneg _)).trans
      (le_of_eq ?_)
    simp only [← H.cut_units, rowE, ← H.sq_units, sum_add_distrib, ← mul_sum]
    ring
  rw [div_le_iff₀ hk]
  refine h2.trans ?_
  have h3 := HM j
  rw [div_le_iff₀ hk] at h3
  have h4 : 0 ≤ ∑ i, rowE (X j) i := sum_nonneg fun i _ => rowE_nonneg _ _
  have h5 := mul_le_mul_of_nonneg_right hδ' h4
  have h6 : ε / (M + 1) * ∑ i, rowE (X j) i ≤ ε * k j := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hε hk]
  have h7 : ∀ a b : ℝ, a * (b / k j) * k j = a * b := fun a b => by field_simp
  rw [add_mul, add_mul, h7, h7]
  linarith

/-- **The middle entries add nothing to the `p`-th power of the sample.** -/
theorem mid_lim : Tendsto (fun j => sampleMean (k j) (fun S => Np p (pad S (band t (T j) (H.C j)))) / k j)
    atTop (𝓝 0) := by
  have hp := H.two_lt
  have ht : 0 < t := by linarith [H.one_le]
  have hK := H.K_nonneg
  obtain ⟨A, hA, HA⟩ := restrict_real hp
  set tl : ℕ → ℝ := fun j => (∑ i, ∑ l, cut (t * frac (k j) (n j)) (X j i l) ^ 2) / k j with htl
  have h0 : Tendsto (fun j => A * ((K / t) ^ (p - 2) * tl j + K ^ (p / 2 - 1) * tl j + T j ^ (p - 2) * tl j))
      atTop (𝓝 0) := by
    have h1 := H.conds.ent t ht
    simpa using (((h1.const_mul ((K / t) ^ (p - 2))).add (h1.const_mul (K ^ (p / 2 - 1)))).add H.tail).const_mul A
  refine squeeze_zero (fun j => div_nonneg (sampleMean_nonneg fun S _ =>
    Np_nonneg (pad_symm (band_symm (H.C_symm j)) S) p) (Nat.cast_nonneg _)) (fun j => ?_) h0
  have hk := H.k_pos j
  have hq := H.q_pos j
  have hT := H.Tpos j
  set q := frac (k j) (n j) with hqd
  set M : Matrix (Fin (n j)) (Fin (n j)) ℝ := q • band t (T j) (H.C j) with hM
  have hMs : M.IsSymm := (band_symm (H.C_symm j)).smul _
  have hMC : q⁻¹ • M = band t (T j) (H.C j) := by rw [hM, smul_smul, inv_mul_cancel₀ hq.ne', one_smul]
  have hM1 : ∀ i l, |M i l| ≤ |cut (t * q) (X j i l)| := by
    intro i l
    rw [hM, Matrix.smul_apply, smul_eq_mul, band, of_apply, ← sq_le_sq, ← H.cut_units]
    split_ifs with h
    · rw [cut, ite_eq_left h.1, mul_pow]
    · rw [mul_zero, zero_pow two_ne_zero]; positivity
  have hM2 : ∀ i l, M i l ^ 2 ≤ cut (t * q) (X j i l) ^ 2 := fun i l => sq_le_sq.2 (hM1 i l)
  have hMr : ∀ i, rowE M i ≤ K * q := fun i =>
    (sum_le_sum fun l _ => (hM2 i l).trans (cut_sq_le _ _)).trans (H.rows j i)
  have hsum : ∑ i, rowE M i ≤ tl j * k j := by
    rw [htl, div_mul_cancel₀ _ hk.ne']
    exact sum_le_sum fun i _ => sum_le_sum fun l _ => hM2 i l
  have hop : OpLe M (K / t) := by
    refine opLe_of_rows hMs fun i => ?_
    refine (sum_le_sum fun l _ => (hM1 i l).trans (abs_cut_le (mul_pos ht hq) _)).trans ?_
    rw [← sum_div, div_le_div_iff₀ (mul_pos ht hq) ht]
    have := mul_le_mul_of_nonneg_right (H.rows j i) ht.le
    rw [rowE] at this
    linarith
  have a1 : Np p M ≤ (K / t) ^ (p - 2) * (tl j * k j) := by
    refine (Np_le_op hMs hop two_pos hp.le).trans ?_
    rw [Np_two hMs]
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have a2 : q * ∑ i, (rowE M i / q) ^ (p / 2) ≤ K ^ (p / 2 - 1) * (tl j * k j) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum (by positivity))
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    have h3 := rpow_le_lin (x := rowE M i / q) (M := K) (a := p / 2)
      (div_nonneg (rowE_nonneg _ _) hq.le) ((div_le_iff₀ hq).2 (hMr i)) (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h3 hq.le
    have h5 : q * (K ^ (p / 2 - 1) * (rowE M i / q)) = K ^ (p / 2 - 1) * rowE M i := by field_simp
    linarith
  have a3 : q ^ 2 * ∑ i, ∑ l, |M i l / q| ^ p ≤ T j ^ (p - 2) * (tl j * k j) := by
    rw [htl, div_mul_cancel₀ _ hk.ne', mul_sum, mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun l _ => ?_
    have e1 : M i l / q = band t (T j) (H.C j) i l := by
      rw [hM, Matrix.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hq.ne']
    rw [e1, ← H.cut_units, band, of_apply]
    split_ifs with h
    · have h2 := rpow_split hp ht h.2
      have hx : 0 < |H.C j i l| := ht.trans h.1
      have h3 : |H.C j i l| ^ p ≤ T j ^ (p - 2) * H.C j i l ^ 2 := by
        rw [← sq_abs (H.C j i l), ← Real.rpow_natCast |H.C j i l| 2]
        calc |H.C j i l| ^ p = |H.C j i l| ^ (p - 2) * |H.C j i l| ^ ((2 : ℕ) : ℝ) := by
              rw [← Real.rpow_add hx]; congr 1; push_cast; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx.le h.2 (by linarith)) (by positivity)
      rw [cut, ite_eq_left h.1]
      have := mul_le_mul_of_nonneg_left h3 (sq_nonneg q)
      linarith
    · rw [abs_zero_rpow (by linarith), mul_zero]; positivity
  have h5 := HA (n j) (k j) (H.samp.one_le j) (H.samp.le j) M hMs (fun i => by
    rw [hM, Matrix.smul_apply, band_diag (H.C_diag j), smul_zero])
  rw [← hqd, hMC] at h5
  rw [div_le_iff₀ hk]
  refine h5.trans ?_
  have h6 := mul_le_mul_of_nonneg_left (add_le_add (add_le_add a1 a2) a3) hA
  linarith

/-- The indices with a large sampled entry are a vanishing share of the sample. -/
theorem hub_lim : Tendsto (fun j => sampleMean (k j) (fun S => (#(hub (T j) (H.C j) S) : ℝ)) / k j)
    atTop (𝓝 0) := by
  refine squeeze_zero (fun j => div_nonneg (sampleMean_nonneg fun S _ => Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (fun j => ?_) H.hub_rate_lim
  rw [div_le_iff₀ (H.k_pos j)]
  have h1 : ∀ S : Finset (Fin (n j)), (#(hub (T j) (H.C j) S) : ℝ) = ∑ i, ind (hub (T j) (H.C j) S) i := by
    intro S; simp [ind]
  simp only [h1]
  rw [sampleMean_sum]
  refine (sum_le_sum fun i _ => mean_hub (H.samp.one_le j) (H.samp.le j) (H.Tpos j) (H.C_diag j) (H.C_rows j) i).trans
    (le_of_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← H.samp.frac_mul j]; ring

theorem abs_band_low (j : ℕ) (i l : Fin (n j)) : |band (T j) (U j) (H.C j) i l| ≤ |low (U j) (H.C j) i l| := by
  rw [band, low, of_apply, of_apply]
  by_cases h : |H.C j i l| ≤ U j <;> by_cases h' : T j < |H.C j i l| <;> simp [h, h']

/-- **The entries that do not stand alone are a small share of the entry sum.** -/
theorem lo_niso (m : ℕ) {g : ℕ → ℝ} (hg : ∀ j, frac (k j) (n j) ^ 2 *
    (∑ i, ∑ l, |low (U j) (H.C j) i l| ^ p) ≤ g j) :
    Lo (fun j => sampleMean (k j) (niso m p (T j) (U j) (H.C j))) g := by
  have hp := H.two_lt
  obtain ⟨A, hA, HA⟩ := mean_niso m
  intro ε hε
  have h1 : Tendsto (fun j => A * (2 * K / T j ^ 2)) atTop (𝓝 0) := by
    have := H.hub_rate_lim.const_mul (A * 2)
    rw [mul_zero] at this
    exact this.congr fun j => by ring
  have h2 : Tendsto (fun j => 8 * K / T j ^ 2) atTop (𝓝 0) := by
    have := H.hub_rate_lim.const_mul 8
    rw [mul_zero] at this
    exact this.congr fun j => by ring
  filter_upwards [h1.eventually_le_const hε, h2.eventually_le_const one_pos,
    H.samp.sparse.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 4)] with j j1 j2 j3
  refine (HA (n j) (k j) (H.samp.one_le j) (H.samp.le j) (H.C j) p (T j) (U j) K (by linarith) (H.Tpos j)
    (H.C_diag j) (H.C_rows j) (by linarith) j2).trans ?_
  have h3 : frac (k j) (n j) ^ 2 * ∑ i, ∑ l, |band (T j) (U j) (H.C j) i l| ^ p ≤ g j := by
    refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => sum_le_sum fun l _ => ?_) (sq_nonneg _)) (hg j)
    exact Real.rpow_le_rpow (abs_nonneg _) (H.abs_band_low j i l) (by linarith)
  exact mul_le_mul j1 h3 (by positivity) hε.le

/-- The diagonal of the large spectral part, in the units of the sample. -/
def dgn (j : ℕ) : Matrix (Fin (n j)) (Fin (n j)) ℝ :=
  diagonal fun i => (frac (k j) (n j))⁻¹ * (H.sd j).big i i

theorem abs_big_diag_le (j : ℕ) (i : Fin (n j)) : |(H.sd j).big i i| ≤
    ∑ a : Fin (n j), |cut t ((eigSeq H.conds.symm j).lam a)| * (eigSeq H.conds.symm j).u a i ^ 2 := by
  have h1 : (H.sd j).big i i = ∑ a : Fin (n j), cut t ((eigSeq H.conds.symm j).lam a) *
      (eigSeq H.conds.symm j).u a i ^ 2 := by
    rw [show (H.sd j).big i i = _ from ((eigSeq H.conds.symm j).fnEig (cut t)).eq i i]
    exact sum_congr rfl fun a _ => by rw [sq]; rfl
  rw [h1]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
  rw [abs_mul, abs_of_nonneg (sq_nonneg ((eigSeq H.conds.symm j).u a i))]

/-- The diagonal of the large spectral part adds nothing to the `p`-th power. -/
theorem dgn_lim : Tendsto (fun j => sampleMean (k j) (fun S => Np p (pad S (H.dgn j))) / k j)
    atTop (𝓝 0) := by
  have hp := H.two_lt
  have ht : 0 < t := by linarith [H.one_le]
  have h0 : Tendsto (fun j => t ^ (p - 2) * t * (spectralSum (X j) (fun x => cut t x ^ 2) / k j)) atTop (𝓝 0) := by
    simpa using H.tail_spec_lim.const_mul (t ^ (p - 2) * t)
  have hs : ∀ j, (H.dgn j).IsSymm := fun j => by rw [dgn]; exact Matrix.isSymm_diagonal _
  refine squeeze_zero (fun j => div_nonneg (sampleMean_nonneg fun S _ =>
    Np_nonneg (pad_symm (hs j) S) p) (Nat.cast_nonneg _)) (fun j => ?_) h0
  have hk := H.k_pos j
  have hq := H.q_pos j
  set q := frac (k j) (n j) with hqd
  have h1 : ∀ i : Fin (n j), |q⁻¹ * (H.sd j).big i i| ≤ t := by
    intro i
    rw [abs_mul, abs_of_pos (inv_pos.2 hq), inv_mul_le_iff₀ hq, mul_comm]
    exact (H.abs_big_diag_le j i).trans ((H.sd j).diag i)
  have h2 : ∀ S : Finset (Fin (n j)), Np p (pad S (H.dgn j)) ≤
      t ^ (p - 2) * t * ∑ i : Fin (n j), q⁻¹ * |(H.sd j).big i i| * if i ∈ S then 1 else 0 := by
    intro S
    refine (Np_le_op (pad_symm (hs j) S) (opLe_pad ht.le (opLe_diagonal h1) S) two_pos hp.le).trans ?_
    rw [Np_two (pad_symm (hs j) S), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht.le _)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [dgn, pad_diagonal, sum_diagonal_sq]
    split_ifs with h
    · have h3 := mul_le_mul_of_nonneg_right (h1 i) (abs_nonneg (q⁻¹ * (H.sd j).big i i))
      rw [abs_mul q⁻¹, abs_of_pos (inv_pos.2 hq)] at h3
      rw [mul_one, ← sq_abs, sq, ← hqd, abs_mul q⁻¹, abs_of_pos (inv_pos.2 hq)]
      exact h3
    · simp
  rw [div_le_iff₀ hk, mul_assoc, div_mul_cancel₀ _ hk.ne']
  refine (sampleMean_mono fun S _ => h2 S).trans ?_
  rw [sampleMean_mul_left, sampleMean_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) ((sum_le_sum fun i _ => H.abs_big_diag_le j i).trans
    (le_trans (le_of_eq ?_) (H.tr_le j)))
  · rw [sampleMean_mul_left, mean_ite (H.samp.le j), ← hqd]; field_simp
  · rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    have := (eigSeq H.conds.symm j).orth a a
    rw [ite_eq_left rfl] at this
    rw [← mul_sum]
    simp only [sq, this, mul_one]
    rfl

end Sep

end SemicircleCriterionSparseRandomPrincipalSubmatrices
