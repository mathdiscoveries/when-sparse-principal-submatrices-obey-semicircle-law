/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.FrameMain
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Tight

/-!
# The one-sided top power controls the entries

An entry of the sampled matrix is bounded by its largest eigenvalue. Let `p > 2`, and cut from the full matrix the
entries above a growing level. For a sample of the cut matrix, the sum of the `p`-th powers of the positive eigenvalues
is a bulk term plus the sum of the pair terms `two (pp p) x` over the sampled entries `x`. The mean error is small
beside `k` plus `q²` times the sum of `|x|^p` over all entries `x` of the cut matrix. Each pair term is exactly
`|x|^p / 2`. So tightness of the power of the positive eigenvalues gives tightness of the entry power.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

/-- A unit vector on two indices whose quadratic form is the absolute value of the entry. -/
theorem exists_pair_vec {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hd : ∀ i, M i i = 0)
    {i l : ι} (hil : i ≠ l) : ∃ v : ι → ℝ, v ⬝ᵥ v = 1 ∧ quad M v = |M i l| := by
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, c ^ 2 = 1 ∧ c * M i l = |M i l| := by
    rcases le_total 0 (M i l) with h | h
    · exact ⟨1, one_pow 2, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  set v : ι → ℝ := fun a => (√2)⁻¹ * ((if a = i then 1 else 0) + c * if a = l then 1 else 0) with hv
  have h2 : (√2)⁻¹ * (√2)⁻¹ = (1 : ℝ) / 2 := by rw [← mul_inv, Real.mul_self_sqrt zero_le_two, one_div]
  have hdot : ∀ x : ι → ℝ, x ⬝ᵥ v = (√2)⁻¹ * (x i + c * x l) := fun x => by
    simp only [dotProduct, hv, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    ring
  have hvi : v i = (√2)⁻¹ := by simp [hv, hil]
  have hvl : v l = (√2)⁻¹ * c := by simp [hv, Ne.symm hil]
  refine ⟨v, ?_, ?_⟩
  · rw [hdot, hvi, hvl]; linear_combination (1 + c ^ 2) * h2 + 1 / 2 * hc1
  · rw [quad_eq_dot, dotProduct_comm, hdot, mulVec, mulVec, hdot, hdot, hd, hd, hM.apply i l]
    linear_combination (2 * c * M i l) * h2 + hc2

/-- A large entry gives a large positive eigenvalue. -/
theorem entry_le_pp {ι : Type} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} (hM : M.IsSymm) (hd : ∀ i, M i i = 0)
    {p : ℝ} (hp : 1 ≤ p) (i l : ι) : |M i l| ^ p ≤ spectralSum M (pp p) := by
  have hp0 : 0 < p := by linarith
  by_cases hil : i = l
  · subst hil; rw [hd, abs_zero_rpow hp0]; exact spectralSum_nonneg hM (pp_nonneg p)
  obtain ⟨v, hvv, hq⟩ := exists_pair_vec hM hd hil
  have hco : IsContr fun _ : Fin 1 => v := by
    refine ⟨fun _ => hvv.le, fun x => ?_⟩
    rw [Fin.sum_univ_one]
    have h3 : 0 ≤ (x - (x ⬝ᵥ v) • v) ⬝ᵥ (x - (x ⬝ᵥ v) • v) := sum_nonneg fun _ _ => mul_self_nonneg _
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, hvv, dotProduct_comm v x] at h3
    simp only [smul_eq_mul] at h3
    nlinarith
  have h4 := sum_quad_le hM (pp_convex hp) (pp_zero hp0) (pp_nonneg p) hco
  rwa [Fin.sum_univ_one, hq, pp_of_nonneg p (abs_nonneg _), abs_abs] at h4

variable {n k d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ} {α : ℝ} (h : IsSampling n k) (hF : IsFrame n d E α)
  (hE : EntryCondition n k fun j => frameArray (E j))

/-- The normalized power of the positive eigenvalues of a sample. -/
def Po (k : ℕ → ℕ) (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (p : ℝ) (j : ℕ) (S : Finset (Fin (n j))) : ℝ :=
  spectralSum (pad S (fC k E j)) (pp p) / k j

theorem fC_symm (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (j : ℕ) : (fC k E j).IsSymm :=
  ((frameArray_symm (E j)).smul _).smul _

/-- The level of the cut. -/
def lev (k : ℕ → ℕ) (p L : ℝ) (j : ℕ) : ℝ := (L * k j) ^ (1 / p)

include hF in
theorem fC_diag (j : ℕ) (i : Fin (n j)) : fC k E j i i = 0 := by
  rw [fC_eq, scaled, Matrix.smul_apply, hF.isArray.diag, smul_zero]

include h hF in
/-- A sample whose positive power is at most `L` has no entry above the level. -/
theorem cut_of_po {p : ℝ} (hp : 1 ≤ p) {L : ℝ} (hL : 0 ≤ L) (j : ℕ) {S : Finset (Fin (n j))} (hS : Po k E p j S ≤ L) :
    pad S (low (lev k p L j) (fC k E j)) = pad S (fC k E j) := by
  have hk : (0 : ℝ) < k j := by exact_mod_cast h.one_le j
  refine (low_or (k := k) (X := fun j => shrunk (k j) (frameArray (E j))) (fun j => (frameArray_symm (E j)).smul _)
    (by linarith : 0 < p) h.one_le hL j S).resolve_right ?_
  rintro ⟨i, hi, l, hl, h1⟩
  have h2 := entry_le_pp (pad_symm (fC_symm (k := k) E j) S) (fun i => by rw [pad_apply, fC_diag hF, ite_self]) hp i l
  rw [pad_of_mem _ hi hl] at h2
  have h3 : |fC k E j i l| ^ p / k j ≤ Po k E p j S := div_le_div_of_nonneg_right h2 hk.le
  exact absurd (h1.trans_le (h3.trans hS)) (lt_irrefl _)

theorem half_le_exp {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have h2 := Real.add_one_le_exp x
  have h3 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-x)
  have h5 : Real.exp (-x) * (x + 1) ≤ 1 := by nlinarith
  nlinarith

/-- The exponent of the Laplace transform at a rate that is inverse to the mass of the kept entries. -/
theorem mass_exponent (hF : IsFrame n d E α) {s K t p L : ℝ} {T : ℕ → ℝ}
    (H : Sep n k (fun j => shrunk (k j) (frameArray (E j))) s K t p T (lev k p L)) (hL : 0 < L) {j : ℕ} {v r : ℝ}
    (hv : 32 * L < v) (hrv : r = 16 / v) (hfM : fM k E (lev k p L) p j = v * k j) :
    8 ≤ frac (k j) (n j) ^ 2 * ∑ i, ∑ l, if i < l then 1 - Real.exp (-H.cost r j i l) else 0 := by
  have hp0 : 0 < p := by linarith [H.two_lt]
  have hk := H.k_pos j
  have hV0 : 0 < v := by linarith
  have hr : 0 < r := by rw [hrv]; positivity
  set lo := low (lev k p L j) (fC k E j) with hlo
  have c1 : ∀ i l : Fin (n j), r / k j * |lo i l| ^ p ≤ 1 - Real.exp (-H.cost (r) j i l) := fun i l => by
    have c0 := H.cost_nonneg (hr) j i l
    by_cases c2 : |fC k E j i l| ≤ lev k p L j
    · have c3 : lo i l = fC k E j i l := by rw [hlo, low, of_apply, ite_eq_left c2]
      have c4 : |fC k E j i l| ^ p ≤ L * k j := by
        have := Real.rpow_le_rpow (abs_nonneg _) c2 hp0.le
        rwa [lev, ← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ hp0.ne', Real.rpow_one] at this
      have c5 : H.cost (r) j i l = 2 * (r / k j * |fC k E j i l| ^ p) := by rw [Sep.cost]; show 2 * r * |fC k E j i l| ^ p / k j = _; ring
      have c6 : r / k j * |fC k E j i l| ^ p ≤ r * L := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hk, mul_assoc]; exact mul_le_mul_of_nonneg_left c4 (hr).le
      have c7 : r * L ≤ 1 / 2 := by
        rw [hrv, div_mul_eq_mul_div, div_le_div_iff₀ hV0 two_pos]; linarith
      have c8 := half_le_exp c0 (by rw [c5]; linarith)
      rw [c3]; rw [c5] at c8 ⊢; linarith
    · have c3 : lo i l = 0 := by rw [hlo, low, of_apply, ite_eq_right c2]
      rw [c3, abs_zero_rpow hp0, mul_zero]
      linarith [Real.exp_le_one_iff.2 (by linarith : -H.cost (r) j i l ≤ 0)]
  have hls : lo.IsSymm := low_symm (fC_symm (k := k) E j)
  have c2 : ∑ i, ∑ l, |lo i l| ^ p = 2 * ∑ e ∈ upper (n j), |lo e.1 e.2| ^ p :=
    sum_symm_upper (f := fun i l => |lo i l| ^ p) (fun i l => by rw [hls.apply])
      fun i => by rw [hlo, low, of_apply, fC_diag hF, ite_self, abs_zero_rpow hp0]
  rw [← sum_upper fun i l => 1 - Real.exp (-H.cost (r) j i l)]
  have c3 : frac (k j) (n j) ^ 2 * ∑ e ∈ upper (n j), r / k j * |lo e.1 e.2| ^ p = 8 := by
    rw [← mul_sum]
    have c4 : frac (k j) (n j) ^ 2 * (2 * ∑ e ∈ upper (n j), |lo e.1 e.2| ^ p) = v * k j := by rw [← c2, ← hfM, fM]
    rw [hrv]; field_simp; linarith
  rw [← c3]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun e _ => c1 _ _) (sq_nonneg _)

/-- A small Laplace transform makes small values rare. -/
theorem laplace_low {n k : ℕ} {Z : Finset (Fin n) → ℝ} {r v : ℝ} (hr : 0 < r) (hv : r * v ≤ 4)
    (hZ : sampleMean k (fun S => Real.exp (-(r * Z S))) ≤ 2 * Real.exp (-8)) : sampleProb k {S | Z S ≤ v} ≤ 1 / 8 := by
  classical
  have c1 : sampleMean k (fun S => Real.exp (-4) * Set.indicator {S | Z S ≤ v} 1 S) ≤
      sampleMean k fun S => Real.exp (-(r * Z S)) := sampleMean_mono fun S _ => by
    simp only [Set.indicator_apply, Pi.one_apply, Set.mem_ofPred_eq]
    split_ifs with c2
    · rw [mul_one]
      exact Real.exp_le_exp.2 (neg_le_neg ((mul_le_mul_of_nonneg_left c2 hr.le).trans hv))
    · rw [mul_zero]; exact (Real.exp_pos _).le
  rw [sampleMean_mul_left] at c1
  change Real.exp (-4) * sampleProb k _ ≤ _ at c1
  have c3 : Real.exp (-8) = Real.exp (-4) * Real.exp (-4) := by rw [← Real.exp_add]; norm_num
  have c4 := Real.exp_pos (-4)
  have c5 : Real.exp (-4) ≤ 1 / 16 := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have c6 : Real.exp 4 = Real.exp 1 ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
    have c7 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    rw [c6]; calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ zero_le_two c7 4
  have c6 : Real.exp (-4) * sampleProb k {S | Z S ≤ v} ≤ Real.exp (-4) * (2 * Real.exp (-4)) := by linarith
  linarith [le_of_mul_le_mul_left c6 c4]

/-- One sample outside three rare events bounds the mass of the kept entries. -/
theorem mass_contra (h : IsSampling n k) (hF : IsFrame n d E α) {p L c v : ℝ} {j : ℕ} (hp : 1 ≤ p) (hL : 0 ≤ L)
    (hc : 0 ≤ c) (hv : 0 < v) (a1 : sampleProb (k j) {S | L < Po k E p j S} ≤ 1 / 8)
    (a2 : sampleProb (k j) {S | (∑ i ∈ S, ∑ l ∈ S, |fC k E j i l| ^ p) / k j ≤ v / 4} ≤ 1 / 8)
    (a3 : sampleMean (k j) (fun S => |spectralSum (pad S (low (lev k p L j) (fC k E j))) (pp p) - c * k j -
      ∑ i, ∑ l, two (pp p) (pad S (low (lev k p L j) (fC k E j)) i l)|) ≤ v / 128 * k j) : v ≤ 16 * L := by
  have hp0 : 0 < p := by linarith
  have hk : (0 : ℝ) < k j := by exact_mod_cast h.one_le j
  set lo := low (lev k p L j) (fC k E j) with hlo
  have hvk : 0 < v / 16 * k j := by positivity
  have b3 : sampleProb (k j) {S | ¬ |spectralSum (pad S lo) (pp p) - c * k j - ∑ i, ∑ l, two (pp p) (pad S lo i l)| ≤
      v / 16 * k j} ≤ 1 / 8 := by
    refine (prob_markov (fun S => abs_nonneg _) hvk).trans ?_
    rw [inv_mul_le_iff₀ hvk]
    linarith
  obtain ⟨S, hS, hbad⟩ := exists_good (h.le j) (A := {S | L < Po k E p j S} ∪
      ({S | (∑ i ∈ S, ∑ l ∈ S, |fC k E j i l| ^ p) / k j ≤ v / 4} ∪
      {S | ¬ |spectralSum (pad S lo) (pp p) - c * k j - ∑ i, ∑ l, two (pp p) (pad S lo i l)| ≤ v / 16 * k j})) (by
    refine (prob_or fun S _ h => h).trans_lt ?_
    refine (add_le_add_right (prob_or fun S _ h => h) _).trans_lt ?_
    linarith)
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_not, not_le] at hbad
  obtain ⟨d1, d2, d3⟩ := hbad
  have d4 : pad S lo = pad S (fC k E j) := cut_of_po h hF hp hL j d1
  have d5 : ∑ i, ∑ l, two (pp p) (pad S (fC k E j) i l) = (∑ i ∈ S, ∑ l ∈ S, |fC k E j i l| ^ p) / 2 := by
    rw [← sum_pad_entry S _ hp0]
    simp only [two_pp hp0, sum_div]
  rw [d4, d5] at d3
  have d6 : spectralSum (pad S (fC k E j)) (pp p) = Po k E p j S * k j := (div_mul_cancel₀ _ hk.ne').symm
  rw [d6] at d3
  rw [lt_div_iff₀ hk] at d2
  have d7 := (abs_le.1 d3).1
  have d8 : 0 ≤ c * k j := mul_nonneg hc hk.le
  have d9 : v / 16 * k j ≤ L * k j := by
    have := mul_le_mul_of_nonneg_right d1 hk.le
    linarith
  have := le_of_mul_le_mul_right d9 hk
  linarith

/-- The bound on the mass at one large size. -/
theorem mass_step (h : IsSampling n k) (hF : IsFrame n d E α) {s K t p L c v r : ℝ} {T : ℕ → ℝ}
    (H : Sep n k (fun j => shrunk (k j) (frameArray (E j))) s K t p T (lev k p L)) (hL : 1 ≤ L) (hc : 0 ≤ c) {j : ℕ}
    (hv : v = fM k E (lev k p L) p j / k j) (hr : r = 16 / max v (32 * L))
    (a1 : sampleProb (k j) {S | L < Po k E p j S} ≤ 1 / 8)
    (a2 : sampleMean (k j) (fun S => Real.exp (-(r * ((∑ i ∈ S, ∑ l ∈ S, |H.C j i l| ^ p) / k j)))) -
      Real.exp (-(frac (k j) (n j) ^ 2 * ∑ i, ∑ l, if i < l then 1 - Real.exp (-H.cost r j i l) else 0)) < Real.exp (-8))
    (a3 : sampleMean (k j) (fun S => |spectralSum (pad S (low (lev k p L j) (fC k E j))) (pp p) - c * k j -
      ∑ i, ∑ l, two (pp p) (pad S (low (lev k p L j) (fC k E j)) i l)|) ≤
        1 / 256 * (k j + fM k E (lev k p L) p j)) : v ≤ 32 * L := by
  have hp := H.two_lt
  by_contra hcon
  rw [not_le] at hcon
  have hk := H.k_pos j
  have hV0 : 0 < v := by linarith
  have hrv : r = 16 / v := by rw [hr, max_eq_left hcon.le]
  have hr0 : 0 < r := by rw [hrv]; positivity
  have hfM : fM k E (lev k p L) p j = v * k j := by rw [hv, div_mul_cancel₀ _ hk.ne']
  have b1 := Real.exp_le_exp.2 (neg_le_neg (mass_exponent hF H (by linarith) hcon hrv hfM))
  have b2 : sampleProb (k j) {S | (∑ i ∈ S, ∑ l ∈ S, |fC k E j i l| ^ p) / k j ≤ v / 4} ≤ 1 / 8 :=
    laplace_low hr0 (le_of_eq (by rw [hrv]; field_simp; norm_num)) (n := n j)
      ((sub_lt_iff_lt_add.1 a2).le.trans (by linarith))
  have b3 : 1 / 256 * ((k j : ℝ) + fM k E (lev k p L) p j) ≤ v / 128 * k j := by
    have c1 : (k j : ℝ) ≤ v * k j := le_mul_of_one_le_left hk.le (by linarith)
    rw [hfM]; linarith
  linarith [mass_contra h hF (by linarith : 1 ≤ p) (by linarith) hc hV0 a1 b2 (a3.trans b3)]

include h hF hE

/-- **The mass of the entries below a level is bounded**, if the positive power stays below the level with probability
at least `7 / 8`. -/
theorem mass_bdd {p : ℝ} (hp : 2 < p) {L : ℝ} (hL : 1 ≤ L)
    (hP : ∀ᶠ j in atTop, sampleProb (k j) {S | L < Po k E p j S} ≤ 1 / 8) :
    ∀ᶠ j in atTop, fM k E (lev k p L) p j / k j ≤ 32 * L := by
  classical
  have hp0 : 0 < p := by linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ∀ j, ρ j = 16 / max (fM k E (lev k p L) p j / k j) (32 * L) := ⟨_, fun _ => rfl⟩
  have hmax : ∀ j, 32 * L ≤ max (fM k E (lev k p L) p j / k j) (32 * L) := fun j => le_max_right _ _
  have hρ0 : ∀ j, 0 < ρ j := fun j => by rw [hρ]; exact div_pos (by norm_num) (by linarith [hmax j])
  have hρ1 : ∀ j, ρ j ≤ 1 := fun j => by
    rw [hρ, div_le_one (by linarith [hmax j])]; linarith [hmax j]
  have hU : Tendsto (lev k p L) atTop atTop := cutoff_lim (X := fun j => shrunk (k j) (frameArray (E j)))
    (fun j => (frameArray_symm (E j)).smul _) hp0 h (by linarith)
  obtain ⟨K, t, T, H⟩ := frame_sep h hF hE hp hU
  have h1 := H.entry_lim_seq hρ0 hρ1
  have h2 := frame_sum h hF hE hp hU (pert_pp (by linarith : 1 ≤ p)) (pp_zero hp0) (pp_cont hp0.le) zero_le_one
    (fun x => by rw [one_mul, abs_of_nonneg (pp_nonneg p x)]; exact pp_le hp0 x) (1 / 256) (by norm_num)
  have hc : 0 ≤ ∫ x, pp p x ∂semicircle (α * (1 - α)) := integral_nonneg (pp_nonneg p)
  filter_upwards [hP, h1.eventually_lt_const (Real.exp_pos (-8)), h2] with j a1 a2 a3
  exact mass_step h hF H (by linarith) hc rfl (hρ j) a1 a2 a3

/-- **Tightness of the positive power gives tightness of the entry power.** -/
theorem tight_of_po {p : ℝ} (hp : 2 < p) (H : Ti k (Po k E p)) :
    Ti k (Ze k p fun j => shrunk (k j) (frameArray (E j))) := by
  have hp0 : 0 < p := by linarith
  intro η hη
  obtain ⟨R0, hR0⟩ := H (min (η / 2) (1 / 8)) (by positivity)
  set L := max R0 1 with hLd
  have hL : 1 ≤ L := le_max_right _ _
  have h1 : ∀ᶠ j in atTop, sampleProb (k j) {S | L < Po k E p j S} ≤ min (η / 2) (1 / 8) :=
    hR0.mono fun j h1 => (prob_mono (B := {S | R0 < Po k E p j S}) fun S _ (h2 : L < _) =>
      show R0 < _ from (le_max_left _ _).trans_lt h2).trans h1
  refine ⟨64 * L / η, ?_⟩
  filter_upwards [h1, mass_bdd h hF hE hp hL (h1.mono fun j h2 => h2.trans (min_le_right _ _))] with j a1 a2
  have hk : (0 : ℝ) < k j := by exact_mod_cast h.one_le j
  set lo := low (lev k p L j) (fC k E j) with hlo
  have a3 : sampleMean (k j) (fun S => (∑ i, ∑ l, |pad S lo i l| ^ p) / k j) ≤ 32 * L := by
    rw [sampleMean_div]
    refine (div_le_div_of_nonneg_right (mean_pad_sum (h.one_le j) (h.le j) (fun i => ?_) hp0) hk.le).trans a2
    rw [hlo, low, of_apply, fC_diag hF, ite_self]
  have a4 := prob_markov (k := k j) (W := fun S => (∑ i, ∑ l, |pad S lo i l| ^ p) / k j) (fun S => by positivity)
    (by positivity : 0 < 64 * L / η)
  have a5 : (64 * L / η)⁻¹ * sampleMean (k j) (fun S => (∑ i, ∑ l, |pad S lo i l| ^ p) / k j) ≤ η / 2 := by
    rw [inv_mul_le_iff₀ (by positivity)]
    refine a3.trans (le_of_eq ?_)
    field_simp; norm_num
  refine (prob_or (B := {S | L < Po k E p j S}) (C := {S | ¬ (∑ i, ∑ l, |pad S lo i l| ^ p) / k j ≤ 64 * L / η})
    fun S _ h2 => ?_).trans (by linarith [min_le_left (η / 2) (1 / 8)])
  rcases lt_or_ge L (Po k E p j S) with h3 | h3
  · exact Or.inl h3
  · refine Or.inr (not_le.2 ?_)
    have h4 : pad S lo = pad S (fC k E j) := cut_of_po h hF (by linarith : 1 ≤ p) (by linarith) j h3
    rw [h4, sum_pad_entry S _ hp0]
    exact h2

end SemicircleCriterionSparseRandomPrincipalSubmatrices
