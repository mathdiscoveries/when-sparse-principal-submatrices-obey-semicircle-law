/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.FrameExp
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.TightPos

/-!
# The optimum of one sample of a frame

When the sampled entry power is tight, the loss of one sample is close to its limit form with probability tending to
one. This gives the expansion of the optimum of one sample and the equivalence of the tightness conditions.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

theorem Likely.of_small {n k : ℕ → ℕ} {P : ∀ j, Finset (Fin (n j)) → Prop}
    (H : ∀ η : ℝ, 0 < η → ∀ᶠ j in atTop, sampleProb (k j) {S | ¬ P j S} ≤ η) : Likely k P := by
  refine tendsto_order.2 ⟨fun x hx => Eventually.of_forall fun j => hx.trans_le (sampleProb_nonneg _), fun x hx => ?_⟩
  exact (H (x / 2) (half_pos hx)).mono fun j h => h.trans_lt (half_lt_self hx)

theorem Likely.small {n k : ℕ → ℕ} {P : ∀ j, Finset (Fin (n j)) → Prop} (H : Likely k P) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ j in atTop, sampleProb (k j) {S | ¬ P j S} ≤ η := H.eventually_le_const hη

theorem topFactor_nonneg {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ} {w : ℕ → ℝ} (hw : IsWeight m w) :
    0 ≤ topFactor α m w := div_nonneg hw.pos.le (pow_nonneg (by linarith [hα.2]) _)

variable {n k d : ℕ → ℕ} {E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ} {α : ℝ} (h : IsSampling n k) (hF : IsFrame n d E α)
  (hE : EntryCondition n k fun j => frameArray (E j))
include h hF hE

theorem frame_seq {p : ℝ} (hp : 2 < p) :
    ∃ K : ℝ, Seq n k (fun j => shrunk (k j) (frameArray (E j))) (α * (1 - α)) K p :=
  seq_of h hF.isArray hF.rowCondition hE (hF.spectralCondition h) hF.rowsBounded hp

/-- A sample whose entry power is at most `L` has no entry above the level. -/
theorem cut_of_ze {p : ℝ} (hp : 0 < p) {L : ℝ} (hL : 0 ≤ L) (j : ℕ) {S : Finset (Fin (n j))}
    (hS : Ze k p (fun j => shrunk (k j) (frameArray (E j))) j S ≤ L) :
    pad S (low (lev k p L j) (fC k E j)) = pad S (fC k E j) := by
  have hk : (0 : ℝ) < k j := by exact_mod_cast h.one_le j
  refine (low_or (k := k) (X := fun j => shrunk (k j) (frameArray (E j))) (fun j => (frameArray_symm (E j)).smul _)
    hp h.one_le hL j S).resolve_right ?_
  rintro ⟨i, hi, l, hl, h1⟩
  refine absurd (h1.trans_le (le_trans (div_le_div_of_nonneg_right ?_ hk.le) hS)) (lt_irrefl _)
  exact (single_le_sum (f := fun l => |((frac (k j) (n j))⁻¹ • shrunk (k j) (frameArray (E j))) i l| ^ p)
    (fun _ _ => by positivity) hl).trans (single_le_sum
      (f := fun i => ∑ l ∈ S, |((frac (k j) (n j))⁻¹ • shrunk (k j) (frameArray (E j))) i l| ^ p)
      (fun _ _ => by positivity) hi)

/-- The weighted top power through the padded sample. -/
theorem top_pad {m : ℕ} (hm : 1 ≤ m) (j : ℕ) (S : Finset (Fin (n j))) : (sD (k j) (E j) S).top m =
    spectralSum (pad S (fC k E j)) (fun y => ((d j : ℝ) / n j + √(frac (k j) (n j)) * y) ^ 2 * y ^ (2 * m)) / k j := by
  have hs : (scaled (k j) (frameArray (E j))).IsSymm := (frameArray_symm (E j)).smul _
  show spectralSum ((scaled (k j) (frameArray (E j))).submatrix _ _) _ / (k j : ℝ) = _
  rw [fC_eq, spectralSum_submatrix hs S (by rw [zero_pow (by omega : 2 * m ≠ 0), mul_zero])]
  rfl

/-- **The weighted top power of one sample under tightness**: it is the limit constant plus the pair loss, and the pair
loss is bounded, up to small probability. -/
theorem top_tight {m : ℕ} (hm : 2 ≤ m) (H : Ti k (Ze k ((2 * m : ℕ) : ℝ) fun j => shrunk (k j) (frameArray (E j))))
    {η : ℝ} (hη : 0 < η) : ∃ M : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, sampleProb (k j) {S | ¬ (|samplePairLoss (k j) (E j) α m S| ≤ M ∧
      |(sD (k j) (E j) S).top m - (α ^ 2 * smom (α * (1 - α)) (2 * m) + samplePairLoss (k j) (E j) α m S)| ≤ δ)} ≤ η := by
  set p : ℝ := ((2 * m : ℕ) : ℝ) with hpd
  have hp : 2 < p := by rw [hpd]; exact_mod_cast (by omega : 2 < 2 * m)
  have hp0 : 0 < p := by linarith
  obtain ⟨K, Q⟩ := frame_seq h hF hE hp
  obtain ⟨Λ, hΛ, h1⟩ := Q.la_bdd (Q.jump_of_tight H)
  obtain ⟨R, h2⟩ := H (η / 2) (half_pos hη)
  set L := max R 1 with hL
  have hL1 : 1 ≤ L := le_max_right _ _
  refine ⟨(α ^ 2 + 1) * L, fun δ hδ => ?_⟩
  have hU : Tendsto (lev k p L) atTop atTop := cutoff_lim (X := fun j => shrunk (k j) (frameArray (E j)))
    (fun j => (frameArray_symm (E j)).smul _) hp0 h (by linarith)
  have hε : 0 < δ * (η / 2) / (1 + 2 * L * Λ) := by positivity
  filter_upwards [h1, h2, top_cut h hF hE hU hm _ hε] with j a1 a2 a3
  have hk : (0 : ℝ) < k j := by exact_mod_cast h.one_le j
  have hq := h.frac_pos j
  set lo := low (lev k p L j) (fC k E j) with hlo
  have a4 : fM k E (lev k p L) p j ≤ 2 * L * Λ * k j := by
    refine (low_mass (k := k) (X := fun j => shrunk (k j) (frameArray (E j))) (fun j => (frameArray_symm (E j)).smul _)
      Q.diag hp0 h.one_le hL1 j).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left a1 (by positivity)) hk.le
  set W : Finset (Fin (n j)) → ℝ := fun S => |spectralSum (pad S lo)
      (fun y => ((d j : ℝ) / n j + √(frac (k j) (n j)) * y) ^ 2 * y ^ (2 * m)) -
        (α ^ 2 * smom (α * (1 - α)) (2 * m) * k j + qP α (frac (k j) (n j)) m (pad S lo))| with hW
  have a5 : sampleProb (k j) {S | ¬ W S ≤ δ * k j} ≤ η / 2 := by
    refine (prob_markov (fun S => abs_nonneg _) (by positivity)).trans ?_
    rw [inv_mul_le_iff₀ (by positivity)]
    refine a3.trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (k j : ℝ) + fM k E (lev k p L) p j ≤ (1 + 2 * L * Λ) * k j := by linarith
    calc δ * (η / 2) * (k j + fM k E (lev k p L) p j) ≤ δ * (η / 2) * ((1 + 2 * L * Λ) * k j) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  refine (prob_or (B := {S | R < Ze k p (fun j => shrunk (k j) (frameArray (E j))) j S}) (C := {S | ¬ W S ≤ δ * k j})
    fun S hS hbad => ?_).trans ((add_le_add a2 a5).trans (by linarith))
  by_contra hcon
  rw [not_or] at hcon
  have b1 : Ze k p (fun j => shrunk (k j) (frameArray (E j))) j S ≤ L := (not_lt.1 hcon.1).trans (le_max_left _ _)
  have b2 : W S ≤ δ * k j := not_not.1 hcon.2
  have b3 : pad S lo = pad S (fC k E j) := cut_of_ze h hF hE hp0 (by linarith) j b1
  refine hbad ⟨?_, ?_⟩
  · have b4 := samplePair_bounds (α := α) hq (hF.orthonormal j) (hF.diag j) (by omega : 1 ≤ m) S
    rw [abs_of_nonneg b4.1]
    refine b4.2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [ze_eq (k := k) (fun j => frameArray (E j))]; exact b1
  · rw [top_pad h hF hE (by omega : 1 ≤ m), samplePairLoss_eq hq (hF.diag j) (by omega : 1 ≤ m), ← fC_eq]
    rw [hW] at b2
    dsimp only at b2
    rw [b3] at b2
    refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) b2) hk
    have e : ∀ x : ℝ, |x| * (k j : ℝ) = |x * k j| := fun x => by rw [abs_mul, abs_of_pos hk]
    rw [e]
    congr 1
    field_simp

variable {ν : ∀ j, Measure (Fin (d j) → ℝ)} (hν : ∀ j, IsWhite (ν j)) {m : ℕ} {w : ℕ → ℝ} (hw : IsWeight m w)
include hν hw

/-- **The expansion for one sample under tightness of the entry power.** -/
theorem sample_expansion (H : Ti k (Ze k ((2 * m : ℕ) : ℝ) fun j => shrunk (k j) (frameArray (E j)))) :
    ConvergesInProb k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S -
      (limitOptimum α m w + topFactor α m w * samplePairLoss (k j) (E j) α m S)) 0 := by
  have hm := hw.two_le
  refine convergesInProb_iff.2 fun ε hε => Likely.of_small fun η hη => ?_
  obtain ⟨M, hM⟩ := top_tight h hF hE hm H (half_pos hη)
  obtain ⟨δ, hδ, h1⟩ := near_opt hF.mem (by omega : 1 ≤ m) hw.nonneg hw.pos M hε
  filter_upwards [hM δ hδ, (sample_near h hF hE hδ).small (half_pos hη), k_le_d h hF] with j a1 a2 a3
  refine (prob_or fun S hS hbad => ?_).trans ((add_le_add a1 a2).trans (by linarith))
  by_contra hcon
  rw [not_or] at hcon
  have b1 := not_not.1 hcon.1
  refine hbad ?_
  rw [sub_zero, sampleOptimum_eq (hF.orthonormal j) (h.one_le j) a3 (hF.lt j) (hν j) hS]
  exact h1 _ (not_not.1 hcon.2) _ b1.1 b1.2

/-- **Tightness of the optimum and tightness of the entry power are equivalent.** -/
theorem tight_opt : Ti k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S) ↔
    Ti k (Ze k ((2 * m : ℕ) : ℝ) fun j => shrunk (k j) (frameArray (E j))) := by
  have hm := hw.two_le
  have hα0 := hF.mem.1
  have hp0 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  constructor
  · intro H
    refine tight_of_po h hF hE (by exact_mod_cast (by omega : 2 < 2 * m)) fun η hη => ?_
    obtain ⟨R, hR⟩ := H (η / 2) (half_pos hη)
    obtain ⟨δ, M, hδ, h1⟩ := near_top hF.mem (by omega : 1 ≤ m) hw.nonneg hw.pos R
    refine ⟨|M| / (α / 2) ^ 2, ?_⟩
    filter_upwards [hR, (sample_near h hF hE hδ).small (half_pos hη), k_le_d h hF,
      hF.ratio.eventually_const_le (half_lt_self hα0)] with j a1 a2 a3 a4
    refine (prob_or fun S hS hbad => ?_).trans ((add_le_add a1 a2).trans (by linarith))
    by_contra hcon
    rw [not_or] at hcon
    have b1 : (sD (k j) (E j) S).Near α δ := not_not.1 hcon.2
    have b2 := h1 _ b1 (by
      rw [← sampleOptimum_eq (hF.orthonormal j) (h.one_le j) a3 (hF.lt j) (hν j) hS]; exact not_lt.1 hcon.1)
    have b3 : (α / 2) ^ 2 * Po k E ((2 * m : ℕ) : ℝ) j S ≤ (sD (k j) (E j) S).top m := by
      have c1 : Po k E ((2 * m : ℕ) : ℝ) j S = (sD (k j) (E j) S).N (pp ((2 * m : ℕ) : ℝ)) := by
        show _ = spectralSum ((scaled (k j) (frameArray (E j))).submatrix _ _) _ / (k j : ℝ)
        have hs : (scaled (k j) (frameArray (E j))).IsSymm := (frameArray_symm (E j)).smul _
        rw [spectralSum_submatrix hs S (pp_zero hp0), Po, fC_eq]
      rw [c1, ← b1.ok.mul]
      refine b1.ok.mono _ _ fun y y0 y1 => ?_
      rcases le_total 0 y with hy | hy
      · rw [pp_of_nonneg _ hy, even_abs]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ 2) (by positivity)
        exact a4.trans (le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) hy))
      · rw [pp_of_nonpos hp0 hy, mul_zero, pow_mul]; positivity
    have hbad' : |M| / (α / 2) ^ 2 < Po k E ((2 * m : ℕ) : ℝ) j S := hbad
    rw [div_lt_iff₀ (by positivity)] at hbad'
    linarith [le_abs_self M]
  · intro H η hη
    have h1 := (convergesInProb_iff.1 (sample_expansion h hF hE hν hw H) 1 one_pos).small (half_pos hη)
    obtain ⟨R, hR⟩ := H (η / 2) (half_pos hη)
    have hc := topFactor_nonneg hF.mem hw
    refine ⟨1 + limitOptimum α m w + topFactor α m w * ((α ^ 2 + 1) * R), ?_⟩
    filter_upwards [h1, hR] with j a1 a2
    refine (prob_or fun S hS hbad => ?_).trans ((add_le_add a1 a2).trans (by linarith))
    by_contra hcon
    rw [not_or] at hcon
    have b1 := (le_abs_self _).trans (not_not.1 hcon.1)
    have b2 : Ze k ((2 * m : ℕ) : ℝ) (fun j => shrunk (k j) (frameArray (E j))) j S ≤ R := not_lt.1 hcon.2
    have b4 := (samplePair_bounds (α := α) (h.frac_pos j) (hF.orthonormal j) (hF.diag j) (by omega : 1 ≤ m) S).2
    rw [ze_eq (k := k) (fun j => frameArray (E j))] at b4
    have b5 := mul_le_mul_of_nonneg_left (b4.trans (mul_le_mul_of_nonneg_left b2 (by positivity))) hc
    have hbad' : 1 + limitOptimum α m w + topFactor α m w * ((α ^ 2 + 1) * R) < sampleOptimum (k j) (E j) (ν j) m w S := hbad
    linarith

/-! ## The statements with upper limits -/

omit hν in
theorem tight_jumps : Ti k (Ze k ((2 * m : ℕ) : ℝ) fun j => shrunk (k j) (frameArray (E j))) ↔
    SmallJumps n k (fun j => frameArray (E j)) (2 * m) := by
  have hm := hw.two_le
  obtain ⟨K, Q⟩ := frame_seq h hF hE (p := ((2 * m : ℕ) : ℝ)) (by exact_mod_cast (by omega : 2 < 2 * m))
  rw [smallJumps_iff, two_cast]
  have e : ∀ r j, jumpExponent (k j) (frameArray (E j)) ((2 * m : ℕ) : ℝ) r =
      Je k ((2 * m : ℕ) : ℝ) (fun j => shrunk (k j) (frameArray (E j))) r j := fun r j => je_eq (fun j => frameArray (E j)) _ r j
  simp only [e]
  exact ⟨Q.jump_of_tight, Q.tight_of_jump⟩

theorem tightness : (IsTight k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S) ↔
      IsTight k (fun j S => sampleEntryPower (k j) (frameArray (E j)) (2 * m) S)) ∧
    (IsTight k (fun j S => sampleEntryPower (k j) (frameArray (E j)) (2 * m) S) ↔
      SmallJumps n k (fun j => frameArray (E j)) (2 * m)) := by
  have e : (fun j S => sampleEntryPower (k j) (frameArray (E j)) (2 * m) S) =
      Ze k ((2 * m : ℕ) : ℝ) fun j => shrunk (k j) (frameArray (E j)) := by
    funext j S; rw [two_cast, ze_eq (k := k) (fun j => frameArray (E j))]
  rw [isTight_iff h, isTight_iff h, e]
  exact ⟨tight_opt h hF hE hν hw, tight_jumps h hF hE hw⟩

theorem expansion_of_tight (hT : IsTight k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S) ∨
      IsTight k (fun j S => sampleEntryPower (k j) (frameArray (E j)) (2 * m) S) ∨
      SmallJumps n k (fun j => frameArray (E j)) (2 * m)) :
    ConvergesInProb k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S -
      (limitOptimum α m w + topFactor α m w * samplePairLoss (k j) (E j) α m S)) 0 := by
  obtain ⟨h1, h2⟩ := tightness h hF hE hν hw
  exact sample_expansion h hF hE hν hw ((tight_jumps h hF hE hw).2 (by tauto))

omit hF hE hν hw in
/-- A bounded entry power gives small jumps. -/
theorem jumps_of_bounded (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) {p : ℝ}
    (hD : IsBoundedSeq fun j => entryPower (k j) (A j) p) : SmallJumps n k A p := by
  obtain ⟨K, hK⟩ := hD
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hK 0)
  refine (smallJumps_iff A p).2 fun η hη => ⟨η / (2 * (K + 1)), by positivity, Eventually.of_forall fun j => ?_⟩
  have h1 : jumpExponent (k j) (A j) p (η / (2 * (K + 1))) ≤ 2 * (η / (2 * (K + 1))) * entryPower (k j) (A j) p := by
    rw [jumpExponent, entryPower]
    have e : 2 * (η / (2 * (K + 1))) * (frac (k j) (n j) ^ 2 / k j * ∑ i, ∑ l, |scaled (k j) (A j) i l| ^ p) =
        frac (k j) (n j) ^ 2 * (2 * (η / (2 * (K + 1))) / k j * ∑ i, ∑ l, |scaled (k j) (A j) i l| ^ p) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    simp only [mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun l _ => ?_
    have h2 : 0 ≤ 2 * (η / (2 * (K + 1))) / k j * |scaled (k j) (A j) i l| ^ p := by positivity
    split_ifs
    · have h3 := Real.add_one_le_exp (-2 * (η / (2 * (K + 1))) * |scaled (k j) (A j) i l| ^ p / k j)
      have h4 : -2 * (η / (2 * (K + 1))) * |scaled (k j) (A j) i l| ^ p / k j =
        -(2 * (η / (2 * (K + 1))) / k j * |scaled (k j) (A j) i l| ^ p) := by ring
      rw [h4] at h3 ⊢
      linarith
    · exact h2
  refine h1.trans ?_
  have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hK j)) (by positivity : 0 ≤ 2 * (η / (2 * (K + 1))))
  refine h2.trans ?_
  have h3 : 2 * (η / (2 * (K + 1))) * K = η * (K / (K + 1)) := by field_simp
  rw [h3]
  exact mul_le_of_le_one_right hη.le ((div_le_one (by linarith)).2 (by linarith))

end SemicircleCriterionSparseRandomPrincipalSubmatrices
