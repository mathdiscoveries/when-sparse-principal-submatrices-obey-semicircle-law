/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.SepMean

/-!
# The decomposition of the moment of a sample

The separation with a cutoff above all entries, in the units of the statement.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

variable {n k : ℕ → ℕ}

theorem rows_shrunk (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hK : RowsBounded n A) :
    ∃ K : ℝ, ∀ j i, rowE (shrunk (k j) (A j)) i ≤ K * frac (k j) (n j) := by
  obtain ⟨K, hK⟩ := hK
  exact ⟨K, fun j i => by
    rw [rowE_shrunk, mul_comm]; exact mul_le_mul_of_nonneg_right (hK j i) (h.frac_pos j).le⟩

theorem decomposition (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ} (hA : IsArray n A s)
    (hR : RowCondition n A s) (hE : EntryCondition n k A) (hF : SpectralCondition n k A)
    (hK : RowsBounded n A) {p : ℝ} (hp : 2 < p) :
    Tendsto (fun j => sampleMean (k j) (fun S => |sampleMoment (k j) (A j) p S - bulkMoment s p -
        spectralPower (k j) (A j) p - sampleEntryPower (k j) (A j) p S|) /
      (1 + entryPower (k j) (A j) p + spectralPower (k j) (A j) p)) atTop (𝓝 0) := by
  have hX : Conds n k (fun j => shrunk (k j) (A j)) s := (conds_iff h hA.symm).2 ⟨hR, hE, hF⟩
  obtain ⟨K, hK⟩ := rows_shrunk h hK
  obtain ⟨t, T, H⟩ := exists_sep h hX (fun j => shrunk_diag (hA.diag j)) hA.pos hK hp
    (topU_lim (k := k) fun j => shrunk (k j) (A j))
  have hs : ∀ j, (shrunk (k j) (A j)).IsSymm := fun j => shrunk_symm (hA.symm j)
  have hC : ∀ j, low (topU (k := k) (fun j => shrunk (k j) (A j)) j) (H.C j) =
    (frac (k j) (n j))⁻¹ • shrunk (k j) (A j) := fun j => low_topU _ j
  have h1 := H.power
  have hG : ∀ j, H.G j = k j * (1 + entryPower (k j) (A j) p + spectralPower (k j) (A j) p) := fun j => by
    have hk := H.k_pos j
    rw [Sep.G, hC, entryPower_eq, spectralPower_eq, HH, DD]
    have e : ∑ i, ∑ l, |((frac (k j) (n j))⁻¹ • shrunk (k j) (A j)) i l| ^ p =
        ∑ i, ∑ l, |shrunk (k j) (A j) i l / frac (k j) (n j)| ^ p :=
      sum_congr rfl fun i _ => sum_congr rfl fun l _ => by
        rw [Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [e]; field_simp; ring
  have hD : ∀ j, 0 < 1 + entryPower (k j) (A j) p + spectralPower (k j) (A j) p := fun j => by
    have h2 : 0 ≤ entryPower (k j) (A j) p := by rw [entryPower_eq]; exact DD_nonneg _ _ _
    have h3 : 0 ≤ spectralPower (k j) (A j) p := by rw [spectralPower_eq]; exact HH_nonneg _ _ (hs j)
    linarith
  refine tendsto_zero_of_le (fun j => div_nonneg (sampleMean_nonneg fun S _ => abs_nonneg _) (hD j).le)
    fun ε hε => ⟨fun _ => ε, ε, le_rfl, tendsto_const_nhds, (h1 ε hε).mono fun j h2 => ?_⟩
  have hk := H.k_pos j
  rw [div_le_iff₀ (hD j)]
  rw [hG, mul_left_comm] at h2
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h2) hk
  rw [← sampleMean_mul_left]
  refine sampleMean_congr fun S _ => ?_
  rw [sampleMoment_eq _ (hA.symm j) (by linarith), spectralPower_eq, HH, sampleEntryPower, scaled_eq, hC]
  rw [← abs_of_pos hk, ← abs_mul, abs_of_pos hk]
  congr 1
  field_simp

end SemicircleCriterionSparseRandomPrincipalSubmatrices
