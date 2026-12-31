/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.LapMain

/-!
# The Laplace transform and the criterion in probability, in the units of the statement
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology

variable {n k : ℕ → ℕ}

theorem seq_of (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ} (hA : IsArray n A s)
    (hR : RowCondition n A s) (hE : EntryCondition n k A) (hF : SpectralCondition n k A)
    (hK : RowsBounded n A) {p : ℝ} (hp : 2 < p) : ∃ K : ℝ, Seq n k (fun j => shrunk (k j) (A j)) s K p :=
  let ⟨K, hK⟩ := rows_shrunk h hK
  ⟨K, h, (conds_iff h hA.symm).2 ⟨hR, hE, hF⟩, fun j => shrunk_diag (hA.diag j), hA.pos, hK, hp⟩

theorem mo_eq {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} (hA : ∀ j, (A j).IsSymm) {p : ℝ} (hp : 0 < p) (j : ℕ)
    (S : Finset (Fin (n j))) : sampleMoment (k j) (A j) p S = Mo k p (fun j => shrunk (k j) (A j)) j S :=
  sampleMoment_eq _ (hA j) hp S

theorem je_eq (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (p r : ℝ) (j : ℕ) :
    jumpExponent (k j) (A j) p r = Je k p (fun j => shrunk (k j) (A j)) r j := by
  rw [jumpExponent, Je, scaled_eq]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  split_ifs
  · congr 2; ring
  · rfl

theorem la_eq (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (p : ℝ) (j : ℕ) :
    truncatedMass (k j) (A j) p = La k p (fun j => shrunk (k j) (A j)) j := by
  rw [truncatedMass, La, scaled_eq, ← sum_upper fun i l => min 1 (|((frac (k j) (n j))⁻¹ • shrunk (k j) (A j)) i l| ^ p / k j)]

theorem ze_eq (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (p : ℝ) (j : ℕ) (S : Finset (Fin (n j))) :
    sampleEntryPower (k j) (A j) p S = Ze k p (fun j => shrunk (k j) (A j)) j S := by
  rw [sampleEntryPower, Ze, scaled_eq]

theorem laplace_iff (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ} (hA : IsArray n A s)
    (hR : RowCondition n A s) (hE : EntryCondition n k A) (hF : SpectralCondition n k A)
    (hK : RowsBounded n A) {p : ℝ} (hp : 2 < p) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun j =>
      sampleMean (k j) (fun S => Real.exp (-t * (sampleMoment (k j) (A j) p S - bulkMoment s p))) -
        Real.exp (-t * spectralPower (k j) (A j) p - jumpExponent (k j) (A j) p t)) atTop (𝓝 0) := by
  obtain ⟨K, Q⟩ := seq_of h hA hR hE hF hK hp
  refine (Q.laplace ht).congr fun j => ?_
  simp only [mo_eq hA.symm (by linarith : 0 < p), je_eq, neg_mul]
  rfl

theorem inProb_iff (h : IsSampling n k) {A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {s : ℝ} (hA : IsArray n A s)
    (hR : RowCondition n A s) (hE : EntryCondition n k A) (hF : SpectralCondition n k A)
    (hK : RowsBounded n A) {p : ℝ} (hp : 2 < p) :
    ConvergesInProb k (fun j S => sampleMoment (k j) (A j) p S) (bulkMoment s p) ↔
    (Tendsto (fun j => spectralPower (k j) (A j) p) atTop (𝓝 0) ∧
      Tendsto (fun j => truncatedMass (k j) (A j) p) atTop (𝓝 0)) := by
  obtain ⟨K, Q⟩ := seq_of h hA hR hE hF hK hp
  simp only [mo_eq hA.symm (by linarith : 0 < p), la_eq]
  exact Q.inProb

end SemicircleCriterionSparseRandomPrincipalSubmatrices
