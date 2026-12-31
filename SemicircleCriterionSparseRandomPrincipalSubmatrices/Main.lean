/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Necc
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.MomentCrit
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Decomp
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.ProbMain
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Residual
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Coef
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.FrameExp
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.FrameSample
public import SemicircleCriterionSparseRandomPrincipalSubmatrices.RareMain

/-!
# The compared theorems

The fourteen theorems of `Challenge.lean`, with the same statements, proved from the modules imported
here. The first five are for symmetric matrices with zero diagonal, the next eight for erased frames, and
`sparse_restrictions_and_erased_frames` puts the general statements together.
-/

@[expose] public section

noncomputable section

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open MeasureTheory Filter Topology Matrix
open scoped ENNReal BoundedContinuousFunction

/-! ## General symmetric matrices -/

/-- **The semicircle criterion.** The empirical spectral measure of `Y = C[S, S]` converges to `σ_s`
weakly in probability if and only if (R), (E) and (F) hold. -/
theorem semicircle_criterion (n k : ℕ → ℕ) (h : IsSampling n k)
    (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) (hA : IsArray n A s) :
    WeakLimit n k A s ↔ RowCondition n A s ∧ EntryCondition n k A ∧ SpectralCondition n k A :=
  weakLimit_iff h hA

/-- **Convergence of the expected moment.** For a real `p > 2`, the weak limit in probability together
with `E M_p → b_p` is equivalent to `n⁻¹ ∑_i |r_i - s|^(p/2) → 0` and `D_p + H_p → 0`. -/
theorem moment_criterion (n k : ℕ → ℕ) (h : IsSampling n k)
    (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) (hA : IsArray n A s) (p : ℝ) (hp : 2 < p) :
    (WeakLimit n k A s ∧
      Tendsto (fun j => sampleMean (k j) (sampleMoment (k j) (A j) p)) atTop (𝓝 (bulkMoment s p))) ↔
    (Tendsto (fun j => (∑ i, |rowEnergy (A j) i - s| ^ (p / 2)) / n j) atTop (𝓝 0) ∧
      Tendsto (fun j => entryPower (k j) (A j) p + spectralPower (k j) (A j) p) atTop (𝓝 0)) :=
  moment_iff h hA hp

/-- **The moment decomposition.** For a real `p > 2`, under (R), (E), (F) and uniformly bounded row
energies, `E |M_p - b_p - H_p - Z_p(S)| = o(1 + D_p + H_p)`. Nothing is assumed on the size of `D_p` and
`H_p`. -/
theorem moment_decomposition (n k : ℕ → ℕ) (h : IsSampling n k)
    (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) (hA : IsArray n A s)
    (hR : RowCondition n A s) (hE : EntryCondition n k A) (hF : SpectralCondition n k A)
    (hK : RowsBounded n A) (p : ℝ) (hp : 2 < p) :
    Tendsto (fun j => sampleMean (k j) (fun S => |sampleMoment (k j) (A j) p S - bulkMoment s p -
        spectralPower (k j) (A j) p - sampleEntryPower (k j) (A j) p S|) /
      (1 + entryPower (k j) (A j) p + spectralPower (k j) (A j) p)) atTop (𝓝 0) :=
  decomposition h hA hR hE hF hK hp

/-- **The Laplace transform.** For a real `p > 2` and a fixed `t > 0`, under (R), (E), (F) and uniformly
bounded row energies,
`E exp (-t (M_p - b_p)) = exp (-t H_p - q² ∑_{i < l} (1 - exp (-2 t |C_il|^p / k))) + o(1)`. Nothing is
assumed on the size of `D_p` and `H_p`. -/
theorem moment_laplace (n k : ℕ → ℕ) (h : IsSampling n k)
    (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) (hA : IsArray n A s)
    (hR : RowCondition n A s) (hE : EntryCondition n k A) (hF : SpectralCondition n k A)
    (hK : RowsBounded n A) (p : ℝ) (hp : 2 < p) (t : ℝ) (ht : 0 < t) :
    Tendsto (fun j =>
      sampleMean (k j) (fun S => Real.exp (-t * (sampleMoment (k j) (A j) p S - bulkMoment s p))) -
        Real.exp (-t * spectralPower (k j) (A j) p - jumpExponent (k j) (A j) p t)) atTop (𝓝 0) :=
  laplace_iff h hA hR hE hF hK hp ht

/-- **Convergence of the moment in probability.** For a real `p > 2`, under (R), (E), (F) and uniformly
bounded row energies, `M_p → b_p` in probability if and only if `H_p → 0` and
`q² ∑_{i < l} min (1, |C_il|^p / k) → 0`. -/
theorem moment_in_probability (n k : ℕ → ℕ) (h : IsSampling n k)
    (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ) (hA : IsArray n A s)
    (hR : RowCondition n A s) (hE : EntryCondition n k A) (hF : SpectralCondition n k A)
    (hK : RowsBounded n A) (p : ℝ) (hp : 2 < p) :
    ConvergesInProb k (fun j S => sampleMoment (k j) (A j) p S) (bulkMoment s p) ↔
    (Tendsto (fun j => spectralPower (k j) (A j) p) atTop (𝓝 0) ∧
      Tendsto (fun j => truncatedMass (k j) (A j) p) atTop (𝓝 0)) :=
  inProb_iff h hA hR hE hF hK hp

/-! ## Erased frames -/

/-- **Both optima are attained.** Let `E` be a real `n × d` matrix with `Eᵀ E = I`, let `ν` be a white
input law, and let the weights `w_2, …, w_{m+1}` be nonnegative. For `1 ≤ k ≤ n` the shared optimum is
the least value of the shared loss, and for a sample `S` with `|S| = k` the optimum of `S` is the least
value of its loss. The theorem says the same of the formulas `sharedLoss` and `sampleLoss` for all natural
numbers `n`, `d`, `k`, `m` and all sets `S`. The shared formula is a mean over samples for `1 ≤ k ≤ n`. The
formula for a fixed `S` uses the given `k`, and it is the loss of a sample only if `1 ≤ k ≤ n` and
`|S| = k`. For `k = 0` both formulas give `0`, and for `k > n` the shared one gives `0`. -/
theorem optima_attained {n d : ℕ} (k : ℕ) (E : Matrix (Fin n) (Fin d) ℝ) (hE : Eᵀ * E = 1)
    (ν : Measure (Fin d → ℝ)) (hν : IsWhite ν) (m : ℕ) (w : ℕ → ℝ)
    (hw : ∀ i ∈ Finset.Icc 2 (m + 1), 0 ≤ w i) :
    IsLeast (Set.range (sharedLoss k E ν m w)) (sharedOptimum k E ν m w) ∧
    ∀ S, IsLeast (Set.range (sampleLoss k E ν m w S)) (sampleOptimum k E ν m w S) :=
  attained k E hE ν hν m w hw

/-- The infimum `B_m` is a minimum. -/
theorem limitOptimum_attained (α : ℝ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) (m : ℕ) (w : ℕ → ℝ)
    (hw : IsWeight m w) :
    IsLeast (Set.range (limitLoss α m w)) (limitOptimum α m w) :=
  isLeast_of_attained (limit_attained α hα m w hw.nonneg)

/-- **Bounded shared loss.** For frames under (E), `J_q = O(1)` if and only if `D_{2m} = O(1)`. -/
theorem sharedOptimum_bounded_iff (n k d : ℕ → ℕ) (h : IsSampling n k)
    (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ) (hF : IsFrame n d E α)
    (ν : ∀ j, Measure (Fin (d j) → ℝ)) (hν : ∀ j, IsWhite (ν j)) (m : ℕ) (w : ℕ → ℝ)
    (hw : IsWeight m w) (hE : EntryCondition n k fun j => frameArray (E j)) :
    IsBoundedSeq (fun j => sharedOptimum (k j) (E j) (ν j) m w) ↔
    IsBoundedSeq (fun j => entryPower (k j) (frameArray (E j)) (2 * m)) :=
  shared_bounded h hF hE hν hw

/-- **The shared optimum.** For frames under (E) with `D_{2m} = O(1)`,
`J_q = B_m + c (q² / k) ∑_{u ≠ v} L_uv + o(1)`. -/
theorem sharedOptimum_expansion (n k d : ℕ → ℕ) (h : IsSampling n k)
    (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ) (hF : IsFrame n d E α)
    (ν : ∀ j, Measure (Fin (d j) → ℝ)) (hν : ∀ j, IsWhite (ν j)) (m : ℕ) (w : ℕ → ℝ)
    (hw : IsWeight m w) (hE : EntryCondition n k fun j => frameArray (E j))
    (hD : IsBoundedSeq fun j => entryPower (k j) (frameArray (E j)) (2 * m)) :
    Tendsto (fun j => sharedOptimum (k j) (E j) (ν j) m w -
      (limitOptimum α m w + topFactor α m w * meanPairLoss (k j) (E j) α m)) atTop (𝓝 0) :=
  shared_expansion h hF hE hν hw hD

/-- **The optimum of one sample.** For frames under (E) with `D_{2m} = O(1)`,
`J_q(S) = B_m + c k⁻¹ ∑_{u, v ∈ S, u ≠ v} L_uv + o(1)` in probability. -/
theorem sampleOptimum_expansion (n k d : ℕ → ℕ) (h : IsSampling n k)
    (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ) (hF : IsFrame n d E α)
    (ν : ∀ j, Measure (Fin (d j) → ℝ)) (hν : ∀ j, IsWhite (ν j)) (m : ℕ) (w : ℕ → ℝ)
    (hw : IsWeight m w) (hE : EntryCondition n k fun j => frameArray (E j))
    (hD : IsBoundedSeq fun j => entryPower (k j) (frameArray (E j)) (2 * m)) :
    ConvergesInProb k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S -
      (limitOptimum α m w + topFactor α m w * samplePairLoss (k j) (E j) α m S)) 0 :=
  expansion_of_tight h hF hE hν hw (Or.inr (Or.inr (jumps_of_bounded h _ hD)))

/-- **Tightness.** For frames under (E) and `p = 2m`, these three conditions are equivalent: `J_q(S)` is
tight, `Z_p(S)` is tight, and `lim_{t ↓ 0} limsup q² ∑_{i < l} (1 - exp (-2 t |C_il|^p / k)) = 0`. -/
theorem tightness_criterion (n k d : ℕ → ℕ) (h : IsSampling n k)
    (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ) (hF : IsFrame n d E α)
    (ν : ∀ j, Measure (Fin (d j) → ℝ)) (hν : ∀ j, IsWhite (ν j)) (m : ℕ) (w : ℕ → ℝ)
    (hw : IsWeight m w) (hE : EntryCondition n k fun j => frameArray (E j)) :
    (IsTight k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S) ↔
      IsTight k (fun j S => sampleEntryPower (k j) (frameArray (E j)) (2 * m) S)) ∧
    (IsTight k (fun j S => sampleEntryPower (k j) (frameArray (E j)) (2 * m) S) ↔
      SmallJumps n k (fun j => frameArray (E j)) (2 * m)) :=
  tightness h hF hE hν hw

/-- **The optimum of one sample beyond bounded means.** For frames under (E), any one of the three
conditions of `tightness_criterion` gives `J_q(S) = B_m + c k⁻¹ ∑_{u, v ∈ S, u ≠ v} L_uv + o(1)` in
probability. Nothing is assumed on the size of `D_{2m}`. -/
theorem sampleOptimum_expansion_of_tight (n k d : ℕ → ℕ) (h : IsSampling n k)
    (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ) (hF : IsFrame n d E α)
    (ν : ∀ j, Measure (Fin (d j) → ℝ)) (hν : ∀ j, IsWhite (ν j)) (m : ℕ) (w : ℕ → ℝ)
    (hw : IsWeight m w) (hE : EntryCondition n k fun j => frameArray (E j))
    (hT : IsTight k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S) ∨
      IsTight k (fun j S => sampleEntryPower (k j) (frameArray (E j)) (2 * m) S) ∨
      SmallJumps n k (fun j => frameArray (E j)) (2 * m)) :
    ConvergesInProb k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S -
      (limitOptimum α m w + topFactor α m w * samplePairLoss (k j) (E j) α m S)) 0 :=
  expansion_of_tight h hF hE hν hw hT

/-- **A frame family with rare large pairs.** There are frames with `α = 1/2` that satisfy (E), for which
at `m = 3`, with weight `1` on the last exit and `0` on the others, `J_q(S)` tends to `1/4` in probability
while the shared optimum `J_q` tends to infinity. This holds for every choice of white input laws. -/
theorem rare_pairs : ∃ (n k d : ℕ → ℕ) (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ),
    IsSampling n k ∧ IsFrame n d E (1 / 2) ∧ EntryCondition n k (fun j => frameArray (E j)) ∧
    ∀ ν : ∀ j, Measure (Fin (d j) → ℝ), (∀ j, IsWhite (ν j)) →
      ConvergesInProb k (fun j S =>
        sampleOptimum (k j) (E j) (ν j) 3 (fun i => if i = 4 then 1 else 0) S) (1 / 4) ∧
      Tendsto (fun j => sharedOptimum (k j) (E j) (ν j) 3 (fun i => if i = 4 then 1 else 0))
        atTop atTop := ⟨rareSize, fun j => j + 1, rareDim, rareFrame, rare_isSampling, rare_isFrame, rare_entryCondition,
    fun _ hν => ⟨rare_sample hν, rare_infinite hν⟩⟩

/-! ## The complete result -/

/-- **The complete result.** Let `1 ≤ k ≤ n`, `k → ∞` and `q = k / n → 0`. The first part is for symmetric
matrices with zero diagonal and `n⁻¹ tr A² → s > 0`: the semicircle criterion, and for each real `p > 2`
the criterion for the expected moment and, under (R), (E), (F) and uniformly bounded row energies, the
decomposition, the Laplace transform and the criterion in probability. The second part is for frames
under (E): for each pair `k`, `n` of the sequences the shared optimum and the optimum of every sample are
attained (the formula for one sample also at sets `S` with `|S| ≠ k`), the shared optimum is bounded
exactly when `D_{2m}` is, both expansions hold in that case, the three tightness conditions are equivalent,
and any one of them gives the expansion for one sample. -/
theorem sparse_restrictions_and_erased_frames (n k : ℕ → ℕ) (h : IsSampling n k) :
    (∀ (A : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ) (s : ℝ), IsArray n A s →
      (WeakLimit n k A s ↔
        RowCondition n A s ∧ EntryCondition n k A ∧ SpectralCondition n k A) ∧
      ∀ p : ℝ, 2 < p →
        ((WeakLimit n k A s ∧ Tendsto (fun j => sampleMean (k j) (sampleMoment (k j) (A j) p)) atTop
            (𝓝 (bulkMoment s p))) ↔
          (Tendsto (fun j => (∑ i, |rowEnergy (A j) i - s| ^ (p / 2)) / n j) atTop (𝓝 0) ∧
            Tendsto (fun j => entryPower (k j) (A j) p + spectralPower (k j) (A j) p) atTop
              (𝓝 0))) ∧
        (RowCondition n A s → EntryCondition n k A → SpectralCondition n k A → RowsBounded n A →
          Tendsto (fun j => sampleMean (k j) (fun S => |sampleMoment (k j) (A j) p S -
              bulkMoment s p - spectralPower (k j) (A j) p - sampleEntryPower (k j) (A j) p S|) /
            (1 + entryPower (k j) (A j) p + spectralPower (k j) (A j) p)) atTop (𝓝 0) ∧
          (∀ t : ℝ, 0 < t → Tendsto (fun j =>
            sampleMean (k j) (fun S =>
              Real.exp (-t * (sampleMoment (k j) (A j) p S - bulkMoment s p))) -
            Real.exp (-t * spectralPower (k j) (A j) p - jumpExponent (k j) (A j) p t))
              atTop (𝓝 0)) ∧
          (ConvergesInProb k (fun j S => sampleMoment (k j) (A j) p S) (bulkMoment s p) ↔
            (Tendsto (fun j => spectralPower (k j) (A j) p) atTop (𝓝 0) ∧
              Tendsto (fun j => truncatedMass (k j) (A j) p) atTop (𝓝 0))))) ∧
    (∀ (d : ℕ → ℕ) (E : ∀ j, Matrix (Fin (n j)) (Fin (d j)) ℝ) (α : ℝ), IsFrame n d E α →
      ∀ ν : ∀ j, Measure (Fin (d j) → ℝ), (∀ j, IsWhite (ν j)) →
      ∀ (m : ℕ) (w : ℕ → ℝ), IsWeight m w → EntryCondition n k (fun j => frameArray (E j)) →
        (∀ j, IsLeast (Set.range (sharedLoss (k j) (E j) (ν j) m w))
            (sharedOptimum (k j) (E j) (ν j) m w) ∧
          ∀ S, IsLeast (Set.range (sampleLoss (k j) (E j) (ν j) m w S))
            (sampleOptimum (k j) (E j) (ν j) m w S)) ∧
        IsLeast (Set.range (limitLoss α m w)) (limitOptimum α m w) ∧
        (IsBoundedSeq (fun j => sharedOptimum (k j) (E j) (ν j) m w) ↔
          IsBoundedSeq (fun j => entryPower (k j) (frameArray (E j)) (2 * m))) ∧
        (IsBoundedSeq (fun j => entryPower (k j) (frameArray (E j)) (2 * m)) →
          Tendsto (fun j => sharedOptimum (k j) (E j) (ν j) m w -
            (limitOptimum α m w + topFactor α m w * meanPairLoss (k j) (E j) α m)) atTop (𝓝 0) ∧
          ConvergesInProb k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S -
            (limitOptimum α m w + topFactor α m w * samplePairLoss (k j) (E j) α m S)) 0) ∧
        (IsTight k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S) ↔
          IsTight k (fun j S => sampleEntryPower (k j) (frameArray (E j)) (2 * m) S)) ∧
        (IsTight k (fun j S => sampleEntryPower (k j) (frameArray (E j)) (2 * m) S) ↔
          SmallJumps n k (fun j => frameArray (E j)) (2 * m)) ∧
        (IsTight k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S) ∨
          IsTight k (fun j S => sampleEntryPower (k j) (frameArray (E j)) (2 * m) S) ∨
          SmallJumps n k (fun j => frameArray (E j)) (2 * m) →
          ConvergesInProb k (fun j S => sampleOptimum (k j) (E j) (ν j) m w S -
            (limitOptimum α m w + topFactor α m w * samplePairLoss (k j) (E j) α m S)) 0)) := by
  refine ⟨fun A s hA => ⟨semicircle_criterion n k h A s hA, fun p hp => ⟨moment_criterion n k h A s hA p hp,
    fun hR hE hF hK => ⟨moment_decomposition n k h A s hA hR hE hF hK p hp,
      fun t ht => moment_laplace n k h A s hA hR hE hF hK p hp t ht,
      moment_in_probability n k h A s hA hR hE hF hK p hp⟩⟩⟩,
    fun d E α hF ν hν m w hw hE => ⟨fun j => optima_attained (k j) (E j) (hF.orthonormal j) (ν j) (hν j) m w hw.nonneg,
      limitOptimum_attained α hF.mem m w hw, sharedOptimum_bounded_iff n k d h E α hF ν hν m w hw hE,
      fun hD => ⟨sharedOptimum_expansion n k d h E α hF ν hν m w hw hE hD,
        sampleOptimum_expansion n k d h E α hF ν hν m w hw hE hD⟩, ?_, ?_,
      sampleOptimum_expansion_of_tight n k d h E α hF ν hν m w hw hE⟩⟩
  · exact (tightness_criterion n k d h E α hF ν hν m w hw hE).1
  · exact (tightness_criterion n k d h E α hF ν hν m w hw hE).2

end SemicircleCriterionSparseRandomPrincipalSubmatrices
