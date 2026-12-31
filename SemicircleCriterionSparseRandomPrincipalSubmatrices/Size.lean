/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import SemicircleCriterionSparseRandomPrincipalSubmatrices.Bulk

/-!
# The semicircle limit for the uniform subset of fixed size

The sample of size `k` is a uniform subset of a random sample whose size `l` lies slightly above `k`. The
power traces of the two are close, because their entry energies are.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedDecidableInType false

namespace SemicircleCriterionSparseRandomPrincipalSubmatrices

open Matrix Finset Filter Topology MeasureTheory

/-- The relative excess `k^(-1/4)` of the inclusion probability `(1 + k^(-1/4)) q` over `q`. -/
def exc (k : ℕ) : ℝ := (√√(k : ℝ))⁻¹

theorem exc_pos {k : ℕ} (hk : 1 ≤ k) : 0 < exc k := by
  have : (0 : ℝ) < k := by exact_mod_cast hk
  exact inv_pos.2 (Real.sqrt_pos.2 (Real.sqrt_pos.2 this))

theorem exc_sq {k : ℕ} (hk : 1 ≤ k) : exc k ^ 2 * k = √(k : ℝ) := by
  have h : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Real.sqrt_pos.2 h
  have h2 := Real.sq_sqrt h.le
  rw [exc, inv_pow, Real.sq_sqrt h1.le]
  nth_rw 2 [← h2]
  field_simp

theorem exc_lim {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) : Tendsto (fun j => exc (k j)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => √√(k j : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hk))
  exact h1.inv_tendsto_atTop

/-- A size slightly above `k` at which the fixed-size mean is controlled by the mean for independent
selectors. -/
theorem exists_size_above {n k : ℕ} (hk : 16 ≤ k) (hkn : k ≤ n) (hu : (1 + exc k) * frac k n ≤ 1)
    {f : Finset (Fin n) → ℝ} (hf : ∀ S, 0 ≤ f S) :
    ∃ l, k ≤ l ∧ l ≤ n ∧ (l : ℝ) ≤ k + 2 * exc k * k ∧
      sampleMean l f ≤ 2 * bern ((1 + exc k) * frac k n) f := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he := exc_pos hk1
  have hs := exc_sq hk1
  have h4 : (4 : ℝ) ≤ √(k : ℝ) := by
    rw [show (4 : ℝ) = √16 by rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; simp]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hk)
  have hq : 0 < frac k n := div_pos hk0 hn0
  have hun : (1 + exc k) * frac k n * n = k + exc k * k := by rw [frac]; field_simp
  have he1 : exc k ≤ 1 := by
    rw [exc]
    refine inv_le_one_of_one_le₀ ?_
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  obtain ⟨l, hl, hl1, hl2⟩ := exists_size (n := n) (u := (1 + exc k) * frac k n) (w := exc k * k)
    (by positivity) hu (by positivity) (by
      rw [hun, mul_pow, sq (k : ℝ), ← mul_assoc, hs]
      nlinarith) hf
  rw [hun, abs_le] at hl1
  exact ⟨l, by exact_mod_cast (by linarith [hl1.1] : (k : ℝ) ≤ l), hl, by linarith [hl1.2], hl2⟩

theorem incP_two (k n : ℕ) : incP k n 2 = k * ((k : ℝ) - 1) / (n * ((n : ℝ) - 1)) := by
  have h : ∀ m : ℕ, ((m.descFactorial 2 : ℕ) : ℝ) = m * ((m : ℝ) - 1) := by
    intro m
    rw [Nat.descFactorial_succ, Nat.descFactorial_one]
    rcases m with _ | m
    · simp
    · push_cast [Nat.succ_sub_one]; ring
  rw [incP, h, h]

/-- The average over the `k`-subsets of an `l`-set, of a function that is bounded for every one of them. -/
theorem nested_le {n k l : ℕ} (hkl : k ≤ l) (hl : l ≤ n) {f g h : Finset (Fin n) → ℝ}
    (H : ∀ S S', S ⊆ S' → #S = k → #S' = l → f S ≤ g S' + h S) :
    sampleMean k f ≤ sampleMean l g + sampleMean k h := by
  rw [← sub_le_iff_le_add, ← sampleMean_sub, ← sampleMean_nested hkl hl]
  refine sampleMean_mono fun S' hS' => ?_
  rw [div_le_iff₀ (choose_pos' hkl)]
  refine (sum_le_sum fun S hS => ?_).trans_eq (b := ∑ S ∈ S'.powersetCard k, g S') ?_
  · have := mem_powersetCard.1 hS
    linarith [H S S' this.1 this.2 hS']
  · rw [sum_const, card_powersetCard, hS', nsmul_eq_mul, mul_comm]

variable {n k : ℕ → ℕ} {B : ∀ j, Matrix (Fin (n j)) (Fin (n j)) ℝ} {K s : ℝ}

theorem IsRedF.shift (H : IsRedF n k B K s) (N : ℕ) :
    IsRedF (fun j => n (j + N)) (fun j => k (j + N)) (fun j => B (j + N)) K s where
  samp := H.samp.shift N
  symm j := H.symm _
  diag j := H.diag _
  one_le := H.one_le
  op j := H.op _
  ent j := H.ent _
  row j := H.row _
  rowlim := H.rowlim.comp (tendsto_add_atTop_nat N)
  four := H.four.comp (tendsto_add_atTop_nat N)
  spec := H.spec.comp (tendsto_add_atTop_nat N)

theorem exc_le_half {k : ℕ} (hk : 16 ≤ k) : exc k ≤ 1 / 2 := by
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk
  rw [exc, show (1 / 2 : ℝ) = (√√(16 : ℝ))⁻¹ by
    rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; norm_num]
  exact inv_anti₀ (Real.sqrt_pos.2 (Real.sqrt_pos.2 (by norm_num)))
    (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hk16))

/-- The entry energy of a sample. -/
def energy {ι : Type} (B : Matrix ι ι ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, ∑ l ∈ S, B i l ^ 2

/-- One `k`-sample inside one larger sample. -/
theorem size_point {ι : Type} [Fintype ι] [DecidableEq ι] {k e κ : ℝ} (hk0 : 0 < k) (he : 0 < e)
    (he1 : e ≤ 1 / 2) (hκ : κ = (1 + e) * k)
    {B : Matrix ι ι ℝ} (hB : B.IsSymm) (m : ℕ) (c : ℝ) {η : ℝ} (hη : 0 < η) {S S' : Finset ι}
    (hSS : S ⊆ S') :
    |k⁻¹ * (pad S B ^ (m + 2)).trace - c| ≤ (2 * |κ⁻¹ * (pad S' B ^ (m + 2)).trace - c| +
        4 * η * (κ⁻¹ * (pad S' B ^ (2 * m + 2)).trace) + (e * |c| +
        (m + 2) ^ 2 / (2 * η) * (k⁻¹ * energy B S'))) +
      -((m + 2) ^ 2 / (2 * η) * (k⁻¹ * energy B S)) := by
  have h1 := trace_nested hB hSS m hη
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hκ2 : k⁻¹ ≤ 2 * κ⁻¹ := by
    rw [hκ, mul_inv, ← mul_assoc]
    refine le_mul_of_one_le_left (inv_pos.2 hk0).le ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (by linarith)]; linarith
  have hP : 0 ≤ (pad S' B ^ (2 * m + 2)).trace := by
    rw [← spectralSum_pow (pad_symm hB S')]
    exact spectralSum_nonneg (pad_symm hB S') fun x => Even.pow_nonneg ⟨m + 1, by ring⟩ x
  generalize (pad S B ^ (m + 2)).trace = a at h1 ⊢
  generalize (pad S' B ^ (m + 2)).trace = a' at h1 ⊢
  generalize (pad S' B ^ (2 * m + 2)).trace = P at h1 hP ⊢
  change |a' - a| ≤ (m + 2) ^ 2 / (2 * η) * (energy B S' - energy B S) + 2 * η * P at h1
  generalize energy B S' = E' at h1 ⊢
  generalize energy B S = E at h1 ⊢
  have hM0 : (0 : ℝ) ≤ (m + 2) ^ 2 / (2 * η) := by positivity
  generalize ((m : ℝ) + 2) ^ 2 / (2 * η) = M at h1 hM0 ⊢
  have e1 : k⁻¹ * a - c = -(k⁻¹ * (a' - a)) + (1 + e) * (κ⁻¹ * a' - c) + e * c := by
    rw [hκ]; field_simp; ring
  have e2 : |k⁻¹ * a - c| ≤ k⁻¹ * |a' - a| + (1 + e) * |κ⁻¹ * a' - c| + e * |c| := by
    rw [e1]
    refine (abs_add_three _ _ _).trans (le_of_eq ?_)
    rw [abs_neg, abs_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.2 hk0), abs_of_pos he,
      abs_of_pos (by linarith : 0 < 1 + e)]
  have e3 : k⁻¹ * |a' - a| ≤ M * (k⁻¹ * E') - M * (k⁻¹ * E) + 4 * η * (κ⁻¹ * P) := by
    calc _ ≤ k⁻¹ * (M * (E' - E) + 2 * η * P) := mul_le_mul_of_nonneg_left h1 (inv_pos.2 hk0).le
      _ = M * (k⁻¹ * E') - M * (k⁻¹ * E) + 2 * η * (k⁻¹ * P) := by ring
      _ ≤ _ := by
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hκ2 hP) hη.le
        linarith
  have e4 : (1 + e) * |κ⁻¹ * a' - c| ≤ 2 * |κ⁻¹ * a' - c| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

/-- The mean entry energies of two nearby sizes are close. -/
theorem energy_diff {n k l : ℕ} (hk : 16 ≤ k) (hkl : k ≤ l) (hln : l ≤ n)
    (hl : (l : ℝ) ≤ k + 2 * exc k * k)
    {B : Matrix (Fin n) (Fin n) ℝ} (hd : ∀ i, B i i = 0) {K : ℝ}
    (hrow : ∀ i, frac k n * ∑ l, B i l ^ 2 ≤ K) :
    (k : ℝ)⁻¹ * sampleMean l (energy B) - (k : ℝ)⁻¹ * sampleMean k (energy B) ≤ 12 * exc k * K := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hkn' : (k : ℝ) ≤ n := by exact_mod_cast hkl.trans hln
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have he := exc_pos hk1
  have he1 := exc_le_half hk
  have hq : 0 < frac k n := div_pos hk0 hn0
  have hEl : ∀ r ≤ n, sampleMean r (energy B) = incP r n 2 * ∑ i, ∑ l, B i l ^ 2 := fun r hr =>
    sampleMean_sum_pair hr (fun i l => B i l ^ 2) fun i => by rw [hd, zero_pow two_ne_zero]
  have hSg : ∑ i, ∑ l, B i l ^ 2 ≤ n * (K / frac k n) := by
    calc _ ≤ ∑ _i : Fin n, K / frac k n :=
          sum_le_sum fun i _ => by rw [le_div_iff₀ hq, mul_comm]; exact hrow i
      _ = _ := by simp
  have hSg0 : 0 ≤ ∑ i, ∑ l, B i l ^ 2 := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hinc : incP l n 2 - incP k n 2 ≤ 12 * exc k * k ^ 2 / n ^ 2 := by
    rw [incP_two, incP_two, ← sub_div]
    have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
    have a1 : (l : ℝ) * (l - 1) - k * (k - 1) ≤ 6 * exc k * k ^ 2 := by
      have : (l : ℝ) * (l - 1) - k * (k - 1) = (l - k) * (l + k - 1) := by ring
      rw [this]
      calc _ ≤ (2 * exc k * k) * (3 * k) :=
            mul_le_mul (by linarith) (by nlinarith) (by linarith) (by positivity)
        _ = _ := by ring
    rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
    have a2 : (n : ℝ) ^ 2 ≤ 2 * (n * (n - 1)) := by nlinarith
    calc _ ≤ 6 * exc k * k ^ 2 * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right a1 (by positivity)
      _ ≤ 6 * exc k * k ^ 2 * (2 * (n * (n - 1))) := mul_le_mul_of_nonneg_left a2 (by positivity)
      _ = _ := by ring
  rw [hEl l hln, hEl k (hkl.trans hln)]
  calc _ = (k : ℝ)⁻¹ * ((incP l n 2 - incP k n 2) * ∑ i, ∑ l, B i l ^ 2) := by ring
    _ ≤ (k : ℝ)⁻¹ * ((12 * exc k * k ^ 2 / n ^ 2) * (n * (K / frac k n))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hinc hSg hSg0 (by positivity)) (inv_pos.2 hk0).le
    _ = _ := by rw [frac]; field_simp

/-- The comparison of one `k`-sample with the larger samples, for one power. -/
theorem size_step {n k : ℕ} (hk : 16 ≤ k) (hkn : k ≤ n) (hu : (1 + exc k) * frac k n ≤ 1)
    {B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsSymm) (hd : ∀ i, B i i = 0) {K : ℝ}
    (hrow : ∀ i, frac k n * ∑ l, B i l ^ 2 ≤ K) (m : ℕ) (c : ℝ) {η : ℝ} (hη : 0 < η) :
    sampleMean k (fun S => |(k : ℝ)⁻¹ * (pad S B ^ (m + 2)).trace - c|) ≤
      4 * bern ((1 + exc k) * frac k n)
        (fun S => |((1 + exc k) * frac k n * n)⁻¹ * (pad S B ^ (m + 2)).trace - c|) +
      8 * η * bern ((1 + exc k) * frac k n)
        (fun S => ((1 + exc k) * frac k n * n)⁻¹ * (pad S B ^ (2 * m + 2)).trace) +
      exc k * |c| + (m + 2) ^ 2 / (2 * η) * (12 * exc k * K) := by
  have hk1 : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have he := exc_pos hk1
  have he1 := exc_le_half hk
  have hun : (1 + exc k) * frac k n * n = (1 + exc k) * k := by rw [frac]; field_simp
  have hκ : 0 < (1 + exc k) * frac k n * n := by rw [hun]; positivity
  generalize (1 + exc k) * frac k n * n = κ at hun hκ ⊢
  have hG0 : ∀ S : Finset (Fin n), 0 ≤ 2 * |κ⁻¹ * (pad S B ^ (m + 2)).trace - c| +
      4 * η * (κ⁻¹ * (pad S B ^ (2 * m + 2)).trace) := fun S => add_nonneg (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (inv_pos.2 hκ).le (by
      rw [← spectralSum_pow (pad_symm hB S)]
      exact spectralSum_nonneg (pad_symm hB S) fun x =>
        Even.pow_nonneg ⟨m + 1, by ring⟩ x)))
  obtain ⟨l, hkl, hln, hl, hmean⟩ := exists_size_above hk hkn hu hG0
  have h2 := nested_le hkl hln fun S S' hSS _ _ => size_point hk0 he he1 hun hB m c hη hSS
  have e8 := energy_diff hk hkl hln hl hd hrow
  have hM0 : (0 : ℝ) ≤ (m + 2) ^ 2 / (2 * η) := by positivity
  generalize ((m : ℝ) + 2) ^ 2 / (2 * η) = M at h2 hM0 ⊢
  have e9 := mul_le_mul_of_nonneg_left e8 hM0
  rw [bern_add, bern_mul_left, bern_mul_left] at hmean
  have e5 : ∀ g : Finset (Fin n) → ℝ, sampleMean l (fun S' => g S' + (exc k * |c| +
      M * ((k : ℝ)⁻¹ * energy B S'))) =
      sampleMean l g + (exc k * |c| + M * ((k : ℝ)⁻¹ * sampleMean l (energy B))) := fun g => by
    rw [sampleMean_add l g fun S' => exc k * |c| + M * ((k : ℝ)⁻¹ * energy B S'),
      sampleMean_add l (fun _ => exc k * |c|) fun S' => M * ((k : ℝ)⁻¹ * energy B S'),
      sampleMean_const hln,
      sampleMean_mul_left l M fun S' => (k : ℝ)⁻¹ * energy B S', sampleMean_mul_left]
  have e6 : sampleMean k (fun S : Finset (Fin n) => -(M * ((k : ℝ)⁻¹ * energy B S))) =
      -(M * ((k : ℝ)⁻¹ * sampleMean k (energy B))) := by
    have : (fun S : Finset (Fin n) => -(M * ((k : ℝ)⁻¹ * energy B S))) =
        fun S => (-(M * (k : ℝ)⁻¹)) * energy B S := by ext S; ring
    rw [this, sampleMean_mul_left]; ring
  rw [e5, e6] at h2
  linarith

/-- **The traces of the powers for the fixed sample size.** -/
theorem IsRedF.trace_lim (H : IsRedF n k B K s) (hs : 0 < s) (h : ℕ) :
    Tendsto (fun j => sampleMean (k j) fun S =>
      |(k j : ℝ)⁻¹ * (pad S (B j) ^ (h + 1)).trace - smom s (h + 1)|) atTop (𝓝 0) := by
  rcases h with _ | m
  · have h1 : smom s 1 = 0 := by simpa using smom_odd hs 0
    refine tendsto_const_nhds.congr fun j => ?_
    have : ∀ S : Finset (Fin (n j)), |(k j : ℝ)⁻¹ * (pad S (B j) ^ (0 + 1)).trace - smom s (0 + 1)| = 0 := by
      intro S
      rw [zero_add, h1, pow_one, Matrix.trace, sum_eq_zero fun i _ => ?_]
      · simp
      · rw [diag_apply, pad_apply]; split <;> simp [H.diag]
    simp only [this, sampleMean_const (H.samp.le j)]
  have hN : ∀ᶠ j in atTop, 16 ≤ k j ∧ frac (k j) (n j) ≤ 1 / 4 :=
    (H.samp.size.eventually_ge_atTop 16).and (H.samp.sparse.eventually_le_const (by norm_num))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hN
  rw [← tendsto_add_atTop_iff_nat N]
  have H' := H.shift N
  have hN' : ∀ j, 16 ≤ k (j + N) ∧ frac (k (j + N)) (n (j + N)) ≤ 1 / 4 := fun j => hN _ (by omega)
  have he := exc_lim H'.samp.size
  have he1 : ∀ j, exc (k (j + N)) ≤ 1 := fun j => by
    rw [exc]
    refine inv_le_one_of_one_le₀ ?_
    rw [show (1 : ℝ) = √√1 by simp]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by exact_mod_cast H'.samp.one_le j))
  have he0 : ∀ j, 0 < exc (k (j + N)) := fun j => exc_pos (H'.samp.one_le j)
  have hle : ∀ j, (1 + exc (k (j + N))) * frac (k (j + N)) (n (j + N)) ≤ 1 / 2 := fun j => by
    have := H'.samp.frac_pos j
    nlinarith [hN' j, he1 j]
  have R := H'.toRed (t := fun j => 1 + exc (k (j + N))) (fun j => by linarith [he0 j])
    (fun j => by linarith [he1 j]) (by simpa using he.const_add 1) hle
  have hκ : Tendsto (fun j => (1 + exc (k (j + N))) * frac (k (j + N)) (n (j + N)) * n (j + N)) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) (tendsto_natCast_atTop_atTop.comp H'.samp.size)
    rw [mul_assoc, H'.samp.frac_mul j]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith [he0 j])
  have L := bern_trace_lim R hs hκ (m + 1)
  obtain ⟨C, hC0, hC⟩ := bern_trace_bound R m
  refine tendsto_zero_of_le (fun j => sampleMean_nonneg fun S _ => abs_nonneg _) fun ε hε => ?_
  set η : ℝ := ε / (8 * (C + 1)) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨fun j => 4 * bern ((1 + exc (k (j + N))) * frac (k (j + N)) (n (j + N))) (fun S =>
      |((1 + exc (k (j + N))) * frac (k (j + N)) (n (j + N)) * n (j + N))⁻¹ *
        (pad S (B (j + N)) ^ (m + 1 + 1)).trace - smom s (m + 1 + 1)|) + 8 * η * C +
      exc (k (j + N)) * |smom s (m + 1 + 1)| + (m + 2) ^ 2 / (2 * η) * (12 * exc (k (j + N)) * K),
    8 * η * C, ?_, ?_, Eventually.of_forall fun j => ?_⟩
  · rw [hη]
    have : 8 * (ε / (8 * (C + 1))) * C = ε * (C / (C + 1)) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right hε.le ((div_le_one (by linarith)).2 (by linarith))
  · have := (((L.const_mul 4).add_const (8 * η * C)).add (he.mul_const |smom s (m + 1 + 1)|)).add
      (((he.const_mul 12).mul_const K).const_mul ((m + 2 : ℝ) ^ 2 / (2 * η)))
    simpa using this
  · refine (size_step (hN' j).1 (H'.samp.le j) (by linarith [hle j]) (H'.symm j) (H'.diag j)
      (H'.row j) m (smom s (m + 1 + 1)) hη0).trans ?_
    have := mul_le_mul_of_nonneg_left (hC j) (by positivity : 0 ≤ 8 * η)
    linarith

/-- **Continuous functions of polynomial growth.** -/
theorem IsRedF.fun_lim (H : IsRedF n k B K s) (hs : 0 < s) {f : ℝ → ℝ} (hf : Continuous f) {A : ℝ}
    {D : ℕ} (hA : ∀ x, |f x| ≤ A * (1 + |x| ^ D)) :
    Tendsto (fun j => sampleMean (k j) fun S =>
      |spectralSum ((B j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val) f / k j -
        ∫ x, f x ∂semicircle s|) atTop (𝓝 0) := by
  have hsub : ∀ j (S : Finset (Fin (n j))),
      ((B j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val).IsSymm := fun j S => by
    ext a b; exact (H.symm j).apply _ _
  have hpow : ∀ i : ℕ, Tendsto (fun j => sampleMean (k j) fun S =>
      |spectralSum ((B j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val) (fun x => x ^ i) / k j -
        smom s i|) atTop (𝓝 0) := by
    intro i
    rcases i with _ | i
    · refine tendsto_const_nhds.congr fun j => ?_
      have hk0 : (k j : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.1 (H.samp.one_le j))
      rw [sampleMean_congr (g := fun _ => 0) fun S hS => ?_, sampleMean_const (H.samp.le j)]
      simp only [pow_zero]
      rw [spectralSum_const (hsub j S), Fintype.card_coe, hS, smom_zero hs, mul_one, div_self hk0, sub_self,
        abs_zero]
    · refine (H.trace_lim hs i).congr fun j => ?_
      refine sampleMean_congr fun S _ => ?_
      rw [spectralSum_submatrix (H.symm j) S (by simp), spectralSum_pow (pad_symm (H.symm j) S),
        div_eq_inv_mul]
  refine tendsto_zero_of_le (fun j => sampleMean_nonneg fun S _ => abs_nonneg _) fun ε hε => ?_
  obtain ⟨P, l, δ, hl, hδ, hδs, hP⟩ := exists_poly_near hs hf hA (show 0 < ε / 4 by linarith)
  have hPc : Continuous fun x => P.eval x := P.continuous
  have hint : |∫ x, P.eval x ∂semicircle s - ∫ x, f x ∂semicircle s| ≤ ε / 4 + δ * smom s (2 * l) := by
    rw [← semi_sub hs hPc hf]
    have e1 : ∫ x, (ε / 4 + δ * x ^ (2 * l)) ∂semicircle s = ε / 4 + δ * smom s (2 * l) := by
      rw [semi_add hs continuous_const (by fun_prop), semi_const hs, integral_const_mul]; rfl
    rw [← e1, abs_le]
    constructor
    · have e2 : -∫ x, (ε / 4 + δ * x ^ (2 * l)) ∂semicircle s =
          ∫ x, -(ε / 4 + δ * x ^ (2 * l)) ∂semicircle s := (integral_neg _).symm
      rw [e2]
      exact semi_mono hs (by fun_prop) (hPc.sub hf) fun x _ => by
        have := (abs_le.1 (hP x)).2; linarith
    · exact semi_mono hs (hPc.sub hf) (by fun_prop) fun x _ => by
        have := (abs_le.1 (hP x)).1; linarith
  refine ⟨fun j => ε / 4 + δ * (sampleMean (k j) (fun S =>
      |spectralSum ((B j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val) (fun x => x ^ (2 * l)) /
        k j - smom s (2 * l)|) + smom s (2 * l)) + ∑ i ∈ range (P.natDegree + 1), |P.coeff i| *
        sampleMean (k j) (fun S =>
      |spectralSum ((B j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val) (fun x => x ^ i) / k j -
        smom s i|) + (ε / 4 + δ * smom s (2 * l)),
    ε / 4 + δ * (0 + smom s (2 * l)) + ∑ i ∈ range (P.natDegree + 1), |P.coeff i| * 0 +
      (ε / 4 + δ * smom s (2 * l)), ?_, ?_, Eventually.of_forall fun j => ?_⟩
  · simp only [mul_zero, sum_const_zero]; linarith
  · exact ((((hpow (2 * l)).add_const _).const_mul δ).const_add _ |>.add
      (tendsto_finsetSum _ fun i _ => (hpow i).const_mul _)).add_const _
  have hk0 : (0 : ℝ) < k j := by exact_mod_cast H.samp.one_le j
  refine (sampleMean_mono (g := fun S => ε / 4 + δ * (|spectralSum ((B j).submatrix
      (Subtype.val : S → Fin (n j)) Subtype.val) (fun x => x ^ (2 * l)) /
        k j - smom s (2 * l)| + smom s (2 * l)) + ∑ i ∈ range (P.natDegree + 1), |P.coeff i| *
      |spectralSum ((B j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val) (fun x => x ^ i) / k j -
        smom s i| + (ε / 4 + δ * smom s (2 * l))) fun S hS => ?_).trans_eq ?_
  swap
  · simp only [sampleMean_add, sampleMean_mul_left, sampleMean_sum, sampleMean_const (H.samp.le j)]
  set M := (B j).submatrix (Subtype.val : S → Fin (n j)) Subtype.val
  have hM : M.IsSymm := hsub j S
  have a1 : |spectralSum M f / k j - spectralSum M (fun x => P.eval x) / k j| ≤
      ε / 4 + δ * (spectralSum M (fun x => x ^ (2 * l)) / k j) := by
    rw [← sub_div, ← spectralSum_fsub, abs_div, abs_of_pos hk0, div_le_iff₀ hk0]
    have b1 : spectralSum M (fun x => ε / 4 + δ * x ^ (2 * l)) =
        (ε / 4 + δ * (spectralSum M (fun x => x ^ (2 * l)) / k j)) * k j := by
      rw [spectralSum_fadd M (fun _ => ε / 4) fun x => δ * x ^ (2 * l), spectralSum_const hM,
        spectralSum_fmul, Fintype.card_coe, hS]
      field_simp
    rw [← b1, abs_le]
    constructor
    · have b2 : -spectralSum M (fun x => ε / 4 + δ * x ^ (2 * l)) =
          spectralSum M (fun x => -1 * (ε / 4 + δ * x ^ (2 * l))) := by rw [spectralSum_fmul]; ring
      rw [b2]
      exact spectralSum_mono hM fun x => by have := (abs_le.1 (hP x)).1; linarith
    · exact spectralSum_mono hM fun x => (abs_le.1 (hP x)).2
  have a2 : |spectralSum M (fun x => P.eval x) / k j - ∫ x, P.eval x ∂semicircle s| ≤
      ∑ i ∈ range (P.natDegree + 1), |P.coeff i| * |spectralSum M (fun x => x ^ i) / k j - smom s i| := by
    have b1 : ∀ N : ℕ, spectralSum M (fun x => ∑ i ∈ range N, P.coeff i * x ^ i) =
        ∑ i ∈ range N, P.coeff i * spectralSum M (fun x => x ^ i) := by
      intro N
      induction N with
      | zero => simp [spectralSum_const hM]
      | succ N ih =>
        simp only [sum_range_succ]
        rw [spectralSum_fadd M (fun x => ∑ i ∈ range N, P.coeff i * x ^ i) fun x => P.coeff N * x ^ N, ih,
          spectralSum_fmul]
    rw [semi_poly hs]
    simp only [Polynomial.eval_eq_sum_range]
    rw [b1, sum_div, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => le_of_eq ?_)
    rw [← abs_mul]; congr 1; ring
  have a3 := le_abs_self (spectralSum M (fun x => x ^ (2 * l)) / k j - smom s (2 * l))
  have a4 := abs_sub_le (spectralSum M f / k j) (spectralSum M (fun x => P.eval x) / k j)
    (∫ x, f x ∂semicircle s)
  have a5 := abs_sub_le (spectralSum M (fun x => P.eval x) / k j) (∫ x, P.eval x ∂semicircle s)
    (∫ x, f x ∂semicircle s)
  have a6 := mul_le_mul_of_nonneg_left a3 hδ
  linarith

end SemicircleCriterionSparseRandomPrincipalSubmatrices
