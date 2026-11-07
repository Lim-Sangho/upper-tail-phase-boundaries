import UpperTailPhaseBoundaries.Stars.Support.StarGraph
import UpperTailPhaseBoundaries.LocalBoundary.Defs

/-!
# The bipodal graphon of `eq:large-star-graphon`

`largeStarGraphon ε u₁₁ u₁₂ u₂₂` is the bipodal graphon with block `A = [0,ε]`, value `u₁₁` on
`A×A`, `u₁₂` across and `u₂₂` on `B×B`, `B = [0,1] ∖ A` (the values are clamped to `[0,1]`, which
does not change them when they lie in `[0,1]`).  For `ε, u₁₁, u₁₂, u₂₂ ∈ [0,1]` this file
computes

* `largeStarGraphon_edgeDensity` — `e(W) = u₁₁ε² + 2u₁₂ε(1-ε) + u₂₂(1-ε)²`;
* `largeStarGraphon_Ip` — `I_r(W) = J_r(u₁₁)ε² + 2J_r(u₁₂)ε(1-ε) + J_r(u₂₂)(1-ε)²`;
* `largeStarGraphon_tDensity` — `t(K_{1,k},W) = ε d_A^k + (1-ε) d_B^k` with the two degree values
  `d_A = εu₁₁ + (1-ε)u₁₂` and `d_B = εu₁₂ + (1-ε)u₂₂`.
-/

namespace UpperTailPhaseBoundaries.Stars

open UpperTailPhaseBoundaries MeasureTheory

/-- The bipodal graphon with block `[0,ε]` and levels `u₁₁` (inside), `u₁₂` (across) and `u₂₂`
(outside), `eq:large-star-graphon`. -/
noncomputable def largeStarGraphon (ε u11 u12 u22 : ℝ) : Graphon :=
  bipodalGraphon (Set.Icc 0 ε) measurableSet_Icc (clamp01 u11) (clamp01 u12) (clamp01 u22)
    (clamp01_mem u11) (clamp01_mem u12) (clamp01_mem u22)

/-- The complement of the block `[0,ε]` has measure `1 - ε`. -/
theorem largeStar_unitμ_compl_toReal {ε : ℝ} (hε : ε ∈ Set.Icc (0:ℝ) 1) :
    (unitμ (Set.Icc 0 ε)ᶜ).toReal = 1 - ε := by
  rw [prob_compl_eq_one_sub measurableSet_Icc,
    ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
    unitμ_Icc_toReal hε.1 hε.2]

/-- `e(W) = u₁₁ε² + 2u₁₂ε(1-ε) + u₂₂(1-ε)²`. -/
theorem largeStarGraphon_edgeDensity {ε u11 u12 u22 : ℝ} (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (h11 : u11 ∈ Set.Icc (0:ℝ) 1) (h12 : u12 ∈ Set.Icc (0:ℝ) 1) (h22 : u22 ∈ Set.Icc (0:ℝ) 1) :
    (largeStarGraphon ε u11 u12 u22).edgeDensity
      = u11 * ε ^ 2 + u12 * (2 * ε * (1 - ε)) + u22 * (1 - ε) ^ 2 := by
  rw [largeStarGraphon, bipodalGraphon_edgeDensity, unitμ_Icc_toReal hε.1 hε.2,
    clamp01_of_mem h11, clamp01_of_mem h12, clamp01_of_mem h22]

/-- `I_r(W) = J_r(u₁₁)ε² + 2J_r(u₁₂)ε(1-ε) + J_r(u₂₂)(1-ε)²`. -/
theorem largeStarGraphon_Ip {ε u11 u12 u22 r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (h11 : u11 ∈ Set.Icc (0:ℝ) 1) (h12 : u12 ∈ Set.Icc (0:ℝ) 1) (h22 : u22 ∈ Set.Icc (0:ℝ) 1) :
    (largeStarGraphon ε u11 u12 u22).Ip r
      = Jp r u11 * ε ^ 2 + Jp r u12 * (2 * ε * (1 - ε)) + Jp r u22 * (1 - ε) ^ 2 := by
  have hJ : ∀ t ∈ Set.Icc (0:ℝ) 1,
      Jp r t = -shannonH t - t * Real.log r - (1 - t) * Real.log (1 - r) := fun t ht => by
    rw [Jp_eq_entIntegrand hr0 hr1 ht.1 ht.2, entIntegrand_eq_neg_shannonH]
  rw [Graphon.Ip_eq_entropy _ hr0 hr1, largeStarGraphon_edgeDensity hε h11 h12 h22,
    largeStarGraphon, bipodalGraphon_entropy, unitμ_Icc_toReal hε.1 hε.2, clamp01_of_mem h11,
    clamp01_of_mem h12, clamp01_of_mem h22, Real.log_div (by linarith) (by linarith),
    hJ u11 h11, hJ u12 h12, hJ u22 h22]
  ring

/-- The degree function of `W` is `d_A = εu₁₁ + (1-ε)u₁₂` on `[0,ε]` and
`d_B = εu₁₂ + (1-ε)u₂₂` off `[0,ε]`. -/
theorem largeStarGraphon_degree {ε u11 u12 u22 : ℝ} (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (h11 : u11 ∈ Set.Icc (0:ℝ) 1) (h12 : u12 ∈ Set.Icc (0:ℝ) 1) (h22 : u22 ∈ Set.Icc (0:ℝ) 1)
    (x : ℝ) :
    (largeStarGraphon ε u11 u12 u22).degree x
      = (Set.Icc 0 ε).indicator (fun _ => ε * u11 + (1 - ε) * u12) x
        + (Set.Icc 0 ε)ᶜ.indicator (fun _ => ε * u12 + (1 - ε) * u22) x := by
  classical
  have hA : MeasurableSet (Set.Icc (0:ℝ) ε) := measurableSet_Icc
  have hint : ∀ c d : ℝ, ∫ y, ((Set.Icc 0 ε).indicator (fun _ => c) y
      + (Set.Icc 0 ε)ᶜ.indicator (fun _ => d) y) ∂unitμ = ε * c + (1 - ε) * d := by
    intro c d
    rw [integral_add ((integrable_const c).indicator hA) ((integrable_const d).indicator hA.compl),
      integral_indicator_const _ hA, integral_indicator_const _ hA.compl, smul_eq_mul,
      smul_eq_mul, measureReal_def, measureReal_def, unitμ_Icc_toReal hε.1 hε.2,
      largeStar_unitμ_compl_toReal hε]
  unfold Graphon.degree
  by_cases hx : x ∈ Set.Icc 0 ε
  · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero,
      ← hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show bipodalValue (Set.Icc 0 ε) (clamp01 u11) (clamp01 u12) (clamp01 u22) (x, y) = _
    unfold bipodalValue
    rw [clamp01_of_mem h11, clamp01_of_mem h12, clamp01_of_mem h22]
    by_cases hy : y ∈ Set.Icc 0 ε
    · simp [hx, hy]
    · simp [hx, hy]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ (Set.Icc 0 ε)ᶜ from hx),
      zero_add, ← hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show bipodalValue (Set.Icc 0 ε) (clamp01 u11) (clamp01 u12) (clamp01 u22) (x, y) = _
    unfold bipodalValue
    rw [clamp01_of_mem h11, clamp01_of_mem h12, clamp01_of_mem h22]
    by_cases hy : y ∈ Set.Icc 0 ε
    · simp [hx, hy]
    · simp [hx, hy]

/-- `t(K_{1,k},W) = ε d_A^k + (1-ε) d_B^k`. -/
theorem largeStarGraphon_tDensity {k : ℕ}
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj]
    {ε u11 u12 u22 : ℝ} (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (h11 : u11 ∈ Set.Icc (0:ℝ) 1) (h12 : u12 ∈ Set.Icc (0:ℝ) 1) (h22 : u22 ∈ Set.Icc (0:ℝ) 1) :
    (largeStarGraphon ε u11 u12 u22).tDensity (completeBipartiteGraph (Fin 1) (Fin k))
      = ε * (ε * u11 + (1 - ε) * u12) ^ k + (1 - ε) * (ε * u12 + (1 - ε) * u22) ^ k := by
  classical
  have hA : MeasurableSet (Set.Icc (0:ℝ) ε) := measurableSet_Icc
  rw [tDensity_star]
  have hpt : ∀ x, (largeStarGraphon ε u11 u12 u22).degree x ^ k
      = (Set.Icc 0 ε).indicator (fun _ => (ε * u11 + (1 - ε) * u12) ^ k) x
        + (Set.Icc 0 ε)ᶜ.indicator (fun _ => (ε * u12 + (1 - ε) * u22) ^ k) x := by
    intro x
    rw [largeStarGraphon_degree hε h11 h12 h22]
    by_cases hx : x ∈ Set.Icc 0 ε
    · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx),
        Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx), add_zero,
        add_zero]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ (Set.Icc 0 ε)ᶜ from hx),
        Set.indicator_of_notMem hx, Set.indicator_of_mem (show x ∈ (Set.Icc 0 ε)ᶜ from hx),
        zero_add, zero_add]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_add ((integrable_const _).indicator hA) ((integrable_const _).indicator hA.compl),
    integral_indicator_const _ hA, integral_indicator_const _ hA.compl, smul_eq_mul,
    smul_eq_mul, measureReal_def, measureReal_def, unitμ_Icc_toReal hε.1 hε.2,
    largeStar_unitμ_compl_toReal hε]

end UpperTailPhaseBoundaries.Stars
