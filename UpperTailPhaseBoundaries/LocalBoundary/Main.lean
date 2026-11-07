import UpperTailPhaseBoundaries.LocalBoundary.Support.Degree
import UpperTailPhaseBoundaries.LocalBoundary.Support.SmallBlock
import UpperTailPhaseBoundaries.LocalBoundary.Support.FirstOrder
import UpperTailPhaseBoundaries.Preliminaries.Graphons.CutPseudometric

/-!
# The local boundary (`sec:local-boundary`)

`lem:small-block-expansion`, `lem:first-order-expansion`, `thm:local-boundary`,
`cor:local-optimality`, `thm:coexistence` and `cor:uniqueness-implies-equality`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory Filter Topology
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

-- `DecidableEq V` is part of the statement, which is fixed, but the proof does not use it.
set_option linter.unusedSectionVars false in
/-- For `Δ(H) ≥ 2`, `D_{H,r}(u) > 0` for every `u ≠ r` and `0 < κ*_H(r) < ∞`. -/
theorem kappaStar_pos (H : SimpleGraph V) [DecidableRel H.Adj] (hΔ : 2 ≤ H.maxDegree)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ u ∈ Set.Icc (0:ℝ) 1, u ≠ r → 0 < DHr H r u) ∧ 0 < kappaStar H r ∧
      BddBelow ((fun u => 2 * Jp r u / DHr H r u) '' (Set.Icc (0:ℝ) 1 \ {r})) := by
  have hK := DHrConst_pos H (by omega) hr0
  -- `2J_r(u)/D_{H,r}(u) ≥ 4/K_{H,r}`, from Pinsker and `D_{H,r}(u) ≤ K_{H,r}(u-r)²`
  have hlow : ∀ u ∈ Set.Icc (0:ℝ) 1 \ {r}, 4 / DHrConst H r ≤ 2 * Jp r u / DHr H r u := by
    rintro u ⟨hu, hne⟩
    have hD := DHr_pos H hΔ hr0 hu.1 hne
    have hDle := DHr_le H hr0 hr1.le hu.1 hu.2
    have hJ := two_sq_le_Jp hr0 hr1 hu.1 hu.2
    rw [div_le_div_iff₀ hK hD]
    nlinarith [mul_le_mul_of_nonneg_left hJ hK.le]
  have hne : (Set.Icc (0:ℝ) 1 \ {r}).Nonempty :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, fun h => hr0.ne (Set.mem_singleton_iff.mp h)⟩
  refine ⟨fun u hu hne => DHr_pos H hΔ hr0 hu.1 hne, ?_, ⟨4 / DHrConst H r, ?_⟩⟩
  · refine lt_of_lt_of_le (show (0:ℝ) < 4 / DHrConst H r by positivity) (le_csInf (hne.image _) ?_)
    rintro _ ⟨u, hu, rfl⟩
    exact hlow u hu
  · rintro _ ⟨u, hu, rfl⟩
    exact hlow u hu

/-- **`lem:small-block-expansion`.**  For `u ∈ [0,1]` there are `ε₀ > 0` and a real-analytic
`s` on `(-ε₀, ε₀)` with `s(0) = r` such that `W_ε = W^{(u)}_{ε,s(ε)}` satisfies `t(H,W_ε) = r^m`,
`e(W_ε) = r - εD_{H,r}(u) + O(ε²)` and `I_r(W_ε) = 2εJ_r(u) + O(ε²)`.  If `u ≠ r`, then
`e(W_ε) < r` for small `ε > 0` and the cost ratio tends to `2J_r(u)/D_{H,r}(u)`. -/
theorem small_block_expansion (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : 2 ≤ H.maxDegree) {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ s : ℝ → ℝ, AnalyticOnNhd ℝ s (Set.Ioo (-ε₀) ε₀) ∧ s 0 = r ∧
      (∀ ε ∈ Set.Ioo (-ε₀) ε₀, s ε ∈ Set.Ioo (0:ℝ) 1) ∧
      (∀ ε ∈ Set.Ioo 0 ε₀, (smallBlockGraphon ε (s ε) u).tDensity H = r ^ H.edgeFinset.card) ∧
      (∃ C : ℝ, ∀ ε ∈ Set.Ioo 0 ε₀,
        |(smallBlockGraphon ε (s ε) u).edgeDensity - (r - ε * DHr H r u)| ≤ C * ε ^ 2 ∧
        |(smallBlockGraphon ε (s ε) u).Ip r - 2 * ε * Jp r u| ≤ C * ε ^ 2) ∧
      (u ≠ r →
        (∀ᶠ ε in 𝓝[>] 0, (smallBlockGraphon ε (s ε) u).edgeDensity < r) ∧
        Tendsto (fun ε => (smallBlockGraphon ε (s ε) u).Ip r /
            (r - (smallBlockGraphon ε (s ε) u).edgeDensity))
          (𝓝[>] 0) (𝓝 (2 * Jp r u / DHr H r u))) := by
  classical
  have hm : 1 ≤ H.edgeFinset.card := edgeFinset_card_pos H (by omega)
  have hmR : (0:ℝ) < H.edgeFinset.card := by exact_mod_cast hm
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (H.edgeFinset.card : ℝ) * r ^ (H.edgeFinset.card - 1) := ⟨_, rfl⟩
  have hcpos : 0 < c := by rw [hc]; positivity
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = (∑ v, u ^ H.degree v * r ^ (H.edgeFinset.card - H.degree v))
      - Fintype.card V * r ^ H.edgeFinset.card := ⟨_, rfl⟩
  -- the implicit within-block density `s(ε)`
  have hpowder : HasDerivAt (fun z : ℝ => sbPoly H u 0 z) c r := by
    have hfun : (fun z : ℝ => sbPoly H u 0 z) = fun z : ℝ => z ^ H.edgeFinset.card :=
      funext fun z => sbPoly_zero H u z
    rw [hfun, hc]
    simpa using hasDerivAt_pow H.edgeFinset.card r
  have hswap : AnalyticAt ℝ (fun w : ℝ × ℝ => (w.2, w.1)) ((r:ℝ), (0:ℝ)) :=
    analyticAt_snd.prod analyticAt_fst
  have hcomp : AnalyticAt ℝ (fun w : ℝ × ℝ => sbPoly H u w.2 w.1) ((r:ℝ), (0:ℝ)) := by
    have h := AnalyticAt.comp (g := fun w : ℝ × ℝ => sbPoly H u w.1 w.2)
      (f := fun w : ℝ × ℝ => (w.2, w.1)) (analyticAt_sbPoly H u (0, r)) hswap
    exact h
  have hFan : AnalyticAt ℝ (fun w : ℝ × ℝ => sbPoly H u w.2 w.1 - r ^ H.edgeFinset.card) (r, 0) :=
    hcomp.sub analyticAt_const
  have hF0 : sbPoly H u 0 r - r ^ H.edgeFinset.card = 0 := by rw [sbPoly_zero]; ring
  have hLs : HasStrictDerivAt (fun z : ℝ => sbPoly H u 0 z - r ^ H.edgeFinset.card) c r := by
    have hfun : (fun z : ℝ => sbPoly H u 0 z - r ^ H.edgeFinset.card)
        = fun z : ℝ => z ^ H.edgeFinset.card - r ^ H.edgeFinset.card :=
      funext fun z => by rw [sbPoly_zero]
    rw [hfun, hc]
    exact (hasStrictDerivAt_pow H.edgeFinset.card r).sub_const _
  obtain ⟨s, hs0, hsol, hsan⟩ :=
    analytic_implicit_scalar (F := fun z p : ℝ => sbPoly H u p z - r ^ H.edgeFinset.card)
      hFan hF0 hcpos.ne' hLs
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = deriv s 0 := ⟨_, rfl⟩
  have hsderiv : HasDerivAt s S 0 := by rw [hS]; exact hsan.differentiableAt.hasDerivAt
  -- implicit differentiation: `A + cS = 0`
  have hchain : HasDerivAt (fun ε => sbPoly H u ε (s ε)) (A + c * S) 0 := by
    refine hasDerivAt_comp_curve (F := fun w : ℝ × ℝ => sbPoly H u w.1 w.2)
      (analyticAt_sbPoly H u (0, r)).differentiableAt ?_ hpowder hsderiv hs0
    rw [hA]
    exact hasDerivAt_sbPoly_fst H u r
  have hconst : HasDerivAt (fun ε => sbPoly H u ε (s ε)) 0 0 := by
    refine (hasDerivAt_const (0:ℝ) (r ^ H.edgeFinset.card)).congr_of_eventuallyEq ?_
    filter_upwards [hsol] with ε hε
    linarith
  have hAcS : A + c * S = 0 := hchain.unique hconst
  have hDHr : DHr H r u = -(S + 2 * (u - r)) := by
    rw [DHr_eq_sbCoeff H hm hr0 u, ← hA, ← hc]
    have hAc : A / c = -S := by
      rw [div_eq_iff hcpos.ne']
      linarith
    rw [hAc]
    ring
  -- the edge-density curve `E(ε) = e(W_ε)`
  obtain ⟨E, hE⟩ : ∃ E : ℝ → ℝ,
      E = fun ε => s ε * ε ^ 2 + u * (2 * ε * (1 - ε)) + s ε * (1 - ε) ^ 2 := ⟨_, rfl⟩
  have hE0 : E 0 = r := by rw [hE]; simp [hs0]
  have hEderiv : HasDerivAt E (-DHr H r u) 0 := by
    rw [hE, hDHr, neg_neg]
    exact hasDerivAt_edgeCurve hsderiv hs0
  have hEan : AnalyticAt ℝ E 0 := by
    rw [hE]
    have hid : AnalyticAt ℝ (fun ε : ℝ => ε) (0:ℝ) := analyticAt_id
    have h1 : AnalyticAt ℝ (fun ε : ℝ => s ε * ε ^ 2) (0:ℝ) := hsan.mul (hid.pow 2)
    have h2 : AnalyticAt ℝ (fun ε : ℝ => u * (2 * ε * (1 - ε))) (0:ℝ) :=
      analyticAt_const.mul ((analyticAt_const.mul hid).mul (analyticAt_const.sub hid))
    have h3 : AnalyticAt ℝ (fun ε : ℝ => s ε * (1 - ε) ^ 2) (0:ℝ) :=
      hsan.mul ((analyticAt_const.sub hid).pow 2)
    exact (h1.add h2).add h3
  obtain ⟨C₁, hC₁⟩ := AnalyticAt.taylor_bound hsan hsderiv
  obtain ⟨C₂, hC₂⟩ := AnalyticAt.taylor_bound hEan hEderiv
  -- the cost constant
  have hJu : 0 ≤ Jp r u := by
    rcases eq_or_ne u r with rfl | hne
    · rw [Jp_self hr0 hr1]
    · exact (Jp_pos_of_ne hr0 hr1 hu.1 hu.2 hne).le
  obtain ⟨C₃, hC₃⟩ : ∃ C₃ : ℝ,
      C₃ = (|S| + |C₁|) ^ 2 / (r * (1 - r)) + 2 * Jp r u := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max C₂ C₃ := ⟨_, rfl⟩
  -- all the local information, collected
  have hs01 : ∀ᶠ ε in 𝓝 (0:ℝ), s ε ∈ Set.Ioo (0:ℝ) 1 := by
    have hmem : Set.Ioo (0:ℝ) 1 ∈ 𝓝 (s 0) := by
      rw [hs0]; exact Ioo_mem_nhds hr0 hr1
    exact hsan.continuousAt.eventually_mem hmem
  have hall : ∀ᶠ ε in 𝓝 (0:ℝ), AnalyticAt ℝ s ε ∧ s ε ∈ Set.Ioo (0:ℝ) 1 ∧
      sbPoly H u ε (s ε) - r ^ H.edgeFinset.card = 0 ∧
      |s ε - r - S * ε| ≤ C₁ * ε ^ 2 ∧ |E ε - r - (-DHr H r u) * ε| ≤ C₂ * ε ^ 2 := by
    filter_upwards [hsan.eventually_analyticAt, hs01, hsol, hC₁, hC₂] with ε h1 h2 h3 h4 h5
    refine ⟨h1, h2, h3, ?_, ?_⟩
    · rw [hs0] at h4; simpa using h4
    · rw [hE0] at h5; simpa using h5
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.eventually_nhds_iff.mp hall
  obtain ⟨ε₀, hε₀def⟩ : ∃ ε₀ : ℝ, ε₀ = min ε₁ 1 := ⟨_, rfl⟩
  have hε₀pos : 0 < ε₀ := by rw [hε₀def]; exact lt_min hε₁ one_pos
  have hprop : ∀ ε ∈ Set.Ioo (-ε₀) ε₀, AnalyticAt ℝ s ε ∧ s ε ∈ Set.Ioo (0:ℝ) 1 ∧
      sbPoly H u ε (s ε) - r ^ H.edgeFinset.card = 0 ∧
      |s ε - r - S * ε| ≤ C₁ * ε ^ 2 ∧ |E ε - r - (-DHr H r u) * ε| ≤ C₂ * ε ^ 2 := by
    intro ε hε
    refine hball ?_
    rw [Real.dist_eq, sub_zero, abs_lt]
    rw [hε₀def] at hε
    exact ⟨lt_of_le_of_lt (neg_le_neg (min_le_left ε₁ 1)) hε.1,
      lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
  have hεle1 : ∀ ε ∈ Set.Ioo (0:ℝ) ε₀, ε ≤ 1 := by
    intro ε hε
    have := hε.2
    rw [hε₀def] at this
    exact le_of_lt (lt_of_lt_of_le this (min_le_right _ _))
  -- the three functionals on `(0, ε₀)`
  have hsmem : ∀ ε ∈ Set.Ioo (0:ℝ) ε₀, s ε ∈ Set.Icc (0:ℝ) 1 := by
    intro ε hε
    have h := (hprop ε ⟨by linarith [hε.1, hε₀pos], hε.2⟩).2.1
    exact ⟨h.1.le, h.2.le⟩
  have hεmem : ∀ ε ∈ Set.Ioo (0:ℝ) ε₀, ε ∈ Set.Icc (0:ℝ) 1 := fun ε hε => ⟨hε.1.le, hεle1 ε hε⟩
  have hedge : ∀ ε ∈ Set.Ioo (0:ℝ) ε₀, (smallBlockGraphon ε (s ε) u).edgeDensity = E ε := by
    intro ε hε
    rw [edgeDensity_smallBlockGraphon (hεmem ε hε) (hsmem ε hε) hu, hE]
  have htd : ∀ ε ∈ Set.Ioo (0:ℝ) ε₀,
      (smallBlockGraphon ε (s ε) u).tDensity H = r ^ H.edgeFinset.card := by
    intro ε hε
    rw [tDensity_smallBlockGraphon H (hεmem ε hε) (hsmem ε hε) hu]
    have h := (hprop ε ⟨by linarith [hε.1, hε₀pos], hε.2⟩).2.2.1
    linarith
  have hIp : ∀ ε ∈ Set.Ioo (0:ℝ) ε₀,
      |(smallBlockGraphon ε (s ε) u).Ip r - 2 * ε * Jp r u| ≤ C₃ * ε ^ 2 := by
    intro ε hε
    have hεmem' := hεmem ε hε
    have hsmem' := hsmem ε hε
    rw [Ip_smallBlockGraphon hr0 hr1 hεmem' hsmem' hu]
    have hsr : |s ε - r| ≤ (|S| + |C₁|) * ε := by
      have h4 := (hprop ε ⟨by linarith [hε.1, hε₀pos], hε.2⟩).2.2.2.1
      have h1 : |s ε - r| ≤ |s ε - r - S * ε| + |S * ε| := by
        have := abs_add_le (s ε - r - S * ε) (S * ε)
        simpa using this
      have h2 : |S * ε| = |S| * ε := by
        rw [abs_mul, abs_of_pos hε.1]
      have h3 : C₁ * ε ^ 2 ≤ |C₁| * ε ^ 2 :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      have h5 : |C₁| * ε ^ 2 ≤ |C₁| * ε := by
        have : ε ^ 2 ≤ ε := by nlinarith [hε.1, hεle1 ε hε]
        exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
      calc |s ε - r| ≤ |s ε - r - S * ε| + |S * ε| := h1
        _ ≤ C₁ * ε ^ 2 + |S| * ε := by rw [h2]; linarith
        _ ≤ |C₁| * ε + |S| * ε := by linarith
        _ = (|S| + |C₁|) * ε := by ring
    have hJs : Jp r (s ε) ≤ (|S| + |C₁|) ^ 2 / (r * (1 - r)) * ε ^ 2 := by
      have h := Jp_le_sq_div hr0 hr1 hsmem'.1 hsmem'.2
      have hsq : (s ε - r) ^ 2 ≤ ((|S| + |C₁|) * ε) ^ 2 := by
        rw [← sq_abs (s ε - r)]
        exact pow_le_pow_left₀ (abs_nonneg _) hsr 2
      have hrr : 0 < r * (1 - r) := by nlinarith
      calc Jp r (s ε) ≤ (s ε - r) ^ 2 / (r * (1 - r)) := h
        _ ≤ ((|S| + |C₁|) * ε) ^ 2 / (r * (1 - r)) := by gcongr
        _ = (|S| + |C₁|) ^ 2 / (r * (1 - r)) * ε ^ 2 := by ring
    have hJs0 : 0 ≤ Jp r (s ε) := by
      rcases eq_or_ne (s ε) r with h | hne
      · rw [h, Jp_self hr0 hr1]
      · exact (Jp_pos_of_ne hr0 hr1 hsmem'.1 hsmem'.2 hne).le
    have hwt : ε ^ 2 + (1 - ε) ^ 2 ≤ 1 := by nlinarith [hε.1, hεle1 ε hε]
    have hexp : Jp r (s ε) * ε ^ 2 + Jp r u * (2 * ε * (1 - ε)) + Jp r (s ε) * (1 - ε) ^ 2
        - 2 * ε * Jp r u
        = Jp r (s ε) * (ε ^ 2 + (1 - ε) ^ 2) - 2 * ε ^ 2 * Jp r u := by ring
    rw [hexp, hC₃]
    have hx0 : 0 ≤ Jp r (s ε) * (ε ^ 2 + (1 - ε) ^ 2) :=
      mul_nonneg hJs0 (by positivity)
    have hy0 : 0 ≤ 2 * ε ^ 2 * Jp r u := by positivity
    have h1 : |Jp r (s ε) * (ε ^ 2 + (1 - ε) ^ 2) - 2 * ε ^ 2 * Jp r u|
        ≤ Jp r (s ε) * (ε ^ 2 + (1 - ε) ^ 2) + 2 * ε ^ 2 * Jp r u := by
      rw [abs_le]
      constructor <;> linarith
    have h2 : Jp r (s ε) * (ε ^ 2 + (1 - ε) ^ 2) ≤ Jp r (s ε) :=
      mul_le_of_le_one_right hJs0 hwt
    calc |Jp r (s ε) * (ε ^ 2 + (1 - ε) ^ 2) - 2 * ε ^ 2 * Jp r u|
        ≤ Jp r (s ε) * (ε ^ 2 + (1 - ε) ^ 2) + 2 * ε ^ 2 * Jp r u := h1
      _ ≤ Jp r (s ε) + 2 * ε ^ 2 * Jp r u := by linarith
      _ ≤ (|S| + |C₁|) ^ 2 / (r * (1 - r)) * ε ^ 2 + 2 * ε ^ 2 * Jp r u := by linarith
      _ = ((|S| + |C₁|) ^ 2 / (r * (1 - r)) + 2 * Jp r u) * ε ^ 2 := by ring
  have hedgeexp : ∀ ε ∈ Set.Ioo (0:ℝ) ε₀,
      |(smallBlockGraphon ε (s ε) u).edgeDensity - (r - ε * DHr H r u)| ≤ C₂ * ε ^ 2 := by
    intro ε hε
    rw [hedge ε hε]
    have h5 := (hprop ε ⟨by linarith [hε.1, hε₀pos], hε.2⟩).2.2.2.2
    have : E ε - (r - ε * DHr H r u) = E ε - r - (-DHr H r u) * ε := by ring
    rw [this]
    exact h5
  refine ⟨ε₀, hε₀pos, s, fun ε hε => (hprop ε hε).1, hs0, fun ε hε => (hprop ε hε).2.1, htd,
    ⟨C, fun ε hε => ⟨?_, ?_⟩⟩, ?_⟩
  · refine (hedgeexp ε hε).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [hCdef]; exact le_max_left _ _
  · refine (hIp ε hε).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [hCdef]; exact le_max_right _ _
  -- the case `u ≠ r`
  intro hne
  have hD : 0 < DHr H r u := DHr_pos H hΔ hr0 hu.1 hne
  obtain ⟨ε₂, hε₂def⟩ : ∃ ε₂ : ℝ, ε₂ = min ε₀ (DHr H r u / (|C| + 1)) := ⟨_, rfl⟩
  have hε₂pos : 0 < ε₂ := by
    rw [hε₂def]
    exact lt_min hε₀pos (by positivity)
  have hC2C : C₂ ≤ |C| := le_trans (by rw [hCdef]; exact le_max_left _ _) (le_abs_self C)
  have hC3C : C₃ ≤ |C| := le_trans (by rw [hCdef]; exact le_max_right _ _) (le_abs_self C)
  have hbounds : ∀ ε ∈ Set.Ioo (0:ℝ) ε₂,
      |(smallBlockGraphon ε (s ε) u).edgeDensity - (r - ε * DHr H r u)| ≤ |C| * ε ^ 2 ∧
      |(smallBlockGraphon ε (s ε) u).Ip r - 2 * ε * Jp r u| ≤ |C| * ε ^ 2 ∧
      ε < DHr H r u / (|C| + 1) := by
    intro ε hε
    have hε' : ε ∈ Set.Ioo (0:ℝ) ε₀ := by
      refine ⟨hε.1, lt_of_lt_of_le hε.2 ?_⟩
      rw [hε₂def]; exact min_le_left _ _
    refine ⟨(hedgeexp ε hε').trans (mul_le_mul_of_nonneg_right hC2C (sq_nonneg _)),
      (hIp ε hε').trans (mul_le_mul_of_nonneg_right hC3C (sq_nonneg _)), ?_⟩
    refine lt_of_lt_of_le hε.2 ?_
    rw [hε₂def]; exact min_le_right _ _
  have hlt : ∀ ε ∈ Set.Ioo (0:ℝ) ε₂, (smallBlockGraphon ε (s ε) u).edgeDensity < r := by
    intro ε hε
    obtain ⟨h1, -, h3⟩ := hbounds ε hε
    have h1' := (abs_le.mp h1).2
    have hCε : |C| * ε < DHr H r u := by
      have h0 : (0:ℝ) < |C| + 1 := by positivity
      have h2 : (|C| + 1) * ε < (|C| + 1) * (DHr H r u / (|C| + 1)) :=
        mul_lt_mul_of_pos_left h3 h0
      rw [mul_div_cancel₀ _ h0.ne'] at h2
      linarith [hε.1]
    have hsq : |C| * ε ^ 2 = |C| * ε * ε := by ring
    have hmul : |C| * ε * ε < DHr H r u * ε := mul_lt_mul_of_pos_right hCε hε.1
    linarith
  have hmemgt : Set.Ioo (0:ℝ) ε₂ ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT hε₂pos
  refine ⟨?_, ?_⟩
  · filter_upwards [hmemgt] with ε hε using hlt ε hε
  -- the cost ratio
  have hCabs : Tendsto (fun ε : ℝ => |C| * ε) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => |C| * ε) (𝓝 (0:ℝ)) (𝓝 0) := by
      have h := (Filter.tendsto_id (x := 𝓝 (0:ℝ))).const_mul |C|
      simpa using h
    exact tendsto_nhdsWithin_of_tendsto_nhds this
  have hf1 : Tendsto (fun ε => (smallBlockGraphon ε (s ε) u).Ip r / ε) (𝓝[>] (0:ℝ))
      (𝓝 (2 * Jp r u)) := by
    have hdiff : Tendsto
        (fun ε => (smallBlockGraphon ε (s ε) u).Ip r / ε - 2 * Jp r u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hCabs
      filter_upwards [hmemgt] with ε hε
      obtain ⟨-, h2, -⟩ := hbounds ε hε
      have hεpos : 0 < ε := hε.1
      rw [Real.norm_eq_abs,
        show (smallBlockGraphon ε (s ε) u).Ip r / ε - 2 * Jp r u
          = ((smallBlockGraphon ε (s ε) u).Ip r - 2 * ε * Jp r u) / ε by field_simp,
        abs_div, abs_of_pos hεpos, div_le_iff₀ hεpos]
      calc |(smallBlockGraphon ε (s ε) u).Ip r - 2 * ε * Jp r u| ≤ |C| * ε ^ 2 := h2
        _ = |C| * ε * ε := by ring
    have := hdiff.add (tendsto_const_nhds (x := 2 * Jp r u))
    simpa using this
  have hf2 : Tendsto (fun ε => (r - (smallBlockGraphon ε (s ε) u).edgeDensity) / ε)
      (𝓝[>] (0:ℝ)) (𝓝 (DHr H r u)) := by
    have hdiff : Tendsto
        (fun ε => (r - (smallBlockGraphon ε (s ε) u).edgeDensity) / ε - DHr H r u)
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hCabs
      filter_upwards [hmemgt] with ε hε
      obtain ⟨h1, -, -⟩ := hbounds ε hε
      have hεpos : 0 < ε := hε.1
      rw [Real.norm_eq_abs,
        show (r - (smallBlockGraphon ε (s ε) u).edgeDensity) / ε - DHr H r u
          = -((smallBlockGraphon ε (s ε) u).edgeDensity - (r - ε * DHr H r u)) / ε by
            field_simp; ring,
        abs_div, abs_of_pos hεpos, abs_neg, div_le_iff₀ hεpos]
      calc |(smallBlockGraphon ε (s ε) u).edgeDensity - (r - ε * DHr H r u)| ≤ |C| * ε ^ 2 := h1
        _ = |C| * ε * ε := by ring
    have := hdiff.add (tendsto_const_nhds (x := DHr H r u))
    simpa using this
  have hdiv := hf1.div hf2 hD.ne'
  refine hdiv.congr' ?_
  filter_upwards [hmemgt] with ε hε
  have hεpos : 0 < ε := hε.1
  have hrpos : 0 < r - (smallBlockGraphon ε (s ε) u).edgeDensity := sub_pos.mpr (hlt ε hε)
  have hεne : ε ≠ 0 := hεpos.ne'
  have hrne : r - (smallBlockGraphon ε (s ε) u).edgeDensity ≠ 0 := hrpos.ne'
  simp only [Pi.div_apply]
  field_simp


/-- **`lem:first-order-expansion`.**  If `a_j = r - e(W_j) → 0` with `a_j > 0` and
`I_r(W_j) = O(a_j)`, then
`t(H,W_j) - r^m = m r^{m-1}(∫ D_{H,r}(d_{W_j}) - a_j) + o(a_j)`. -/
theorem first_order_expansion (H : SimpleGraph V) [DecidableRel H.Adj] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {Ws : ℕ → Graphon} (hpos : ∀ j, 0 < r - (Ws j).edgeDensity)
    (hlim : Tendsto (fun j => r - (Ws j).edgeDensity) atTop (𝓝 0))
    (hcost : ∃ C : ℝ, ∀ j, (Ws j).Ip r ≤ C * (r - (Ws j).edgeDensity)) :
    Tendsto (fun j => ((Ws j).tDensity H - r ^ H.edgeFinset.card
        - H.edgeFinset.card * r ^ (H.edgeFinset.card - 1) *
          ((∫ x, DHr H r ((Ws j).degree x) ∂unitμ) - (r - (Ws j).edgeDensity)))
        / (r - (Ws j).edgeDensity))
      atTop (𝓝 0) := by
  classical
  rcases Nat.eq_zero_or_pos H.edgeFinset.card with hm0 | hm
  · -- `H` has no edges: the numerator vanishes identically
    have hE : H.edgeFinset = ∅ := Finset.card_eq_zero.mp hm0
    have hzero : ∀ j, ((Ws j).tDensity H - r ^ H.edgeFinset.card
        - H.edgeFinset.card * r ^ (H.edgeFinset.card - 1) *
          ((∫ x, DHr H r ((Ws j).degree x) ∂unitμ) - (r - (Ws j).edgeDensity)))
        / (r - (Ws j).edgeDensity) = 0 := by
      intro j
      have ht : (Ws j).tDensity H = 1 := by
        unfold Graphon.tDensity
        rw [hE]
        simp
      rw [ht, hm0]
      simp
    simp only [hzero]
    exact tendsto_const_nhds
  · obtain ⟨C, hC⟩ := hcost
    obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = max (C / 2) 0 := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by rw [hKdef]; exact le_max_right _ _
    have hmR : (0:ℝ) < H.edgeFinset.card := by exact_mod_cast hm
    obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = 1 + 1 / (H.edgeFinset.card : ℝ) := ⟨_, rfl⟩
    have hβ1 : 1 < β := by
      rw [hβdef]
      have : 0 < 1 / (H.edgeFinset.card : ℝ) := by positivity
      linarith
    -- Pinsker's inequality bounds `M₂` by a multiple of the edge-density deficit
    have hpins : ∀ j, mTwo (Ws j) r ≤ K * (r - (Ws j).edgeDensity) := by
      intro j
      have h1 := two_mTwo_le_Ip (Ws j) hr0 hr1
      have h2 := hC j
      have h3 : C / 2 ≤ K := by rw [hKdef]; exact le_max_left _ _
      have h4 : 0 < r - (Ws j).edgeDensity := hpos j
      nlinarith
    -- the error bound
    have hKa : ∀ᶠ j in atTop, K * (r - (Ws j).edgeDensity) ≤ 1 := by
      have hlim' : Tendsto (fun j => K * (r - (Ws j).edgeDensity)) atTop (𝓝 0) := by
        have := hlim.const_mul K
        simpa using this
      exact hlim'.eventually (eventually_le_nhds one_pos)
    have hbound : ∀ᶠ j in atTop, ‖((Ws j).tDensity H - r ^ H.edgeFinset.card
        - H.edgeFinset.card * r ^ (H.edgeFinset.card - 1) *
          ((∫ x, DHr H r ((Ws j).degree x) ∂unitμ) - (r - (Ws j).edgeDensity)))
        / (r - (Ws j).edgeDensity)‖
        ≤ (2 ^ H.edgeFinset.card : ℝ) * ((r - (Ws j).edgeDensity)
            + K ^ β * (r - (Ws j).edgeDensity) ^ (β - 1)) := by
      filter_upwards [hKa] with j hj
      have ha : 0 < r - (Ws j).edgeDensity := hpos j
      have hm2 : mTwo (Ws j) r ≤ 1 := le_trans (hpins j) hj
      have hbnd := first_order_error_bound H (Ws j) hr0 hr1 hm hm2
      rw [← hβdef] at hbnd
      rw [Real.norm_eq_abs, abs_div, abs_of_pos ha, div_le_iff₀ ha]
      refine le_trans hbnd ?_
      have hrp : mTwo (Ws j) r ^ β ≤ (K * (r - (Ws j).edgeDensity)) ^ β :=
        Real.rpow_le_rpow (mTwo_nonneg _ _) (hpins j) (by linarith)
      have hsplit : (K * (r - (Ws j).edgeDensity)) ^ β
          = K ^ β * (r - (Ws j).edgeDensity) ^ (β - 1) * (r - (Ws j).edgeDensity) := by
        rw [Real.mul_rpow hK0 ha.le, Real.rpow_sub ha, Real.rpow_one]
        field_simp
      have hkey : mTwo (Ws j) r ^ β
          ≤ K ^ β * (r - (Ws j).edgeDensity) ^ (β - 1) * (r - (Ws j).edgeDensity) := by
        rw [← hsplit]; exact hrp
      have h2m : (0:ℝ) ≤ 2 ^ H.edgeFinset.card := by positivity
      have hsq : (r - (Ws j).edgeDensity) ^ 2
          = (r - (Ws j).edgeDensity) * (r - (Ws j).edgeDensity) := sq _
      calc (2 ^ H.edgeFinset.card : ℝ) * ((r - (Ws j).edgeDensity) ^ 2 + mTwo (Ws j) r ^ β)
          ≤ (2 ^ H.edgeFinset.card : ℝ) * ((r - (Ws j).edgeDensity) * (r - (Ws j).edgeDensity)
              + K ^ β * (r - (Ws j).edgeDensity) ^ (β - 1) * (r - (Ws j).edgeDensity)) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (le_of_eq hsq) hkey) h2m
        _ = (2 ^ H.edgeFinset.card : ℝ) * ((r - (Ws j).edgeDensity)
              + K ^ β * (r - (Ws j).edgeDensity) ^ (β - 1)) * (r - (Ws j).edgeDensity) := by
            ring
    -- the bound tends to zero
    have hrpow : Tendsto (fun j => (r - (Ws j).edgeDensity) ^ (β - 1)) atTop (𝓝 0) := by
      have hne : β - 1 ≠ 0 := by linarith
      have hcont : ContinuousAt (fun x : ℝ => x ^ (β - 1)) 0 :=
        Real.continuousAt_rpow_const 0 (β - 1) (Or.inr (by linarith))
      have h := hcont.tendsto.comp hlim
      rwa [Real.zero_rpow hne] at h
    have hgoal : Tendsto (fun j => (2 ^ H.edgeFinset.card : ℝ) * ((r - (Ws j).edgeDensity)
        + K ^ β * (r - (Ws j).edgeDensity) ^ (β - 1))) atTop (𝓝 0) := by
      have h := (hlim.add (hrpow.const_mul (K ^ β))).const_mul ((2:ℝ) ^ H.edgeFinset.card)
      simpa using h
    exact squeeze_zero_norm' hbound hgoal


/-! ### Consequences of the small-block expansion -/

omit [DecidableEq V] in
/-- `W^{(u)}_{ε,s}` is bipodal. -/
theorem isBipodal_smallBlockGraphon (ε s u : ℝ) : IsBipodal (smallBlockGraphon ε s u) :=
  ⟨Set.Icc 0 ε, clamp01 s, clamp01 u, clamp01 s, measurableSet_Icc, clamp01_mem s,
    clamp01_mem u, clamp01_mem s, Eventually.of_forall fun _ => rfl⟩

/-- The small-block family of `lem:small-block-expansion` for `u ≠ r`, packaged as a family
`ε ↦ W_ε` of feasible bipodal graphons with `e(W_ε) < r`, `e(W_ε) → r` and cost ratio tending to
`2J_r(u)/D_{H,r}(u)` as `ε ↓ 0`. -/
theorem small_block_family (H : SimpleGraph V) [DecidableRel H.Adj] (hΔ : 2 ≤ H.maxDegree)
    {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu : u ∈ Set.Icc (0:ℝ) 1) (hne : u ≠ r) :
    ∃ Wε : ℝ → Graphon,
      (∀ᶠ ε in 𝓝[>] 0, Feasible H r (Wε ε) ∧ IsBipodal (Wε ε) ∧ (Wε ε).edgeDensity < r) ∧
      Tendsto (fun ε => r - (Wε ε).edgeDensity) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun ε => (Wε ε).Ip r / (r - (Wε ε).edgeDensity)) (𝓝[>] 0)
        (𝓝 (2 * Jp r u / DHr H r u)) := by
  obtain ⟨ε₀, hε₀, s, -, -, -, ht, ⟨C, hC⟩, hlt⟩ := small_block_expansion H hΔ hr0 hr1 hu
  obtain ⟨hev, hlim⟩ := hlt hne
  have hmem : Set.Ioo (0:ℝ) ε₀ ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT hε₀
  refine ⟨fun ε => smallBlockGraphon ε (s ε) u, ?_, ?_, hlim⟩
  · filter_upwards [hev, hmem] with ε he hε
    exact ⟨(ht ε hε).ge, isBipodal_smallBlockGraphon _ _ _, he⟩
  · -- `|r - e(W_ε)| ≤ ε |D| + |C| ε²`
    have hbound : ∀ᶠ ε in 𝓝[>] (0:ℝ),
        ‖r - (smallBlockGraphon ε (s ε) u).edgeDensity‖ ≤ ε * |DHr H r u| + |C| * ε ^ 2 := by
      filter_upwards [hmem] with ε hε
      have h1 := abs_le.mp (hC ε hε).1
      have hD1 : ε * DHr H r u ≤ ε * |DHr H r u| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) hε.1.le
      have hD2 : -(ε * |DHr H r u|) ≤ ε * DHr H r u := by
        rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.1.le
      have hC1 : C * ε ^ 2 ≤ |C| * ε ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [h1.1, h1.2]
    refine squeeze_zero_norm' hbound ?_
    have hc : Continuous fun ε : ℝ => ε * |DHr H r u| + |C| * ε ^ 2 := by fun_prop
    have h0 := hc.tendsto 0
    simp only [zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h0
    exact tendsto_nhdsWithin_of_tendsto_nhds h0

/-! ### The infimum at a fixed scale -/

/-- A feasible graphon with `0 < r - e(W) ≤ η` bounds the infimum at scale `η` from above. -/
theorem kappaLoc_inf_le (H : SimpleGraph V) [DecidableRel H.Adj] {r η : ℝ} {W : Graphon}
    (hW : Feasible H r W) (ha : 0 < r - W.edgeDensity) (hη : r - W.edgeDensity ≤ η) :
    (⨅ (W : Graphon) (_ : Feasible H r W ∧ 0 < r - W.edgeDensity ∧ r - W.edgeDensity ≤ η),
      ENNReal.ofReal (W.Ip r / (r - W.edgeDensity)))
      ≤ ENNReal.ofReal (W.Ip r / (r - W.edgeDensity)) :=
  iInf₂_le (f := fun (W : Graphon)
    (_ : Feasible H r W ∧ 0 < r - W.edgeDensity ∧ r - W.edgeDensity ≤ η) =>
      ENNReal.ofReal (W.Ip r / (r - W.edgeDensity))) W ⟨hW, ha, hη⟩

/-- If `θ < κ^loc_H(r)`, there is `η > 0` such that every feasible `W` with `0 < r - e(W) ≤ η`
has cost ratio larger than `θ`. -/
theorem exists_eta_of_lt_kappaLoc (H : SimpleGraph V) [DecidableRel H.Adj] {r θ : ℝ}
    (h : ENNReal.ofReal θ < kappaLoc H r) :
    ∃ η : ℝ, 0 < η ∧ ∀ W : Graphon, Feasible H r W → 0 < r - W.edgeDensity →
      r - W.edgeDensity ≤ η → θ < W.Ip r / (r - W.edgeDensity) := by
  unfold kappaLoc at h
  obtain ⟨η, h⟩ := lt_iSup_iff.mp h
  obtain ⟨hη, h⟩ := lt_iSup_iff.mp h
  refine ⟨η, hη, fun W hW ha hle => ?_⟩
  exact (ENNReal.ofReal_lt_ofReal_iff'.mp (h.trans_le (kappaLoc_inf_le H hW ha hle))).1

/-- **`thm:local-boundary`.**  For `Δ(H) ≥ 2` and `r ∈ (0,1)`, `κ^loc_H(r) = κ*_H(r)`.
Consequently `κ_H(r) ≤ κ*_H(r)` and `p_H(r) ≥ p*_H(r)`. -/
theorem local_boundary (H : SimpleGraph V) [DecidableRel H.Adj] (hΔ : 2 ≤ H.maxDegree)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    kappaLoc H r = ENNReal.ofReal (kappaStar H r) ∧
      kappaH H r ≤ ENNReal.ofReal (kappaStar H r) ∧ pStar H r ≤ pH H r := by
  obtain ⟨-, hκpos, hbdd⟩ := kappaStar_pos H hΔ hr0 hr1
  have himg : ((fun u => 2 * Jp r u / DHr H r u) '' (Set.Icc (0:ℝ) 1 \ {r})).Nonempty :=
    ⟨_, 0, ⟨⟨le_rfl, zero_le_one⟩, fun h => hr0.ne (Set.mem_singleton_iff.mp h)⟩, rfl⟩
  -- Upper bound: the small-block graphons.
  have hup : kappaLoc H r ≤ ENNReal.ofReal (kappaStar H r) := by
    refine iSup₂_le fun η hη => ?_
    have hu_bound : ∀ u ∈ Set.Icc (0:ℝ) 1 \ {r},
        (⨅ (W : Graphon) (_ : Feasible H r W ∧ 0 < r - W.edgeDensity ∧ r - W.edgeDensity ≤ η),
          ENNReal.ofReal (W.Ip r / (r - W.edgeDensity)))
          ≤ ENNReal.ofReal (2 * Jp r u / DHr H r u) := by
      rintro u ⟨hu, hne⟩
      obtain ⟨Wε, hev, hlim0, hlim⟩ := small_block_family H hΔ hr0 hr1 hu hne
      refine ge_of_tendsto (ENNReal.tendsto_ofReal hlim) ?_
      filter_upwards [hev, hlim0.eventually (eventually_le_nhds hη)] with ε ⟨hf, _, he⟩ hle
      exact kappaLoc_inf_le H hf (sub_pos.mpr he) hle
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt himg
      (show kappaStar H r < kappaStar H r + δ by
        have : (0:ℝ) < δ := hδ
        linarith)
    calc _ ≤ ENNReal.ofReal (2 * Jp r u / DHr H r u) := hu_bound u hu
      _ ≤ ENNReal.ofReal (kappaStar H r + δ) := ENNReal.ofReal_le_ofReal hlt.le
      _ = ENNReal.ofReal (kappaStar H r) + δ := by
          rw [ENNReal.ofReal_add hκpos.le δ.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  -- Lower bound: the first-order expansion and the degree-function bound.
  have hm : 1 ≤ H.edgeFinset.card := edgeFinset_card_pos H (by omega)
  have hdown : ∀ γ : ℝ, 0 < γ → ∃ η : ℝ, 0 < η ∧ ∀ W : Graphon, Feasible H r W →
      0 < r - W.edgeDensity → r - W.edgeDensity ≤ η →
        kappaStar H r - γ ≤ W.Ip r / (r - W.edgeDensity) := by
    intro γ hγ
    by_contra hcon
    push Not at hcon
    choose Ws hfeas hpos hle hlt using fun j : ℕ => hcon (1 / ((j:ℝ) + 1)) (by positivity)
    have hlim : Tendsto (fun j => r - (Ws j).edgeDensity) atTop (𝓝 0) :=
      squeeze_zero (fun j => (hpos j).le) hle tendsto_one_div_add_atTop_nhds_zero_nat
    have hIlt : ∀ j, (Ws j).Ip r < (kappaStar H r - γ) * (r - (Ws j).edgeDensity) := fun j =>
      (div_lt_iff₀ (hpos j)).mp (hlt j)
    have hcost : ∃ C : ℝ, ∀ j, (Ws j).Ip r ≤ C * (r - (Ws j).edgeDensity) :=
      ⟨kappaStar H r, fun j => by nlinarith [hIlt j, hpos j]⟩
    have hρ := first_order_expansion H hr0 hr1 hpos hlim hcost
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = H.edgeFinset.card * r ^ (H.edgeFinset.card - 1) := ⟨_, rfl⟩
    have hMpos : 0 < M := by
      rw [hM]
      have : (0:ℝ) < H.edgeFinset.card := by exact_mod_cast hm
      positivity
    -- the key inequality for every `j`
    have hkey : ∀ j, γ < kappaStar H r *
        (((Ws j).tDensity H - r ^ H.edgeFinset.card
          - H.edgeFinset.card * r ^ (H.edgeFinset.card - 1) *
            ((∫ x, DHr H r ((Ws j).degree x) ∂unitμ) - (r - (Ws j).edgeDensity)))
          / (r - (Ws j).edgeDensity)) / M
        + (r - (Ws j).edgeDensity) / (r * (1 - r)) := by
      intro j
      obtain ⟨a, ha⟩ : ∃ a, a = r - (Ws j).edgeDensity := ⟨_, rfl⟩
      obtain ⟨X, hX⟩ : ∃ X, X = ∫ x, DHr H r ((Ws j).degree x) ∂unitμ := ⟨_, rfl⟩
      obtain ⟨T, hT⟩ : ∃ T, T = (Ws j).tDensity H := ⟨_, rfl⟩
      rw [← hM, ← ha, ← hX, ← hT]
      have hapos : 0 < a := ha ▸ hpos j
      obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = (T - r ^ H.edgeFinset.card - M * (X - a)) / a := ⟨_, rfl⟩
      rw [← hρdef]
      have hρa : ρ * a = T - r ^ H.edgeFinset.card - M * (X - a) := by
        rw [hρdef]; field_simp
      have hfe : r ^ H.edgeFinset.card ≤ T := hT ▸ hfeas j
      -- `X ≥ a - ρ a / M`
      have hX1 : -(ρ * a) / M ≤ X - a := by
        rw [div_le_iff₀ hMpos]; nlinarith
      -- `κ* X ≤ 2 ∫ J_r(d_W)`
      have hint1 : Integrable (fun x => kappaStar H r * DHr H r ((Ws j).degree x)) unitμ :=
        ((Ws j).integrable_comp_degree_of_continuousOn (continuous_DHr H r).measurable
          (continuous_DHr H r).continuousOn).const_mul _
      have hint2 : Integrable (fun x => 2 * Jp r ((Ws j).degree x)) unitμ :=
        ((Ws j).integrable_comp_degree_of_continuousOn (measurable_Jp r) (continuousOn_Jp_Icc hr0 hr1)).const_mul _
      have hX2 : kappaStar H r * X ≤ 2 * ∫ x, Jp r ((Ws j).degree x) ∂unitμ := by
        rw [hX, ← integral_const_mul, ← integral_const_mul]
        exact integral_mono hint1 hint2 fun x =>
          kappaStar_mul_DHr_le H hΔ hr0 hr1 hbdd ((Ws j).degree_mem_Icc x)
      -- `I_r(W) ≥ 2∫J_r(d_W) - J_r(e(W))` and `J_r(e(W)) ≤ a²/(r(1-r))`
      have hdeg := degree_function_bound (Ws j) hr0 hr1
      have hJe : Jp r (Ws j).edgeDensity ≤ a ^ 2 / (r * (1 - r)) := by
        have h := Jp_le_sq_div hr0 hr1 (edgeDensity_nonneg (Ws j)) (edgeDensity_le_one (Ws j))
        rwa [show ((Ws j).edgeDensity - r) ^ 2 = a ^ 2 by rw [ha]; ring] at h
      have hI := hIlt j
      rw [← ha] at hI
      have hκX := mul_le_mul_of_nonneg_left
        (show a + -(ρ * a) / M ≤ X by linarith) hκpos.le
      have hchain : γ * a < a * (kappaStar H r * ρ / M + a / (r * (1 - r))) := by
        have e1 : kappaStar H r * (a + -(ρ * a) / M) = kappaStar H r * a
            - a * (kappaStar H r * ρ / M) := by field_simp; ring
        have e2 : a ^ 2 / (r * (1 - r)) = a * (a / (r * (1 - r))) := by ring
        nlinarith
      have : a * γ < a * (kappaStar H r * ρ / M + a / (r * (1 - r))) := by linarith
      exact lt_of_mul_lt_mul_left this hapos.le
    have htend : Tendsto (fun j => kappaStar H r *
        (((Ws j).tDensity H - r ^ H.edgeFinset.card
          - H.edgeFinset.card * r ^ (H.edgeFinset.card - 1) *
            ((∫ x, DHr H r ((Ws j).degree x) ∂unitμ) - (r - (Ws j).edgeDensity)))
          / (r - (Ws j).edgeDensity)) / M
        + (r - (Ws j).edgeDensity) / (r * (1 - r))) atTop (𝓝 0) := by
      have h := ((hρ.const_mul (kappaStar H r)).div_const M).add (hlim.div_const (r * (1 - r)))
      simpa using h
    obtain ⟨j, hj⟩ := (htend.eventually (eventually_lt_nhds hγ)).exists
    exact lt_irrefl _ ((hkey j).trans hj)
  have hge : ENNReal.ofReal (kappaStar H r) ≤ kappaLoc H r := by
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_
    obtain ⟨η, hη, hW⟩ := hdown δ hδ
    have hle : ENNReal.ofReal (kappaStar H r - δ) ≤ kappaLoc H r := by
      refine le_trans ?_ (le_iSup₂_of_le η hη le_rfl)
      exact le_iInf₂ fun W ⟨hf, hp, hl⟩ => ENNReal.ofReal_le_ofReal (hW W hf hp hl)
    calc ENNReal.ofReal (kappaStar H r)
        = ENNReal.ofReal ((kappaStar H r - δ) + δ) := by ring_nf
      _ ≤ ENNReal.ofReal (kappaStar H r - δ) + ENNReal.ofReal δ := ENNReal.ofReal_add_le
      _ ≤ kappaLoc H r + δ := by rw [ENNReal.ofReal_coe_nnreal]; gcongr
  have heq : kappaLoc H r = ENNReal.ofReal (kappaStar H r) := le_antisymm hup hge
  -- `κ_H(r) ≤ κ^loc_H(r)`
  have hκH : kappaH H r ≤ kappaLoc H r := by
    refine le_trans ?_ (le_iSup₂_of_le 1 one_pos le_rfl)
    refine le_iInf₂ fun W ⟨hf, hp, _⟩ => ?_
    unfold kappaH
    exact iInf₂_le (f := fun (W : Graphon) (_ : Feasible H r W ∧ W.edgeDensity < r) =>
      ENNReal.ofReal (W.Ip r / (r - W.edgeDensity))) W ⟨hf, sub_pos.mp hp⟩
  have hκH' : kappaH H r ≤ ENNReal.ofReal (kappaStar H r) := heq ▸ hκH
  refine ⟨heq, hκH', ?_⟩
  have htop : kappaH H r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hκH'
  unfold pStar pH
  rw [if_neg htop]
  apply strictMono_sigmoid.monotone
  have : (kappaH H r).toReal ≤ kappaStar H r := ENNReal.toReal_le_of_le_ofReal hκpos.le hκH'
  linarith

/-- **`cor:local-optimality`.**  Let `Δ(H) ≥ 2` and `0 < p < r < 1`.
(a) If `p > p*_H(r)`, there is `η > 0` such that every feasible `W` with `0 < r - e(W) ≤ η`
satisfies `I_p(W) > J_p(r)`.
(b) If `p < p*_H(r)`, then for every `η > 0` there is a feasible bipodal `W` with
`0 < r - e(W) ≤ η` and `I_p(W) < J_p(r)`. -/
theorem local_optimality (H : SimpleGraph V) [DecidableRel H.Adj] (hΔ : 2 ≤ H.maxDegree)
    {p r : ℝ} (hp0 : 0 < p) (hpr : p < r) (hr1 : r < 1) :
    (pStar H r < p → ∃ η : ℝ, 0 < η ∧ ∀ W : Graphon, Feasible H r W →
        0 < r - W.edgeDensity → r - W.edgeDensity ≤ η → Jp p r < W.Ip p) ∧
      (p < pStar H r → ∀ η : ℝ, 0 < η → ∃ W : Graphon, Feasible H r W ∧ IsBipodal W ∧
        0 < r - W.edgeDensity ∧ r - W.edgeDensity ≤ η ∧ W.Ip p < Jp p r) := by
  have hr0 : 0 < r := hp0.trans hpr
  have hp1 : p < 1 := hpr.trans hr1
  obtain ⟨-, hκpos, -⟩ := kappaStar_pos H hΔ hr0 hr1
  have hloc := (local_boundary H hΔ hr0 hr1).1
  constructor
  · intro hlt
    have hμκ : logOdds r - logOdds p < kappaStar H r := by
      by_contra hcon
      push Not at hcon
      have := strictMono_sigmoid.monotone (show logOdds p ≤ logOdds r - kappaStar H r by linarith)
      rw [sigmoid_logOdds hp0 hp1] at this
      unfold pStar at hlt
      linarith
    have hlt' : ENNReal.ofReal (logOdds r - logOdds p) < kappaLoc H r := by
      rw [hloc]; exact (ENNReal.ofReal_lt_ofReal_iff hκpos).mpr hμκ
    obtain ⟨η, hη, hW⟩ := exists_eta_of_lt_kappaLoc H hlt'
    refine ⟨η, hη, fun W hf ha hle => ?_⟩
    have hratio := hW W hf ha hle
    rw [lt_div_iff₀ ha] at hratio
    have hcr := change_of_reference W hp0 hp1 hr0 hr1
    linarith
  · intro hlt η hη
    have hμκ : kappaStar H r < logOdds r - logOdds p := by
      by_contra hcon
      push Not at hcon
      have := strictMono_sigmoid.monotone (show logOdds r - kappaStar H r ≤ logOdds p by linarith)
      rw [sigmoid_logOdds hp0 hp1] at this
      unfold pStar at hlt
      linarith
    have himg : ((fun u => 2 * Jp r u / DHr H r u) '' (Set.Icc (0:ℝ) 1 \ {r})).Nonempty :=
      ⟨_, 0, ⟨⟨le_rfl, zero_le_one⟩, fun h => hr0.ne (Set.mem_singleton_iff.mp h)⟩, rfl⟩
    obtain ⟨_, ⟨u, ⟨hu, hne⟩, rfl⟩, hlt2⟩ := exists_lt_of_csInf_lt himg hμκ
    obtain ⟨Wε, hev, hlim0, hlim⟩ := small_block_family H hΔ hr0 hr1 hu hne
    have hev2 := hlim.eventually (eventually_lt_nhds hlt2)
    obtain ⟨ε, ⟨hf, hbip, he⟩, hle, hratio⟩ :=
      (hev.and ((hlim0.eventually (eventually_le_nhds hη)).and hev2)).exists
    have ha : 0 < r - (Wε ε).edgeDensity := sub_pos.mpr he
    refine ⟨Wε ε, hf, hbip, ha, hle, ?_⟩
    rw [div_lt_iff₀ ha] at hratio
    have hcr := change_of_reference (Wε ε) hp0 hp1 hr0 hr1
    linarith

/-- The cost of the constant graphon is `I_p(W ≡ r) = J_p(r)`. -/
theorem Ip_constGraphon (p : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (constGraphon r hr).Ip p = Jp p r := by
  unfold Graphon.Ip; simp only [constGraphon_apply]; rw [integral_const]; simp

/-- The edge density of the constant graphon is `r`. -/
theorem edgeDensity_constGraphon {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (constGraphon r hr).edgeDensity = r :=
  edgeDensity_ae_const _ (Eventually.of_forall fun _ => rfl)

/-- Weakly isomorphic graphons have the same edge density. -/
theorem edgeDensity_eq_of_cutDist_eq_zero {W W' : Graphon} (h : cutDist W W' = 0) :
    W.edgeDensity = W'.edgeDensity := by
  have hc : CutTendsto (fun _ => W) W' := by
    show Tendsto (fun _ => cutDist W W') atTop (𝓝 0)
    rw [h]; exact tendsto_const_nhds
  exact tendsto_nhds_unique tendsto_const_nhds (edgeDensity_cutContinuous hc)

/-- **`thm:coexistence`.**  Let `Δ(H) ≥ 2`, `r ∈ (0,1)` and `κ_H(r) < κ*_H(r)`.
(a) Some feasible `W₀` with `e(W₀) < r` attains the infimum defining `κ_H(r)`; at `p = p_H(r)`
both `W ≡ r` and `W₀` are minimizers, and they are distinct up to relabeling.
(b) There are `c > 0` and `p₀ ∈ (0, p_H(r))` such that every minimizer at every
`p ∈ (p₀, p_H(r))` satisfies `e(W) ≤ r - c`. -/
theorem coexistence (H : SimpleGraph V) [DecidableRel H.Adj] (hΔ : 2 ≤ H.maxDegree)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hgap : kappaH H r < ENNReal.ofReal (kappaStar H r)) :
    (∃ W₀ : Graphon, Feasible H r W₀ ∧ W₀.edgeDensity < r ∧
        ENNReal.ofReal (W₀.Ip r / (r - W₀.edgeDensity)) = kappaH H r ∧
        IsMinimizer H (pH H r) r W₀ ∧
        IsMinimizer H (pH H r) r (constGraphon r ⟨hr0.le, hr1.le⟩) ∧
        0 < cutDist W₀ (constGraphon r ⟨hr0.le, hr1.le⟩)) ∧
      ∃ c p₀ : ℝ, 0 < c ∧ 0 < p₀ ∧ p₀ < pH H r ∧
        ∀ p ∈ Set.Ioo p₀ (pH H r), ∀ W : Graphon, IsMinimizer H p r W →
          W.edgeDensity ≤ r - c := by
  have hrmem : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr0.le, hr1.le⟩
  have hm : 1 ≤ H.edgeFinset.card := edgeFinset_card_pos H (by omega)
  obtain ⟨-, hκpos, -⟩ := kappaStar_pos H hΔ hr0 hr1
  have hloc := (local_boundary H hΔ hr0 hr1).1
  have htop : kappaH H r ≠ ⊤ := ne_top_of_lt hgap
  obtain ⟨κ, hκdef⟩ : ∃ κ, κ = (kappaH H r).toReal := ⟨_, rfl⟩
  have hκeq : kappaH H r = ENNReal.ofReal κ := by rw [hκdef, ENNReal.ofReal_toReal htop]
  have hκnn : 0 ≤ κ := hκdef ▸ ENNReal.toReal_nonneg
  have hκlt : κ < kappaStar H r := by
    rw [hκeq] at hgap; exact (ENNReal.ofReal_lt_ofReal_iff hκpos).mp hgap
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = (κ + kappaStar H r) / 2 := ⟨_, rfl⟩
  have hκθ : κ < θ := by rw [hθ]; linarith
  have hθκ : θ < kappaStar H r := by rw [hθ]; linarith
  obtain ⟨η, hη, hWη⟩ := exists_eta_of_lt_kappaLoc H (θ := θ)
    (by rw [hloc]; exact (ENNReal.ofReal_lt_ofReal_iff hκpos).mpr hθκ)
  -- ratios below `θ` force a deficit larger than `η`
  have hfar : ∀ W : Graphon, Feasible H r W → W.edgeDensity < r →
      W.Ip r / (r - W.edgeDensity) ≤ θ → η < r - W.edgeDensity := by
    intro W hf he hr
    by_contra hcon
    push Not at hcon
    exact absurd (hWη W hf (sub_pos.mpr he) hcon) (not_lt.mpr hr)
  -- every feasible `W` with `e(W) < r` has ratio at least `κ`
  have hκle : ∀ W : Graphon, Feasible H r W → W.edgeDensity < r →
      κ ≤ W.Ip r / (r - W.edgeDensity) := by
    intro W hf he
    have hle : kappaH H r ≤ ENNReal.ofReal (W.Ip r / (r - W.edgeDensity)) := by
      unfold kappaH
      exact iInf₂_le (f := fun (W : Graphon) (_ : Feasible H r W ∧ W.edgeDensity < r) =>
        ENNReal.ofReal (W.Ip r / (r - W.edgeDensity))) W ⟨hf, he⟩
    have hnn : 0 ≤ W.Ip r / (r - W.edgeDensity) :=
      div_nonneg (Ip_nonneg W hr0 hr1) (sub_pos.mpr he).le
    exact hκdef ▸ ENNReal.toReal_le_of_le_ofReal hnn hle
  -- the phase boundary
  have hpH : pH H r = sigmoid (logOdds r - κ) := by unfold pH; rw [if_neg htop, ← hκdef]
  have hpH0 : 0 < pH H r := hpH ▸ (sigmoid_mem_Ioo _).1
  have hpHr : pH H r < r := ((kappa_positive H hm hr0 hr1).2 hΔ).2
  have hℓpH : logOdds (pH H r) = logOdds r - κ := by rw [hpH, logOdds_sigmoid]
  have hconstmin : IsMinimizer H (pH H r) r (constGraphon r hrmem) :=
    ((phase_characterization H hm hpH0 hpHr hr1).2.2 rfl).1
  have hphi : phiVar H (pH H r) r = Jp (pH H r) r := by
    rw [← hconstmin.2, Ip_constGraphon]
  have hfeasc : Feasible H r (constGraphon r hrmem) :=
    le_of_eq (tDensity_constGraphon hrmem H).symm
  refine ⟨?_, ?_⟩
  · -- (a) a minimizing sequence and its cut limit
    have hex : ∀ j : ℕ, ∃ W : Graphon, Feasible H r W ∧ W.edgeDensity < r ∧
        W.Ip r / (r - W.edgeDensity) < κ + (θ - κ) / ((j:ℝ) + 1) := by
      intro j
      have hpos : 0 < (θ - κ) / ((j:ℝ) + 1) := div_pos (by linarith) (by positivity)
      have hlt : kappaH H r < ENNReal.ofReal (κ + (θ - κ) / ((j:ℝ) + 1)) := by
        rw [hκeq]; exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      unfold kappaH at hlt
      obtain ⟨W, hlt⟩ := iInf_lt_iff.mp hlt
      obtain ⟨⟨hf, he⟩, hlt⟩ := iInf_lt_iff.mp hlt
      exact ⟨W, hf, he, (ENNReal.ofReal_lt_ofReal_iff'.mp hlt).1⟩
    choose Ws hfeas hed hratio using hex
    have hratio_lim : Tendsto (fun j => (Ws j).Ip r / (r - (Ws j).edgeDensity)) atTop (𝓝 κ) := by
      have hup : Tendsto (fun j : ℕ => κ + (θ - κ) / ((j:ℝ) + 1)) atTop (𝓝 κ) := by
        have h := tendsto_const_nhds (x := κ).add
          ((tendsto_const_nhds (x := θ - κ)).div_atTop
            (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop))
        simpa using h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun j => hκle _ (hfeas j) (hed j)) (fun j => (hratio j).le)
    have hfar' : ∀ j, (Ws j).edgeDensity ≤ r - η := by
      intro j
      have h := hfar _ (hfeas j) (hed j) ((hratio j).le.trans (by
        have : (θ - κ) / ((j:ℝ) + 1) ≤ θ - κ :=
          div_le_self (by linarith) (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
        linarith))
      linarith
    obtain ⟨φ, W₀, hφ, hcut⟩ := cut_seqCompact Ws
    have hf₀ : Feasible H r W₀ :=
      ge_of_tendsto' (tDensity_cutContinuous H hcut) fun n => hfeas (φ n)
    have he_lim := edgeDensity_cutContinuous hcut
    have he₀ : W₀.edgeDensity ≤ r - η := le_of_tendsto' he_lim fun n => hfar' (φ n)
    have he₀r : W₀.edgeDensity < r := by linarith
    have ha₀ : 0 < r - W₀.edgeDensity := sub_pos.mpr he₀r
    -- `I_r(W₀) ≤ κ (r - e(W₀))`
    have hIlim : Tendsto (fun n => (Ws (φ n)).Ip r) atTop (𝓝 (κ * (r - W₀.edgeDensity))) := by
      have h := (hratio_lim.comp hφ.tendsto_atTop).mul ((tendsto_const_nhds (x := r)).sub he_lim)
      refine h.congr fun n => ?_
      have ha : r - (Ws (φ n)).edgeDensity ≠ 0 := (sub_pos.mpr (hed (φ n))).ne'
      simp only [Function.comp_apply]
      field_simp
    have hI₀ : W₀.Ip r ≤ κ * (r - W₀.edgeDensity) := by
      refine le_of_forall_pos_le_add fun δ hδ => ?_
      refine Ip_cut_lowerSemicontinuous hr0 hr1 hcut ?_
      exact (hIlim.eventually (eventually_le_nhds (by linarith)))
    have hratio₀ : W₀.Ip r / (r - W₀.edgeDensity) = κ :=
      le_antisymm ((div_le_iff₀ ha₀).mpr hI₀) (hκle W₀ hf₀ he₀r)
    have hmin₀ : IsMinimizer H (pH H r) r W₀ := by
      refine ⟨hf₀, ?_⟩
      have hcr := change_of_reference W₀ hpH0 (hpHr.trans hr1) hr0 hr1
      rw [hℓpH] at hcr
      have hI : W₀.Ip r = κ * (r - W₀.edgeDensity) := by
        rw [← hratio₀]; field_simp
      rw [hphi]
      have : logOdds r - (logOdds r - κ) = κ := by ring
      rw [this, hI] at hcr
      linarith
    refine ⟨W₀, hf₀, he₀r, by rw [hratio₀, hκeq], hmin₀, hconstmin, ?_⟩
    rcases (cutDist_nonneg W₀ (constGraphon r hrmem)).lt_or_eq with h | h
    · exact h
    · exfalso
      have := edgeDensity_eq_of_cutDist_eq_zero h.symm
      rw [edgeDensity_constGraphon] at this
      linarith
  · -- (b)
    refine ⟨η, sigmoid (logOdds r - θ), hη, (sigmoid_mem_Ioo _).1, ?_, ?_⟩
    · rw [hpH]; exact strictMono_sigmoid (by linarith)
    · rintro p ⟨hp₀, hp⟩ W hW
      have hp0 : 0 < p := (sigmoid_mem_Ioo _).1.trans hp₀
      have hpr : p < r := hp.trans hpHr
      have hp1 : p < 1 := hpr.trans hr1
      obtain ⟨hnotmin, hlt⟩ := (phase_characterization H hm hp0 hpr hr1).2.1 hp
      have he := hlt W hW
      -- `I_p(W) < J_p(r)`
      have hle : W.Ip p ≤ Jp p r := by
        rw [hW.2]
        exact csInf_le (phiVar_bddBelow H hp0 hp1)
          ⟨constGraphon r hrmem, hfeasc, Ip_constGraphon p hrmem⟩
      have hIlt : W.Ip p < Jp p r := by
        exact lt_of_le_of_ne hle fun heq =>
          hnotmin ⟨hfeasc, (Ip_constGraphon p _).trans (heq.symm.trans hW.2)⟩
      have hcr := change_of_reference W hp0 hp1 hr0 hr1
      have hℓ : logOdds r - θ < logOdds p := by
        have h := strictMonoOn_logOdds (sigmoid_mem_Ioo (logOdds r - θ)) ⟨hp0, hp1⟩ hp₀
        rwa [logOdds_sigmoid] at h
      have ha : 0 < r - W.edgeDensity := sub_pos.mpr he
      have hr : W.Ip r / (r - W.edgeDensity) ≤ θ := by
        rw [div_le_iff₀ ha]
        nlinarith
      have := hfar W hW.1 he hr
      linarith

/-- **`cor:uniqueness-implies-equality`.**  If `W ≡ r` is the unique minimizer at `p = p_H(r)`,
then `κ_H(r) = κ*_H(r)`; moreover, if `p_j ↑ p_H(r)` and `W_j ∈ 𝒲_H(p_j,r)`, then
`δ_□(W_j, r) → 0`. -/
theorem uniqueness_implies_equality (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : 2 ≤ H.maxDegree) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (huniq : ∀ W : Graphon, IsMinimizer H (pH H r) r W → W.IsConst r) :
    kappaH H r = ENNReal.ofReal (kappaStar H r) ∧
      ∀ (ps : ℕ → ℝ) (Ws : ℕ → Graphon), (∀ j, 0 < ps j ∧ ps j < pH H r) →
        Tendsto ps atTop (𝓝 (pH H r)) → (∀ j, IsMinimizer H (ps j) r (Ws j)) →
          Tendsto (fun j => cutDist (Ws j) (constGraphon r ⟨hr0.le, hr1.le⟩)) atTop (𝓝 0) := by
  have hrmem : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr0.le, hr1.le⟩
  have hm : 1 ≤ H.edgeFinset.card := edgeFinset_card_pos H (by omega)
  have heq : kappaH H r = ENNReal.ofReal (kappaStar H r) := by
    refine le_antisymm (local_boundary H hΔ hr0 hr1).2.1 (not_lt.mp fun hgap => ?_)
    obtain ⟨W₀, -, he₀, -, hmin₀, -, -⟩ := (coexistence H hΔ hr0 hr1 hgap).1
    have := edgeDensity_ae_const W₀ (huniq W₀ hmin₀)
    linarith
  refine ⟨heq, fun ps Ws hps hlim hmin => ?_⟩
  have htop : kappaH H r ≠ ⊤ := by rw [heq]; exact ENNReal.ofReal_ne_top
  have hpH0 : 0 < pH H r := by unfold pH; rw [if_neg htop]; exact (sigmoid_mem_Ioo _).1
  have hpHr : pH H r < r := ((kappa_positive H hm hr0 hr1).2 hΔ).2
  -- every subsequence has a further subsequence converging to `W ≡ r`
  by_contra hcon
  obtain ⟨δ, hδ, hfreq⟩ : ∃ δ > 0, ∃ᶠ j in atTop,
      δ ≤ cutDist (Ws j) (constGraphon r hrmem) := by
    rw [Metric.tendsto_atTop] at hcon
    push Not at hcon
    obtain ⟨δ, hδ, h⟩ := hcon
    refine ⟨δ, hδ, frequently_atTop.mpr fun N => ?_⟩
    obtain ⟨j, hj, hd⟩ := h N
    refine ⟨j, hj, ?_⟩
    rw [Real.dist_eq, sub_zero] at hd
    exact hd.trans (abs_of_nonneg (cutDist_nonneg _ _)).le
  obtain ⟨ψ, hψ, hψδ⟩ := extraction_of_frequently_atTop hfreq
  obtain ⟨φ, W, hφ, hcut⟩ := cut_seqCompact fun n => Ws (ψ n)
  have hmonoψφ : StrictMono (ψ ∘ φ) := hψ.comp hφ
  have hWmin : IsMinimizer H (pH H r) r W :=
    limits_of_minimizers H hpH0 hpHr hr1 (hlim.comp hmonoψφ.tendsto_atTop)
      (fun n => hmin (ψ (φ n))) hcut
  have hW0 : cutDist W (constGraphon r hrmem) = 0 := by
    have hae : (fun z : ℝ × ℝ => (constGraphon r hrmem).toFun z.1 z.2) =ᵐ[gμ]
        fun z => W.toFun z.1 z.2 := by
      filter_upwards [huniq W hWmin] with z hz
      rw [hz]; rfl
    rw [cutDist_congr_right_ae hae, cutDist_self]
  have hlim0 : Tendsto (fun n => cutDist (Ws (ψ (φ n))) (constGraphon r hrmem)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => cutDist_nonneg _ _) (fun n => ?_) hcut
    calc cutDist (Ws (ψ (φ n))) (constGraphon r hrmem)
        ≤ cutDist (Ws (ψ (φ n))) W + cutDist W (constGraphon r hrmem) := cutDist_triangle _ _ _
      _ = cutDist (Ws (ψ (φ n))) W := by rw [hW0, add_zero]
  obtain ⟨n, hn⟩ := (hlim0.eventually (eventually_lt_nhds hδ)).exists
  exact absurd (hψδ (φ n)) (not_le.mpr hn)

end UpperTailPhaseBoundaries
