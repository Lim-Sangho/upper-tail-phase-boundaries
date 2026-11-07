import UpperTailPhaseBoundaries.Preliminaries.Support.DegreeFunction

/-!
# The two halves of the conditional mutual information

The integrand of `condMutualInfo W` (`lem:mutual-information-identity`) is the sum of
`klTerm W` and `klTerm (1 - W)`, where

`klTerm W (x,y) = W(x,y) log (W(x,y) e(W) / (d_W(x) d_W(y)))`.

* `Graphon.integral_klTerm` — `∫∫ klTerm W = ∫∫ W log W + e(W) log e(W) - 2 ∫ d_W log d_W`;
* `Graphon.integral_klTerm_nonneg` — `∫∫ klTerm W ≥ 0` (Gibbs' inequality: `W` and
  `d_W(x) d_W(y)/e(W)` have the same total mass `e(W)`).
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory Real

/-- `w log(ws/(ab)) = w log w + w log s - w log a - w log b`, when `a, b > 0` wherever `w > 0`. -/
theorem mul_log_ratio_eq {w s a b : ℝ} (hw : 0 ≤ w) (hs : 0 < s) (h : 0 < w → 0 < a ∧ 0 < b) :
    w * Real.log (w * s / (a * b))
      = w * Real.log w + w * Real.log s - w * Real.log a - w * Real.log b := by
  rcases hw.lt_or_eq with hw | hw
  · obtain ⟨ha, hb⟩ := h hw
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul hw.ne' hs.ne',
      Real.log_mul ha.ne' hb.ne']
    ring
  · subst hw; simp

/-- Gibbs' pointwise inequality `w log(ws/(ab)) ≥ w - ab/s`, when `a, b > 0` wherever `w > 0`. -/
theorem sub_le_mul_log_ratio {w s a b : ℝ} (hw : 0 ≤ w) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : 0 < w → 0 < a ∧ 0 < b) :
    w - a * b / s ≤ w * Real.log (w * s / (a * b)) := by
  rcases hw.lt_or_eq with hw | hw
  · obtain ⟨ha, hb⟩ := h hw
    have hx : 0 < w * s / (a * b) := by positivity
    have hl := Real.one_sub_inv_le_log_of_pos hx
    rw [inv_div] at hl
    have heq : w * (1 - a * b / (w * s)) = w - a * b / s := by field_simp
    calc w - a * b / s = w * (1 - a * b / (w * s)) := heq.symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hl hw.le
  · subst hw
    have : 0 ≤ a * b / s := by positivity
    simp only [zero_sub, zero_mul]
    linarith

/-- `|t log t| ≤ 1` on `[0,1]`. -/
theorem abs_mul_log_le_one {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) : |t * Real.log t| ≤ 1 := by
  rcases ht.1.lt_or_eq with h0 | h0
  · rw [mul_comm]; exact (Real.abs_log_mul_self_lt t h0 ht.2).le
  · subst h0; simp

/-- **`∫ J_r(f)` in entropy form.**  For a measurable `f` with values in `[0,1]` on a probability
space, `∫ J_r(f) = ∫ f log f + ∫ (1-f) log(1-f) - (∫ f) log r - (1 - ∫ f) log(1-r)`. -/
theorem integral_Jp_comp {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (hf01 : ∀ a, f a ∈ Set.Icc (0:ℝ) 1) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    ∫ a, Jp r (f a) ∂μ = (∫ a, f a * Real.log (f a) ∂μ)
      + (∫ a, (1 - f a) * Real.log (1 - f a) ∂μ)
      - (∫ a, f a ∂μ) * Real.log r - (1 - ∫ a, f a ∂μ) * Real.log (1 - r) := by
  have hcomp : ∀ {h : ℝ → ℝ}, Continuous h → Integrable (fun a => h (f a)) μ := by
    intro h hh
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
      hh.continuousOn
    exact integrable_of_abs_le (hh.measurable.comp hf) C fun a => by
      simpa [Real.norm_eq_abs] using hC _ (hf01 a)
  have hA : Integrable (fun a => f a * Real.log (f a)) μ := hcomp Real.continuous_mul_log
  have hB : Integrable (fun a => (1 - f a) * Real.log (1 - f a)) μ :=
    hcomp (h := fun t => (1 - t) * Real.log (1 - t))
      (Real.continuous_mul_log.comp (continuous_const.sub continuous_id))
  have hF : Integrable f μ := hcomp (h := id) continuous_id
  have hC : Integrable (fun a => f a * Real.log r) μ := hF.mul_const _
  have hD : Integrable (fun a => (1 - f a) * Real.log (1 - r)) μ :=
    ((integrable_const 1).sub hF).mul_const _
  have hpt : ∀ a, Jp r (f a) = f a * Real.log (f a) + (1 - f a) * Real.log (1 - f a)
      - f a * Real.log r - (1 - f a) * Real.log (1 - r) := fun a => by
    rw [Jp_eq_entIntegrand hr0 hr1 (hf01 a).1 (hf01 a).2, entIntegrand]
  have e1 : ∫ a, (f a * Real.log (f a) + (1 - f a) * Real.log (1 - f a)
      - f a * Real.log r - (1 - f a) * Real.log (1 - r)) ∂μ
      = (∫ a, (f a * Real.log (f a) + (1 - f a) * Real.log (1 - f a) - f a * Real.log r) ∂μ)
        - ∫ a, (1 - f a) * Real.log (1 - r) ∂μ := integral_sub ((hA.add hB).sub hC) hD
  have e2 : ∫ a, (f a * Real.log (f a) + (1 - f a) * Real.log (1 - f a) - f a * Real.log r) ∂μ
      = (∫ a, (f a * Real.log (f a) + (1 - f a) * Real.log (1 - f a)) ∂μ)
        - ∫ a, f a * Real.log r ∂μ := integral_sub (hA.add hB) hC
  have e3 : ∫ a, (f a * Real.log (f a) + (1 - f a) * Real.log (1 - f a)) ∂μ
      = (∫ a, f a * Real.log (f a) ∂μ) + ∫ a, (1 - f a) * Real.log (1 - f a) ∂μ :=
    integral_add hA hB
  have e4 : ∫ a, f a * Real.log r ∂μ = (∫ a, f a ∂μ) * Real.log r := integral_mul_const _ _
  have e5 : ∫ a, (1 - f a) * Real.log (1 - r) ∂μ = (∫ a, (1 - f a) ∂μ) * Real.log (1 - r) :=
    integral_mul_const _ _
  have e6 : ∫ a, (1 - f a) ∂μ = 1 - ∫ a, f a ∂μ := by
    rw [integral_sub (integrable_const 1) hF]; simp
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), e1, e2, e3, e4, e5, e6]

namespace Graphon

variable (W : Graphon)

/-- Half of the integrand of the conditional mutual information:
`W(x,y) log (W(x,y) e(W) / (d_W(x) d_W(y)))`. -/
noncomputable def klTerm (z : ℝ × ℝ) : ℝ :=
  W.toFun z.1 z.2 * Real.log (W.toFun z.1 z.2 * W.edgeDensity / (W.degree z.1 * W.degree z.2))

/-- `z ↦ W log W` is integrable. -/
theorem integrable_mul_log :
    Integrable (fun z : ℝ × ℝ => W.toFun z.1 z.2 * Real.log (W.toFun z.1 z.2)) gμ :=
  W.integrable_comp (g := fun t => t * Real.log t) Real.continuous_mul_log.measurable
    Real.continuous_mul_log.continuousOn

/-- **The integral of `klTerm`.**  For `e(W) > 0`, `klTerm W` is integrable and
`∫∫ klTerm W = ∫∫ W log W + e(W) log e(W) - 2 ∫ d_W log d_W`. -/
theorem integral_klTerm (he : 0 < W.edgeDensity) :
    Integrable W.klTerm gμ ∧
      ∫ z, W.klTerm z ∂gμ = (∫ z, W.toFun z.1 z.2 * Real.log (W.toFun z.1 z.2) ∂gμ)
        + W.edgeDensity * Real.log W.edgeDensity
        - 2 * ∫ x, W.degree x * Real.log (W.degree x) ∂unitμ := by
  have hbd : ∀ t ∈ Set.Icc (0:ℝ) 1, |t * Real.log t| ≤ 1 := fun t ht => abs_mul_log_le_one ht
  obtain ⟨hC1, hv1⟩ := W.integral_mul_comp_degree_fst Real.measurable_log 1 hbd
  obtain ⟨hC2, hv2⟩ := W.integral_mul_comp_degree_snd Real.measurable_log 1 hbd
  have hA := W.integrable_mul_log
  have hB : Integrable (fun z : ℝ × ℝ => W.toFun z.1 z.2 * Real.log W.edgeDensity) gμ :=
    W.integrable_self.mul_const _
  have hae : W.klTerm =ᵐ[gμ] fun z => W.toFun z.1 z.2 * Real.log (W.toFun z.1 z.2)
      + W.toFun z.1 z.2 * Real.log W.edgeDensity - W.toFun z.1 z.2 * Real.log (W.degree z.1)
      - W.toFun z.1 z.2 * Real.log (W.degree z.2) := by
    filter_upwards [W.ae_degree_fst_pos, W.ae_degree_snd_pos] with z h1 h2
    exact mul_log_ratio_eq (W.nonneg' z.1 z.2) he fun hw => ⟨h1 hw, h2 hw⟩
  have hsum := ((hA.add hB).sub hC1).sub hC2
  refine ⟨hsum.congr hae.symm, ?_⟩
  have e1 : ∫ z, (W.toFun z.1 z.2 * Real.log (W.toFun z.1 z.2)
      + W.toFun z.1 z.2 * Real.log W.edgeDensity - W.toFun z.1 z.2 * Real.log (W.degree z.1)
      - W.toFun z.1 z.2 * Real.log (W.degree z.2)) ∂gμ
      = (∫ z, (W.toFun z.1 z.2 * Real.log (W.toFun z.1 z.2)
        + W.toFun z.1 z.2 * Real.log W.edgeDensity - W.toFun z.1 z.2 * Real.log (W.degree z.1)) ∂gμ)
        - ∫ z, W.toFun z.1 z.2 * Real.log (W.degree z.2) ∂gμ :=
    integral_sub ((hA.add hB).sub hC1) hC2
  have e2 : ∫ z, (W.toFun z.1 z.2 * Real.log (W.toFun z.1 z.2)
      + W.toFun z.1 z.2 * Real.log W.edgeDensity - W.toFun z.1 z.2 * Real.log (W.degree z.1)) ∂gμ
      = (∫ z, (W.toFun z.1 z.2 * Real.log (W.toFun z.1 z.2)
        + W.toFun z.1 z.2 * Real.log W.edgeDensity) ∂gμ)
        - ∫ z, W.toFun z.1 z.2 * Real.log (W.degree z.1) ∂gμ :=
    integral_sub (hA.add hB) hC1
  have e3 : ∫ z, (W.toFun z.1 z.2 * Real.log (W.toFun z.1 z.2)
      + W.toFun z.1 z.2 * Real.log W.edgeDensity) ∂gμ
      = (∫ z, W.toFun z.1 z.2 * Real.log (W.toFun z.1 z.2) ∂gμ)
        + ∫ z, W.toFun z.1 z.2 * Real.log W.edgeDensity ∂gμ :=
    integral_add hA hB
  have e4 : ∫ z, W.toFun z.1 z.2 * Real.log W.edgeDensity ∂gμ
      = W.edgeDensity * Real.log W.edgeDensity := integral_mul_const _ _
  rw [integral_congr_ae hae, e1, e2, e3, e4, hv1, hv2]
  ring

/-- **Gibbs' inequality for `klTerm`.**  For `e(W) > 0`, `∫∫ klTerm W ≥ 0`. -/
theorem integral_klTerm_nonneg (he : 0 < W.edgeDensity) : 0 ≤ ∫ z, W.klTerm z ∂gμ := by
  have hdd : Integrable (fun z : ℝ × ℝ => W.degree z.1 * W.degree z.2) gμ := by
    rw [gμ]; exact W.integrable_degree.mul_prod W.integrable_degree
  have hlow : Integrable (fun z : ℝ × ℝ =>
      W.toFun z.1 z.2 - W.degree z.1 * W.degree z.2 / W.edgeDensity) gμ :=
    W.integrable_self.sub (hdd.div_const _)
  have hval : ∫ z, (W.toFun z.1 z.2 - W.degree z.1 * W.degree z.2 / W.edgeDensity) ∂gμ = 0 := by
    rw [integral_sub W.integrable_self (hdd.div_const _), integral_div]
    have hprod : ∫ z, W.degree z.1 * W.degree z.2 ∂gμ = W.edgeDensity * W.edgeDensity := by
      rw [gμ, integral_prod_mul (μ := unitμ) (ν := unitμ) W.degree W.degree, W.integral_degree]
    rw [hprod, Graphon.edgeDensity]
    field_simp
    ring
  have hle : (fun z : ℝ × ℝ => W.toFun z.1 z.2 - W.degree z.1 * W.degree z.2 / W.edgeDensity)
      ≤ᵐ[gμ] W.klTerm := by
    filter_upwards [W.ae_degree_fst_pos, W.ae_degree_snd_pos] with z h1 h2
    exact sub_le_mul_log_ratio (W.nonneg' z.1 z.2) he (W.degree_nonneg _) (W.degree_nonneg _)
      fun hw => ⟨h1 hw, h2 hw⟩
  rw [← hval]
  exact integral_mono_ae hlow (W.integral_klTerm he).1 hle

end Graphon

end UpperTailPhaseBoundaries
