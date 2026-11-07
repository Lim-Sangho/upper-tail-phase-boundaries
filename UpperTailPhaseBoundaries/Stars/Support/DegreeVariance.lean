import UpperTailPhaseBoundaries.Stars.Support.StarGraph

/-!
# The centred moments of the degree function

The proof of `lem:mutual-information-variance` compares the conditional mutual information with
the variance `∫ d_W² - e(W)²` of the degree function.  This file records that the degree function
and its square are integrable, and computes the two centred integrals.
-/

namespace UpperTailPhaseBoundaries.Stars

open MeasureTheory

variable (W : Graphon)

/-- The square of the degree function is integrable: it is bounded by `1`. -/
theorem integrable_degree_sq : Integrable (fun x => W.degree x ^ 2) unitμ := by
  refine (integrable_const (1 : ℝ)).mono'
    ((W.measurable_degree.pow_const 2).aestronglyMeasurable) ?_
  filter_upwards with x
  have hx := W.degree_mem_Icc x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact pow_le_one₀ hx.1 hx.2

/-- The centred degree function `d_W - e(W)` is integrable. -/
theorem integrable_degree_sub :
    Integrable (fun x => W.degree x - W.edgeDensity) unitμ :=
  W.integrable_degree.sub (integrable_const _)

/-- `∫ (d_W - e(W)) = 0`. -/
theorem integral_degree_sub :
    ∫ x, (W.degree x - W.edgeDensity) ∂unitμ = 0 := by
  rw [integral_sub W.integrable_degree (integrable_const _), W.integral_degree, integral_const]
  simp

/-- The squared centred degree function is integrable. -/
theorem integrable_degree_sub_sq :
    Integrable (fun x => (W.degree x - W.edgeDensity) ^ 2) unitμ := by
  have h : (fun x => (W.degree x - W.edgeDensity) ^ 2)
      = fun x => W.degree x ^ 2 - (2 * W.edgeDensity * W.degree x - W.edgeDensity ^ 2) := by
    funext x; ring
  rw [h]
  exact (integrable_degree_sq W).sub ((W.integrable_degree.const_mul _).sub (integrable_const _))

/-- `∫ (d_W - e(W))² = ∫ d_W² - e(W)²`. -/
theorem integral_degree_sub_sq :
    ∫ x, (W.degree x - W.edgeDensity) ^ 2 ∂unitμ
      = (∫ x, W.degree x ^ 2 ∂unitμ) - W.edgeDensity ^ 2 := by
  have hlin : Integrable
      (fun x => 2 * W.edgeDensity * W.degree x - W.edgeDensity ^ 2) unitμ :=
    (W.integrable_degree.const_mul _).sub (integrable_const _)
  have h : (fun x => (W.degree x - W.edgeDensity) ^ 2)
      = fun x => W.degree x ^ 2 - (2 * W.edgeDensity * W.degree x - W.edgeDensity ^ 2) := by
    funext x; ring
  rw [h, integral_sub (integrable_degree_sq W) hlin,
    integral_sub (W.integrable_degree.const_mul _) (integrable_const _),
    integral_const_mul, W.integral_degree, integral_const]
  simp
  ring

end UpperTailPhaseBoundaries.Stars
