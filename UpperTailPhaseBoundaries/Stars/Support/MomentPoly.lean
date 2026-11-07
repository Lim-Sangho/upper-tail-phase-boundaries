import UpperTailPhaseBoundaries.Stars.Support.DegreeVariance

/-!
# Polynomial moments of the degree function and `lem:star-variance`

`lem:star-variance` bounds the variance of the degree function of a graphon from below in terms
of its first and `k`-th moments.  For `k = 3` it integrates the pointwise inequality
`(d_W - α)²(1 - d_W) ≥ 0`, and for `k = 4` the inequality
`(d_W - α)²(1 - d_W)(d_W + 2α + 1) ≥ 0`, where `α = α_k(s)` solves `eq:alpha-definition`.
-/

namespace UpperTailPhaseBoundaries.Stars

open MeasureTheory

variable (W : Graphon)

/-- Every power of the degree function is integrable. -/
theorem integrable_degree_pow (d : ℕ) : Integrable (fun x => W.degree x ^ d) unitμ :=
  W.integrable_comp_degree (h := fun t : ℝ => t ^ d) (by continuity)

/-- The integral of a cubic polynomial in the degree function. -/
theorem integral_degree_cubic (c₃ c₂ c₁ c₀ : ℝ) :
    ∫ x, (c₃ * W.degree x ^ 3 + c₂ * W.degree x ^ 2 + c₁ * W.degree x + c₀) ∂unitμ
      = c₃ * (∫ x, W.degree x ^ 3 ∂unitμ) + c₂ * (∫ x, W.degree x ^ 2 ∂unitμ)
        + c₁ * W.edgeDensity + c₀ := by
  have h3 : Integrable (fun x => c₃ * W.degree x ^ 3) unitμ :=
    (integrable_degree_pow W 3).const_mul _
  have h2 : Integrable (fun x => c₂ * W.degree x ^ 2) unitμ :=
    (integrable_degree_pow W 2).const_mul _
  have h1 : Integrable (fun x => c₁ * W.degree x) unitμ := W.integrable_degree.const_mul _
  have h0 : Integrable (fun _ : ℝ => c₀) unitμ := integrable_const _
  have h32 : Integrable (fun x => c₃ * W.degree x ^ 3 + c₂ * W.degree x ^ 2) unitμ := h3.add h2
  have h321 : Integrable
      (fun x => c₃ * W.degree x ^ 3 + c₂ * W.degree x ^ 2 + c₁ * W.degree x) unitμ := h32.add h1
  rw [integral_add h321 h0, integral_add h32 h1, integral_add h3 h2,
    integral_const_mul, integral_const_mul, integral_const_mul, W.integral_degree,
    integral_const]
  simp

/-- The integral of a quartic polynomial in the degree function. -/
theorem integral_degree_quartic (c₄ c₃ c₂ c₁ c₀ : ℝ) :
    ∫ x, (c₄ * W.degree x ^ 4 + c₃ * W.degree x ^ 3 + c₂ * W.degree x ^ 2
        + c₁ * W.degree x + c₀) ∂unitμ
      = c₄ * (∫ x, W.degree x ^ 4 ∂unitμ) + c₃ * (∫ x, W.degree x ^ 3 ∂unitμ)
        + c₂ * (∫ x, W.degree x ^ 2 ∂unitμ) + c₁ * W.edgeDensity + c₀ := by
  have h4 : Integrable (fun x => c₄ * W.degree x ^ 4) unitμ :=
    (integrable_degree_pow W 4).const_mul _
  have h3 : Integrable (fun x => c₃ * W.degree x ^ 3) unitμ :=
    (integrable_degree_pow W 3).const_mul _
  have h2 : Integrable (fun x => c₂ * W.degree x ^ 2) unitμ :=
    (integrable_degree_pow W 2).const_mul _
  have h1 : Integrable (fun x => c₁ * W.degree x) unitμ := W.integrable_degree.const_mul _
  have h0 : Integrable (fun _ : ℝ => c₀) unitμ := integrable_const _
  have h43 : Integrable (fun x => c₄ * W.degree x ^ 4 + c₃ * W.degree x ^ 3) unitμ := h4.add h3
  have h432 : Integrable
      (fun x => c₄ * W.degree x ^ 4 + c₃ * W.degree x ^ 3 + c₂ * W.degree x ^ 2) unitμ :=
    h43.add h2
  have h4321 : Integrable
      (fun x => c₄ * W.degree x ^ 4 + c₃ * W.degree x ^ 3 + c₂ * W.degree x ^ 2
        + c₁ * W.degree x) unitμ := h432.add h1
  rw [integral_add h4321 h0, integral_add h432 h1, integral_add h43 h2, integral_add h4 h3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    W.integral_degree, integral_const]
  simp

/-- **`lem:star-variance` for `k = 3`.**  If `(α + α²)(1 - s) = s - m₃` with `α ≥ 0`, then
`Var(d_W) ≥ (s - α)(1 - s)`. -/
theorem variance_ge_three {α : ℝ} (hα : 0 ≤ α)
    (hrel : (α + α ^ 2) * (1 - W.edgeDensity)
      = W.edgeDensity - ∫ x, W.degree x ^ 3 ∂unitμ) :
    (W.edgeDensity - α) * (1 - W.edgeDensity)
      ≤ (∫ x, W.degree x ^ 2 ∂unitμ) - W.edgeDensity ^ 2 := by
  have hpt : ∀ x : ℝ, (0:ℝ) ≤ (-1) * W.degree x ^ 3 + (1 + 2 * α) * W.degree x ^ 2
      + (-(2 * α + α ^ 2)) * W.degree x + α ^ 2 := by
    intro x
    have h1 := W.degree_nonneg x
    have h2 := W.degree_le_one x
    nlinarith [sq_nonneg (W.degree x - α)]
  have hnn : (0:ℝ) ≤ ∫ x, ((-1) * W.degree x ^ 3 + (1 + 2 * α) * W.degree x ^ 2
      + (-(2 * α + α ^ 2)) * W.degree x + α ^ 2) ∂unitμ :=
    integral_nonneg hpt
  rw [integral_degree_cubic] at hnn
  nlinarith [hnn, hrel]

/-- **`lem:star-variance` for `k = 4`.**  If `(α + α² + α³)(1 - s) = s - m₄` with `α ≥ 0`, then
`Var(d_W) ≥ (s - α)(1 - s)`. -/
theorem variance_ge_four {α : ℝ} (hα : 0 ≤ α)
    (hrel : (α + α ^ 2 + α ^ 3) * (1 - W.edgeDensity)
      = W.edgeDensity - ∫ x, W.degree x ^ 4 ∂unitμ) :
    (W.edgeDensity - α) * (1 - W.edgeDensity)
      ≤ (∫ x, W.degree x ^ 2 ∂unitμ) - W.edgeDensity ^ 2 := by
  have hpt : ∀ x : ℝ, (0:ℝ) ≤ (-1) * W.degree x ^ 4 + 0 * W.degree x ^ 3
      + (1 + 2 * α + 3 * α ^ 2) * W.degree x ^ 2
      + (-(2 * α * (1 + α) ^ 2)) * W.degree x + (α ^ 2 + 2 * α ^ 3) := by
    intro x
    have h1 := W.degree_nonneg x
    have h2 := W.degree_le_one x
    have hfac : (0:ℝ) ≤ (W.degree x - α) ^ 2 * (1 - W.degree x) * (W.degree x + 2 * α + 1) := by
      have : (0:ℝ) ≤ W.degree x + 2 * α + 1 := by linarith
      positivity
    nlinarith [hfac]
  have hnn : (0:ℝ) ≤ ∫ x, ((-1) * W.degree x ^ 4 + 0 * W.degree x ^ 3
      + (1 + 2 * α + 3 * α ^ 2) * W.degree x ^ 2
      + (-(2 * α * (1 + α) ^ 2)) * W.degree x + (α ^ 2 + 2 * α ^ 3)) ∂unitμ :=
    integral_nonneg hpt
  rw [integral_degree_quartic] at hnn
  nlinarith [hnn, hrel]

end UpperTailPhaseBoundaries.Stars
