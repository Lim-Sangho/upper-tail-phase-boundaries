import UpperTailPhaseBoundaries.Stars.Support.DegreeVariance
import UpperTailPhaseBoundaries.Stars.Support.Variance

/-!
# The conditional mutual information and the degree variance

This file carries the proof of `lem:mutual-information-variance`: the conditional mutual
information `I(Z₁;Z₂|ξ)` of `lem:mutual-information-identity` is at least
`8 Var(d_W)² / (9 e(W)(1-e(W)))`.  The statement is re-exported from `Stars/Main.lean` as
`mutual_information_variance`; it is proved here so that it is also available to the support
files of `prop:star-strict`.
-/

namespace UpperTailPhaseBoundaries.Stars

open MeasureTheory

/-- **`lem:mutual-information-variance`.**  `I(Z₁;Z₂|ξ) ≥ 8Var(X)²/(9s(1-s))`, where
`Var(X) = ∫d_W² - s²` and `s = e(W) ∈ (0,1)`. -/
theorem condMutualInfo_ge_variance (W : Graphon) (hs0 : 0 < W.edgeDensity)
    (hs1 : W.edgeDensity < 1) :
    8 * (∫ x, W.degree x ^ 2 ∂unitμ - W.edgeDensity ^ 2) ^ 2
        / (9 * W.edgeDensity * (1 - W.edgeDensity)) ≤ condMutualInfo W := by
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = W.edgeDensity := ⟨_, rfl⟩
  rw [← hsdef] at hs0 hs1
  have hs1' : (0:ℝ) < 1 - s := by linarith
  have hss : (0:ℝ) < s * (1 - s) := by positivity
  -- the two centred moments
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ, f = fun x => (W.degree x - s) ^ 2 := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℝ → ℝ, g = fun x => W.degree x - s := ⟨_, rfl⟩
  have hfint : Integrable f unitμ := by rw [hfdef, hsdef]; exact Stars.integrable_degree_sub_sq W
  have hgint : Integrable g unitμ := by rw [hgdef, hsdef]; exact Stars.integrable_degree_sub W
  have hfval : ∫ x, f x ∂unitμ = (∫ x, W.degree x ^ 2 ∂unitμ) - s ^ 2 := by
    rw [hfdef, hsdef]; exact Stars.integral_degree_sub_sq W
  have hgval : ∫ x, g x ∂unitμ = 0 := by rw [hgdef, hsdef]; exact Stars.integral_degree_sub W
  -- the bounding function
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = 8 / (9 * (s * (1 - s))) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = 1 / (s * (1 - s)) := ⟨_, rfl⟩
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ × ℝ → ℝ,
      G = fun z => A * (f z.1 * f z.2) - B * (g z.1 * g z.2) := ⟨_, rfl⟩
  have hff : Integrable (fun z : ℝ × ℝ => f z.1 * f z.2) gμ := by
    rw [gμ]; exact hfint.mul_prod hfint
  have hgg : Integrable (fun z : ℝ × ℝ => g z.1 * g z.2) gμ := by
    rw [gμ]; exact hgint.mul_prod hgint
  have hGint : Integrable G gμ := by
    rw [hGdef]; exact (hff.const_mul A).sub (hgg.const_mul B)
  have hGval : ∫ z, G z ∂gμ
      = A * ((∫ x, W.degree x ^ 2 ∂unitμ) - s ^ 2) ^ 2 := by
    rw [hGdef, integral_sub (hff.const_mul A) (hgg.const_mul B), integral_const_mul,
      integral_const_mul]
    rw [show (∫ z : ℝ × ℝ, f z.1 * f z.2 ∂gμ) = (∫ x, f x ∂unitμ) * ∫ x, f x ∂unitμ by
      rw [gμ]; exact integral_prod_mul f f]
    rw [show (∫ z : ℝ × ℝ, g z.1 * g z.2 ∂gμ) = (∫ x, g x ∂unitμ) * ∫ x, g x ∂unitμ by
      rw [gμ]; exact integral_prod_mul g g]
    rw [hfval, hgval]
    ring
  -- the integrand of the conditional mutual information
  have hc0 : 0 < W.compl.edgeDensity := by rw [W.compl_edgeDensity, ← hsdef]; linarith
  have hK1 := (W.integral_klTerm (hsdef ▸ hs0)).1
  have hK2 := (W.compl.integral_klTerm hc0).1
  have hsplit : (fun z : ℝ × ℝ => W.toFun z.1 z.2 *
        Real.log (W.toFun z.1 z.2 * W.edgeDensity / (W.degree z.1 * W.degree z.2)) +
      (1 - W.toFun z.1 z.2) *
        Real.log ((1 - W.toFun z.1 z.2) * (1 - W.edgeDensity) /
          ((1 - W.degree z.1) * (1 - W.degree z.2))))
      = fun z => W.klTerm z + W.compl.klTerm z := by
    funext z
    simp only [Graphon.klTerm, Graphon.compl_apply, W.compl_edgeDensity, W.compl_degree]
  have hIint : Integrable (fun z : ℝ × ℝ => W.toFun z.1 z.2 *
        Real.log (W.toFun z.1 z.2 * W.edgeDensity / (W.degree z.1 * W.degree z.2)) +
      (1 - W.toFun z.1 z.2) *
        Real.log ((1 - W.toFun z.1 z.2) * (1 - W.edgeDensity) /
          ((1 - W.degree z.1) * (1 - W.degree z.2)))) gμ := by
    rw [hsplit]; exact hK1.add hK2
  -- the pointwise bound
  have hle : G ≤ᵐ[gμ] fun z : ℝ × ℝ => W.toFun z.1 z.2 *
        Real.log (W.toFun z.1 z.2 * W.edgeDensity / (W.degree z.1 * W.degree z.2)) +
      (1 - W.toFun z.1 z.2) *
        Real.log ((1 - W.toFun z.1 z.2) * (1 - W.edgeDensity) /
          ((1 - W.degree z.1) * (1 - W.degree z.2))) := by
    filter_upwards [W.ae_degree_fst_pos, W.ae_degree_snd_pos, W.compl.ae_degree_fst_pos,
      W.compl.ae_degree_snd_pos] with z h1 h2 h3 h4
    have hpos : 0 < W.toFun z.1 z.2 → 0 < W.degree z.1 ∧ 0 < W.degree z.2 :=
      fun h => ⟨h1 h, h2 h⟩
    have hneg : W.toFun z.1 z.2 < 1 → W.degree z.1 < 1 ∧ W.degree z.2 < 1 := by
      intro h
      have h3' := h3 (by simp only [Graphon.compl_apply]; linarith)
      have h4' := h4 (by simp only [Graphon.compl_apply]; linarith)
      rw [W.compl_degree] at h3' h4'
      exact ⟨by linarith, by linarith⟩
    have hmain := Stars.klSum_ge hs0 hs1 (W.nonneg' z.1 z.2) (W.le_one' z.1 z.2)
      (W.degree_nonneg z.1) (W.degree_le_one z.1) (W.degree_nonneg z.2) (W.degree_le_one z.2)
      (fun h => (hpos h).1) (fun h => (hpos h).2) (fun h => (hneg h).1) (fun h => (hneg h).2)
    rw [← hsdef]
    refine le_trans (le_of_eq ?_) hmain
    rw [hGdef, hfdef, hgdef, hAdef, hBdef]
    field_simp
  -- conclude
  have hfinal : ∫ z, G z ∂gμ ≤ condMutualInfo W := by
    unfold condMutualInfo
    exact integral_mono_ae hGint hIint hle
  rw [hGval, hAdef] at hfinal
  rw [← hsdef]
  refine le_trans (le_of_eq ?_) hfinal
  field_simp

end UpperTailPhaseBoundaries.Stars
