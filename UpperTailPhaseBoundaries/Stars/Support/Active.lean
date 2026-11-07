import UpperTailPhaseBoundaries.Stars.Support.StarGraph

/-!
# The mixing path `W_θ = (1-θ)r + θW` (`lem:star-active`)

Elementary properties of the affine path `W_θ` used in the proof of `lem:star-active`:
its degree function, its edge density, the bound `I_r(W_θ) ≤ θ I_r(W)` coming from the
convexity of `J_r`, and a second-order upper bound for `t(K_{1,k}, W_θ)`.
-/

namespace UpperTailPhaseBoundaries.Stars

open UpperTailPhaseBoundaries MeasureTheory

/-- The degree function of the mixture `W_θ = (1-θ)p + θW`. -/
theorem degree_Wmix (W : Graphon) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) (x : ℝ) :
    (Wmix W p hp θ hθ).degree x = (1 - θ) * p + θ * W.degree x := by
  show (∫ y, ((1 - θ) * p + θ * W.toFun x y) ∂unitμ) = _
  rw [integral_add (integrable_const _) ((W.integrable_section x).const_mul θ),
    integral_const, integral_const_mul]
  simp [Graphon.degree]

/-- The edge density of the mixture. -/
theorem edgeDensity_Wmix (W : Graphon) {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    (Wmix W p hp θ hθ).edgeDensity = (1 - θ) * p + θ * W.edgeDensity := by
  show (∫ z, ((1 - θ) * p + θ * W.toFun z.1 z.2) ∂gμ) = _
  rw [integral_add (integrable_const _) (W.integrable_self.const_mul θ),
    integral_const, integral_const_mul]
  simp [Graphon.edgeDensity]

/-- Convexity of `J_r` gives `I_r(W_θ) ≤ θ I_r(W)` for the mixture at `p = r`. -/
theorem Ip_Wmix_le (W : Graphon) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    (Wmix W r ⟨hr0.le, hr1.le⟩ θ hθ).Ip r ≤ θ * W.Ip r := by
  have hconv := convexOn_Jp hr0 hr1
  have hA : Integrable (fun z : ℝ × ℝ => Jp r ((Wmix W r ⟨hr0.le, hr1.le⟩ θ hθ).toFun z.1 z.2)) gμ :=
    (Wmix W r ⟨hr0.le, hr1.le⟩ θ hθ).integrable_comp (measurable_Jp r)
      (continuousOn_Jp_Icc hr0 hr1)
  have hB : Integrable (fun z : ℝ × ℝ => θ * Jp r (W.toFun z.1 z.2)) gμ :=
    (W.integrable_comp (measurable_Jp r) (continuousOn_Jp_Icc hr0 hr1)).const_mul θ
  have hptwise : ∀ z : ℝ × ℝ,
      Jp r ((Wmix W r ⟨hr0.le, hr1.le⟩ θ hθ).toFun z.1 z.2) ≤ θ * Jp r (W.toFun z.1 z.2) := by
    intro z
    have h := hconv.2 (Set.mem_Icc.mpr ⟨hr0.le, hr1.le⟩) (W.mem_Icc z.1 z.2)
      (by linarith [hθ.2] : (0:ℝ) ≤ 1 - θ) hθ.1 (by ring : (1 - θ) + θ = 1)
    rw [Jp_self hr0 hr1] at h
    simp only [smul_eq_mul, mul_zero, zero_add] at h
    exact h
  calc (Wmix W r ⟨hr0.le, hr1.le⟩ θ hθ).Ip r
      ≤ ∫ z, θ * Jp r (W.toFun z.1 z.2) ∂gμ := integral_mono hA hB hptwise
    _ = θ * W.Ip r := by rw [integral_const_mul]; rfl

/-- **Second-order bound for the star density along the mixing path.** -/
theorem tDensity_Wmix_le {k : ℕ} [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj]
    (W : Graphon) {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) {θ : ℝ} (hθ : θ ∈ Set.Icc (0:ℝ) 1) :
    (Wmix W r hr θ hθ).tDensity (completeBipartiteGraph (Fin 1) (Fin k))
      ≤ r ^ k + (k : ℝ) * r ^ (k - 1) * θ * (W.edgeDensity - r) + (k : ℝ) ^ 2 * θ ^ 2 := by
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = (k : ℝ) * r ^ (k - 1) * θ := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = r ^ k - B * r + (k : ℝ) ^ 2 * θ ^ 2 := ⟨_, rfl⟩
  rw [tDensity_star]
  have hd : ∀ x, (Wmix W r hr θ hθ).degree x = (1 - θ) * r + θ * W.degree x := degree_Wmix W hr hθ
  have hmemx : ∀ x, (Wmix W r hr θ hθ).degree x ∈ Set.Icc (0:ℝ) 1 := fun x =>
    (Wmix W r hr θ hθ).degree_mem_Icc x
  have hbd : ∀ x, ((Wmix W r hr θ hθ).degree x) ^ k ≤ A + B * W.degree x := by
    intro x
    have h1 := tangentRemainder_le k (hmemx x).1 (hmemx x).2 hr.1 hr.2
    unfold tangentRemainder at h1
    rw [hd x] at h1
    rw [hd x, hAdef, hBdef]
    have hdx := W.degree_mem_Icc x
    have hsq : ((1 - θ) * r + θ * W.degree x - r) ^ 2 ≤ θ ^ 2 := by
      have he : (1 - θ) * r + θ * W.degree x - r = θ * (W.degree x - r) := by ring
      rw [he, mul_pow]
      have : (W.degree x - r) ^ 2 ≤ 1 := by nlinarith [hdx.1, hdx.2, hr.1, hr.2]
      nlinarith [sq_nonneg θ]
    have hk2 : (0:ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    nlinarith [h1, hsq, hk2]
  have hint1 : Integrable (fun x => ((Wmix W r hr θ hθ).degree x) ^ k) unitμ :=
    integrable_of_abs_le ((Wmix W r hr θ hθ).measurable_degree.pow_const k) 1 fun x => by
      rw [abs_of_nonneg (pow_nonneg (hmemx x).1 k)]
      exact pow_le_one₀ (hmemx x).1 (hmemx x).2
  have hint2 : Integrable (fun x => A + B * W.degree x) unitμ :=
    (integrable_const A).add (W.integrable_degree.const_mul B)
  calc ∫ x, ((Wmix W r hr θ hθ).degree x) ^ k ∂unitμ
      ≤ ∫ x, (A + B * W.degree x) ∂unitμ := integral_mono hint1 hint2 hbd
    _ = A + B * W.edgeDensity := by
        rw [integral_add (integrable_const A) (W.integrable_degree.const_mul B),
          integral_const, integral_const_mul, W.integral_degree]
        simp
    _ = r ^ k + (k : ℝ) * r ^ (k - 1) * θ * (W.edgeDensity - r) + (k : ℝ) ^ 2 * θ ^ 2 := by
        rw [hAdef, hBdef]; ring

end UpperTailPhaseBoundaries.Stars
