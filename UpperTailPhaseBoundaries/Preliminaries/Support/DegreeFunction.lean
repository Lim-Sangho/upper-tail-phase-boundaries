import UpperTailPhaseBoundaries.Preliminaries.Kernel

/-!
# The degree function and Fubini over `gμ`

Facts about `d_W(x) = ∫ W(x,y) dy` used for `lem:mutual-information-identity`:

* `Graphon.measurable_degree`, `Graphon.degree_nonneg`, `Graphon.degree_le_one`,
  `Graphon.integral_degree` (`∫ d_W = e(W)`);
* `Graphon.compl` — the complementary graphon `1 - W`, with `d_{1-W} = 1 - d_W` and
  `e(1-W) = 1 - e(W)`;
* `Graphon.integral_mul_comp_degree_fst`, `Graphon.integral_mul_comp_degree_snd` —
  `∫∫ W(x,y) g(d_W(x)) = ∫ d_W g(d_W)` whenever `t g(t)` is bounded on `[0,1]`;
* `Graphon.ae_degree_fst_pos`, `Graphon.ae_degree_snd_pos` — almost everywhere, `W(x,y) > 0`
  forces `d_W(x) > 0` and `d_W(y) > 0`;
* `Graphon.ae_degree_eq_of_ae_eq` — an a.e. constant graphon has an a.e. constant degree function.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory Real

namespace Graphon

variable (W : Graphon)

/-- Each section `y ↦ W(x,y)` is measurable. -/
theorem measurable_section (x : ℝ) : Measurable fun y => W.toFun x y :=
  W.meas'.comp measurable_prodMk_left

/-- Each section `y ↦ W(x,y)` is integrable. -/
theorem integrable_section (x : ℝ) : Integrable (fun y => W.toFun x y) unitμ :=
  integrable_of_abs_le (W.measurable_section x) 1 fun y => by
    rw [abs_of_nonneg (W.nonneg' x y)]; exact W.le_one' x y

/-- The degree function is measurable. -/
theorem measurable_degree : Measurable W.degree := by
  have h := (W.meas'.stronglyMeasurable).integral_prod_right' (ν := unitμ)
  exact h.measurable

/-- `d_W(x) ≥ 0`. -/
theorem degree_nonneg (x : ℝ) : 0 ≤ W.degree x :=
  integral_nonneg fun y => W.nonneg' x y

/-- `d_W(x) ≤ 1`. -/
theorem degree_le_one (x : ℝ) : W.degree x ≤ 1 := by
  have h := integral_mono (W.integrable_section x) (integrable_const (1:ℝ)) fun y => W.le_one' x y
  simpa [Graphon.degree] using h

/-- `d_W(x) ∈ [0,1]`. -/
theorem degree_mem_Icc (x : ℝ) : W.degree x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨W.degree_nonneg x, W.degree_le_one x⟩

/-- `∫ d_W = e(W)`. -/
theorem integral_degree : ∫ x, W.degree x ∂unitμ = W.edgeDensity := by
  rw [Graphon.edgeDensity, gμ, integral_prod _ W.integrable_self]
  rfl

/-- The degree function is integrable. -/
theorem integrable_degree : Integrable W.degree unitμ :=
  integrable_of_abs_le W.measurable_degree 1 fun x => by
    rw [abs_of_nonneg (W.degree_nonneg x)]; exact W.degree_le_one x

/-- A continuous function of the degree function is integrable. -/
theorem integrable_comp_degree {h : ℝ → ℝ} (hh : Continuous h) :
    Integrable (fun x => h (W.degree x)) unitμ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hh.continuousOn
  exact integrable_of_abs_le (hh.measurable.comp W.measurable_degree) C fun x => by
    simpa [Real.norm_eq_abs] using hC _ (W.degree_mem_Icc x)

/-- The complementary graphon `1 - W`. -/
def compl : Graphon where
  toFun x y := 1 - W.toFun x y
  symm' x y := by rw [W.symm']
  meas' := by
    show Measurable fun z : ℝ × ℝ => 1 - W.toFun z.1 z.2
    exact measurable_const.sub W.measurable_uncurry
  nonneg' x y := by linarith [W.le_one' x y]
  le_one' x y := by linarith [W.nonneg' x y]

/-- `(1 - W)(x,y) = 1 - W(x,y)`. -/
@[simp] theorem compl_apply (x y : ℝ) : W.compl.toFun x y = 1 - W.toFun x y := rfl

/-- `d_{1-W} = 1 - d_W`. -/
theorem compl_degree (x : ℝ) : W.compl.degree x = 1 - W.degree x := by
  show ∫ y, (1 - W.toFun x y) ∂unitμ = 1 - W.degree x
  rw [integral_sub (integrable_const 1) (W.integrable_section x)]
  simp [Graphon.degree]

/-- `e(1-W) = 1 - e(W)`. -/
theorem compl_edgeDensity : W.compl.edgeDensity = 1 - W.edgeDensity := by
  show ∫ z, (1 - W.toFun z.1 z.2) ∂gμ = 1 - W.edgeDensity
  rw [integral_sub (integrable_const 1) W.integrable_self]
  simp [Graphon.edgeDensity]

/-- **Fubini for a function of the first degree.**  If `|t g(t)| ≤ C` on `[0,1]`, then
`(x,y) ↦ W(x,y) g(d_W(x))` is integrable and `∫∫ W(x,y) g(d_W(x)) = ∫ d_W g(d_W)`. -/
theorem integral_mul_comp_degree_fst {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ)
    (hC : ∀ t ∈ Set.Icc (0:ℝ) 1, |t * g t| ≤ C) :
    Integrable (fun z : ℝ × ℝ => W.toFun z.1 z.2 * g (W.degree z.1)) gμ ∧
      ∫ z, W.toFun z.1 z.2 * g (W.degree z.1) ∂gμ = ∫ x, W.degree x * g (W.degree x) ∂unitμ := by
  have hmeas : Measurable fun z : ℝ × ℝ => W.toFun z.1 z.2 * g (W.degree z.1) :=
    W.meas'.mul (hg.comp (W.measurable_degree.comp measurable_fst))
  have hint : Integrable (fun z : ℝ × ℝ => W.toFun z.1 z.2 * g (W.degree z.1)) gμ := by
    rw [gμ, integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x => by
      simpa using (W.integrable_section x).mul_const (g (W.degree x)), ?_⟩
    have hnorm : (fun x => ∫ y, ‖W.toFun (x, y).1 (x, y).2 * g (W.degree (x, y).1)‖ ∂unitμ)
        = fun x => |W.degree x * g (W.degree x)| := by
      funext x
      simp only [Real.norm_eq_abs, abs_mul]
      rw [integral_mul_const, abs_of_nonneg (W.degree_nonneg x)]
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun y => abs_of_nonneg (W.nonneg' x y))
    rw [hnorm]
    exact integrable_of_abs_le (by
      exact ((W.measurable_degree.mul (hg.comp W.measurable_degree))).abs) C
      fun x => by rw [abs_abs]; exact hC _ (W.degree_mem_Icc x)
  refine ⟨hint, ?_⟩
  rw [gμ] at hint ⊢
  rw [integral_prod _ hint]
  congr 1
  funext x
  show ∫ y, W.toFun x y * g (W.degree x) ∂unitμ = _
  rw [integral_mul_const]
  rfl

/-- **Fubini for a function of the second degree**, by symmetry of `W`. -/
theorem integral_mul_comp_degree_snd {g : ℝ → ℝ} (hg : Measurable g) (C : ℝ)
    (hC : ∀ t ∈ Set.Icc (0:ℝ) 1, |t * g t| ≤ C) :
    Integrable (fun z : ℝ × ℝ => W.toFun z.1 z.2 * g (W.degree z.2)) gμ ∧
      ∫ z, W.toFun z.1 z.2 * g (W.degree z.2) ∂gμ = ∫ x, W.degree x * g (W.degree x) ∂unitμ := by
  obtain ⟨hint, hval⟩ := W.integral_mul_comp_degree_fst hg C hC
  have hswap : (fun z : ℝ × ℝ => W.toFun z.1 z.2 * g (W.degree z.2))
      = fun z => (fun z : ℝ × ℝ => W.toFun z.1 z.2 * g (W.degree z.1)) z.swap := by
    funext z
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [W.symm']
  rw [hswap]
  refine ⟨hint.swap, ?_⟩
  rw [← hval, gμ]
  exact integral_prod_swap (μ := unitμ) (ν := unitμ)
    (fun z : ℝ × ℝ => W.toFun z.1 z.2 * g (W.degree z.1))

/-- Almost everywhere, `W(x,y) > 0` forces `d_W(x) > 0`. -/
theorem ae_degree_fst_pos : ∀ᵐ z ∂gμ, 0 < W.toFun z.1 z.2 → 0 < W.degree z.1 := by
  classical
  let g : ℝ → ℝ := fun t => if t = 0 then 1 else 0
  have hg : Measurable g := Measurable.ite (measurableSet_singleton 0) measurable_const
    measurable_const
  have hC : ∀ t ∈ Set.Icc (0:ℝ) 1, |t * g t| ≤ 0 := by
    intro t _
    by_cases ht : t = 0 <;> simp [g, ht]
  obtain ⟨hint, hval⟩ := W.integral_mul_comp_degree_fst hg 0 hC
  have hzero : ∫ x, W.degree x * g (W.degree x) ∂unitμ = 0 := by
    refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun x => ?_)
    by_cases hx : W.degree x = 0 <;> simp [g, hx]
  have hnn : 0 ≤ fun z : ℝ × ℝ => W.toFun z.1 z.2 * g (W.degree z.1) := by
    intro z
    by_cases hz : W.degree z.1 = 0 <;> simp [g, hz, W.nonneg' z.1 z.2]
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp (hval.trans hzero)
  filter_upwards [hae] with z hz hpos
  rcases (W.degree_nonneg z.1).lt_or_eq with h | h
  · exact h
  · exfalso
    have : W.toFun z.1 z.2 * g (W.degree z.1) = W.toFun z.1 z.2 := by simp [g, ← h]
    simp only [Pi.zero_apply] at hz
    rw [this] at hz
    exact hpos.ne' hz

/-- Almost everywhere, `W(x,y) > 0` forces `d_W(y) > 0`. -/
theorem ae_degree_snd_pos : ∀ᵐ z ∂gμ, 0 < W.toFun z.1 z.2 → 0 < W.degree z.2 := by
  have h := W.ae_degree_fst_pos
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) gμ gμ := by
    rw [gμ]; exact Measure.measurePreserving_swap
  filter_upwards [hmp.quasiMeasurePreserving.ae h] with z hz hpos
  simp only [Prod.fst_swap, Prod.snd_swap] at hz
  rw [W.symm'] at hpos
  exact hz hpos

/-- If `W = c` almost everywhere, then `d_W = c` almost everywhere. -/
theorem ae_degree_eq_of_ae_eq {c : ℝ} (h : ∀ᵐ z ∂gμ, W.toFun z.1 z.2 = c) :
    ∀ᵐ x ∂unitμ, W.degree x = c := by
  rw [gμ] at h
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx
  rw [Graphon.degree, integral_congr_ae hx]
  simp

end Graphon

end UpperTailPhaseBoundaries
