import UpperTailPhaseBoundaries.Preliminaries.Support.Finner

/-!
# Log-convexity of kernel moments

`kernel_moment_log_convexity` is `lem:moment-log-convexity`: Hölder's inequality applied to
`U^b = (U^a)^{1-θ} (U^c)^θ` with `θ = (b-a)/(c-a)`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory Real

/-- A real power of a nonnegative kernel is bounded and measurable, hence in every `L^p`. -/
theorem Kernel.memLp_rpow (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {t : ℝ} (ht : 0 ≤ t)
    (q : ENNReal) : MemLp (fun z : ℝ × ℝ => U.toFun z.1 z.2 ^ t) q gμ := by
  obtain ⟨C, hC⟩ := U.bdd'
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  refine MemLp.of_bound (U.meas'.pow_const t).aestronglyMeasurable (C ^ t)
    (Filter.Eventually.of_forall fun z => ?_)
  have h0 := hU z.1 z.2
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 t)]
  exact Real.rpow_le_rpow h0 ((le_abs_self _).trans (hC z.1 z.2)) ht

/-- **`lem:moment-log-convexity`.**  For a nonnegative kernel `U` and `0 ≤ a < b < c`,
`M_b(U) ≤ M_a(U)^{(c-b)/(c-a)} M_c(U)^{(b-a)/(c-a)}`. -/
theorem kernel_moment_log_convexity (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    U.moment b ≤ U.moment a ^ ((c - b) / (c - a)) * U.moment c ^ ((b - a) / (c - a)) := by
  have hca : 0 < c - a := by linarith
  have hcb : 0 < c - b := by linarith
  have hba : 0 < b - a := by linarith
  -- the Hölder exponents `P = (c-a)/(c-b)` and `Q = (c-a)/(b-a)`
  have hPQ : Real.HolderConjugate ((c - a) / (c - b)) ((c - a) / (b - a)) := by
    rw [Real.holderConjugate_iff]
    refine ⟨by rw [one_lt_div hcb]; linarith, ?_⟩
    rw [inv_div, inv_div]
    field_simp
    ring
  set s₁ := a * ((c - b) / (c - a)) with hs₁
  set s₂ := c * ((b - a) / (c - a)) with hs₂
  have hs₁0 : 0 ≤ s₁ := by positivity
  have hs₂0 : 0 ≤ s₂ := by
    have : 0 ≤ c := by linarith
    positivity
  have hsum : s₁ + s₂ = b := by
    rw [hs₁, hs₂]; field_simp; ring
  have hH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := gμ) hPQ
    (f := fun z : ℝ × ℝ => U.toFun z.1 z.2 ^ s₁) (g := fun z : ℝ × ℝ => U.toFun z.1 z.2 ^ s₂)
    (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (hU z.1 z.2) _)
    (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (hU z.1 z.2) _)
    (U.memLp_rpow hU hs₁0 _) (U.memLp_rpow hU hs₂0 _)
  have e1 : (fun z : ℝ × ℝ => U.toFun z.1 z.2 ^ s₁ * U.toFun z.1 z.2 ^ s₂)
      = fun z => U.toFun z.1 z.2 ^ b := by
    funext z
    rw [← Real.rpow_add' (hU z.1 z.2) (by rw [hsum]; linarith), hsum]
  have e2 : (fun z : ℝ × ℝ => (U.toFun z.1 z.2 ^ s₁) ^ ((c - a) / (c - b)))
      = fun z => U.toFun z.1 z.2 ^ a := by
    funext z
    rw [← Real.rpow_mul (hU z.1 z.2), hs₁]
    congr 1
    field_simp
  have e3 : (fun z : ℝ × ℝ => (U.toFun z.1 z.2 ^ s₂) ^ ((c - a) / (b - a)))
      = fun z => U.toFun z.1 z.2 ^ c := by
    funext z
    rw [← Real.rpow_mul (hU z.1 z.2), hs₂]
    congr 1
    field_simp
  simp only [e1, e2, e3, one_div, inv_div] at hH
  exact hH

/-- `M_0(U) = 1`. -/
theorem Kernel.moment_zero (U : Kernel) : U.moment 0 = 1 := by
  simp [Kernel.moment]

/-- `M_b(U)^{1/b} ≤ M_c(U)^{1/c}` for `0 < b < c` (the case `a = 0` of
`lem:moment-log-convexity`). -/
theorem kernel_moment_rpow_mono (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {b c : ℝ}
    (hb : 0 < b) (hbc : b < c) : U.moment b ^ (1 / b) ≤ U.moment c ^ (1 / c) := by
  have hc : 0 < c := hb.trans hbc
  have h := kernel_moment_log_convexity U hU le_rfl hb hbc
  rw [U.moment_zero, Real.one_rpow, one_mul, sub_zero, sub_zero] at h
  calc U.moment b ^ (1 / b) ≤ (U.moment c ^ (b / c)) ^ (1 / b) :=
        Real.rpow_le_rpow (U.moment_nonneg hU b) h (by positivity)
    _ = U.moment c ^ (1 / c) := by
        rw [← Real.rpow_mul (U.moment_nonneg hU c)]
        congr 1
        field_simp

end UpperTailPhaseBoundaries
