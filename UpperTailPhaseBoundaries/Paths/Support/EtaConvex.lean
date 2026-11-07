import UpperTailPhaseBoundaries.Preliminaries.AnalyticInequalities

/-!
# The function `ψ` of `sec:paths` (`lem:eta-convex`)

`ψ(a) = g((1+√(1-4a))/2)` on `[0,1/4]`, where `g = entIntegrand`; it satisfies
`g(t) = ψ(t(1-t))` because `g(t) = g(1-t)`.  `ψ` is decreasing and convex, and
`2ψ''(a) ≥ 1/a`.  The consequence used in `prop:P3-strict` is the strict convexity of
`F(σ) = 2ψ(σ - r²) - g(σ)` on `[r², r]`, in the tangent-line form `P3_tangent_lt`.

## Implementation

Everything is driven by the substitution `z = √(1-4a)`.  Writing
`E(z) = (1+z)log(1+z) + (1-z)log(1-z)` (an even, analytic function of `z`), one has

`ψ(a) = -log 2 + E(√(1-4a))/2`,  `ψ'(a) = -E'(z)/z`,  `ψ''(a) = 2(2z/(1-z²) - E'(z))/z³`,

with `E'(z) = log(1+z) - log(1-z) = 2 artanh z`.  The analytic core of `lem:eta-convex` is
`entSym'_key`: `2z - (1-z²)E'(z) > z³` on `(0,1)`, which is exactly `2ψ''(a) ≥ 1/a`.
-/

namespace UpperTailPhaseBoundaries.Paths

open UpperTailPhaseBoundaries MeasureTheory Filter Topology

/-! ### A mean value lemma -/

/-- If `f 0 = 0` and `f` has a positive derivative on `(0,1)`, then `f > 0` on `(0,1)`. -/
theorem pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x ∈ Set.Ico (0:ℝ) 1, HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < f' x) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : 0 < f z := by
  have hc : ContinuousOn f (Set.Icc 0 z) := fun x hx =>
    (hd x ⟨hx.1, lt_of_le_of_lt hx.2 hz1⟩).continuousAt.continuousWithinAt
  obtain ⟨c, hc', hceq⟩ := exists_hasDerivAt_eq_slope f f' hz0 hc
    (fun x hx => hd x ⟨le_of_lt hx.1, lt_trans hx.2 hz1⟩)
  have hpos : 0 < f' c := hp c ⟨hc'.1, lt_trans hc'.2 hz1⟩
  rw [hceq, h0, sub_zero, sub_zero, lt_div_iff₀ hz0, zero_mul] at hpos
  exact hpos

/-! ### The symmetric entropy function `E` -/

/-- `E(s) = (1+s)log(1+s) + (1-s)log(1-s)`; it satisfies `ψ(a) = -log 2 + E(√(1-4a))/2`. -/
noncomputable def entSym (s : ℝ) : ℝ := (1 + s) * Real.log (1 + s) + (1 - s) * Real.log (1 - s)

/-- `E'(s) = log(1+s) - log(1-s) = 2 artanh s`, the derivative of `entSym` on `(-1,1)`. -/
noncomputable def entSym' (s : ℝ) : ℝ := Real.log (1 + s) - Real.log (1 - s)

@[simp] theorem entSym'_zero : entSym' 0 = 0 := by simp [entSym']

/-- The derivative of `E` on `(-1,1)`. -/
theorem hasDerivAt_entSym {s : ℝ} (h1 : -1 < s) (h2 : s < 1) :
    HasDerivAt entSym (entSym' s) s := by
  have hp : (0:ℝ) < 1 + s := by linarith
  have hm : (0:ℝ) < 1 - s := by linarith
  have hpne : (1:ℝ) + s ≠ 0 := hp.ne'
  have hmne : (1:ℝ) - s ≠ 0 := hm.ne'
  have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
    simpa using (hasDerivAt_id s).const_add (1:ℝ)
  have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1:ℝ)
  have hla : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
    simpa using ha.log hpne
  have hlb : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - s)) s := by
    simpa using hb.log hmne
  have h := (ha.mul hla).add (hb.mul hlb)
  have hval : 1 * Real.log (1 + s) + (1 + s) * (1 / (1 + s)) +
      (-1 * Real.log (1 - s) + (1 - s) * (-1 / (1 - s))) = entSym' s := by
    rw [entSym']; field_simp; ring
  rw [show entSym = fun x : ℝ => (1 + x) * Real.log (1 + x) + (1 - x) * Real.log (1 - x) from rfl,
    ← hval]
  exact h

/-- The derivative of `E'` on `(-1,1)`: `E''(s) = 2/(1-s²)`. -/
theorem hasDerivAt_entSym' {s : ℝ} (h1 : -1 < s) (h2 : s < 1) :
    HasDerivAt entSym' (2 / (1 - s ^ 2)) s := by
  have hp : (0:ℝ) < 1 + s := by linarith
  have hm : (0:ℝ) < 1 - s := by linarith
  have hpne : (1:ℝ) + s ≠ 0 := hp.ne'
  have hmne : (1:ℝ) - s ≠ 0 := hm.ne'
  have ha : HasDerivAt (fun x : ℝ => 1 + x) 1 s := by
    simpa using (hasDerivAt_id s).const_add (1:ℝ)
  have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub (1:ℝ)
  have hla : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + s)) s := by
    simpa using ha.log hpne
  have hlb : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - s)) s := by
    simpa using hb.log hmne
  have h := hla.sub hlb
  have hval : 1 / (1 + s) - -1 / (1 - s) = 2 / (1 - s ^ 2) := by
    have : (1:ℝ) - s ^ 2 = (1 + s) * (1 - s) := by ring
    rw [this]; field_simp; ring
  rw [show entSym' = fun x : ℝ => Real.log (1 + x) - Real.log (1 - x) from rfl, ← hval]
  exact h

/-- `artanh s > s` on `(0,1)`, in the form `E'(s) > 2s`. -/
theorem two_mul_lt_entSym' {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) : 2 * s < entSym' s := by
  have key : 0 < entSym' s - 2 * s := by
    refine pos_of_hasDerivAt_pos (f := fun x => entSym' x - 2 * x)
      (f' := fun x => 2 / (1 - x ^ 2) - 2) (by simp) ?_ ?_ hs0 hs1
    · intro x hx
      exact (hasDerivAt_entSym' (by linarith [hx.1]) hx.2).sub
        (by simpa using (hasDerivAt_id x).const_mul (2:ℝ))
    · intro x hx
      have h1 : (0:ℝ) < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      have h2 : (1:ℝ) - x ^ 2 < 1 := by nlinarith [hx.1]
      have : (2:ℝ) < 2 / (1 - x ^ 2) := by
        rw [lt_div_iff₀ h1]; nlinarith
      linarith
  linarith

/-- **The analytic core of `lem:eta-convex`.**  For `0 < z < 1`,
`2z - (1-z²) E'(z) > z³`, i.e. `z - (1-z²) artanh z > z³/2`. -/
theorem entSym'_key {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    z ^ 3 < 2 * z - (1 - z ^ 2) * entSym' z := by
  have key : 0 < 2 * z - (1 - z ^ 2) * entSym' z - z ^ 3 := by
    refine pos_of_hasDerivAt_pos (f := fun x => 2 * x - (1 - x ^ 2) * entSym' x - x ^ 3)
      (f' := fun x => x * (2 * entSym' x - 3 * x)) (by simp) ?_ ?_ hz0 hz1
    · intro x hx
      have hx1 : x < 1 := hx.2
      have hx' : (-1:ℝ) < x := by linarith [hx.1]
      have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2:ℝ)
      have h2 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := by
        simpa using ((hasDerivAt_pow 2 x).const_sub 1)
      have h3 : HasDerivAt entSym' (2 / (1 - x ^ 2)) x := hasDerivAt_entSym' hx' hx1
      have h4 : HasDerivAt (fun y : ℝ => y ^ 3) (3 * x ^ 2) x := by
        simpa using hasDerivAt_pow 3 x
      have h := (h1.sub (h2.mul h3)).sub h4
      have hne : (1:ℝ) - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      have hval : 2 - (-(2 * x) * entSym' x + (1 - x ^ 2) * (2 / (1 - x ^ 2))) - 3 * x ^ 2
          = x * (2 * entSym' x - 3 * x) := by field_simp; ring
      rw [← hval]
      exact h
    · intro x hx
      have := two_mul_lt_entSym' hx.1 hx.2
      nlinarith [hx.1]
  linarith

/-! ### `ψ` in terms of `E` -/

/-- **`ψ(a) = g((1+√(1-4a))/2)`.** -/
noncomputable def psi (a : ℝ) : ℝ := entIntegrand ((1 + Real.sqrt (1 - 4 * a)) / 2)

/-- `g(1-t) = g(t)`: the entropy integrand is symmetric about `1/2`. -/
private theorem entIntegrand_one_sub (t : ℝ) : entIntegrand (1 - t) = entIntegrand t := by
  rw [entIntegrand, entIntegrand, show (1:ℝ) - (1 - t) = t from by ring]
  ring

/-- `g((1+z)/2) = -log 2 + E(z)/2` for `z ≥ 0`. -/
theorem entIntegrand_half_add {z : ℝ} (hz : 0 ≤ z) :
    entIntegrand ((1 + z) / 2) = -Real.log 2 + entSym z / 2 := by
  have hp : (0:ℝ) < 1 + z := by linarith
  rcases eq_or_ne z 1 with h1 | h1
  · subst h1
    rw [entIntegrand, entSym]
    norm_num
  · have hm : (1:ℝ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
    rw [entIntegrand, entSym, show (1:ℝ) - (1 + z) / 2 = (1 - z) / 2 from by ring,
      Real.log_div hp.ne' (two_ne_zero), Real.log_div hm (two_ne_zero)]
    ring

/-- `ψ(a) = -log 2 + E(√(1-4a))/2`, for every real `a`. -/
theorem psi_eq (a : ℝ) : psi a = -Real.log 2 + entSym (Real.sqrt (1 - 4 * a)) / 2 := by
  rw [psi]
  exact entIntegrand_half_add (Real.sqrt_nonneg _)

/-- `g(t) = ψ(t(1-t))` on `[0,1]`. -/
theorem psi_mul_one_sub {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    psi (t * (1 - t)) = entIntegrand t := by
  -- `ht` is not needed: `1 - 4t(1-t) = (1-2t)²` and `g(1-t) = g(t)` hold for all `t`
  have _ht := ht
  rw [psi, show 1 - 4 * (t * (1 - t)) = (1 - 2 * t) ^ 2 from by ring, Real.sqrt_sq_eq_abs]
  rcases le_or_gt t (1 / 2) with hc | hc
  · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ 1 - 2 * t),
      show (1 + (1 - 2 * t)) / 2 = 1 - t from by ring]
    exact entIntegrand_one_sub t
  · rw [abs_of_neg (by linarith : (1:ℝ) - 2 * t < 0),
      show (1 + -(1 - 2 * t)) / 2 = t from by ring]

/-- `ψ` is continuous on all of `ℝ`. -/
theorem continuous_psi : Continuous psi := by
  rw [show psi = fun a : ℝ => entIntegrand ((1 + Real.sqrt (1 - 4 * a)) / 2) from rfl]
  exact continuous_entIntegrand.comp (by fun_prop)

/-- `ψ` is continuous on `[0,1/4]`. -/
theorem continuousOn_psi : ContinuousOn psi (Set.Icc (0:ℝ) (1 / 4)) :=
  continuous_psi.continuousOn

/-- `ψ` is measurable. -/
theorem measurable_psi : Measurable psi := continuous_psi.measurable

/-! ### The first two derivatives of `ψ` -/

/-- `ψ'(a) = -E'(z)/z` with `z = √(1-4a)`, extended by its limit `-2` at `a = 1/4`. -/
noncomputable def psiDeriv (a : ℝ) : ℝ :=
  if a = 1 / 4 then -2 else -(entSym' (Real.sqrt (1 - 4 * a)) / Real.sqrt (1 - 4 * a))

/-- `ψ''(a) = 2(2z/(1-z²) - E'(z))/z³` with `z = √(1-4a)` and `1 - z² = 4a`. -/
noncomputable def psiSecond (a : ℝ) : ℝ :=
  2 * (2 * Real.sqrt (1 - 4 * a) / (4 * a) - entSym' (Real.sqrt (1 - 4 * a))) /
    Real.sqrt (1 - 4 * a) ^ 3

/-- The derivative of `a ↦ √(1-4a)` for `a < 1/4`. -/
theorem hasDerivAt_sqrtAux {a : ℝ} (ha : a < 1 / 4) :
    HasDerivAt (fun x : ℝ => Real.sqrt (1 - 4 * x)) (-2 / Real.sqrt (1 - 4 * a)) a := by
  have hpos : (0:ℝ) < 1 - 4 * a := by linarith
  have hzpos : 0 < Real.sqrt (1 - 4 * a) := Real.sqrt_pos.mpr hpos
  have hin : HasDerivAt (fun x : ℝ => 1 - 4 * x) (-4) a := by
    simpa using ((hasDerivAt_id a).const_mul (4:ℝ)).const_sub (1:ℝ)
  have h := hin.sqrt (by simpa using hpos.ne')
  have hval : (-4 : ℝ) / (2 * Real.sqrt (1 - 4 * a)) = -2 / Real.sqrt (1 - 4 * a) := by
    field_simp; norm_num
  rwa [hval] at h

/-- `√(1-4a) ∈ (0,1)` for `a ∈ (0,1/4)`. -/
theorem sqrtAux_mem {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 4) :
    0 < Real.sqrt (1 - 4 * a) ∧ Real.sqrt (1 - 4 * a) < 1 := by
  refine ⟨Real.sqrt_pos.mpr (by linarith), ?_⟩
  calc Real.sqrt (1 - 4 * a) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    _ = 1 := Real.sqrt_one

/-- **The first derivative of `ψ`** on `(0,1/4)`. -/
theorem hasDerivAt_psi {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 4) :
    HasDerivAt psi (psiDeriv a) a := by
  obtain ⟨hz0, hz1⟩ := sqrtAux_mem ha0 ha1
  have hzne : Real.sqrt (1 - 4 * a) ≠ 0 := hz0.ne'
  have h1 : HasDerivAt entSym (entSym' (Real.sqrt (1 - 4 * a))) (Real.sqrt (1 - 4 * a)) :=
    hasDerivAt_entSym (by linarith) hz1
  have h2 := h1.comp a (hasDerivAt_sqrtAux ha1)
  have h3 := (h2.div_const 2).const_add (-Real.log 2)
  have hval : (entSym' (Real.sqrt (1 - 4 * a)) * (-2 / Real.sqrt (1 - 4 * a))) / 2
      = psiDeriv a := by
    rw [psiDeriv, if_neg (ne_of_lt ha1)]
    field_simp
  rw [show psi = fun x : ℝ => -Real.log 2 + entSym (Real.sqrt (1 - 4 * x)) / 2 from
      funext psi_eq, ← hval]
  simpa [Function.comp_def] using h3

/-- The algebraic identity behind `ψ''`: with `z = √(1-4a)` and `A = 1 - z² = 4a`,
`-((E''(z)z - E'(z))/z²)·(-2/z) = 2(2z/A - E'(z))/z³`. -/
theorem psiSecond_aux {z w A : ℝ} (hz : z ≠ 0) (hzA : 1 - z ^ 2 = A) (hA : A ≠ 0) :
    -((2 / (1 - z ^ 2) * z - w * 1) / z ^ 2) * (-2 / z) = 2 * (2 * z / A - w) / z ^ 3 := by
  subst hzA
  field_simp

/-- **The second derivative of `ψ`** on `(0,1/4)`. -/
theorem hasDerivAt_psiDeriv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 4) :
    HasDerivAt psiDeriv (psiSecond a) a := by
  obtain ⟨hz0, hz1⟩ := sqrtAux_mem ha0 ha1
  have hzne : Real.sqrt (1 - 4 * a) ≠ 0 := hz0.ne'
  have hz2 : (1:ℝ) - Real.sqrt (1 - 4 * a) ^ 2 = 4 * a := by
    rw [Real.sq_sqrt (by linarith : (0:ℝ) ≤ 1 - 4 * a)]; ring
  -- the outer function `φ(s) = -(E'(s)/s)`
  have hφ := (((hasDerivAt_entSym' (s := Real.sqrt (1 - 4 * a)) (by linarith) hz1).div
    (hasDerivAt_id (Real.sqrt (1 - 4 * a))) hzne)).neg
  have hcomp := hφ.comp a (hasDerivAt_sqrtAux ha1)
  -- identify the value with `psiSecond a`
  have hval := psiSecond_aux (w := entSym' (Real.sqrt (1 - 4 * a))) hzne hz2 (by positivity)
  rw [psiSecond, ← hval]
  -- `psiDeriv` agrees with `φ ∘ √(1-4·)` near `a`
  refine HasDerivAt.congr_of_eventuallyEq (by simpa [Function.comp_def] using hcomp) ?_
  filter_upwards [isOpen_ne.mem_nhds (ne_of_lt ha1 : a ≠ 1 / 4)] with x hx
  rw [psiDeriv, if_neg hx]

/-! ### `lem:eta-convex` -/

/-- **`lem:eta-convex`, the second-derivative bound.**  `2ψ''(a) ≥ 1/a` on `(0,1/4)`. -/
theorem one_div_le_two_mul_psiSecond {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 4) :
    1 / a ≤ 2 * psiSecond a := by
  obtain ⟨z, hz⟩ : ∃ z, z = Real.sqrt (1 - 4 * a) := ⟨_, rfl⟩
  obtain ⟨hz0, hz1⟩ := sqrtAux_mem ha0 ha1
  rw [← hz] at hz0 hz1
  have hzne : z ≠ 0 := hz0.ne'
  have hz2 : z ^ 2 = 1 - 4 * a := by rw [hz]; exact Real.sq_sqrt (by linarith)
  have h4a : (4:ℝ) * a = 1 - z ^ 2 := by rw [hz2]; ring
  have hsplit : 2 * psiSecond a - 1 / a
      = (2 * z - 4 * a * entSym' z - z ^ 3) / (a * z ^ 3) := by
    rw [psiSecond, ← hz]
    field_simp
    ring
  have hnum : 0 < 2 * z - 4 * a * entSym' z - z ^ 3 := by
    rw [h4a]; linarith [entSym'_key hz0 hz1]
  have hden : 0 < a * z ^ 3 := by positivity
  have : 0 < 2 * psiSecond a - 1 / a := by rw [hsplit]; exact div_pos hnum hden
  linarith

/-- `ψ'' > 0` on `(0,1/4)`. -/
theorem psiSecond_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 4) : 0 < psiSecond a := by
  have h := one_div_le_two_mul_psiSecond ha0 ha1
  have : (0:ℝ) < 1 / a := by positivity
  linarith

/-- `ψ' < 0` on `(0,1/4)`; in fact `ψ'(a) < -2`. -/
theorem psiDeriv_neg {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1 / 4) : psiDeriv a < 0 := by
  obtain ⟨hz0, hz1⟩ := sqrtAux_mem ha0 ha1
  have h := two_mul_lt_entSym' hz0 hz1
  rw [psiDeriv, if_neg (ne_of_lt ha1), neg_lt, neg_zero]
  exact div_pos (by linarith) hz0

/-- **`lem:eta-convex`, convexity.** -/
theorem convexOn_psi : ConvexOn ℝ (Set.Icc (0:ℝ) (1 / 4)) psi := by
  refine StrictConvexOn.convexOn ?_
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc _ _) continuousOn_psi ?_
  rw [interior_Icc]
  have hmono : StrictMonoOn psiDeriv (Set.Ioo (0:ℝ) (1 / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x hx => ((hasDerivAt_psiDeriv hx.1 hx.2).continuousAt).continuousWithinAt) ?_
    intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    rw [(hasDerivAt_psiDeriv hx.1 hx.2).deriv]
    exact psiSecond_pos hx.1 hx.2
  intro x hx y hy hxy
  rw [(hasDerivAt_psi hx.1 hx.2).deriv, (hasDerivAt_psi hy.1 hy.2).deriv]
  exact hmono hx hy hxy

/-- **`lem:eta-convex`, monotonicity.**  `ψ` is decreasing on `[0,1/4]`. -/
theorem antitoneOn_psi : AntitoneOn psi (Set.Icc (0:ℝ) (1 / 4)) := by
  refine StrictAntiOn.antitoneOn ?_
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuousOn_psi ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_psi hx.1 hx.2).deriv]
  exact psiDeriv_neg hx.1 hx.2

/-! ### The slope at the right end -/

/-- **`2ψ'(r - r²)`**: equals `2ℓ(r)/(1-2r)`, read as `-4` when `r = 1/2`. -/
noncomputable def psiSlope (r : ℝ) : ℝ :=
  if r = 1 / 2 then -4 else 2 * logOdds r / (1 - 2 * r)

/-- `ψ'(r - r²) = ℓ(r)/(1-2r)`, with the value `-2` at `r = 1/2`. -/
theorem psiDeriv_eq_psiSlope {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    psiDeriv (r - r ^ 2) = psiSlope r / 2 := by
  rcases eq_or_ne r (1 / 2) with h | h
  · subst h
    norm_num [psiDeriv, psiSlope]
  · have hd2 : (1:ℝ) - 2 * r ≠ 0 := fun hc => h (by linarith)
    have hne : r - r ^ 2 ≠ 1 / 4 := by
      intro hc
      have h2 : (2 * r - 1) ^ 2 = 0 := by linear_combination (-4 : ℝ) * hc
      exact hd2 (by linarith [sq_eq_zero_iff.mp h2])
    have hsq : Real.sqrt (1 - 4 * (r - r ^ 2)) = |1 - 2 * r| := by
      rw [show 1 - 4 * (r - r ^ 2) = (1 - 2 * r) ^ 2 from by ring, Real.sqrt_sq_eq_abs]
    have hlog : Real.log r - Real.log (1 - r) = logOdds r := by
      rw [logOdds, Real.log_div hr0.ne' (by linarith : (1:ℝ) - r ≠ 0)]
    rw [psiDeriv, if_neg hne, hsq, psiSlope, if_neg h]
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have habs : |1 - 2 * r| = 1 - 2 * r := abs_of_pos (by linarith)
      have hval : entSym' (1 - 2 * r) = -logOdds r := by
        rw [entSym', show (1:ℝ) + (1 - 2 * r) = 2 * (1 - r) from by ring,
          show (1:ℝ) - (1 - 2 * r) = 2 * r from by ring,
          Real.log_mul two_ne_zero (by linarith : (1:ℝ) - r ≠ 0),
          Real.log_mul two_ne_zero hr0.ne', ← hlog]
        ring
      rw [habs, hval]
      field_simp
    · have habs : |1 - 2 * r| = 2 * r - 1 := by
        rw [abs_of_neg (by linarith : (1:ℝ) - 2 * r < 0)]; ring
      have hval : entSym' (2 * r - 1) = logOdds r := by
        rw [entSym', show (1:ℝ) + (2 * r - 1) = 2 * r from by ring,
          show (1:ℝ) - (2 * r - 1) = 2 * (1 - r) from by ring,
          Real.log_mul two_ne_zero hr0.ne',
          Real.log_mul two_ne_zero (by linarith : (1:ℝ) - r ≠ 0), ← hlog]
        ring
      have hd : (2:ℝ) * r - 1 ≠ 0 := fun hc => h (by linarith)
      rw [habs, hval]
      field_simp
      ring

/-- `E'(s)/s → 2` as `s → 0`: the limit behind the value `psiSlope (1/2) = -4`. -/
theorem entSym'_slope_tendsto :
    Tendsto (fun s : ℝ => entSym' s / s) (𝓝[≠] (0:ℝ)) (𝓝 2) := by
  have h : HasDerivAt entSym' (2 / (1 - (0:ℝ) ^ 2)) 0 :=
    hasDerivAt_entSym' (by norm_num) (by norm_num)
  rw [show (2:ℝ) / (1 - (0:ℝ) ^ 2) = 2 from by norm_num] at h
  simpa [slope_fun_def_field, sub_zero] using h.tendsto_slope

/-- `ψ'` is continuous from the left on `(0,1/4]`; at the right endpoint this is the limit
`ψ'(a) → -2` as `a → 1/4⁻`. -/
theorem psiDeriv_tendsto_left {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 4) :
    Tendsto psiDeriv (𝓝[<] a) (𝓝 (psiDeriv a)) := by
  rcases lt_or_eq_of_le ha1 with h | h
  · exact ((hasDerivAt_psiDeriv ha0 h).continuousAt).continuousWithinAt
  · have hval : psiDeriv a = -2 := by rw [psiDeriv, if_pos h]
    rw [hval]
    have hs : Tendsto (fun x : ℝ => Real.sqrt (1 - 4 * x)) (𝓝[<] a) (𝓝[≠] (0:ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have hc : Continuous (fun x : ℝ => Real.sqrt (1 - 4 * x)) := by fun_prop
        have h0 : Real.sqrt (1 - 4 * a) = 0 := by rw [h]; norm_num
        simpa [h0] using (hc.tendsto a).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with x hx
        have hx' : x < a := hx
        rw [h] at hx'
        exact ne_of_gt (Real.sqrt_pos.mpr (by linarith))
    have hlim : Tendsto (fun x : ℝ =>
        -(entSym' (Real.sqrt (1 - 4 * x)) / Real.sqrt (1 - 4 * x))) (𝓝[<] a) (𝓝 (-2)) := by
      simpa [Function.comp_def] using (entSym'_slope_tendsto.comp hs).neg
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : x < a := hx
    rw [h] at hx'
    rw [psiDeriv, if_neg (ne_of_lt hx')]

/-! ### The strict convexity used in `prop:P3-strict` -/

/-- `g` has derivative `ℓ` on `(0,1)`. -/
private theorem hasDerivAt_entIntegrand {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt entIntegrand (logOdds t) t := by
  have h1t : (0:ℝ) < 1 - t := by linarith
  have htne : t ≠ 0 := ht0.ne'
  have h1tne : (1:ℝ) - t ≠ 0 := h1t.ne'
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1:ℝ)
  have hl1 : HasDerivAt (fun x : ℝ => Real.log x) (1 / t) t := by simpa using hid.log htne
  have hl2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
    simpa using hsub.log h1tne
  have h := (hid.mul hl1).add (hsub.mul hl2)
  have hval : 1 * Real.log t + t * (1 / t) +
      (-1 * Real.log (1 - t) + (1 - t) * (-1 / (1 - t))) = logOdds t := by
    rw [logOdds, Real.log_div htne h1tne]; field_simp; ring
  rw [show entIntegrand = fun x : ℝ => x * Real.log x + (1 - x) * Real.log (1 - x) from rfl, ← hval]
  exact h

/-- `ℓ` has derivative `1/(t(1-t))` on `(0,1)`. -/
private theorem hasDerivAt_logOdds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt logOdds (1 / (t * (1 - t))) t := by
  have h1t : (0:ℝ) < 1 - t := by linarith
  have htne : t ≠ 0 := ht0.ne'
  have h1tne : (1:ℝ) - t ≠ 0 := h1t.ne'
  have hid : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
  have hsub : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
    simpa using (hasDerivAt_id t).const_sub (1:ℝ)
  have hdiv : HasDerivAt (fun x : ℝ => x / (1 - x)) ((1 * (1 - t) - t * -1) / (1 - t) ^ 2) t :=
    hid.div hsub h1tne
  have h := hdiv.log (div_pos ht0 h1t).ne'
  have hval : ((1 * (1 - t) - t * -1) / (1 - t) ^ 2) / (t / (1 - t)) = 1 / (t * (1 - t)) := by
    field_simp; ring
  rw [show logOdds = fun x : ℝ => Real.log (x / (1 - x)) from rfl, ← hval]
  exact h

/-- `F_r(σ) = 2ψ(σ - r²) - g(σ)`, the function of `prop:P3-strict`. -/
noncomputable def P3Fun (r σ : ℝ) : ℝ := 2 * psi (σ - r ^ 2) - entIntegrand σ

/-- `F_r'(σ) = 2ψ'(σ - r²) - ℓ(σ)`. -/
noncomputable def P3Deriv (r σ : ℝ) : ℝ := 2 * psiDeriv (σ - r ^ 2) - logOdds σ

/-- `F_r` is continuous. -/
theorem continuous_P3Fun (r : ℝ) : Continuous (P3Fun r) := by
  rw [show P3Fun r = fun σ : ℝ => 2 * psi (σ - r ^ 2) - entIntegrand σ from rfl]
  exact (continuous_const.mul (continuous_psi.comp (by fun_prop))).sub continuous_entIntegrand

/-- `F_r(r) = g(r)`. -/
theorem P3Fun_right {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : P3Fun r r = entIntegrand r := by
  rw [P3Fun, show r - r ^ 2 = r * (1 - r) from by ring, psi_mul_one_sub ⟨hr0, hr1⟩]
  ring

/-- `F_r` has derivative `F_r'` on `(r², r)`. -/
theorem hasDerivAt_P3Fun {r s : ℝ} (hr1 : r < 1) (hs : s ∈ Set.Ioo (r ^ 2) r) :
    HasDerivAt (P3Fun r) (P3Deriv r s) s := by
  have hq : r - r ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
  have h1 : 0 < s - r ^ 2 := by linarith [hs.1]
  have h2 : s - r ^ 2 < 1 / 4 := by linarith [hs.2]
  have hs0 : 0 < s := lt_of_le_of_lt (sq_nonneg r) hs.1
  have hs1 : s < 1 := lt_trans hs.2 hr1
  have hshift : HasDerivAt (fun x : ℝ => x - r ^ 2) 1 s := by
    simpa using (hasDerivAt_id s).sub_const (r ^ 2)
  have hcomp : HasDerivAt (fun x : ℝ => psi (x - r ^ 2)) (psiDeriv (s - r ^ 2)) s := by
    simpa [Function.comp_def] using (hasDerivAt_psi h1 h2).comp s hshift
  rw [show P3Fun r = fun σ : ℝ => 2 * psi (σ - r ^ 2) - entIntegrand σ from rfl, P3Deriv]
  exact (hcomp.const_mul 2).sub (hasDerivAt_entIntegrand hs0 hs1)

/-- `F_r'` has a positive derivative on `(r², r)`: this is where `2ψ'' ≥ 1/a` is used. -/
theorem hasDerivAt_P3Deriv {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs : s ∈ Set.Ioo (r ^ 2) r) :
    HasDerivAt (P3Deriv r) (2 * psiSecond (s - r ^ 2) - 1 / (s * (1 - s))) s ∧
      0 < 2 * psiSecond (s - r ^ 2) - 1 / (s * (1 - s)) := by
  have hq : r - r ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
  have h1 : 0 < s - r ^ 2 := by linarith [hs.1]
  have h2 : s - r ^ 2 < 1 / 4 := by linarith [hs.2]
  have hs0 : 0 < s := lt_of_le_of_lt (sq_nonneg r) hs.1
  have hs1 : s < 1 := lt_trans hs.2 hr1
  constructor
  · have hshift : HasDerivAt (fun x : ℝ => x - r ^ 2) 1 s := by
      simpa using (hasDerivAt_id s).sub_const (r ^ 2)
    have hcomp : HasDerivAt (fun x : ℝ => psiDeriv (x - r ^ 2)) (psiSecond (s - r ^ 2)) s := by
      simpa [Function.comp_def] using (hasDerivAt_psiDeriv h1 h2).comp s hshift
    rw [show P3Deriv r = fun σ : ℝ => 2 * psiDeriv (σ - r ^ 2) - logOdds σ from rfl]
    exact (hcomp.const_mul 2).sub (hasDerivAt_logOdds hs0 hs1)
  · have hk := one_div_le_two_mul_psiSecond h1 h2
    have hprod : (0:ℝ) < s * (1 - s) := mul_pos hs0 (by linarith)
    have hcmp : 1 / (s * (1 - s)) < 1 / (s - r ^ 2) := by
      rw [div_lt_div_iff₀ hprod h1]
      nlinarith [hs.2, hs0, hr0]
    linarith

/-- **Strict convexity of `F(σ) = 2ψ(σ-r²) - g(σ)` on `[r²,r]`**, in tangent-line form:
`F(σ) > F(r) + F'(r)(σ - r)`, where `F(r) = g(r)` and `F'(r) = 2ψ'(r-r²) - ℓ(r)`.
This is the analytic heart of `prop:P3-strict`. -/
theorem P3_tangent_lt {r σ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hσ : r ^ 2 ≤ σ) (hσr : σ < r) :
    entIntegrand r + (psiSlope r - logOdds r) * (σ - r) < 2 * psi (σ - r ^ 2) - entIntegrand σ := by
  have hq0 : 0 < r - r ^ 2 := by nlinarith
  have hq : r - r ^ 2 ≤ 1 / 4 := by nlinarith [sq_nonneg (r - 1 / 2)]
  -- `F_r'` is strictly increasing on `(r², r)`
  have hmono : StrictMonoOn (P3Deriv r) (Set.Ioo (r ^ 2) r) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun x hx => ((hasDerivAt_P3Deriv hr0 hr1 hx).1.continuousAt).continuousWithinAt) ?_
    intro x hx
    rw [isOpen_Ioo.interior_eq] at hx
    rw [(hasDerivAt_P3Deriv hr0 hr1 hx).1.deriv]
    exact (hasDerivAt_P3Deriv hr0 hr1 hx).2
  -- `F_r'(σ) → psiSlope r - ℓ(r)` as `σ → r⁻`
  have hlim : Tendsto (P3Deriv r) (𝓝[<] r) (𝓝 (psiSlope r - logOdds r)) := by
    have h1 : Tendsto (fun x : ℝ => x - r ^ 2) (𝓝[<] r) (𝓝[<] (r - r ^ 2)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨((continuous_id.sub continuous_const).tendsto r).mono_left nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with x hx
      have : x < r := hx
      simpa using by linarith
    have h2 := psiDeriv_tendsto_left hq0 hq
    have h3 : Tendsto (fun x : ℝ => psiDeriv (x - r ^ 2)) (𝓝[<] r) (𝓝 (psiSlope r / 2)) := by
      rw [← psiDeriv_eq_psiSlope hr0 hr1]
      exact h2.comp h1
    have h4 : Tendsto logOdds (𝓝[<] r) (𝓝 (logOdds r)) :=
      ((hasDerivAt_logOdds hr0 hr1).continuousAt).continuousWithinAt
    have h5 := (h3.const_mul 2).sub h4
    rw [show (2:ℝ) * (psiSlope r / 2) - logOdds r = psiSlope r - logOdds r from by ring] at h5
    exact h5
  -- hence `F_r' ≤ psiSlope r - ℓ(r)` on `(r², r)`
  have hbound : ∀ x ∈ Set.Ioo (r ^ 2) r, P3Deriv r x ≤ psiSlope r - logOdds r := by
    intro x hx
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hx.2] with y hy
    exact le_of_lt (hmono hx ⟨lt_trans hx.1 hy.1, hy.2⟩ hy.1)
  -- mean value theorem on `[σ, r]`
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (P3Fun r) (P3Deriv r) hσr
    (continuous_P3Fun r).continuousOn
    (fun x hx => hasDerivAt_P3Fun hr1 ⟨lt_of_le_of_lt hσ hx.1, hx.2⟩)
  have hξmem : ξ ∈ Set.Ioo (r ^ 2) r := ⟨lt_of_le_of_lt hσ hξ.1, hξ.2⟩
  -- strictly below the limiting slope
  have hηmem : (ξ + r) / 2 ∈ Set.Ioo (r ^ 2) r := by
    constructor <;> [linarith [hξmem.1, hξ.2]; linarith [hξ.2]]
  have hstrict : P3Deriv r ξ < psiSlope r - logOdds r :=
    lt_of_lt_of_le (hmono hξmem hηmem (by linarith [hξ.2])) (hbound _ hηmem)
  rw [hξeq, div_lt_iff₀ (by linarith : (0:ℝ) < r - σ)] at hstrict
  rw [P3Fun_right hr0.le hr1.le] at hstrict
  have hFσ : P3Fun r σ = 2 * psi (σ - r ^ 2) - entIntegrand σ := rfl
  rw [hFσ] at hstrict
  nlinarith [hstrict]

end UpperTailPhaseBoundaries.Paths
