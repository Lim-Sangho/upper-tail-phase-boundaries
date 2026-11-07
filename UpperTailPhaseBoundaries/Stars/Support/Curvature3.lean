import UpperTailPhaseBoundaries.Stars.Support.PolyDeriv
import UpperTailPhaseBoundaries.Stars.Support.PsiBridge

/-!
# The curvature of the variance term for `K_{1,3}` (`lem:K13-C-curvature`)

For `k = 3` the variance bound of `lem:star-variance` contributes
`𝒱₃(s) = (s - α₃(s))²(1-s)/(2s)` to `eq:star-reduction`, where `α₃(s) ∈ [0,s]` is defined by
`eq:alpha-definition`.  Writing `𝒞(s,α) = (s-α)²(1-s)/(2s)` and using the implicit derivatives

`α' = (1+α+α²)/((1-s)(1+2α))`,  `α'' = 6α(1+α)(1+α+α²)/((1-s)²(1+2α)³)`,

the second derivative of `𝒱₃` is `𝔠(s, α₃(s))` for the explicit rational function
`𝔠 = 𝒞_ss + 2α'𝒞_{sα} + α'²𝒞_{αα} + α''𝒞_α` implemented here as `curvC2`.  The main results are
that `curvC2 s ·` is antitone on `[0,s]` and that `curvC2 s s = 9s³/((1-s)(1+2s)²)`.

The parametrization of `eq:alpha-definition` used below runs over `α` rather than over `s`:
with `R = r^k`, `sOf R α = (α + α² + R)/(1 + α + α²)` is the value of `s` attached to `α`, and
`alV R α = 𝒞(sOf R α, α)`, `alE1 R α = (𝒞_s + 𝒞_α α')(sOf R α, α)`.
-/

namespace UpperTailPhaseBoundaries.Stars

/-! ### The two-variable curvature `𝔠(s,α)` -/

/-- Numerator of `𝔠(s,α)`, a polynomial of degree five in `α`. -/
noncomputable def ccNum (s a : ℝ) : ℝ :=
  (-s ^ 4 - s ^ 3 - s ^ 2) + (-6 * s ^ 4 + 2 * s ^ 3 - 4 * s ^ 2 + 2 * s) * a
    + (-12 * s ^ 4 + 6 * s ^ 3 - 13 * s ^ 2 + 11 * s - 1) * a ^ 2
    + (-8 * s ^ 4 + 4 * s ^ 3 - 20 * s ^ 2 + 24 * s - 6) * a ^ 3
    + (-2 * s ^ 3 - 17 * s ^ 2 + 28 * s - 12) * a ^ 4
    + (-8 * s ^ 2 + 16 * s - 8) * a ^ 5

/-- Denominator of `𝔠(s,α)`. -/
noncomputable def ccDen (s a : ℝ) : ℝ := s ^ 3 * (2 * a + 1) ^ 3 * (s - 1)

/-- **`𝔠(s,α)`**, the second derivative of `𝒱₃` expressed in `(s,α)`. -/
noncomputable def curvC2 (s a : ℝ) : ℝ := ccNum s a / ccDen s a

/-- The derivative of `ccNum s ·`. -/
noncomputable def ccNumDer (s a : ℝ) : ℝ :=
  (-6 * s ^ 4 + 2 * s ^ 3 - 4 * s ^ 2 + 2 * s)
    + 2 * (-12 * s ^ 4 + 6 * s ^ 3 - 13 * s ^ 2 + 11 * s - 1) * a
    + 3 * (-8 * s ^ 4 + 4 * s ^ 3 - 20 * s ^ 2 + 24 * s - 6) * a ^ 2
    + 4 * (-2 * s ^ 3 - 17 * s ^ 2 + 28 * s - 12) * a ^ 3
    + 5 * (-8 * s ^ 2 + 16 * s - 8) * a ^ 4

/-- The derivative of `ccDen s ·`. -/
noncomputable def ccDenDer (s a : ℝ) : ℝ := 6 * s ^ 3 * (2 * a + 1) ^ 2 * (s - 1)

/-- The polynomial `𝔐` with `∂_α𝔠 = -2𝔐/(s³(1+2α)⁴(s-1))`. -/
noncomputable def ccM (s a : ℝ) : ℝ :=
  16 * a ^ 5 * s ^ 2 - 32 * a ^ 5 * s + 16 * a ^ 5 + 2 * a ^ 4 * s ^ 3 + 37 * a ^ 4 * s ^ 2
    - 68 * a ^ 4 * s + 32 * a ^ 4 + 4 * a ^ 3 * s ^ 3 + 34 * a ^ 3 * s ^ 2 - 56 * a ^ 3 * s
    + 24 * a ^ 3 + 17 * a ^ 2 * s ^ 2 - 25 * a ^ 2 * s + 8 * a ^ 2 - 2 * a * s ^ 3
    + 5 * a * s ^ 2 - 7 * a * s + a - 4 * s ^ 3 - s ^ 2 - s

/-- The Bernstein form of `-𝔐(1-α)²` from `lem:K13-C-curvature`. -/
noncomputable def ccBern (s a : ℝ) : ℝ :=
  (9 * a ^ 4 * (1 + a) * (1 + 2 * a)) * (1 - s) ^ 3
    + (16 * a ^ 6 + 27 * a ^ 5 + 27 * a ^ 4 + 28 * a ^ 3 + 27 * a ^ 2 + 9 * a + 1)
      * ((s - a) * (1 - s) ^ 2)
    + (3 * (a ^ 2 + a + 1) * (4 * a ^ 2 + 7 * a + 1)) * ((s - a) ^ 2 * (1 - s))
    + (3 * (a + 2) * (a ^ 2 + a + 1)) * (s - a) ^ 3

theorem ccM_mul_sq (s a : ℝ) : ccM s a * (1 - a) ^ 2 = -ccBern s a := by
  unfold ccM ccBern; ring

theorem ccBern_nonneg {s a : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs1 : s ≤ 1) :
    0 ≤ ccBern s a := by
  have h1 : (0:ℝ) ≤ 1 - s := by linarith
  have h2 : (0:ℝ) ≤ s - a := by linarith
  unfold ccBern
  have t0 : (0:ℝ) ≤ (9 * a ^ 4 * (1 + a) * (1 + 2 * a)) * (1 - s) ^ 3 := by positivity
  have t1 : (0:ℝ) ≤ (16 * a ^ 6 + 27 * a ^ 5 + 27 * a ^ 4 + 28 * a ^ 3 + 27 * a ^ 2 + 9 * a + 1)
      * ((s - a) * (1 - s) ^ 2) := by positivity
  have t2 : (0:ℝ) ≤ (3 * (a ^ 2 + a + 1) * (4 * a ^ 2 + 7 * a + 1)) * ((s - a) ^ 2 * (1 - s)) := by
    positivity
  have t3 : (0:ℝ) ≤ (3 * (a + 2) * (a ^ 2 + a + 1)) * (s - a) ^ 3 := by positivity
  linarith

theorem ccM_nonpos {s a : ℝ} (ha : 0 ≤ a) (has : a ≤ s) (hs1 : s ≤ 1) (ha1 : a < 1) :
    ccM s a ≤ 0 := by
  have hb := ccBern_nonneg ha has hs1
  have hsq : (0:ℝ) < (1 - a) ^ 2 := by positivity
  nlinarith [ccM_mul_sq s a, hb, hsq]

/-- The derivative of the numerator of `𝔠`. -/
theorem hasDerivAt_ccNum (s a : ℝ) : HasDerivAt (ccNum s) (ccNumDer s a) a := by
  refine hasDerivAt_poly12' (-s ^ 4 - s ^ 3 - s ^ 2) (-6 * s ^ 4 + 2 * s ^ 3 - 4 * s ^ 2 + 2 * s)
    (-12 * s ^ 4 + 6 * s ^ 3 - 13 * s ^ 2 + 11 * s - 1)
    (-8 * s ^ 4 + 4 * s ^ 3 - 20 * s ^ 2 + 24 * s - 6)
    (-2 * s ^ 3 - 17 * s ^ 2 + 28 * s - 12) (-8 * s ^ 2 + 16 * s - 8) 0 0 0 0 0 0 0 a
    (fun y => by unfold ccNum; ring) (by unfold ccNumDer; ring)

/-- The derivative of the denominator of `𝔠`. -/
theorem hasDerivAt_ccDen (s a : ℝ) : HasDerivAt (ccDen s) (ccDenDer s a) a := by
  refine hasDerivAt_poly12' (s ^ 4 - s ^ 3) (6 * s ^ 4 - 6 * s ^ 3) (12 * s ^ 4 - 12 * s ^ 3)
    (8 * s ^ 4 - 8 * s ^ 3) 0 0 0 0 0 0 0 0 0 a
    (fun y => by unfold ccDen; ring) (by unfold ccDenDer; ring)

theorem ccDen_ne_zero {s a : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (ha : 2 * a + 1 ≠ 0) :
    ccDen s a ≠ 0 := by
  unfold ccDen
  have : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  positivity

theorem hasDerivAt_curvC2 {s a : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) (ha : 2 * a + 1 ≠ 0) :
    HasDerivAt (curvC2 s)
      ((ccNumDer s a * ccDen s a - ccNum s a * ccDenDer s a) / ccDen s a ^ 2) a :=
  (hasDerivAt_ccNum s a).div (hasDerivAt_ccDen s a) (ccDen_ne_zero hs0 hs1 ha)

/-- `∂_α𝔠 ≤ 0` on `0 ≤ α ≤ s < 1`, `lem:K13-C-curvature`. -/
theorem curvC2_deriv_nonpos {s a : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 ≤ a) (has : a ≤ s) :
    (ccNumDer s a * ccDen s a - ccNum s a * ccDenDer s a) / ccDen s a ^ 2 ≤ 0 := by
  have ha1 : a < 1 := lt_of_le_of_lt has hs1
  have hM := ccM_nonpos ha has hs1.le ha1
  have hid : ccNumDer s a * ccDen s a - ccNum s a * ccDenDer s a
      = -2 * ccM s a * (s ^ 3 * (2 * a + 1) ^ 2 * (s - 1)) := by
    unfold ccNumDer ccDen ccNum ccDenDer ccM; ring
  have hden : (0:ℝ) < ccDen s a ^ 2 := by
    have : ccDen s a ≠ 0 := ccDen_ne_zero hs0.ne' hs1.ne (by positivity)
    positivity
  rw [hid]
  apply div_nonpos_of_nonpos_of_nonneg _ hden.le
  have h1 : (0:ℝ) ≤ s ^ 3 * (2 * a + 1) ^ 2 := by positivity
  have hA : (0:ℝ) ≤ -2 * ccM s a := by linarith
  have hB : s ^ 3 * (2 * a + 1) ^ 2 * (s - 1) ≤ 0 :=
    mul_nonpos_iff.mpr (Or.inl ⟨h1, by linarith⟩)
  exact mul_nonpos_iff.mpr (Or.inl ⟨hA, hB⟩)

/-- `𝔠(s,s) = 9s³/((1-s)(1+2s)²)`. -/
theorem curvC2_self {s : ℝ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    curvC2 s s = 9 * s ^ 3 / ((1 - s) * (1 + 2 * s) ^ 2) := by
  by_cases hz : 2 * s + 1 = 0
  · have hs : s = -(1/2) := by linarith
    subst hs
    unfold curvC2 ccNum ccDen
    norm_num
  · have h2s : (1 + 2 * s) ≠ 0 := by intro h; exact hz (by linarith)
    have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    have h1s : (1 - s) ≠ 0 := by intro h; exact hs1' (by linarith)
    unfold curvC2 ccNum ccDen
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring

/-- **`lem:K13-C-curvature`.**  For `0 ≤ α ≤ s < 1`, `𝔠(s,α) ≥ 9s³/((1-s)(1+2s)²)`. -/
theorem curvC2_ge {s a : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 ≤ a) (has : a ≤ s) :
    9 * s ^ 3 / ((1 - s) * (1 + 2 * s) ^ 2) ≤ curvC2 s a := by
  rw [← curvC2_self hs0.ne' hs1.ne]
  have hanti : AntitoneOn (curvC2 s) (Set.Icc 0 s) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 s) ?_ ?_ ?_
    · intro x hx
      have hx0 : 0 ≤ x := hx.1
      have hx' : 2 * x + 1 ≠ 0 := by positivity
      exact ((hasDerivAt_curvC2 hs0.ne' hs1.ne hx').continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := hx.1.le
      have hx' : 2 * x + 1 ≠ 0 := by positivity
      exact ((hasDerivAt_curvC2 hs0.ne' hs1.ne hx').differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx0 : 0 ≤ x := hx.1.le
      have hx' : 2 * x + 1 ≠ 0 := by positivity
      rw [(hasDerivAt_curvC2 hs0.ne' hs1.ne hx').deriv]
      exact curvC2_deriv_nonpos hs0 hs1 hx0 hx.2.le
  exact hanti ⟨ha, has⟩ ⟨hs0.le, le_rfl⟩ has

/-! ### The `α`-parametrization of `eq:alpha-definition` -/

/-- `s(α) = (α + α² + R)/(1 + α + α²)`, the inverse of `eq:alpha-definition` for `k = 3`. -/
noncomputable def sOf (R a : ℝ) : ℝ := (a + a ^ 2 + R) / (1 + a + a ^ 2)

/-- `s'(α)`. -/
noncomputable def sDer (R a : ℝ) : ℝ := (1 - R) * (1 + 2 * a) / (1 + a + a ^ 2) ^ 2

/-- `𝒱₃(s(α)) = (s-α)²(1-s)/(2s)` written in `α`. -/
noncomputable def alV (R a : ℝ) : ℝ :=
  (R - a ^ 3) ^ 2 * (1 - R) / (2 * (a + a ^ 2 + R) * (1 + a + a ^ 2) ^ 2)

/-- Numerator of `𝒱₃'(s(α))`. -/
noncomputable def e1Num (R a : ℝ) : ℝ :=
  (-2 * R ^ 3 - R ^ 2) + (-4 * R ^ 3 - 5 * R ^ 2) * a + (-15 * R ^ 2) * a ^ 2
    + (-8 * R ^ 2 - 4 * R) * a ^ 3 + (2 * R ^ 2 - 2 * R) * a ^ 4 + (12 * R) * a ^ 5
    + (10 * R + 5) * a ^ 6 + (2 * R + 7) * a ^ 7 + 3 * a ^ 8

/-- Denominator of `𝒱₃'(s(α))`. -/
noncomputable def e1Den (R a : ℝ) : ℝ := 2 * (2 * a + 1) * (R + a ^ 2 + a) ^ 2 * (a ^ 2 + a + 1)

/-- `𝒱₃'(s(α))` written in `α`. -/
noncomputable def alE1 (R a : ℝ) : ℝ := e1Num R a / e1Den R a

theorem quad_pos (a : ℝ) : (0:ℝ) < 1 + a + a ^ 2 := by nlinarith [sq_nonneg (2 * a + 1)]

theorem sOf_pos {R a : ℝ} (ha : 0 ≤ a) (hR : 0 < R) : 0 < sOf R a := by
  unfold sOf
  have := quad_pos a
  positivity

theorem sOf_lt_one {R a : ℝ} (_ha : 0 ≤ a) (hR : R < 1) : sOf R a < 1 := by
  unfold sOf
  rw [div_lt_one (quad_pos a)]
  linarith

theorem sOf_self (r : ℝ) : sOf (r ^ 3) r = r := by
  unfold sOf
  rw [div_eq_iff (quad_pos r).ne']
  ring

theorem sOf_sub (R a : ℝ) : sOf R a - a = (R - a ^ 3) / (1 + a + a ^ 2) := by
  unfold sOf
  have h := (quad_pos a).ne'
  field_simp
  ring

theorem le_sOf {R a : ℝ} (h : a ^ 3 ≤ R) : a ≤ sOf R a := by
  have hq := quad_pos a
  have hnn : 0 ≤ (R - a ^ 3) / (1 + a + a ^ 2) := div_nonneg (by linarith) hq.le
  linarith [sOf_sub R a]

theorem sDer_pos {R a : ℝ} (ha : 0 ≤ a) (hR : R < 1) : 0 < sDer R a := by
  unfold sDer
  have := quad_pos a
  have h1 : (0:ℝ) < 1 - R := by linarith
  positivity

theorem hasDerivAt_sOf (R a : ℝ) : HasDerivAt (sOf R) (sDer R a) a := by
  have hd : (1 + a + a ^ 2) ≠ 0 := (quad_pos a).ne'
  have hN : HasDerivAt (fun y : ℝ => y + y ^ 2 + R) (1 + 2 * a) a :=
    hasDerivAt_poly12' R 1 1 0 0 0 0 0 0 0 0 0 0 a (fun y => by ring) (by ring)
  have hD : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2) (1 + 2 * a) a :=
    hasDerivAt_poly12' 1 1 1 0 0 0 0 0 0 0 0 0 0 a (fun y => by ring) (by ring)
  unfold sOf
  refine (hN.div hD hd).congr_deriv ?_
  unfold sDer
  field_simp
  ring

theorem e1Den_pos {R a : ℝ} (ha : 0 ≤ a) (hR : 0 < R) : 0 < e1Den R a := by
  unfold e1Den
  have h1 : (0:ℝ) < R + a ^ 2 + a := by positivity
  have h2 : (0:ℝ) < a ^ 2 + a + 1 := by positivity
  positivity

theorem alVden_pos {R a : ℝ} (ha : 0 ≤ a) (hR : 0 < R) :
    (0:ℝ) < 2 * (a + a ^ 2 + R) * (1 + a + a ^ 2) ^ 2 := by
  have h1 : (0:ℝ) < a + a ^ 2 + R := by positivity
  have h2 := quad_pos a
  positivity

theorem hasDerivAt_alV {R a : ℝ} (ha : 0 ≤ a) (hR : 0 < R) :
    HasDerivAt (alV R) (alE1 R a * sDer R a) a := by
  have hq := quad_pos a
  have hden : (0:ℝ) < 2 * (a + a ^ 2 + R) * (1 + a + a ^ 2) ^ 2 := alVden_pos ha hR
  have hcube : (0:ℝ) < a + a ^ 2 + R := by positivity
  have hN : HasDerivAt (fun y : ℝ => (R - y ^ 3) ^ 2 * (1 - R))
      (3 * (2 * R ^ 2 - 2 * R) * a ^ 2 + 6 * (1 - R) * a ^ 5) a :=
    hasDerivAt_poly12' (R ^ 2 - R ^ 3) 0 0 (2 * R ^ 2 - 2 * R) 0 0 (1 - R) 0 0 0 0 0 0 a
      (fun y => by ring) (by ring)
  have hD : HasDerivAt (fun y : ℝ => 2 * (y + y ^ 2 + R) * (1 + y + y ^ 2) ^ 2)
      ((4 * R + 2) + 2 * (6 * R + 6) * a + 3 * (4 * R + 10) * a ^ 2 + 4 * (2 * R + 10) * a ^ 3
        + 5 * 6 * a ^ 4 + 6 * 2 * a ^ 5) a :=
    hasDerivAt_poly12' (2 * R) (4 * R + 2) (6 * R + 6) (4 * R + 10) (2 * R + 10) 6 2
      0 0 0 0 0 0 a (fun y => by ring) (by ring)
  unfold alV
  refine (hN.div hD hden.ne').congr_deriv ?_
  unfold alE1 sDer e1Num e1Den
  have h1 : (2 * a + 1) ≠ 0 := by positivity
  have h2 : (R + a ^ 2 + a) ≠ 0 := by positivity
  have h3 : (a ^ 2 + a + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- `ccT R α = ccNum (s(α)) α · (1+α+α²)^4`, a polynomial in `(R, α)`. -/
noncomputable def ccT (R a : ℝ) : ℝ :=
  -8 * R ^ 4 * a ^ 3 - 12 * R ^ 4 * a ^ 2 - 6 * R ^ 4 * a - R ^ 4 - 2 * R ^ 3 * a ^ 6
    - 30 * R ^ 3 * a ^ 5 - 72 * R ^ 3 * a ^ 4 - 60 * R ^ 3 * a ^ 3 - 21 * R ^ 3 * a ^ 2
    - 3 * R ^ 3 * a - R ^ 3 - 8 * R ^ 2 * a ^ 9 - 39 * R ^ 2 * a ^ 8 - 126 * R ^ 2 * a ^ 7
    - 258 * R ^ 2 * a ^ 6 - 300 * R ^ 2 * a ^ 5 - 198 * R ^ 2 * a ^ 4 - 84 * R ^ 2 * a ^ 3
    - 30 * R ^ 2 * a ^ 2 - 9 * R ^ 2 * a - R ^ 2 - 12 * R * a ^ 10 - 56 * R * a ^ 9
    - 147 * R * a ^ 8 - 207 * R * a ^ 7 - 153 * R * a ^ 6 - 48 * R * a ^ 5 + 2 * R * a ^ 3
    - 3 * a ^ 12 - 18 * a ^ 11 - 51 * a ^ 10 - 86 * a ^ 9 - 84 * a ^ 8 - 45 * a ^ 7
    - 10 * a ^ 6

theorem ccNum_sOf (R a : ℝ) : ccNum (sOf R a) a * (1 + a + a ^ 2) ^ 4 = ccT R a := by
  have hq := (quad_pos a).ne'
  unfold ccNum sOf ccT
  field_simp
  ring

theorem ccDen_sOf (R a : ℝ) :
    ccDen (sOf R a) a * (1 + a + a ^ 2) ^ 4
      = (a ^ 2 + a + R) ^ 3 * (2 * a + 1) ^ 3 * (R - 1) := by
  have hq := (quad_pos a).ne'
  unfold ccDen sOf
  field_simp
  ring

/-- `𝔠(s(α), α)` in closed form. -/
theorem curvC2_sOf {R a : ℝ} (ha : 0 ≤ a) (hR0 : 0 < R) (hR1 : R < 1) :
    curvC2 (sOf R a) a = ccT R a / ((a ^ 2 + a + R) ^ 3 * (2 * a + 1) ^ 3 * (R - 1)) := by
  have hq : (0:ℝ) < 1 + a + a ^ 2 := quad_pos a
  have h2 : (0:ℝ) < a ^ 2 + a + R := by positivity
  have h1 : (0:ℝ) < 2 * a + 1 := by positivity
  have h4 : (R - 1) ≠ 0 := by intro h; exact absurd (by linarith : R = 1) hR1.ne
  rw [← ccNum_sOf R a, ← ccDen_sOf R a]
  unfold curvC2
  rw [mul_div_mul_right _ _ (pow_ne_zero 4 hq.ne')]

theorem hasDerivAt_alE1 {R a : ℝ} (ha : 0 ≤ a) (hR0 : 0 < R) (hR1 : R < 1) :
    HasDerivAt (alE1 R) (curvC2 (sOf R a) a * sDer R a) a := by
  have hq : (0:ℝ) < 1 + a + a ^ 2 := quad_pos a
  have hP : (0:ℝ) < a ^ 2 + a + R := by positivity
  have h1 : (0:ℝ) < 2 * a + 1 := by positivity
  have h4 : (R - 1) ≠ 0 := by intro h; exact absurd (by linarith : R = 1) hR1.ne
  have hden : (0:ℝ) < e1Den R a := e1Den_pos ha hR0
  have hN : HasDerivAt (e1Num R)
      ((-4 * R ^ 3 - 5 * R ^ 2) + 2 * (-15 * R ^ 2) * a + 3 * (-8 * R ^ 2 - 4 * R) * a ^ 2
        + 4 * (2 * R ^ 2 - 2 * R) * a ^ 3 + 5 * (12 * R) * a ^ 4 + 6 * (10 * R + 5) * a ^ 5
        + 7 * (2 * R + 7) * a ^ 6 + 8 * 3 * a ^ 7) a :=
    hasDerivAt_poly12' (-2 * R ^ 3 - R ^ 2) (-4 * R ^ 3 - 5 * R ^ 2) (-15 * R ^ 2)
      (-8 * R ^ 2 - 4 * R) (2 * R ^ 2 - 2 * R) (12 * R) (10 * R + 5) (2 * R + 7) 3 0 0 0 0 a
      (fun y => by unfold e1Num; ring) (by ring)
  have hD : HasDerivAt (e1Den R)
      ((6 * R ^ 2 + 4 * R) + 2 * (6 * R ^ 2 + 16 * R + 2) * a
        + 3 * (4 * R ^ 2 + 24 * R + 10) * a ^ 2 + 4 * (20 * R + 20) * a ^ 3
        + 5 * (8 * R + 22) * a ^ 4 + 6 * 14 * a ^ 5 + 7 * 4 * a ^ 6) a :=
    hasDerivAt_poly12' (2 * R ^ 2) (6 * R ^ 2 + 4 * R) (6 * R ^ 2 + 16 * R + 2)
      (4 * R ^ 2 + 24 * R + 10) (20 * R + 20) (8 * R + 22) 14 4 0 0 0 0 0 a
      (fun y => by unfold e1Den; ring) (by ring)
  -- the quotient rule, with the numerator identified by `ccT`
  have hkey : ((-4 * R ^ 3 - 5 * R ^ 2) + 2 * (-15 * R ^ 2) * a
        + 3 * (-8 * R ^ 2 - 4 * R) * a ^ 2 + 4 * (2 * R ^ 2 - 2 * R) * a ^ 3
        + 5 * (12 * R) * a ^ 4 + 6 * (10 * R + 5) * a ^ 5 + 7 * (2 * R + 7) * a ^ 6
        + 8 * 3 * a ^ 7) * e1Den R a
      - e1Num R a * ((6 * R ^ 2 + 4 * R) + 2 * (6 * R ^ 2 + 16 * R + 2) * a
        + 3 * (4 * R ^ 2 + 24 * R + 10) * a ^ 2 + 4 * (20 * R + 20) * a ^ 3
        + 5 * (8 * R + 22) * a ^ 4 + 6 * 14 * a ^ 5 + 7 * 4 * a ^ 6)
      = -4 * ccT R a * (R + a ^ 2 + a) := by
    unfold e1Num e1Den ccT; ring
  unfold alE1
  refine (hN.div hD hden.ne').congr_deriv ?_
  rw [hkey, curvC2_sOf ha hR0 hR1]
  unfold sDer e1Den
  rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
  ring


/-! ### The variance term dominates the bridge function -/

theorem alV_self (r : ℝ) : alV (r ^ 3) r = 0 := by
  unfold alV
  have : (r ^ 3 - r ^ 3) ^ 2 = 0 := by ring
  rw [this]
  simp

theorem e1Num_self (r : ℝ) : e1Num (r ^ 3) r = 0 := by unfold e1Num; ring

theorem alE1_self (r : ℝ) : alE1 (r ^ 3) r = 0 := by
  unfold alE1
  rw [e1Num_self]
  simp

/-- **The `α`-side of `prop:star-strict` for `k = 3`.**  With `R = r³`, the variance contribution
`𝒱₃(s(α))` dominates the bridge function `Ψ(s(α))` for `0 ≤ α ≤ r`. -/
theorem psi_le_alV {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a : ℝ} (ha : 0 ≤ a) (har : a ≤ r) :
    psi r (sOf (r ^ 3) a) ≤ alV (r ^ 3) a := by
  have hR0 : (0:ℝ) < r ^ 3 := by positivity
  have hR1 : r ^ 3 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  have hrmem : r ∈ Set.Ioo (0:ℝ) 1 := ⟨hr0, hr1⟩
  have hsmem : ∀ x : ℝ, 0 ≤ x → sOf (r ^ 3) x ∈ Set.Ioo (0:ℝ) 1 :=
    fun x hx => ⟨sOf_pos hx hR0, sOf_lt_one hx hR1⟩
  have hsr : sOf (r ^ 3) r = r := sOf_self r
  have hxle : ∀ x : ℝ, 0 ≤ x → x ≤ r → x ≤ sOf (r ^ 3) x := fun x hx hxr =>
    le_sOf (pow_le_pow_left₀ hx hxr 3)
  -- the derivative of `𝒱₃'(s(α)) - Ψ'(s(α))` is nonnegative
  have hEderiv : ∀ x : ℝ, 0 ≤ x → x ≤ r →
      HasDerivAt (fun y => alE1 (r ^ 3) y - psi1 r (sOf (r ^ 3) y))
        ((curvC2 (sOf (r ^ 3) x) x - curvW (sOf (r ^ 3) x)) * sDer (r ^ 3) x) x := by
    intro x hx hxr
    have h1 := hasDerivAt_alE1 hx hR0 hR1
    have h2 : HasDerivAt (fun y => psi1 r (sOf (r ^ 3) y))
        (curvW (sOf (r ^ 3) x) * sDer (r ^ 3) x) x :=
      (hasDerivAt_psi1 (hsmem x hx) hrmem).comp x (hasDerivAt_sOf (r ^ 3) x)
    have := h1.sub h2
    refine this.congr_deriv ?_
    ring
  have hEnn : ∀ x : ℝ, 0 ≤ x → x ≤ r →
      0 ≤ (curvC2 (sOf (r ^ 3) x) x - curvW (sOf (r ^ 3) x)) * sDer (r ^ 3) x := by
    intro x hx hxr
    have hs := hsmem x hx
    have hge := curvC2_ge hs.1 hs.2 hx (hxle x hx hxr)
    have hw : curvW (sOf (r ^ 3) x) = 9 * sOf (r ^ 3) x ^ 3
        / ((1 - sOf (r ^ 3) x) * (1 + 2 * sOf (r ^ 3) x) ^ 2) := rfl
    have hd := sDer_pos hx hR1
    rw [hw]
    exact mul_nonneg (by linarith) hd.le
  have hmono : MonotoneOn (fun y => alE1 (r ^ 3) y - psi1 r (sOf (r ^ 3) y)) (Set.Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
    · intro x hx
      exact ((hEderiv x hx.1 hx.2).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hEderiv x hx.1.le hx.2.le).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hEderiv x hx.1.le hx.2.le).deriv]
      exact hEnn x hx.1.le hx.2.le
  have hEle : ∀ x : ℝ, 0 ≤ x → x ≤ r →
      alE1 (r ^ 3) x - psi1 r (sOf (r ^ 3) x) ≤ 0 := by
    intro x hx hxr
    have := hmono ⟨hx, hxr⟩ ⟨hr0.le, le_rfl⟩ hxr
    simpa [hsr, alE1_self r] using this
  -- hence `𝒱₃(s(α)) - Ψ(s(α))` is nonincreasing and vanishes at `α = r`
  have hDderiv : ∀ x : ℝ, 0 ≤ x → x ≤ r →
      HasDerivAt (fun y => alV (r ^ 3) y - psi r (sOf (r ^ 3) y))
        ((alE1 (r ^ 3) x - psi1 r (sOf (r ^ 3) x)) * sDer (r ^ 3) x) x := by
    intro x hx hxr
    have h1 := hasDerivAt_alV hx hR0
    have h2 : HasDerivAt (fun y => psi r (sOf (r ^ 3) y))
        (psi1 r (sOf (r ^ 3) x) * sDer (r ^ 3) x) x :=
      (hasDerivAt_psi (hsmem x hx) hrmem).comp x (hasDerivAt_sOf (r ^ 3) x)
    have := h1.sub h2
    refine this.congr_deriv ?_
    ring
  have hanti : AntitoneOn (fun y => alV (r ^ 3) y - psi r (sOf (r ^ 3) y)) (Set.Icc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r) ?_ ?_ ?_
    · intro x hx
      exact ((hDderiv x hx.1 hx.2).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hDderiv x hx.1.le hx.2.le).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hDderiv x hx.1.le hx.2.le).deriv]
      exact mul_nonpos_iff.mpr
        (Or.inr ⟨hEle x hx.1.le hx.2.le, (sDer_pos hx.1.le hR1).le⟩)
  have := hanti ⟨ha, har⟩ ⟨hr0.le, le_rfl⟩ har
  simp only [hsr, alV_self, psi_self] at this
  linarith


end UpperTailPhaseBoundaries.Stars
