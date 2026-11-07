import UpperTailPhaseBoundaries.Stars.Support.Envelope
import UpperTailPhaseBoundaries.Stars.Support.PolyDeriv

/-!
# The touching pairs of `K_{1,3}` (`app:stars`, three leaves)

The pairs `0 < a < b < 1` with `a²(1-a) = b²(1-b)` are parametrized in `app:stars` by
`t = a + b ∈ [1, 4/3]`.  Substituting `t = 4/(3+z²)` with `z ∈ (0,1)` makes the parametrization
rational:

`a(z) = 2(1-z)/(3+z²)`,  `b(z) = 2(1+z)/(3+z²)`.

With `R = r³`, the mean of the two-point law on `{a(z), b(z)}` with third moment `R` is

`s(z) = 4(1-z²)/(3+z²)² + R(3+z²)/4`,

and the coefficients `Λ, 𝖠, 𝖡` of the support polynomial `eq:star-support-polynomial` become the
explicit functions `zLam, zA, zB` below.  They are written with `ℓ(z)/z`, where
`ℓ(z) = log((1+z)/(1-z))`; extended by its limit `2` at `z = 0` this quotient is continuous on
`[0,1)`, so the degenerate pair `a = b = 2/3` at `z = 0` (which is `r = r_3`) is covered too.

This file computes the derivatives of `zA, zB, zLam, s`, proves the envelope identity
`𝖠' + 𝖡's + Λ'R = 0` (`eq:J-envelope-derivative`), `lem:K13-B-bound` in the variable `z`, and the
polynomial inequality that finishes the proof of `prop:star-strict` for `k = 3`.
-/

namespace UpperTailPhaseBoundaries.Stars

/-! ### The parametrization -/

/-- `ℓ(z) = log((1+z)/(1-z)) = 2 artanh z`. -/
noncomputable def zell (z : ℝ) : ℝ := Real.log (1 + z) - Real.log (1 - z)

/-- `ℓ(z)/z`, extended by its limit `2` at `z = 0`. -/
noncomputable def zellq (z : ℝ) : ℝ := if z = 0 then 2 else zell z / z

/-- The smaller element `a(z)` of the touching pair. -/
noncomputable def za (z : ℝ) : ℝ := 2 * (1 - z) / (3 + z ^ 2)

/-- The larger element `b(z)` of the touching pair. -/
noncomputable def zb (z : ℝ) : ℝ := 2 * (1 + z) / (3 + z ^ 2)

/-- The mean `s(z)` of the two-point law on `{a(z), b(z)}` with third moment `R`. -/
noncomputable def zs (R z : ℝ) : ℝ := 4 * (1 - z ^ 2) / (3 + z ^ 2) ^ 2 + R * (3 + z ^ 2) / 4

/-- `Λ` at the touching pair `(a(z), b(z))`. -/
noncomputable def zLam (z : ℝ) : ℝ := zellq z * (3 + z ^ 2) ^ 2 / 16

/-- `𝖠` at the touching pair `(a(z), b(z))`. -/
noncomputable def zA (z : ℝ) : ℝ :=
  2 * Real.log (1 + z) - Real.log (3 + z ^ 2) + zellq z * ((1 - z) ^ 3 / (3 + z ^ 2))

/-- `𝖡` at the touching pair `(a(z), b(z))`. -/
noncomputable def zB (z : ℝ) : ℝ :=
  Real.log 2 + Real.log (1 - z) - 2 * Real.log (1 + z) - 3 * zellq z * (1 - z) ^ 2 / 4

/-- `s'(z)`. -/
noncomputable def zsD (R z : ℝ) : ℝ :=
  z * (R * z ^ 6 + 9 * R * z ^ 4 + 27 * R * z ^ 2 + 27 * R + 16 * z ^ 2 - 80)
    / (2 * (z ^ 2 + 3) ^ 3)

theorem quad3_pos (z : ℝ) : (0:ℝ) < 3 + z ^ 2 := by positivity

theorem za_pos {z : ℝ} (hz1 : z < 1) : 0 < za z := by
  unfold za
  have h : (0:ℝ) < 1 - z := by linarith
  have := quad3_pos z
  positivity

theorem za_nonneg {z : ℝ} (hz1 : z ≤ 1) : 0 ≤ za z := by
  unfold za
  have h : (0:ℝ) ≤ 1 - z := by linarith
  have := quad3_pos z
  positivity

theorem za_lt_one {z : ℝ} (hz0 : 0 < z) : za z < 1 := by
  unfold za
  rw [div_lt_one (quad3_pos z)]
  nlinarith

theorem zb_pos {z : ℝ} (hz0 : 0 < z) : 0 < zb z := by
  unfold zb
  have := quad3_pos z
  positivity

theorem zb_lt_one {z : ℝ} (hz1 : z < 1) : zb z < 1 := by
  unfold zb
  rw [div_lt_one (quad3_pos z)]
  nlinarith [sq_nonneg (z - 1)]

theorem za_lt_zb {z : ℝ} (hz0 : 0 < z) : za z < zb z := by
  unfold za zb
  exact div_lt_div_of_pos_right (by linarith) (quad3_pos z)

theorem zb_ne_za {z : ℝ} (hz0 : 0 < z) : zb z ≠ za z := (za_lt_zb hz0).ne'

/-- The touching condition `a²(1-a) = b²(1-b)`, i.e. `φ₁(b) = φ₁(a)`. -/
theorem z_level (z : ℝ) : phiFun 1 (zb z) = phiFun 1 (za z) := by
  unfold phiFun za zb
  have h := (quad3_pos z).ne'
  field_simp
  ring

@[simp] theorem za_zero : za 0 = 2 / 3 := by unfold za; norm_num

@[simp] theorem zb_zero : zb 0 = 2 / 3 := by unfold zb; norm_num

@[simp] theorem za_one : za 1 = 0 := by unfold za; norm_num

@[simp] theorem zb_one : zb 1 = 1 := by unfold zb; norm_num

theorem continuous_za : Continuous za := by
  unfold za
  exact Continuous.div (by fun_prop) (by fun_prop) fun z => (quad3_pos z).ne'

theorem continuous_zb : Continuous zb := by
  unfold zb
  exact Continuous.div (by fun_prop) (by fun_prop) fun z => (quad3_pos z).ne'

theorem continuous_zs (R : ℝ) : Continuous (zs R) := by
  unfold zs
  have h : Continuous fun z : ℝ => 4 * (1 - z ^ 2) / (3 + z ^ 2) ^ 2 :=
    Continuous.div (by fun_prop) (by fun_prop) fun z => by have := quad3_pos z; positivity
  exact h.add (by fun_prop)

/-- `a(z)` is nonincreasing on `[0,1]`. -/
theorem za_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : za y ≤ za x := by
  unfold za
  rw [div_le_div_iff₀ (quad3_pos y) (quad3_pos x)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (by nlinarith : (0:ℝ) ≤ 3 + (x + y) - x * y)]

@[simp] theorem zs_one (R : ℝ) : zs R 1 = R := by unfold zs; norm_num

/-- The two-point law on `{a(z), b(z)}` with third moment `a(z)³` is the point mass at `a(z)`. -/
theorem zs_za (z : ℝ) : zs (za z ^ 3) z = za z := by
  unfold zs za
  have h := (quad3_pos z).ne'
  field_simp
  ring

/-- The two-point law on `{a(z), b(z)}` with third moment `b(z)³` is the point mass at `b(z)`. -/
theorem zs_zb (z : ℝ) : zs (zb z ^ 3) z = zb z := by
  unfold zs zb
  have h := (quad3_pos z).ne'
  field_simp
  ring

/-- `s(z) - a(z) = (R - a(z)³)(3+z²)/4`; in particular the mean lies above `a(z)` as soon as
`R ≥ a(z)³`. -/
theorem zs_sub_za (R z : ℝ) : zs R z - za z = (R - za z ^ 3) * (3 + z ^ 2) / 4 := by
  unfold zs za
  have h := (quad3_pos z).ne'
  field_simp
  ring

theorem za_le_zs {R z : ℝ} (h : za z ^ 3 ≤ R) : za z ≤ zs R z := by
  have := zs_sub_za R z
  have hq := quad3_pos z
  have : 0 ≤ (R - za z ^ 3) * (3 + z ^ 2) / 4 := by
    have : 0 ≤ R - za z ^ 3 := by linarith
    positivity
  linarith

/-! ### The coefficients at a genuine touching pair -/

theorem one_sub_za (z : ℝ) : 1 - za z = (1 + z) ^ 2 / (3 + z ^ 2) := by
  unfold za
  have h := (quad3_pos z).ne'
  field_simp
  ring

theorem zb_div_za {z : ℝ} (hz1 : z < 1) : zb z / za z = (1 + z) / (1 - z) := by
  unfold za zb
  have h := (quad3_pos z).ne'
  have h1 : (1 - z) ≠ 0 := by intro h'; linarith
  field_simp

theorem zellq_of_ne {z : ℝ} (hz : z ≠ 0) : zellq z = zell z / z := by
  rw [zellq, if_neg hz]

@[simp] theorem zellq_zero : zellq 0 = 2 := by rw [zellq, if_pos rfl]

theorem envLam_z {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : envLam 1 (za z) (zb z) = zLam z := by
  have hq := (quad3_pos z).ne'
  have h1 : (0:ℝ) < 1 - z := by linarith
  have h2 : (0:ℝ) < 1 + z := by linarith
  have hden : zb z ^ (1 + 1) - za z ^ (1 + 1) = 16 * z / (3 + z ^ 2) ^ 2 := by
    norm_num only
    unfold za zb
    field_simp
    ring
  rw [envLam, zb_div_za hz1, Real.log_div h2.ne' h1.ne', hden, zLam, zellq_of_ne hz0.ne']
  unfold zell
  field_simp

theorem envA_z {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : envA 1 (za z) (zb z) = zA z := by
  have hq := quad3_pos z
  have h2 : (0:ℝ) < 1 + z := by linarith
  rw [envA, envLam_z hz0 hz1, one_sub_za, Real.log_div (by positivity) hq.ne', Real.log_pow,
    zA, zLam]
  unfold za
  push_cast
  field_simp
  ring

theorem envB_z {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : envB 1 (za z) (zb z) = zB z := by
  have hq := quad3_pos z
  have h1 : (0:ℝ) < 1 - z := by linarith
  have h2 : (0:ℝ) < 1 + z := by linarith
  have hodds : za z / (1 - za z) = 2 * (1 - z) / (1 + z) ^ 2 := by
    rw [one_sub_za]
    unfold za
    field_simp
  rw [envB, envLam_z hz0 hz1, logOdds, hodds, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by norm_num) h1.ne', Real.log_pow, zB, zLam]
  unfold za
  push_cast
  field_simp
  ring

/-! ### Derivatives -/

theorem hasDerivAt_zell {z : ℝ} (hz0 : -1 < z) (hz1 : z < 1) :
    HasDerivAt zell (2 / (1 - z ^ 2)) z := by
  have h1 : (0:ℝ) < 1 - z := by linarith
  have h2 : (0:ℝ) < 1 + z := by linarith
  have hA : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + z)) z := by
    have := ((hasDerivAt_id z).const_add 1).log h2.ne'
    simpa using this
  have hB : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - z)) z := by
    have := ((hasDerivAt_id z).const_sub 1).log h1.ne'
    simpa using this
  refine (hA.sub hB).congr_deriv ?_
  have h3 : (1 - z ^ 2) ≠ 0 := by nlinarith
  field_simp
  ring

@[simp] theorem zell_zero : zell 0 = 0 := by simp [zell]

/-- `ℓ(z)/z → 2` as `z → 0`, so `zellq` is continuous at `0`. -/
theorem continuousAt_zellq_zero : ContinuousAt zellq 0 := by
  have hd : HasDerivAt zell 2 0 := by
    have := hasDerivAt_zell (z := 0) (by norm_num) (by norm_num)
    simpa using this
  have hslope := hd.tendsto_slope
  have heq : slope zell 0 =ᶠ[nhdsWithin 0 {0}ᶜ] zellq := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    rw [slope_def_field, zellq_of_ne hy]
    simp
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, zellq_zero]
  exact hslope.congr' heq

/-- The derivative of `ℓ(z)/z`. -/
noncomputable def zellqD (z : ℝ) : ℝ := (2 * z / (1 - z ^ 2) - zell z) / z ^ 2

theorem hasDerivAt_zellq {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    HasDerivAt zellq (zellqD z) z := by
  have hev : (fun y => zell y / y) =ᶠ[nhds z] zellq := by
    filter_upwards [Ioi_mem_nhds hz0] with y hy
    rw [zellq_of_ne (ne_of_gt hy)]
  have h := (hasDerivAt_zell (by linarith) hz1).div (hasDerivAt_id z) hz0.ne'
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  unfold zellqD
  simp only [id]
  have h3 : (1 - z ^ 2) ≠ 0 := by nlinarith
  field_simp

theorem continuousAt_zellq {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : ContinuousAt zellq z := by
  rcases hz0.lt_or_eq with h | h
  · exact (hasDerivAt_zellq h hz1).continuousAt
  · rw [← h]; exact continuousAt_zellq_zero

/-- `Λ'(z)`. -/
noncomputable def zLamD (z : ℝ) : ℝ :=
  zellqD z * (3 + z ^ 2) ^ 2 / 16 + zellq z * (z * (3 + z ^ 2) / 4)

/-- `𝖠'(z)`. -/
noncomputable def zAD (z : ℝ) : ℝ :=
  2 / (1 + z) - 2 * z / (3 + z ^ 2) + zellqD z * (1 - z) ^ 3 / (3 + z ^ 2)
    + zellq z * ((-3 * (1 - z) ^ 2 * (3 + z ^ 2) - (1 - z) ^ 3 * (2 * z)) / (3 + z ^ 2) ^ 2)

/-- `𝖡'(z)`. -/
noncomputable def zBD (z : ℝ) : ℝ :=
  -1 / (1 - z) - 2 / (1 + z) - 3 / 4 * (zellqD z * (1 - z) ^ 2 - 2 * zellq z * (1 - z))

theorem hasDerivAt_zLam {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : HasDerivAt zLam (zLamD z) z := by
  have hp : HasDerivAt (fun y : ℝ => (3 + y ^ 2) ^ 2 / 16) (z * (3 + z ^ 2) / 4) z :=
    hasDerivAt_poly12' (9 / 16) 0 (6 / 16) 0 (1 / 16) 0 0 0 0 0 0 0 0 z (fun y => by ring)
      (by ring)
  have h := (hasDerivAt_zellq hz0 hz1).mul hp
  unfold zLam
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply]; ring
  · unfold zLamD; ring

theorem hasDerivAt_zA {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : HasDerivAt zA (zAD z) z := by
  have hq := quad3_pos z
  have h2 : (0:ℝ) < 1 + z := by linarith
  have hl1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + z)) z := by
    have := ((hasDerivAt_id z).const_add 1).log h2.ne'
    simpa using this
  have hq' : HasDerivAt (fun y : ℝ => 3 + y ^ 2) (2 * z) z :=
    hasDerivAt_poly12' 3 0 1 0 0 0 0 0 0 0 0 0 0 z (fun y => by ring) (by ring)
  have hl3 : HasDerivAt (fun y : ℝ => Real.log (3 + y ^ 2)) (2 * z / (3 + z ^ 2)) z :=
    hq'.log hq.ne'
  have hc : HasDerivAt (fun y : ℝ => (1 - y) ^ 3) (-3 * (1 - z) ^ 2) z :=
    hasDerivAt_poly12' 1 (-3) 3 (-1) 0 0 0 0 0 0 0 0 0 z (fun y => by ring) (by ring)
  have hr : HasDerivAt (fun y : ℝ => (1 - y) ^ 3 / (3 + y ^ 2))
      ((-3 * (1 - z) ^ 2 * (3 + z ^ 2) - (1 - z) ^ 3 * (2 * z)) / (3 + z ^ 2) ^ 2) z :=
    hc.div hq' hq.ne'
  have h := ((hl1.const_mul 2).sub hl3).add ((hasDerivAt_zellq hz0 hz1).mul hr)
  unfold zA
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  · unfold zAD; ring

theorem hasDerivAt_zB {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : HasDerivAt zB (zBD z) z := by
  have h1 : (0:ℝ) < 1 - z := by linarith
  have h2 : (0:ℝ) < 1 + z := by linarith
  have hl1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + z)) z := by
    have := ((hasDerivAt_id z).const_add 1).log h2.ne'
    simpa using this
  have hl2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) (-1 / (1 - z)) z := by
    have := ((hasDerivAt_id z).const_sub 1).log h1.ne'
    simpa using this
  have hc : HasDerivAt (fun y : ℝ => (1 - y) ^ 2) (-2 * (1 - z)) z :=
    hasDerivAt_poly12' 1 (-2) 1 0 0 0 0 0 0 0 0 0 0 z (fun y => by ring) (by ring)
  have h := (((hasDerivAt_const z (Real.log 2)).add hl2).sub (hl1.const_mul 2)).sub
    (((hasDerivAt_zellq hz0 hz1).mul hc).const_mul (3 / 4))
  unfold zB
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · (try simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]); ring
  · unfold zBD; ring

theorem hasDerivAt_zs (R z : ℝ) : HasDerivAt (zs R) (zsD R z) z := by
  have hq := quad3_pos z
  have hn : HasDerivAt (fun y : ℝ => 4 * (1 - y ^ 2)) (-8 * z) z :=
    hasDerivAt_poly12' 4 0 (-4) 0 0 0 0 0 0 0 0 0 0 z (fun y => by ring) (by ring)
  have hd : HasDerivAt (fun y : ℝ => (3 + y ^ 2) ^ 2) (4 * z * (3 + z ^ 2)) z :=
    hasDerivAt_poly12' 9 0 6 0 1 0 0 0 0 0 0 0 0 z (fun y => by ring) (by ring)
  have hl : HasDerivAt (fun y : ℝ => R * (3 + y ^ 2) / 4) (R * z / 2) z :=
    hasDerivAt_poly12' (3 * R / 4) 0 (R / 4) 0 0 0 0 0 0 0 0 0 0 z (fun y => by ring) (by ring)
  have h := (hn.div hd (by positivity)).add hl
  unfold zs
  refine h.congr_deriv ?_
  unfold zsD
  have : (z ^ 2 + 3) ≠ 0 := by positivity
  field_simp
  ring

theorem continuousAt_zB {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : ContinuousAt zB z := by
  have hQ := continuousAt_zellq hz0 hz1
  have h1 : (0:ℝ) < 1 - z := by linarith
  have h2 : (0:ℝ) < 1 + z := by linarith
  unfold zB
  have hl1 : ContinuousAt (fun y : ℝ => Real.log (1 + y)) z :=
    ContinuousAt.log (by fun_prop) h2.ne'
  have hl2 : ContinuousAt (fun y : ℝ => Real.log (1 - y)) z :=
    ContinuousAt.log (by fun_prop) h1.ne'
  fun_prop

theorem continuousAt_zA {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : ContinuousAt zA z := by
  have hQ := continuousAt_zellq hz0 hz1
  have h2 : (0:ℝ) < 1 + z := by linarith
  unfold zA
  have hl1 : ContinuousAt (fun y : ℝ => Real.log (1 + y)) z :=
    ContinuousAt.log (by fun_prop) h2.ne'
  have hl3 : ContinuousAt (fun y : ℝ => Real.log (3 + y ^ 2)) z :=
    ContinuousAt.log (by fun_prop) (quad3_pos z).ne'
  have hr : ContinuousAt (fun y : ℝ => (1 - y) ^ 3 / (3 + y ^ 2)) z :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (quad3_pos z).ne'
  exact ((hl1.const_mul 2).sub hl3).add (hQ.mul hr)

theorem continuousAt_zLam {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) : ContinuousAt zLam z := by
  have hQ := continuousAt_zellq hz0 hz1
  unfold zLam
  fun_prop

/-! ### The envelope identity and `lem:K13-B-bound` -/

/-- **`eq:J-envelope-derivative`** for `K_{1,3}`: `𝖠' + 𝖡's + Λ'R = 0`. -/
theorem envelope_identity_three (R : ℝ) {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    zAD z + zBD z * zs R z + zLamD z * R = 0 := by
  have hq := (quad3_pos z).ne'
  have h1 : (1 - z) ≠ 0 := by intro h; linarith
  have h2 : (1 + z) ≠ 0 := by intro h; linarith
  have h3 : (1 - z ^ 2) ≠ 0 := by nlinarith
  unfold zAD zBD zLamD zellqD zs
  rw [zellq_of_ne hz0.ne']
  field_simp
  ring

/-- `2𝖡'(z)` in terms of `t'(z) L₃(t)` and the bracket of `lem:K13-B-bound`. -/
theorem two_zBD (z : ℝ) (hz0 : 0 < z) (hz1 : z < 1) :
    2 * zBD z = -2 * z * (9 - z ^ 2) / ((3 + z ^ 2) * (1 - z ^ 2))
      - 3 * (z * (3 - z ^ 2) - (1 - z ^ 2) * (z ^ 2 + 3) * zell z / 2) / (z ^ 2 * (3 + z ^ 2)) := by
  have hq := (quad3_pos z).ne'
  have h1 : (1 - z) ≠ 0 := by intro h; linarith
  have h2 : (1 + z) ≠ 0 := by intro h; linarith
  have h3 : (1 - z ^ 2) ≠ 0 := by nlinarith
  have h4 : (z ^ 2 + 3) ≠ 0 := by positivity
  unfold zBD zellqD
  rw [zellq_of_ne hz0.ne']
  field_simp
  ring

/-- The rational upper bound for `ℓ`: `ℓ(z) ≤ 2z(3-z²)/((1-z²)(3+z²))` on `[0,1)`. -/
theorem zell_le {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    zell z ≤ 2 * z * (3 - z ^ 2) / ((1 - z ^ 2) * (3 + z ^ 2)) := by
  let f : ℝ → ℝ := fun y => 2 * y * (3 - y ^ 2) / ((1 - y ^ 2) * (3 + y ^ 2)) - zell y
  have hderiv : ∀ y : ℝ, 0 ≤ y → y < 1 →
      HasDerivAt f (32 * y ^ 4 / ((1 - y ^ 2) ^ 2 * (3 + y ^ 2) ^ 2)) y := by
    intro y hy0 hy1
    have hden : (1 - y ^ 2) * (3 + y ^ 2) ≠ 0 := by
      have : (0:ℝ) < 1 - y ^ 2 := by nlinarith
      have := quad3_pos y
      positivity
    have hn : HasDerivAt (fun x : ℝ => 2 * x * (3 - x ^ 2)) (6 - 6 * y ^ 2) y :=
      hasDerivAt_poly12' 0 6 0 (-2) 0 0 0 0 0 0 0 0 0 y (fun x => by ring) (by ring)
    have hd : HasDerivAt (fun x : ℝ => (1 - x ^ 2) * (3 + x ^ 2)) (-4 * y - 4 * y ^ 3) y :=
      hasDerivAt_poly12' 3 0 (-2) 0 (-1) 0 0 0 0 0 0 0 0 y (fun x => by ring) (by ring)
    have h := (hn.div hd hden).sub (hasDerivAt_zell (by linarith) hy1)
    refine h.congr_deriv ?_
    have h3 : (1 - y ^ 2) ≠ 0 := by nlinarith
    have := (quad3_pos y).ne'
    field_simp
    ring
  have hmono : MonotoneOn f (Set.Icc 0 z) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 z) ?_ ?_ ?_
    · intro x hx
      exact (hderiv x hx.1 (lt_of_le_of_lt hx.2 hz1)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x hx.1.le (hx.2.trans hz1)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x hx.1.le (hx.2.trans hz1)).deriv]
      have : (0:ℝ) < 1 - x ^ 2 := by nlinarith [hx.2.trans hz1, hx.1]
      have := quad3_pos x
      positivity
  have h := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  simp only [f, zell_zero] at h
  norm_num at h
  linarith

/-- **`lem:K13-B-bound`**, in the variable `z`: `2𝖡'(z) ≤ t'(z) L₃(t)`, where
`t'(z) L₃(t) = -2z(9-z²)/((3+z²)(1-z²))`. -/
theorem two_zBD_le {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    2 * zBD z ≤ -2 * z * (9 - z ^ 2) / ((3 + z ^ 2) * (1 - z ^ 2)) := by
  rw [two_zBD z hz0 hz1]
  have hq := quad3_pos z
  have h3 : (0:ℝ) < 1 - z ^ 2 := by nlinarith
  have hle := zell_le hz0.le hz1
  have hbr : 0 ≤ z * (3 - z ^ 2) - (1 - z ^ 2) * (z ^ 2 + 3) * zell z / 2 := by
    rw [le_div_iff₀ (by positivity)] at hle
    nlinarith [hle]
  have : 0 ≤ 3 * (z * (3 - z ^ 2) - (1 - z ^ 2) * (z ^ 2 + 3) * zell z / 2)
      / (z ^ 2 * (3 + z ^ 2)) := by positivity
  linarith

/-! ### The polynomial inequality for `K_{1,3}` -/

/-- `ϰ̂(z,s) = 3t - 2 - s/t` with `t = 4/(3+z²)`: on the envelope, `s'(z) = t'(z) ϰ̂(z,s(z))`. -/
noncomputable def zkap (z s : ℝ) : ℝ := 2 * (3 - z ^ 2) / (3 + z ^ 2) - s * (3 + z ^ 2) / 4

/-- `L₃(t) = 2/(t-1) + 1/t` with `t = 4/(3+z²)`. -/
noncomputable def zL3 (z : ℝ) : ℝ := (3 + z ^ 2) * (9 - z ^ 2) / (4 * (1 - z ^ 2))

/-- `R₃(s) = 1/(s(1-s)) - 9s³/((1-s)(1+2s)²)`. -/
noncomputable def R3fun (s : ℝ) : ℝ := (1 + 3 * s) * (1 + 2 * s + 3 * s ^ 2) / (s * (1 + 2 * s) ^ 2)

theorem zsD_eq (R z : ℝ) : zsD R z = -8 * z / (3 + z ^ 2) ^ 2 * zkap z (zs R z) := by
  unfold zsD zkap zs
  have hq := (quad3_pos z).ne'
  have : (z ^ 2 + 3) ≠ 0 := by positivity
  field_simp
  ring

theorem zsD_neg {R z : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) (hz0 : 0 < z) (hz1 : z < 1) :
    zsD R z < 0 := by
  unfold zsD
  have hq : (0:ℝ) < z ^ 2 + 3 := by positivity
  apply div_neg_of_neg_of_pos _ (by positivity)
  have hz2 : z ^ 2 < 1 := by nlinarith
  have hcube : R * (z ^ 2 + 3) ^ 3 ≤ 64 * R := by
    have : (z ^ 2 + 3) ^ 3 ≤ 64 := by
      have h4 : z ^ 2 + 3 ≤ 4 := by linarith
      calc (z ^ 2 + 3) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ hq.le h4 3
        _ = 64 := by norm_num
    nlinarith
  have hexp : R * z ^ 6 + 9 * R * z ^ 4 + 27 * R * z ^ 2 + 27 * R = R * (z ^ 2 + 3) ^ 3 := by ring
  nlinarith

theorem R3fun_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    R3fun s = 1 / (s * (1 - s)) - 9 * s ^ 3 / ((1 - s) * (1 + 2 * s) ^ 2) := by
  unfold R3fun
  have h1 : (1 - s) ≠ 0 := by intro h; linarith
  have h2 : (1 + 2 * s) ≠ 0 := by positivity
  field_simp
  ring

theorem R3fun_anti {a s : ℝ} (ha : 0 < a) (has : a ≤ s) : R3fun s ≤ R3fun a := by
  unfold R3fun
  have hs : 0 < s := ha.trans_le has
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hfac : (1 + 3 * a) * (1 + 2 * a + 3 * a ^ 2) * (s * (1 + 2 * s) ^ 2)
      - (1 + 3 * s) * (1 + 2 * s + 3 * s ^ 2) * (a * (1 + 2 * a) ^ 2)
      = (s - a) * (11 * a ^ 2 * s + 4 * a ^ 2 + 11 * a * s ^ 2 + 15 * a * s + 4 * a + 4 * s ^ 2
          + 4 * s + 1) := by ring
  have : 0 ≤ (s - a) * (11 * a ^ 2 * s + 4 * a ^ 2 + 11 * a * s ^ 2 + 15 * a * s + 4 * a
      + 4 * s ^ 2 + 4 * s + 1) := by
    have : 0 ≤ s - a := by linarith
    positivity
  linarith

/-- `L₃ - ϰ̂(z,a(z)) R₃(a(z)) = (3-z)N₃(z)/(2(1-z²)(3+z²)(z²-4z+7)²)`, with `N₃ > 0`. -/
theorem zkap_R3_lt_at_za {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) :
    zkap z (za z) * R3fun (za z) < zL3 z := by
  have hq := quad3_pos z
  have h1 : (0:ℝ) < 1 - z := by linarith
  have h2 : (0:ℝ) < 1 + z := by linarith
  have h7 : (0:ℝ) < z ^ 2 - 4 * z + 7 := by nlinarith
  have hN : (0:ℝ) < 256 * z + 128 * z * (1 - z) ^ 2 + 192 * (1 - z) ^ 4 + 24 * (1 - z) ^ 5
      + 8 * z * (1 - z) ^ 6 + z * (1 - z) ^ 8 := by positivity
  have hR3 : R3fun (za z) = (z - 3) ^ 2 * (z ^ 4 - 4 * z ^ 3 + 22 * z ^ 2 - 36 * z + 33)
      / (2 * (1 - z) * (z ^ 2 - 4 * z + 7) ^ 2) := by
    have e1 : 1 + 2 * za z = (z ^ 2 - 4 * z + 7) / (3 + z ^ 2) := by
      unfold za; field_simp; ring
    have e2 : 1 + 3 * za z = (z - 3) ^ 2 / (3 + z ^ 2) := by
      unfold za; field_simp; ring
    have e3 : 1 + 2 * za z + 3 * za z ^ 2
        = (z ^ 4 - 4 * z ^ 3 + 22 * z ^ 2 - 36 * z + 33) / (3 + z ^ 2) ^ 2 := by
      unfold za; field_simp; ring
    unfold R3fun
    rw [e3, e1, e2]
    unfold za
    rw [div_mul_div_comm, div_pow, div_mul_div_comm, div_div_div_eq,
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hkap : zkap z (za z) = 2 * (3 - z ^ 2) / (3 + z ^ 2) - (1 - z) / 2 := by
    unfold zkap za
    field_simp
    ring
  have hdiff : zL3 z - zkap z (za z) * R3fun (za z)
      = (3 - z) * (256 * z + 128 * z * (1 - z) ^ 2 + 192 * (1 - z) ^ 4 + 24 * (1 - z) ^ 5
          + 8 * z * (1 - z) ^ 6 + z * (1 - z) ^ 8)
        / (2 * ((1 - z) * (1 + z)) * (3 + z ^ 2) * (z ^ 2 - 4 * z + 7) ^ 2) := by
    rw [hR3, hkap]
    unfold zL3
    have h3 : (1 - z ^ 2) ≠ 0 := by nlinarith
    have h4 : (3 + z ^ 2) ≠ 0 := hq.ne'
    rw [div_sub_div _ _ h4 two_ne_zero, div_mul_div_comm,
      div_sub_div _ _ (by positivity) (by positivity),
      div_eq_div_iff (by positivity) (by positivity)]
    ring
  have : 0 < (3 - z) * (256 * z + 128 * z * (1 - z) ^ 2 + 192 * (1 - z) ^ 4 + 24 * (1 - z) ^ 5
          + 8 * z * (1 - z) ^ 6 + z * (1 - z) ^ 8)
        / (2 * ((1 - z) * (1 + z)) * (3 + z ^ 2) * (z ^ 2 - 4 * z + 7) ^ 2) := by
    have : (0:ℝ) < 3 - z := by linarith
    positivity
  linarith

/-- **The polynomial inequality of `prop:star-strict` for `k = 3`.**  If `a(z) ≤ s` and
`ϰ̂(z,s) > 0`, then `ϰ̂(z,s) R₃(s) < L₃(t)`. -/
theorem zkap_R3_lt {z s : ℝ} (hz0 : 0 < z) (hz1 : z < 1) (has : za z ≤ s)
    (hk : 0 < zkap z s) : zkap z s * R3fun s < zL3 z := by
  have ha := za_pos hz1
  have hs := ha.trans_le has
  have hR : 0 < R3fun s := by unfold R3fun; positivity
  have hkap : zkap z s ≤ zkap z (za z) := by
    unfold zkap
    have := quad3_pos z
    nlinarith
  have hle : zkap z s * R3fun s ≤ zkap z (za z) * R3fun (za z) :=
    mul_le_mul hkap (R3fun_anti ha has) hR.le (hk.le.trans hkap)
  exact hle.trans_lt (zkap_R3_lt_at_za hz0 hz1)

end UpperTailPhaseBoundaries.Stars
