import UpperTailPhaseBoundaries.Stars.Support.Envelope
import UpperTailPhaseBoundaries.Stars.Support.PolyDeriv

/-!
# The touching pairs of `K_{1,4}` (`app:stars`, four leaves)

`app:stars` parametrizes the touching pairs `a³(1-a) = b³(1-b)` by `t = b/a ≥ 1`.  We use
`u = 1/t ∈ (0,1]` instead, so that the parameter interval is bounded:

`a(u) = u(1+u+u²)/(1+u+u²+u³)`,  `b(u) = (1+u+u²)/(1+u+u²+u³)`.

At `u = 1` the pair degenerates to `a = b = 3/4 = r_4`, and as `u → 0` it tends to `{0,1}`.
With `R = r⁴` the mean of the two-point law on `{a(u), b(u)}` with fourth moment `R` is

`s(u) = u(1+u+u²)²/(1+u+u²+u³)² + R(1+u+u²+u³)²/(1+u+u²)³`.

The coefficients `Λ, 𝖠, 𝖡` of the support polynomial `eq:star-support-polynomial` are written
with `h(u) = -log u/(1-u)`, extended by its limit `1` at `u = 1`.  This file proves the envelope
identity `𝖠' + 𝖡's + Λ'R = 0` (`eq:J-envelope-derivative`), `lem:K14-B-bound` in the variable `u`
(`𝖡'(u) ≥ (1-u)(1+3u)/(u(1+u+u²))`, which is `t²L₄(t)`), and the formula for `s'(u)` obtained by
eliminating `R` (the function `ϰ̂` of `app:stars`).
-/

namespace UpperTailPhaseBoundaries.Stars

open Set

/-! ### The parametrization -/

/-- `h(u) = -log u/(1-u)`, extended by its limit `1` at `u = 1`. -/
noncomputable def uh (u : ℝ) : ℝ := if u = 1 then 1 else -Real.log u / (1 - u)

/-- The smaller element `a(u)` of the touching pair. -/
noncomputable def ua (u : ℝ) : ℝ := u * (1 + u + u ^ 2) / (1 + u + u ^ 2 + u ^ 3)

/-- The larger element `b(u)` of the touching pair. -/
noncomputable def ub (u : ℝ) : ℝ := (1 + u + u ^ 2) / (1 + u + u ^ 2 + u ^ 3)

/-- The mean `s(u)` of the two-point law on `{a(u), b(u)}` with fourth moment `R`. -/
noncomputable def us (R u : ℝ) : ℝ :=
  u * (1 + u + u ^ 2) ^ 2 / (1 + u + u ^ 2 + u ^ 3) ^ 2
    + R * (1 + u + u ^ 2 + u ^ 3) ^ 2 / (1 + u + u ^ 2) ^ 3

/-- `Λ` at the touching pair `(a(u), b(u))`. -/
noncomputable def uLam (u : ℝ) : ℝ := uh u * (1 + u + u ^ 2 + u ^ 3) ^ 3 / (1 + u + u ^ 2) ^ 4

/-- `𝖠` at the touching pair `(a(u), b(u))`. -/
noncomputable def uA (u : ℝ) : ℝ :=
  -Real.log (1 + u + u ^ 2 + u ^ 3) + 3 * u ^ 4 * uh u / (1 + u + u ^ 2 + u ^ 3)

/-- `𝖡` at the touching pair `(a(u), b(u))`. -/
noncomputable def uB (u : ℝ) : ℝ :=
  Real.log (1 + u + u ^ 2) - uh u * (1 + 3 * u ^ 3) / (1 + u + u ^ 2)

/-- `p(u) = 1 + u + u² + u³ > 0` for `u ≥ 0`. -/
theorem cub_pos {u : ℝ} (hu : 0 ≤ u) : (0:ℝ) < 1 + u + u ^ 2 + u ^ 3 := by positivity

/-- `q(u) = 1 + u + u² > 0` for `u ≥ 0`. -/
theorem uq_pos {u : ℝ} (hu : 0 ≤ u) : (0:ℝ) < 1 + u + u ^ 2 := by positivity

/-- `h(u) = -log u/(1-u)` away from `u = 1`. -/
theorem uh_of_ne {u : ℝ} (h : u ≠ 1) : uh u = -Real.log u / (1 - u) := by
  rw [uh, if_neg h]

/-- `h(1) = 1`. -/
@[simp] theorem uh_one : uh 1 = 1 := by rw [uh, if_pos rfl]

/-- `a(u) > 0` for `u > 0`. -/
theorem ua_pos {u : ℝ} (hu : 0 < u) : 0 < ua u := by
  unfold ua
  have := cub_pos hu.le
  positivity

/-- `a(u) < 1`. -/
theorem ua_lt_one {u : ℝ} (hu : 0 ≤ u) : ua u < 1 := by
  unfold ua
  rw [div_lt_one (cub_pos hu)]
  linarith

/-- `b(u) > 0`. -/
theorem ub_pos {u : ℝ} (hu : 0 ≤ u) : 0 < ub u := by
  unfold ub
  have := cub_pos hu
  positivity

/-- `b(u) < 1` for `u > 0`. -/
theorem ub_lt_one {u : ℝ} (hu : 0 < u) : ub u < 1 := by
  unfold ub
  rw [div_lt_one (cub_pos hu.le)]
  have : 0 < u ^ 3 := by positivity
  linarith

/-- `a(u) < b(u)` for `u < 1`. -/
theorem ua_lt_ub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : ua u < ub u := by
  unfold ua ub
  refine div_lt_div_of_pos_right ?_ (cub_pos hu0)
  have := uq_pos hu0
  nlinarith

/-- `a(u) ≤ b(u)` for `u ≤ 1`. -/
theorem ua_le_ub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : ua u ≤ ub u := by
  unfold ua ub
  refine div_le_div_of_nonneg_right ?_ (cub_pos hu0).le
  have := uq_pos hu0
  nlinarith

/-- The pair `(a(u), b(u))` is genuine for `u < 1`. -/
theorem ub_ne_ua {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) : ub u ≠ ua u := (ua_lt_ub hu0 hu1).ne'

/-- The touching condition `a³(1-a) = b³(1-b)`, i.e. `φ₂(b) = φ₂(a)`. -/
theorem u_level {u : ℝ} (hu : 0 ≤ u) : phiFun 2 (ub u) = phiFun 2 (ua u) := by
  unfold phiFun ua ub
  have h := (cub_pos hu).ne'
  field_simp
  ring

/-- `a(0) = 0`. -/
@[simp] theorem ua_zero : ua 0 = 0 := by unfold ua; norm_num

/-- `b(0) = 1`. -/
@[simp] theorem ub_zero : ub 0 = 1 := by unfold ub; norm_num

/-- `a(1) = 3/4 = r_4`. -/
@[simp] theorem ua_one : ua 1 = 3 / 4 := by unfold ua; norm_num

/-- `b(1) = 3/4 = r_4`. -/
@[simp] theorem ub_one : ub 1 = 3 / 4 := by unfold ub; norm_num

/-- `s(0) = R`: the two-point law degenerates to `{0,1}`. -/
@[simp] theorem us_zero (R : ℝ) : us R 0 = R := by unfold us; norm_num

/-- `a` is continuous on `[0,1]`. -/
theorem continuousOn_ua : ContinuousOn ua (Icc 0 1) := by
  unfold ua
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => (cub_pos hu.1).ne'

/-- `b` is continuous on `[0,1]`. -/
theorem continuousOn_ub : ContinuousOn ub (Icc 0 1) := by
  unfold ub
  exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => (cub_pos hu.1).ne'

/-- `s` is continuous on `[0,∞)`. -/
theorem continuousAt_us (R : ℝ) {u : ℝ} (hu : 0 ≤ u) : ContinuousAt (us R) u := by
  unfold us
  have h1 : ContinuousAt (fun y : ℝ => y * (1 + y + y ^ 2) ^ 2 / (1 + y + y ^ 2 + y ^ 3) ^ 2) u :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by have := cub_pos hu; positivity)
  have h2 : ContinuousAt (fun y : ℝ => R * (1 + y + y ^ 2 + y ^ 3) ^ 2 / (1 + y + y ^ 2) ^ 3) u :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by have := uq_pos hu; positivity)
  exact h1.add h2

/-- `s` is continuous on `[0,1]`. -/
theorem continuousOn_us (R : ℝ) : ContinuousOn (us R) (Icc 0 1) := fun _ hu =>
  (continuousAt_us R hu.1).continuousWithinAt

/-- `a(u)` is nondecreasing on `[0,∞)`. -/
theorem ua_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ua x ≤ ua y := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold ua
  rw [div_le_div_iff₀ (cub_pos hx) (cub_pos hy)]
  -- `a = 1 - 1/p` with `p` increasing
  have hp : (1 + x + x ^ 2 + x ^ 3) ≤ (1 + y + y ^ 2 + y ^ 3) := by
    have h2 : x ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx hxy 2
    have h3 : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx hxy 3
    linarith
  nlinarith

/-- `b(u)` is nonincreasing on `[0,∞)`. -/
theorem ub_anti {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : ub y ≤ ub x := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold ub
  rw [div_le_div_iff₀ (cub_pos hy) (cub_pos hx)]
  -- `(1+y+y²)(1+x+x²+x³) - (1+x+x²)(1+y+y²+y³) = x³(1+y+y²) - y³(1+x+x²) ≤ 0`
  have h3 : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx hxy 3
  have key : x ^ 3 * (1 + y + y ^ 2) ≤ y ^ 3 * (1 + x + x ^ 2) := by
    have e : y ^ 3 * (1 + x + x ^ 2) - x ^ 3 * (1 + y + y ^ 2)
        = (y - x) * (x ^ 2 + x * y + y ^ 2 + x ^ 2 * y ^ 2 + x * y * (x + y)) := by ring
    have : 0 ≤ (y - x) * (x ^ 2 + x * y + y ^ 2 + x ^ 2 * y ^ 2 + x * y * (x + y)) := by
      have : 0 ≤ y - x := by linarith
      positivity
    linarith
  nlinarith

/-- `s(u) - a(u) = (R - a(u)⁴)p²/q³`. -/
theorem us_sub_ua (R : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    us R u - ua u = (R - ua u ^ 4) * (1 + u + u ^ 2 + u ^ 3) ^ 2 / (1 + u + u ^ 2) ^ 3 := by
  have h1 := (cub_pos hu).ne'
  have h2 := (uq_pos hu).ne'
  unfold us ua
  field_simp
  ring

/-- `s(u) - b(u) = (R - b(u)⁴)p²/q³`. -/
theorem us_sub_ub (R : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    us R u - ub u = (R - ub u ^ 4) * (1 + u + u ^ 2 + u ^ 3) ^ 2 / (1 + u + u ^ 2) ^ 3 := by
  have h1 := (cub_pos hu).ne'
  have h2 := (uq_pos hu).ne'
  unfold us ub
  field_simp
  ring

/-- The mean lies above `a(u)` as soon as `R ≥ a(u)⁴`. -/
theorem ua_le_us {R u : ℝ} (hu : 0 ≤ u) (h : ua u ^ 4 ≤ R) : ua u ≤ us R u := by
  have := us_sub_ua R hu
  have : 0 ≤ (R - ua u ^ 4) * (1 + u + u ^ 2 + u ^ 3) ^ 2 / (1 + u + u ^ 2) ^ 3 := by
    have : 0 ≤ R - ua u ^ 4 := by linarith
    have := uq_pos hu
    positivity
  linarith

/-- The mean lies below `b(u)` as soon as `R ≤ b(u)⁴`. -/
theorem us_le_ub {R u : ℝ} (hu : 0 ≤ u) (h : R ≤ ub u ^ 4) : us R u ≤ ub u := by
  have e := us_sub_ub R hu
  have : (R - ub u ^ 4) * (1 + u + u ^ 2 + u ^ 3) ^ 2 / (1 + u + u ^ 2) ^ 3 ≤ 0 := by
    have hq := uq_pos hu
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (by positivity)
  linarith

/-- The law with fourth moment `a(u)⁴` is the point mass at `a(u)`. -/
theorem us_ua {u : ℝ} (hu : 0 ≤ u) : us (ua u ^ 4) u = ua u := by
  have := us_sub_ua (ua u ^ 4) hu
  simp only [sub_self, zero_mul, zero_div] at this
  linarith

/-- The law with fourth moment `b(u)⁴` is the point mass at `b(u)`. -/
theorem us_ub {u : ℝ} (hu : 0 ≤ u) : us (ub u ^ 4) u = ub u := by
  have := us_sub_ub (ub u ^ 4) hu
  simp only [sub_self, zero_mul, zero_div] at this
  linarith

/-! ### The coefficients at a genuine touching pair -/

/-- `Λ_{a(u),b(u)}` in closed form. -/
theorem envLam_u {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : envLam 2 (ua u) (ub u) = uLam u := by
  have hp := (cub_pos hu0.le).ne'
  have hq := (uq_pos hu0.le).ne'
  have h1 : (1 - u) ≠ 0 := by intro h; linarith
  have hdiv : ub u / ua u = u⁻¹ := by
    unfold ua ub
    field_simp
  have hden : ub u ^ (2 + 1) - ua u ^ (2 + 1)
      = (1 - u) * (1 + u + u ^ 2) ^ 4 / (1 + u + u ^ 2 + u ^ 3) ^ 3 := by
    norm_num only
    unfold ua ub
    field_simp
    ring
  rw [envLam, hdiv, Real.log_inv, hden, uLam, uh_of_ne hu1.ne]
  field_simp

/-- `𝖠_{a(u),b(u)}` in closed form. -/
theorem envA_u {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : envA 2 (ua u) (ub u) = uA u := by
  have hp := cub_pos hu0.le
  have hq := (uq_pos hu0.le).ne'
  have h1a : 1 - ua u = 1 / (1 + u + u ^ 2 + u ^ 3) := by
    unfold ua
    field_simp
    ring
  rw [envA, envLam_u hu0 hu1, h1a, one_div, Real.log_inv, uA, uLam]
  unfold ua
  push_cast
  field_simp
  ring

/-- `𝖡_{a(u),b(u)}` in closed form. -/
theorem envB_u {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : envB 2 (ua u) (ub u) = uB u := by
  have hp := cub_pos hu0.le
  have hq := uq_pos hu0.le
  have h1 : (1 - u) ≠ 0 := by intro h; linarith
  have hodds : ua u / (1 - ua u) = u * (1 + u + u ^ 2) := by
    unfold ua
    field_simp
    ring
  rw [envB, envLam_u hu0 hu1, logOdds, hodds, Real.log_mul hu0.ne' hq.ne', uB, uLam,
    uh_of_ne hu1.ne]
  unfold ua
  push_cast
  field_simp
  ring

/-! ### Derivatives -/

/-- `h'(u)`. -/
noncomputable def uhD (u : ℝ) : ℝ := (uh u - 1 / u) / (1 - u)

/-- The derivative of `h`. -/
theorem hasDerivAt_uh {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : HasDerivAt uh (uhD u) u := by
  have h1 : (1 - u) ≠ 0 := by intro h; linarith
  have hev : (fun y => -Real.log y / (1 - y)) =ᶠ[nhds u] uh := by
    filter_upwards [eventually_ne_nhds hu1.ne] with y hy
    rw [uh_of_ne hy]
  have h := ((Real.hasDerivAt_log hu0.ne').neg).div ((hasDerivAt_id u).const_sub 1) h1
  refine (h.congr_of_eventuallyEq hev.symm).congr_deriv ?_
  unfold uhD
  rw [uh_of_ne hu1.ne]
  simp only [id, Pi.neg_apply]
  field_simp
  ring

/-- `h(u) → 1` as `u → 1`: `h` is the slope of `log` at `1`. -/
theorem continuousAt_uh_one : ContinuousAt uh 1 := by
  have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log (one_ne_zero (α := ℝ))
  have hslope := hd.tendsto_slope
  have heq : slope Real.log 1 =ᶠ[nhdsWithin 1 {1}ᶜ] uh := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ 1 := hy
    rw [slope_def_field, uh_of_ne hy', Real.log_one, sub_zero]
    have h1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy'
    have h2 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy')
    rw [div_eq_div_iff h1 h2]
    ring
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt, uh_one]
  exact hslope.congr' heq

/-- `h` is continuous on `(0,1]`. -/
theorem continuousAt_uh {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : ContinuousAt uh u := by
  rcases hu1.lt_or_eq with h | h
  · exact (hasDerivAt_uh hu0 h).continuousAt
  · rw [h]; exact continuousAt_uh_one

/-- `Λ'(u)`. -/
noncomputable def uLamD (u : ℝ) : ℝ :=
  uhD u * (1 + u + u ^ 2 + u ^ 3) ^ 3 / (1 + u + u ^ 2) ^ 4
    + uh u * ((1 + u + u ^ 2 + u ^ 3) ^ 2 * (3 * (1 + 2 * u + 3 * u ^ 2) * (1 + u + u ^ 2)
      - 4 * (1 + u + u ^ 2 + u ^ 3) * (1 + 2 * u)) / (1 + u + u ^ 2) ^ 5)

/-- `𝖠'(u)`. -/
noncomputable def uAD (u : ℝ) : ℝ :=
  -(1 + 2 * u + 3 * u ^ 2) / (1 + u + u ^ 2 + u ^ 3)
    + 3 * (4 * u ^ 3 * uh u + u ^ 4 * uhD u) / (1 + u + u ^ 2 + u ^ 3)
    - 3 * u ^ 4 * uh u * (1 + 2 * u + 3 * u ^ 2) / (1 + u + u ^ 2 + u ^ 3) ^ 2

/-- `𝖡'(u)`. -/
noncomputable def uBD (u : ℝ) : ℝ :=
  (1 + 2 * u) / (1 + u + u ^ 2)
    - ((uhD u * (1 + 3 * u ^ 3) + 9 * u ^ 2 * uh u) * (1 + u + u ^ 2)
      - uh u * (1 + 3 * u ^ 3) * (1 + 2 * u)) / (1 + u + u ^ 2) ^ 2

/-- `s'(u)`. -/
noncomputable def usD (R u : ℝ) : ℝ :=
  (1 - u) * ((u ^ 14 + 8 * u ^ 13 + 36 * u ^ 12 + 108 * u ^ 11 + 241 * u ^ 10 + 416 * u ^ 9
      + 573 * u ^ 8 + 636 * u ^ 7 + 573 * u ^ 6 + 416 * u ^ 5 + 241 * u ^ 4 + 108 * u ^ 3
      + 36 * u ^ 2 + 8 * u + 1)
    - R * (u ^ 14 + 8 * u ^ 13 + 27 * u ^ 12 + 64 * u ^ 11 + 121 * u ^ 10 + 184 * u ^ 9
      + 235 * u ^ 8 + 256 * u ^ 7 + 235 * u ^ 6 + 184 * u ^ 5 + 121 * u ^ 4 + 64 * u ^ 3
      + 27 * u ^ 2 + 8 * u + 1))
    / ((1 + u + u ^ 2 + u ^ 3) ^ 3 * (1 + u + u ^ 2) ^ 4)

/-- The derivative of `Λ(u)`. -/
theorem hasDerivAt_uLam {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : HasDerivAt uLam (uLamD u) u := by
  have hq := uq_pos hu0.le
  have hp := cub_pos hu0.le
  have hP : HasDerivAt (fun y : ℝ => (1 + y + y ^ 2 + y ^ 3) ^ 3)
      (3 + 2 * 6 * u + 3 * 10 * u ^ 2 + 4 * 12 * u ^ 3 + 5 * 12 * u ^ 4 + 6 * 10 * u ^ 5
        + 7 * 6 * u ^ 6 + 8 * 3 * u ^ 7 + 9 * 1 * u ^ 8) u :=
    hasDerivAt_poly12' 1 3 6 10 12 12 10 6 3 1 0 0 0 u (fun y => by ring) (by ring)
  have hQ : HasDerivAt (fun y : ℝ => (1 + y + y ^ 2) ^ 4)
      (4 + 2 * 10 * u + 3 * 16 * u ^ 2 + 4 * 19 * u ^ 3 + 5 * 16 * u ^ 4 + 6 * 10 * u ^ 5
        + 7 * 4 * u ^ 6 + 8 * 1 * u ^ 7) u :=
    hasDerivAt_poly12' 1 4 10 16 19 16 10 4 1 0 0 0 0 u (fun y => by ring) (by ring)
  have h := ((hasDerivAt_uh hu0 hu1).mul hP).div hQ (by positivity)
  unfold uLam
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · rfl
  · simp only [Pi.mul_apply]
    unfold uLamD
    field_simp
    ring

/-- The derivative of `𝖠(u)`. -/
theorem hasDerivAt_uA {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : HasDerivAt uA (uAD u) u := by
  have hp := cub_pos hu0.le
  have hP : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2 + y ^ 3) (1 + 2 * 1 * u + 3 * 1 * u ^ 2) u :=
    hasDerivAt_poly12' 1 1 1 1 0 0 0 0 0 0 0 0 0 u (fun y => by ring) (by ring)
  have h4 : HasDerivAt (fun y : ℝ => 3 * y ^ 4) (4 * 3 * u ^ 3) u :=
    hasDerivAt_poly12' 0 0 0 0 3 0 0 0 0 0 0 0 0 u (fun y => by ring) (by ring)
  have h := (hP.log hp.ne').neg.add ((h4.mul (hasDerivAt_uh hu0 hu1)).div hP hp.ne')
  unfold uA
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · rfl
  · simp only [Pi.mul_apply]
    unfold uAD
    field_simp
    ring

/-- The derivative of `𝖡(u)`. -/
theorem hasDerivAt_uB {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : HasDerivAt uB (uBD u) u := by
  have hq := uq_pos hu0.le
  have hQ : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2) (1 + 2 * 1 * u) u :=
    hasDerivAt_poly12' 1 1 1 0 0 0 0 0 0 0 0 0 0 u (fun y => by ring) (by ring)
  have hC : HasDerivAt (fun y : ℝ => 1 + 3 * y ^ 3) (3 * 3 * u ^ 2) u :=
    hasDerivAt_poly12' 1 0 0 3 0 0 0 0 0 0 0 0 0 u (fun y => by ring) (by ring)
  have h := (hQ.log hq.ne').sub (((hasDerivAt_uh hu0 hu1).mul hC).div hQ hq.ne')
  unfold uB
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · rfl
  · simp only [Pi.mul_apply]
    unfold uBD
    field_simp
    ring

/-- The derivative of `s(u)`. -/
theorem hasDerivAt_us (R : ℝ) {u : ℝ} (hu : 0 ≤ u) : HasDerivAt (us R) (usD R u) u := by
  have hp := cub_pos hu
  have hq := uq_pos hu
  have hN1 : HasDerivAt (fun y : ℝ => y * (1 + y + y ^ 2) ^ 2)
      (1 + 2 * 2 * u + 3 * 3 * u ^ 2 + 4 * 2 * u ^ 3 + 5 * 1 * u ^ 4) u :=
    hasDerivAt_poly12' 0 1 2 3 2 1 0 0 0 0 0 0 0 u (fun y => by ring) (by ring)
  have hD1 : HasDerivAt (fun y : ℝ => (1 + y + y ^ 2 + y ^ 3) ^ 2)
      (2 + 2 * 3 * u + 3 * 4 * u ^ 2 + 4 * 3 * u ^ 3 + 5 * 2 * u ^ 4 + 6 * 1 * u ^ 5) u :=
    hasDerivAt_poly12' 1 2 3 4 3 2 1 0 0 0 0 0 0 u (fun y => by ring) (by ring)
  have hN2 : HasDerivAt (fun y : ℝ => R * (1 + y + y ^ 2 + y ^ 3) ^ 2)
      (2 * R + 2 * (3 * R) * u + 3 * (4 * R) * u ^ 2 + 4 * (3 * R) * u ^ 3
        + 5 * (2 * R) * u ^ 4 + 6 * R * u ^ 5) u :=
    hasDerivAt_poly12' R (2 * R) (3 * R) (4 * R) (3 * R) (2 * R) R 0 0 0 0 0 0 u
      (fun y => by ring) (by ring)
  have hD2 : HasDerivAt (fun y : ℝ => (1 + y + y ^ 2) ^ 3)
      (3 + 2 * 6 * u + 3 * 7 * u ^ 2 + 4 * 6 * u ^ 3 + 5 * 3 * u ^ 4 + 6 * 1 * u ^ 5) u :=
    hasDerivAt_poly12' 1 3 6 7 6 3 1 0 0 0 0 0 0 u (fun y => by ring) (by ring)
  have h := (hN1.div hD1 (by positivity)).add (hN2.div hD2 (by positivity))
  unfold us
  refine h.congr_deriv ?_
  unfold usD
  field_simp
  ring

/-- `𝖠` is continuous on `(0,1]`. -/
theorem continuousAt_uA {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : ContinuousAt uA u := by
  have hH := continuousAt_uh hu0 hu1
  have hp := cub_pos hu0.le
  unfold uA
  have hl : ContinuousAt (fun y : ℝ => Real.log (1 + y + y ^ 2 + y ^ 3)) u :=
    ContinuousAt.log (by fun_prop) hp.ne'
  have hr : ContinuousAt (fun y : ℝ => 3 * y ^ 4 * uh y / (1 + y + y ^ 2 + y ^ 3)) u :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hp.ne'
  exact hl.neg.add hr

/-- `𝖡` is continuous on `(0,1]`. -/
theorem continuousAt_uB {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : ContinuousAt uB u := by
  have hH := continuousAt_uh hu0 hu1
  have hq := uq_pos hu0.le
  unfold uB
  have hl : ContinuousAt (fun y : ℝ => Real.log (1 + y + y ^ 2)) u :=
    ContinuousAt.log (by fun_prop) hq.ne'
  have hr : ContinuousAt (fun y : ℝ => uh y * (1 + 3 * y ^ 3) / (1 + y + y ^ 2)) u :=
    ContinuousAt.div (by fun_prop) (by fun_prop) hq.ne'
  exact hl.sub hr

/-- `Λ` is continuous on `(0,1]`. -/
theorem continuousAt_uLam {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : ContinuousAt uLam u := by
  have hH := continuousAt_uh hu0 hu1
  have hq := uq_pos hu0.le
  unfold uLam
  exact ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)

/-! ### The envelope identity and `lem:K14-B-bound` -/

/-- **`eq:J-envelope-derivative`** for `K_{1,4}`: `𝖠' + 𝖡's + Λ'R = 0`. -/
theorem envelope_identity_four (R : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    uAD u + uBD u * us R u + uLamD u * R = 0 := by
  have hp := (cub_pos hu0.le).ne'
  have hq := (uq_pos hu0.le).ne'
  have h1 : (1 - u) ≠ 0 := by intro h; linarith
  have hu : u ≠ 0 := hu0.ne'
  unfold uAD uBD uLamD uhD us
  field_simp
  ring

/-- `φ(u) = 3 - u - 3u³ + u⁴ + 6u log u`, the function `u⁴φ₄(1/u)` of `lem:K14-B-bound`. -/
noncomputable def phi4 (u : ℝ) : ℝ := 3 - u - 3 * u ^ 3 + u ^ 4 + 6 * u * Real.log u

/-- `φ ≥ 0` on `(0,1]`: `φ(1) = φ'(1) = 0` and `φ''(u) = 6(1-u)²(1+2u)/u ≥ 0`. -/
theorem phi4_nonneg {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) : 0 ≤ phi4 u := by
  have hd1 : ∀ x : ℝ, 0 < x →
      HasDerivAt phi4 (5 - 9 * x ^ 2 + 4 * x ^ 3 + 6 * Real.log x) x := by
    intro x hx
    have hpoly : HasDerivAt (fun y : ℝ => 3 - y - 3 * y ^ 3 + y ^ 4)
        (-1 + 3 * (-3) * x ^ 2 + 4 * 1 * x ^ 3) x :=
      hasDerivAt_poly12' 3 (-1) 0 (-3) 1 0 0 0 0 0 0 0 0 x (fun y => by ring) (by ring)
    have hlog : HasDerivAt (fun y : ℝ => 6 * y * Real.log y)
        (6 * Real.log x + 6 * x * x⁻¹) x := by
      have := ((hasDerivAt_id x).const_mul 6).mul (Real.hasDerivAt_log hx.ne')
      refine (this.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
      · simp
      · simp
    have h := hpoly.add hlog
    unfold phi4
    refine h.congr_deriv ?_
    field_simp
    ring
  have hd2 : ∀ x : ℝ, 0 < x → HasDerivAt (fun y => 5 - 9 * y ^ 2 + 4 * y ^ 3 + 6 * Real.log y)
      (6 * (1 - x) ^ 2 * (1 + 2 * x) / x) x := by
    intro x hx
    have hpoly : HasDerivAt (fun y : ℝ => 5 - 9 * y ^ 2 + 4 * y ^ 3)
        (2 * (-9) * x + 3 * 4 * x ^ 2) x :=
      hasDerivAt_poly12' 5 0 (-9) 4 0 0 0 0 0 0 0 0 0 x (fun y => by ring) (by ring)
    have h := hpoly.add ((Real.hasDerivAt_log hx.ne').const_mul 6)
    refine h.congr_deriv ?_
    field_simp
    ring
  have hmono : MonotoneOn (fun y => 5 - 9 * y ^ 2 + 4 * y ^ 3 + 6 * Real.log y) (Ioc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
    · intro x hx
      exact (hd2 x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hd2 x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hd2 x hx.1).deriv]
      have := hx.1
      positivity
  have hd1le : ∀ x ∈ Ioc (0:ℝ) 1, 5 - 9 * x ^ 2 + 4 * x ^ 3 + 6 * Real.log x ≤ 0 := by
    intro x hx
    have := hmono hx ⟨one_pos, le_rfl⟩ hx.2
    simp only [one_pow, Real.log_one, mul_zero, add_zero] at this
    linarith
  have hanti : AntitoneOn phi4 (Ioc 0 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
    · intro x hx
      exact (hd1 x hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      exact (hd1 x hx.1).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hd1 x hx.1).deriv]
      exact hd1le x ⟨hx.1, hx.2.le⟩
  have h1 := hanti ⟨hu0, hu1⟩ ⟨one_pos, le_rfl⟩ hu1
  have h0 : phi4 1 = 0 := by unfold phi4; simp
  linarith

/-- **`lem:K14-B-bound`** in the variable `u = 1/t`: `𝖡'(u) ≥ (1-u)(1+3u)/(u(1+u+u²))`, which is
`t²L₄(t)` since `dt/du = -t²`. -/
theorem uBD_ge {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    (1 - u) * (1 + 3 * u) / (u * (1 + u + u ^ 2)) ≤ uBD u := by
  have hq := uq_pos hu0.le
  have h1 : (1 - u) ≠ 0 := by intro h; linarith
  have hid : uBD u - (1 - u) * (1 + 3 * u) / (u * (1 + u + u ^ 2))
      = 2 * u * phi4 u / ((1 - u) ^ 2 * (1 + u + u ^ 2) ^ 2) := by
    unfold uBD uhD phi4
    rw [uh_of_ne hu1.ne]
    field_simp
    ring
  have hφ := phi4_nonneg hu0 hu1.le
  have : 0 ≤ 2 * u * phi4 u / ((1 - u) ^ 2 * (1 + u + u ^ 2) ^ 2) := by positivity
  linarith

/-! ### The formula for `s'(u)` on the envelope -/

/-- The polynomial `P₈` of `app:stars` (palindromic, so the same in `t` and in `u`). -/
noncomputable def uP8 (u : ℝ) : ℝ :=
  u ^ 8 + 6 * u ^ 7 + 12 * u ^ 6 + 18 * u ^ 5 + 22 * u ^ 4 + 18 * u ^ 3 + 12 * u ^ 2 + 6 * u + 1

/-- The polynomial `Q₈` of `app:stars`. -/
noncomputable def uQ8 (u : ℝ) : ℝ :=
  u ^ 8 + 6 * u ^ 7 + 21 * u ^ 6 + 38 * u ^ 5 + 48 * u ^ 4 + 38 * u ^ 3 + 21 * u ^ 2 + 6 * u + 1

/-- Eliminating `R` between `s(u)` and `s'(u)`: `s'(u) = (1-u)(Q₈ - sP₈)/(p³q)`, the analogue
of `ϰ̂(t,s)`. -/
theorem usD_eq (R : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    usD R u = (1 - u) * (uQ8 u - us R u * uP8 u)
      / ((1 + u + u ^ 2 + u ^ 3) ^ 3 * (1 + u + u ^ 2)) := by
  have hp := (cub_pos hu).ne'
  have hq := (uq_pos hu).ne'
  unfold usD uQ8 us uP8
  field_simp
  ring

/-- `s'(u) > 0` on `(0,1)`: the mean increases from `R` to `r` as `u` runs up to `u_r`. -/
theorem usD_pos {R u : ℝ} (hR1 : R < 1) (hu0 : 0 < u) (hu1 : u < 1) :
    0 < usD R u := by
  have hp := cub_pos hu0.le
  have hq := uq_pos hu0.le
  unfold usD
  have h1 : (0:ℝ) < 1 - u := by linarith
  have h2 : (0:ℝ) < 1 - R := by linarith
  have hsplit : (u ^ 14 + 8 * u ^ 13 + 36 * u ^ 12 + 108 * u ^ 11 + 241 * u ^ 10 + 416 * u ^ 9
      + 573 * u ^ 8 + 636 * u ^ 7 + 573 * u ^ 6 + 416 * u ^ 5 + 241 * u ^ 4 + 108 * u ^ 3
      + 36 * u ^ 2 + 8 * u + 1)
    - R * (u ^ 14 + 8 * u ^ 13 + 27 * u ^ 12 + 64 * u ^ 11 + 121 * u ^ 10 + 184 * u ^ 9
      + 235 * u ^ 8 + 256 * u ^ 7 + 235 * u ^ 6 + 184 * u ^ 5 + 121 * u ^ 4 + 64 * u ^ 3
      + 27 * u ^ 2 + 8 * u + 1)
    = (1 - R) * (u ^ 14 + 8 * u ^ 13 + 27 * u ^ 12 + 64 * u ^ 11 + 121 * u ^ 10 + 184 * u ^ 9
      + 235 * u ^ 8 + 256 * u ^ 7 + 235 * u ^ 6 + 184 * u ^ 5 + 121 * u ^ 4 + 64 * u ^ 3
      + 27 * u ^ 2 + 8 * u + 1)
      + u ^ 2 * (9 * u ^ 10 + 44 * u ^ 9 + 120 * u ^ 8 + 232 * u ^ 7 + 338 * u ^ 6 + 380 * u ^ 5
        + 338 * u ^ 4 + 232 * u ^ 3 + 120 * u ^ 2 + 44 * u + 9) := by ring
  rw [hsplit]
  positivity

end UpperTailPhaseBoundaries.Stars
