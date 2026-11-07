import UpperTailPhaseBoundaries.Stars.Support.Envelope4
import UpperTailPhaseBoundaries.Stars.Support.Curvature4
import UpperTailPhaseBoundaries.Stars.Support.StrictReduction

/-!
# `prop:star-strict` for `K_{1,4}` (`app:stars`, four leaves)

This file follows `Strict3.lean`, with the touching pairs `(a(u), b(u))` of `Envelope4.lean`
(`u = 1/t`) and the bridge function `Ψ_{W₄}` of `Curvature4.lean`.  With `R = r⁴`, `s = s(u)`,

`F(u) = 2(𝖠 + 𝖡s + ΛR - ℓ(r)s - log(1-r)) - J_r(s) + Ψ_{W₄}(s) - κ(r - s)`,
`G(u) = 2(𝖡 - ℓ(r)) - J_r'(s) + Ψ_{W₄}'(s) + κ`,

so that `F' = s'G` and `G' = 2𝖡' - s'(1/(s(1-s)) - W₄(s))`.  The positivity of `G'` is the
content of `lem:K14-B-bound`, `lem:K14-low` and `lem:K14-high`:

* `k14_low`: for `a(u) ≤ σ ≤ 1/2`, `ℋ(σ) = 2(1+3u)p³σ(1-σ) - u(Q₈ - σP₈) > 0`
  (`p = 1+u+u²+u³`); `ℋ` is a concave quadratic, positive at `a(u)` and at `1/2`.
* `k14_high`: for `max(a(u),1/2) ≤ σ ≤ b(u)`,
  `2(1+3u)p³·81σ(1-σ) - u(Q₈ - σP₈)(81 - 64σ⁴) > 0`; after division by `81 - 64σ⁴` this is a
  concave function of `σ` (the concavity of `𝒦(σ) = 81σ(1-σ)/(81-64σ⁴)` on `[1/2,1]`), positive
  at the endpoints.

The two endpoint inequalities at `σ = 1/2` use `a(u) ≤ 1/2`, i.e. `1 - u - u² - u³ ≥ 0`; they are
proved by an explicit decomposition `f = (1-u-u²-u³)A + B` with `A` and `B` nonnegative on
`[0,1]`.
-/

namespace UpperTailPhaseBoundaries.Stars

open Set

/-! ### `lem:K14-low` -/

/-- `ℋ(σ) = 2(1+3u)p³σ(1-σ) - u(Q₈ - σP₈)`, a positive multiple of `ℋ_t(σ)` of `lem:K14-low`. -/
noncomputable def lowH (u σ : ℝ) : ℝ :=
  2 * (1 + 3 * u) * (1 + u + u ^ 2 + u ^ 3) ^ 3 * σ * (1 - σ) - u * (uQ8 u - σ * uP8 u)

/-- `a(u) ≤ 1/2` forces `1 - u - u² - u³ ≥ 0`. -/
theorem R0_nonneg_of_ua_le {u : ℝ} (hu : 0 ≤ u) (h : ua u ≤ 1 / 2) :
    0 ≤ 1 - u - u ^ 2 - u ^ 3 := by
  unfold ua at h
  rw [div_le_iff₀ (cub_pos hu)] at h
  nlinarith

/-- `ℋ(a(u)) > 0` when `a(u) ≤ 1/2`. -/
theorem lowH_ua_pos {u : ℝ} (hu0 : 0 < u) (hR0 : 0 ≤ 1 - u - u ^ 2 - u ^ 3) :
    0 < lowH u (ua u) := by
  have hp := (cub_pos hu0.le).ne'
  have hid : lowH u (ua u) = u * (1 + u + u ^ 2)
      * ((1 - u - u ^ 2 - u ^ 3) * (1 + 3 * u) + 2 * u + 2 * u ^ 2) := by
    unfold lowH ua uQ8 uP8
    field_simp
    ring
  rw [hid]
  positivity

/-- `ℋ(1/2) > 0` when `a(u) ≤ 1/2`. -/
theorem lowH_half_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hR0 : 0 ≤ 1 - u - u ^ 2 - u ^ 3) :
    0 < lowH u (1 / 2) := by
  have h1 : 0 ≤ 1 - u := by linarith
  have hid : 2 * lowH u (1 / 2) = (1 - u - u ^ 2 - u ^ 3) * (10 * u ^ 2 * (1 + u))
      + (1 * (u ^ 0 * (1 - u) ^ 10) + 15 * (u ^ 1 * (1 - u) ^ 9) + 89 * (u ^ 2 * (1 - u) ^ 8)
        + 290 * (u ^ 3 * (1 - u) ^ 7) + 592 * (u ^ 4 * (1 - u) ^ 6)
        + 802 * (u ^ 5 * (1 - u) ^ 5) + 728 * (u ^ 6 * (1 - u) ^ 4)
        + 432 * (u ^ 7 * (1 - u) ^ 3) + 176 * (u ^ 8 * (1 - u) ^ 2)
        + 76 * (u ^ 9 * (1 - u) ^ 1) + 32 * (u ^ 10 * (1 - u) ^ 0)) := by
    unfold lowH uQ8 uP8
    ring
  have hA : 0 ≤ (1 - u - u ^ 2 - u ^ 3) * (10 * u ^ 2 * (1 + u)) := by positivity
  have hB : 0 < 1 * (u ^ 0 * (1 - u) ^ 10) + 15 * (u ^ 1 * (1 - u) ^ 9)
      + 89 * (u ^ 2 * (1 - u) ^ 8) + 290 * (u ^ 3 * (1 - u) ^ 7) + 592 * (u ^ 4 * (1 - u) ^ 6)
      + 802 * (u ^ 5 * (1 - u) ^ 5) + 728 * (u ^ 6 * (1 - u) ^ 4)
      + 432 * (u ^ 7 * (1 - u) ^ 3) + 176 * (u ^ 8 * (1 - u) ^ 2)
      + 76 * (u ^ 9 * (1 - u) ^ 1) + 32 * (u ^ 10 * (1 - u) ^ 0) := by
    have hsum : (1 - u) ^ 10 + u ^ 10 ≤ 1 * (u ^ 0 * (1 - u) ^ 10) + 15 * (u ^ 1 * (1 - u) ^ 9)
        + 89 * (u ^ 2 * (1 - u) ^ 8) + 290 * (u ^ 3 * (1 - u) ^ 7)
        + 592 * (u ^ 4 * (1 - u) ^ 6) + 802 * (u ^ 5 * (1 - u) ^ 5)
        + 728 * (u ^ 6 * (1 - u) ^ 4) + 432 * (u ^ 7 * (1 - u) ^ 3)
        + 176 * (u ^ 8 * (1 - u) ^ 2) + 76 * (u ^ 9 * (1 - u) ^ 1)
        + 32 * (u ^ 10 * (1 - u) ^ 0) := by
      have t1 : 0 ≤ 15 * (u ^ 1 * (1 - u) ^ 9) + 89 * (u ^ 2 * (1 - u) ^ 8)
          + 290 * (u ^ 3 * (1 - u) ^ 7) + 592 * (u ^ 4 * (1 - u) ^ 6)
          + 802 * (u ^ 5 * (1 - u) ^ 5) + 728 * (u ^ 6 * (1 - u) ^ 4)
          + 432 * (u ^ 7 * (1 - u) ^ 3) + 176 * (u ^ 8 * (1 - u) ^ 2)
          + 76 * (u ^ 9 * (1 - u) ^ 1) := by positivity
      have t2 : 0 ≤ u ^ 10 := by positivity
      simp only [pow_zero, one_mul, mul_one] at t1 ⊢
      nlinarith
    have hpos : 0 < (1 - u) ^ 10 + u ^ 10 := by
      rcases eq_or_lt_of_le hu0 with h | h
      · rw [← h]; norm_num
      · have := pow_pos h 10
        have := pow_nonneg h1 10
        linarith
    linarith
  linarith

/-- The chord identity for the quadratic `ℋ`. -/
theorem lowH_chord (u e₁ e₂ σ : ℝ) :
    lowH u σ * (e₂ - e₁) = (e₂ - σ) * lowH u e₁ + (σ - e₁) * lowH u e₂
      + 2 * (1 + 3 * u) * (1 + u + u ^ 2 + u ^ 3) ^ 3 * ((σ - e₁) * (e₂ - σ) * (e₂ - e₁)) := by
  unfold lowH
  ring

/-- **`lem:K14-low`** in the variable `u`. -/
theorem k14_low {u σ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (haσ : ua u ≤ σ) (hσ : σ ≤ 1 / 2) :
    0 < lowH u σ := by
  have hR0 := R0_nonneg_of_ua_le hu0.le (haσ.trans hσ)
  have h1 := lowH_ua_pos hu0 hR0
  have h2 := lowH_half_pos hu0.le hu1.le hR0
  rcases eq_or_lt_of_le (haσ.trans hσ) with heq | hlt
  · have : σ = 1 / 2 := le_antisymm hσ (heq ▸ haσ)
    rw [this]; exact h2
  · have key := lowH_chord u (ua u) (1 / 2) σ
    have hd : 0 < 1 / 2 - ua u := by linarith
    have ht3 : 0 ≤ 2 * (1 + 3 * u) * (1 + u + u ^ 2 + u ^ 3) ^ 3
        * ((σ - ua u) * (1 / 2 - σ) * (1 / 2 - ua u)) := by
      have : 0 ≤ σ - ua u := by linarith
      have : 0 ≤ 1 / 2 - σ := by linarith
      positivity
    have ht12 : 0 < (1 / 2 - σ) * lowH u (ua u) + (σ - ua u) * lowH u (1 / 2) := by
      rcases eq_or_lt_of_le hσ with hs | hs
      · rw [hs]
        have : 0 < (1 / 2 - ua u) * lowH u (1 / 2) := mul_pos hd h2
        linarith
      · have : 0 < (1 / 2 - σ) * lowH u (ua u) := mul_pos (by linarith) h1
        have : 0 ≤ (σ - ua u) * lowH u (1 / 2) := mul_nonneg (by linarith) h2.le
        linarith
    have : 0 < lowH u σ * (1 / 2 - ua u) := by linarith
    exact pos_of_mul_pos_left this hd.le

/-! ### `lem:K14-high` -/

/-- `2(1+3u)p³·81σ(1-σ) - u(Q₈ - σP₈)(81 - 64σ⁴)`, a positive multiple of `E_t(σ) - R₁(σ)`. -/
noncomputable def highH (u σ : ℝ) : ℝ :=
  2 * (1 + 3 * u) * (1 + u + u ^ 2 + u ^ 3) ^ 3 * (81 * σ * (1 - σ))
    - u * (uQ8 u - σ * uP8 u) * (81 - 64 * σ ^ 4)

/-- The endpoint inequality of `lem:K14-high` at `σ = a(u)`. -/
theorem highH_ua_pos {u : ℝ} (hu0 : 0 < u) : 0 < highH u (ua u) := by
  have hp := cub_pos hu0.le
  have hid : highH u (ua u) = u * (1 + u + u ^ 2)
      * (333 * u ^ 16 + 1776 * u ^ 15 + 5584 * u ^ 14 + 11288 * u ^ 13 + 16464 * u ^ 12
        + 17424 * u ^ 11 + 13560 * u ^ 10 + 7320 * u ^ 9 + 3210 * u ^ 8 + 3024 * u ^ 7
        + 4896 * u ^ 6 + 6344 * u ^ 5 + 5896 * u ^ 4 + 3888 * u ^ 3 + 1944 * u ^ 2 + 648 * u
        + 81) / (1 + u + u ^ 2 + u ^ 3) ^ 4 := by
    unfold highH ua uQ8 uP8
    field_simp
    ring
  rw [hid]
  positivity

/-- The endpoint inequality of `lem:K14-high` at `σ = b(u)`. -/
theorem highH_ub_pos {u : ℝ} (hu0 : 0 < u) : 0 < highH u (ub u) := by
  have hp := cub_pos hu0.le
  have hid : highH u (ub u) = u ^ 3 * (1 + u + u ^ 2)
      * (405 * u ^ 16 + 1944 * u ^ 15 + 5184 * u ^ 14 + 10368 * u ^ 13 + 15616 * u ^ 12
        + 18008 * u ^ 11 + 15912 * u ^ 10 + 9504 * u ^ 9 + 3210 * u ^ 8 + 840 * u ^ 7
        + 2544 * u ^ 6 + 5760 * u ^ 5 + 6744 * u ^ 4 + 4808 * u ^ 3 + 2344 * u ^ 2 + 480 * u
        + 9) / (1 + u + u ^ 2 + u ^ 3) ^ 4 := by
    unfold highH ub uQ8 uP8
    field_simp
    ring
  rw [hid]
  positivity

/-- The endpoint inequality of `lem:K14-high` at `σ = 1/2`, when `a(u) ≤ 1/2`. -/
theorem highH_half_pos {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hR0 : 0 ≤ 1 - u - u ^ 2 - u ^ 3) :
    0 < highH u (1 / 2) := by
  have h1 : 0 ≤ 1 - u := by linarith
  have hid : 2 * highH u (1 / 2) = (1 - u - u ^ 2 - u ^ 3) * (700 * u ^ 2 * (1 + u))
      + (81 * (u ^ 0 * (1 - u) ^ 10) + 1219 * (u ^ 1 * (1 - u) ^ 9)
        + 7379 * (u ^ 2 * (1 - u) ^ 8) + 24826 * (u ^ 3 * (1 - u) ^ 7)
        + 52892 * (u ^ 4 * (1 - u) ^ 6) + 75638 * (u ^ 5 * (1 - u) ^ 5)
        + 73734 * (u ^ 6 * (1 - u) ^ 4) + 48640 * (u ^ 7 * (1 - u) ^ 3)
        + 22728 * (u ^ 8 * (1 - u) ^ 2) + 9456 * (u ^ 9 * (1 - u) ^ 1)
        + 3208 * (u ^ 10 * (1 - u) ^ 0)) := by
    unfold highH uQ8 uP8
    ring
  have hA : 0 ≤ (1 - u - u ^ 2 - u ^ 3) * (700 * u ^ 2 * (1 + u)) := by positivity
  have hB : 0 < 81 * (u ^ 0 * (1 - u) ^ 10) + 1219 * (u ^ 1 * (1 - u) ^ 9)
        + 7379 * (u ^ 2 * (1 - u) ^ 8) + 24826 * (u ^ 3 * (1 - u) ^ 7)
        + 52892 * (u ^ 4 * (1 - u) ^ 6) + 75638 * (u ^ 5 * (1 - u) ^ 5)
        + 73734 * (u ^ 6 * (1 - u) ^ 4) + 48640 * (u ^ 7 * (1 - u) ^ 3)
        + 22728 * (u ^ 8 * (1 - u) ^ 2) + 9456 * (u ^ 9 * (1 - u) ^ 1)
        + 3208 * (u ^ 10 * (1 - u) ^ 0) := by
    have t1 : 0 ≤ 1219 * (u ^ 1 * (1 - u) ^ 9)
        + 7379 * (u ^ 2 * (1 - u) ^ 8) + 24826 * (u ^ 3 * (1 - u) ^ 7)
        + 52892 * (u ^ 4 * (1 - u) ^ 6) + 75638 * (u ^ 5 * (1 - u) ^ 5)
        + 73734 * (u ^ 6 * (1 - u) ^ 4) + 48640 * (u ^ 7 * (1 - u) ^ 3)
        + 22728 * (u ^ 8 * (1 - u) ^ 2) + 9456 * (u ^ 9 * (1 - u) ^ 1) := by positivity
    have hpos : 0 < (1 - u) ^ 10 + u ^ 10 := by
      rcases eq_or_lt_of_le hu0 with h | h
      · rw [← h]; norm_num
      · have := pow_pos h 10
        have := pow_nonneg h1 10
        linarith
    have t2 : 0 ≤ (1 - u) ^ 10 := pow_nonneg h1 10
    have t3 : 0 ≤ u ^ 10 := pow_nonneg hu0 10
    simp only [pow_zero, one_mul, mul_one] at t1 ⊢
    nlinarith
  linarith

/-- `𝒦(σ) = 81σ(1-σ)/(81 - 64σ⁴) = 1/R₁(σ)`. -/
noncomputable def kK (σ : ℝ) : ℝ := 81 * σ * (1 - σ) / (81 - 64 * σ ^ 4)

/-- `𝒦'(σ)`. -/
noncomputable def kKD (σ : ℝ) : ℝ :=
  -81 * (128 * σ ^ 5 - 192 * σ ^ 4 + 162 * σ - 81) / (81 - 64 * σ ^ 4) ^ 2

/-- `𝒦''(σ)`. -/
noncomputable def kKD2 (σ : ℝ) : ℝ :=
  -486 * (4096 * σ ^ 8 - 8192 * σ ^ 7 + 20736 * σ ^ 4 - 17280 * σ ^ 3 + 2187)
    / (81 - 64 * σ ^ 4) ^ 3

/-- `81 - 64σ⁴ > 0` on `[0,1]`. -/
theorem kK_den_pos {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : 0 < 81 - 64 * σ ^ 4 := by
  have : σ ^ 4 ≤ 1 := pow_le_one₀ h0 h1
  linarith

/-- The derivative of `𝒦`. -/
theorem hasDerivAt_kK {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : HasDerivAt kK (kKD σ) σ := by
  have hd := kK_den_pos h0 h1
  have hN : HasDerivAt (fun y : ℝ => 81 * y * (1 - y)) (81 + 2 * (-81) * σ) σ :=
    hasDerivAt_poly12' 0 81 (-81) 0 0 0 0 0 0 0 0 0 0 σ (fun y => by ring) (by ring)
  have hD : HasDerivAt (fun y : ℝ => 81 - 64 * y ^ 4) (4 * (-64) * σ ^ 3) σ :=
    hasDerivAt_poly12' 81 0 0 0 (-64) 0 0 0 0 0 0 0 0 σ (fun y => by ring) (by ring)
  unfold kK
  refine (hN.div hD hd.ne').congr_deriv ?_
  unfold kKD
  field_simp
  ring

/-- The second derivative of `𝒦`. -/
theorem hasDerivAt_kKD {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) : HasDerivAt kKD (kKD2 σ) σ := by
  have hd := kK_den_pos h0 h1
  have hN : HasDerivAt (fun y : ℝ => -81 * (128 * y ^ 5 - 192 * y ^ 4 + 162 * y - 81))
      (-81 * 162 + 4 * (-81 * (-192)) * σ ^ 3 + 5 * (-81 * 128) * σ ^ 4) σ :=
    hasDerivAt_poly12' (-81 * (-81)) (-81 * 162) 0 0 (-81 * (-192)) (-81 * 128) 0 0 0 0 0 0 0
      σ (fun y => by ring) (by ring)
  have hD : HasDerivAt (fun y : ℝ => (81 - 64 * y ^ 4) ^ 2)
      (4 * (2 * 81 * (-64)) * σ ^ 3 + 8 * 4096 * σ ^ 7) σ :=
    hasDerivAt_poly12' (81 ^ 2) 0 0 0 (2 * 81 * (-64)) 0 0 0 4096 0 0 0 0 σ
      (fun y => by ring) (by ring)
  unfold kKD
  refine (hN.div hD (by positivity)).congr_deriv ?_
  unfold kKD2
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- `𝒦'' ≤ 0` on `[1/2,1]`, since `Π(σ) > 0` there. -/
theorem kKD2_nonpos {σ : ℝ} (h0 : 1 / 2 ≤ σ) (h1 : σ ≤ 1) : kKD2 σ ≤ 0 := by
  have hd := kK_den_pos (by linarith) h1
  have hy0 : 0 ≤ 2 * σ - 1 := by linarith
  have hy1 : 2 * σ - 1 ≤ 1 := by linarith
  have h5 : (2 * σ - 1) ^ 5 ≤ (2 * σ - 1) ^ 3 := pow_le_pow_of_le_one hy0 hy1 (by norm_num)
  have hPi : 0 < 4096 * σ ^ 8 - 8192 * σ ^ 7 + 20736 * σ ^ 4 - 17280 * σ ^ 3 + 2187 := by
    have hid : 4096 * σ ^ 8 - 8192 * σ ^ 7 + 20736 * σ ^ 4 - 17280 * σ ^ 3 + 2187
        = 16 * (2 * σ - 1) ^ 8 + 64 * (2 * σ - 1) ^ 7 + 176 * (2 * σ - 1) ^ 4
          + 1232 * (2 * σ - 1) ^ 3 + 400 * (1 - (2 * σ - 1)) ^ 2 + 816 * (1 - (2 * σ - 1)) + 59
          + 448 * ((2 * σ - 1) ^ 3 - (2 * σ - 1) ^ 5) := by ring
    have h2 : 0 ≤ 1 - (2 * σ - 1) := by linarith
    have : 0 ≤ 16 * (2 * σ - 1) ^ 8 + 64 * (2 * σ - 1) ^ 7 + 176 * (2 * σ - 1) ^ 4
          + 1232 * (2 * σ - 1) ^ 3 + 400 * (1 - (2 * σ - 1)) ^ 2 + 816 * (1 - (2 * σ - 1)) := by
      positivity
    linarith
  unfold kKD2
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  linarith

/-- `D(σ) = 2(1+3u)p³𝒦(σ) - u(Q₈ - σP₈)`; `highH u σ = (81 - 64σ⁴) D(σ)`. -/
noncomputable def highD (u σ : ℝ) : ℝ :=
  2 * (1 + 3 * u) * (1 + u + u ^ 2 + u ^ 3) ^ 3 * kK σ - u * (uQ8 u - σ * uP8 u)

/-- The polynomial of `lem:K14-high` is `(81 - 64σ⁴)D(σ)`. -/
theorem highH_eq {u σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ ≤ 1) :
    highH u σ = (81 - 64 * σ ^ 4) * highD u σ := by
  have hd := (kK_den_pos h0 h1).ne'
  have hk : (81 - 64 * σ ^ 4) * kK σ = 81 * σ * (1 - σ) := by
    unfold kK
    field_simp
  unfold highH highD
  linear_combination (-(2 * (1 + 3 * u) * (1 + u + u ^ 2 + u ^ 3) ^ 3)) * hk

/-- The derivative of `D`. -/
theorem hasDerivAt_highD (u : ℝ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    HasDerivAt (highD u) (2 * (1 + 3 * u) * (1 + u + u ^ 2 + u ^ 3) ^ 3 * kKD x + u * uP8 u) x := by
  have h := ((hasDerivAt_kK h0 h1).const_mul (2 * (1 + 3 * u) * (1 + u + u ^ 2 + u ^ 3) ^ 3)).sub
    ((((hasDerivAt_id x).mul_const (uP8 u)).const_sub (uQ8 u)).const_mul u)
  unfold highD
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.sub_apply, id]
  · ring

/-- `D` is concave on `[1/2,1]`. -/
theorem highD_concave (u : ℝ) (hu : 0 ≤ u) : ConcaveOn ℝ (Icc (1 / 2) 1) (highD u) := by
  have hc : 0 ≤ 2 * (1 + 3 * u) * (1 + u + u ^ 2 + u ^ 3) ^ 3 := by positivity
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _) (f' := fun σ =>
      2 * (1 + 3 * u) * (1 + u + u ^ 2 + u ^ 3) ^ 3 * kKD σ + u * uP8 u)
    (f'' := fun σ => 2 * (1 + 3 * u) * (1 + u + u ^ 2 + u ^ 3) ^ 3 * kKD2 σ) ?_ ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_highD u (by linarith [hx.1]) hx.2).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_highD u (by linarith [hx.1]) hx.2.le).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have := hasDerivAt_kKD (σ := x) (by linarith [hx.1]) hx.2.le
    exact ((this.const_mul _).add_const _).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact mul_nonpos_of_nonneg_of_nonpos hc (kKD2_nonpos hx.1.le hx.2.le)

/-- **`lem:K14-high`** in the variable `u`. -/
theorem k14_high {u σ : ℝ} (hu0 : 0 < u) (hu1 : u < 1) (haσ : ua u ≤ σ) (hσb : σ ≤ ub u)
    (hσ : 1 / 2 ≤ σ) : 0 < highH u σ := by
  have hb1 : ub u < 1 := ub_lt_one hu0
  have hσ1 : σ ≤ 1 := hσb.trans hb1.le
  -- positivity of `D` at the two endpoints
  have hDb : 0 < highD u (ub u) := by
    have h := highH_ub_pos hu0
    rw [highH_eq (ub_pos hu0.le).le hb1.le] at h
    exact pos_of_mul_pos_right h (kK_den_pos (ub_pos hu0.le).le hb1.le).le
  obtain ⟨e, he1, he2, heσ, hDe⟩ : ∃ e : ℝ, 1 / 2 ≤ e ∧ e ≤ 1 ∧ e ≤ σ ∧ 0 < highD u e := by
    rcases le_total (ua u) (1 / 2) with ha | ha
    · refine ⟨1 / 2, le_rfl, by norm_num, hσ, ?_⟩
      have h := highH_half_pos hu0.le hu1.le (R0_nonneg_of_ua_le hu0.le ha)
      rw [highH_eq (by norm_num) (by norm_num)] at h
      exact pos_of_mul_pos_right h (kK_den_pos (by norm_num) (by norm_num)).le
    · refine ⟨ua u, ha, (ua_lt_one hu0.le).le, haσ, ?_⟩
      have h := highH_ua_pos hu0
      rw [highH_eq (ua_pos hu0).le (ua_lt_one hu0.le).le] at h
      exact pos_of_mul_pos_right h (kK_den_pos (ua_pos hu0).le (ua_lt_one hu0.le).le).le
  have hconc := highD_concave u hu0.le
  have hseg : σ ∈ segment ℝ e (ub u) := by
    rw [segment_eq_Icc (heσ.trans hσb)]
    exact ⟨heσ, hσb⟩
  have hmin := hconc.ge_on_segment ⟨he1, he2⟩ ⟨hσ.trans hσb, hb1.le⟩ hseg
  have hDσ : 0 < highD u σ := lt_of_lt_of_le (lt_min hDe hDb) hmin
  rw [highH_eq (by linarith) hσ1]
  exact mul_pos (kK_den_pos (by linarith) hσ1) hDσ

/-! ### The contact parameter -/

/-- Every `r ∈ (0,1)` belongs to the touching pair `(a(u_r), b(u_r))` for some `u_r ∈ (0,1]`. -/
theorem exists_contact4 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ (r = ua u ∨ r = ub u) := by
  rcases le_total r (3 / 4) with h | h
  · obtain ⟨u, hu, hval⟩ := intermediate_value_Icc (zero_le_one' ℝ) continuousOn_ua
      (show r ∈ Icc (ua 0) (ua 1) by rw [ua_zero, ua_one]; exact ⟨hr0.le, h⟩)
    refine ⟨u, lt_of_le_of_ne hu.1 fun h0 => ?_, hu.2, Or.inl hval.symm⟩
    rw [← h0, ua_zero] at hval
    linarith
  · obtain ⟨u, hu, hval⟩ := intermediate_value_Icc' (zero_le_one' ℝ) continuousOn_ub
      (show r ∈ Icc (ub 1) (ub 0) by rw [ub_one, ub_zero]; exact ⟨h, hr1.le⟩)
    refine ⟨u, lt_of_le_of_ne hu.1 fun h0 => ?_, hu.2, Or.inr hval.symm⟩
    rw [← h0, ub_zero] at hval
    linarith

/-- Below the contact parameter, `r` stays between `a(u)` and `b(u)`. -/
theorem ua_le_le_ub {r ur u : ℝ} (hu0 : 0 ≤ u) (hur : u ≤ ur) (hur1 : ur ≤ 1)
    (hr : r = ua ur ∨ r = ub ur) : ua u ≤ r ∧ r ≤ ub u := by
  have ha := ua_mono hu0 hur
  have hb := ub_anti hu0 hur
  have hab := ua_le_ub (hu0.trans hur) hur1
  rcases hr with rfl | rfl
  · exact ⟨ha, hab.trans hb⟩
  · exact ⟨ha.trans hab, hb⟩

/-- At the contact parameter the mean is `r`. -/
theorem us_contact {r u : ℝ} (hu : 0 ≤ u) (hr : r = ua u ∨ r = ub u) : us (r ^ 4) u = r := by
  rcases hr with rfl | rfl
  · exact us_ua hu
  · exact us_ub hu

/-- For `u ∈ (0, u_r]`, the mean `s(u)` lies in `[a(u), b(u)] ⊆ (0,1)`. -/
theorem us_mem {r ur u : ℝ} (hr0 : 0 < r) (hu0 : 0 < u) (hur : u ≤ ur) (hur1 : ur ≤ 1)
    (hr : r = ua ur ∨ r = ub ur) :
    ua u ≤ us (r ^ 4) u ∧ us (r ^ 4) u ≤ ub u ∧ us (r ^ 4) u ∈ Ioo (0:ℝ) 1 := by
  obtain ⟨h1, h2⟩ := ua_le_le_ub hu0.le hur hur1 hr
  have hlo := ua_le_us (R := r ^ 4) hu0.le (pow_le_pow_left₀ (ua_pos hu0).le h1 4)
  have hhi := us_le_ub (R := r ^ 4) hu0.le (pow_le_pow_left₀ hr0.le h2 4)
  exact ⟨hlo, hhi, (ua_pos hu0).trans_le hlo, hhi.trans_lt (ub_lt_one hu0)⟩

/-- At a contact point the support polynomial meets the entropy integrand:
`𝖠 + 𝖡r + Λr⁴ = ℓ(r)r + log(1-r)`. -/
theorem upoly_contact {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hr : r = ua u ∨ r = ub u) :
    uA u + uB u * r + uLam u * r ^ 4 = logOdds r * r + Real.log (1 - r) := by
  have hent : entIntegrand r = logOdds r * r + Real.log (1 - r) := by
    rw [entIntegrand, logOdds, Real.log_div hr0.ne' (by linarith)]
    ring
  rcases hu1.lt_or_eq with hu | hu
  · have hpoly : envPoly 2 (ua u) (ub u) r = entIntegrand r := by
      rcases hr with rfl | rfl
      · exact envPoly_self (ua_pos hu0) (ua_lt_one hu0.le)
      · exact envPoly_partner (ua_pos hu0) (ua_lt_one hu0.le) (ub_pos hu0.le) (ub_lt_one hu0)
          (ub_ne_ua hu0.le hu) (u_level hu0.le)
    rw [envPoly, envA_u hu0 hu, envB_u hu0 hu, envLam_u hu0 hu] at hpoly
    rw [← hent, ← hpoly]
  · subst hu
    have hr34 : r = 3 / 4 := by rcases hr with h | h <;> simpa using h
    subst hr34
    have hl : logOdds (3 / 4 : ℝ) = Real.log 3 := by
      unfold logOdds; norm_num
    rw [hl]
    unfold uA uB uLam
    simp only [uh_one]
    have h4 : Real.log (1 - 3 / 4 : ℝ) = -Real.log 4 := by
      rw [show (1 - 3 / 4 : ℝ) = 4⁻¹ by norm_num, Real.log_inv]
    rw [h4]
    norm_num
    ring

/-! ### The two functions `F` and `G` -/

/-- `G(u) = 2(𝖡(u) - ℓ(r)) - J_r'(s(u)) + Ψ_{W₄}'(s(u)) + κ`. -/
noncomputable def gap4D (r κ u : ℝ) : ℝ :=
  2 * (uB u - logOdds r) - Jp' r (us (r ^ 4) u) + gpsi1 curvW4 r (us (r ^ 4) u) + κ

/-- `F(u) = 2(𝖠 + 𝖡s + ΛR - ℓ(r)s - log(1-r)) - J_r(s) + Ψ_{W₄}(s) - κ(r-s)` at `s = s(u)`. -/
noncomputable def gap4 (r κ u : ℝ) : ℝ :=
  2 * (uA u + uB u * us (r ^ 4) u + uLam u * r ^ 4 - logOdds r * us (r ^ 4) u
      - Real.log (1 - r))
    - Jp r (us (r ^ 4) u) + gpsi curvW4 r (us (r ^ 4) u) - κ * (r - us (r ^ 4) u)

/-- `F' = s'G`, by the envelope identity `eq:J-envelope-derivative`. -/
theorem hasDerivAt_gap4 {r κ u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hs : us (r ^ 4) u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (gap4 r κ) (usD (r ^ 4) u * gap4D r κ u) u := by
  have hS := hasDerivAt_us (r ^ 4) hu0.le
  have hJ : HasDerivAt (fun y => Jp r (us (r ^ 4) y)) (Jp' r (us (r ^ 4) u) * usD (r ^ 4) u) u :=
    (hasDerivAt_Jp hr0 hr1 hs.1 hs.2).comp u hS
  have hP : HasDerivAt (fun y => gpsi curvW4 r (us (r ^ 4) y))
      (gpsi1 curvW4 r (us (r ^ 4) u) * usD (r ^ 4) u) u :=
    (hasDerivAt_gpsi continuousOn_curvW4 hs ⟨hr0, hr1⟩).comp u hS
  have h := ((((((((hasDerivAt_uA hu0 hu1).add ((hasDerivAt_uB hu0 hu1).mul hS)).add
    ((hasDerivAt_uLam hu0 hu1).mul_const (r ^ 4))).sub (hS.const_mul (logOdds r))).sub_const
    (Real.log (1 - r))).const_mul 2).sub hJ).add hP).sub ((hS.const_sub r).const_mul κ)
  unfold gap4
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  · unfold gap4D
    linear_combination 2 * envelope_identity_four (r ^ 4) hu0 hu1

/-- `G' = 2𝖡' - s'(1/(s(1-s)) - W₄(s))`. -/
theorem hasDerivAt_gap4D {r κ u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (hs : us (r ^ 4) u ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (gap4D r κ)
      (2 * uBD u - usD (r ^ 4) u * (Jp'' (us (r ^ 4) u) - curvW4 (us (r ^ 4) u))) u := by
  have hS := hasDerivAt_us (r ^ 4) hu0.le
  have hJ : HasDerivAt (fun y => Jp' r (us (r ^ 4) y)) (Jp'' (us (r ^ 4) u) * usD (r ^ 4) u) u :=
    (hasDerivAt_Jp' hr0 hr1 hs.1 hs.2).comp u hS
  have hP : HasDerivAt (fun y => gpsi1 curvW4 r (us (r ^ 4) y))
      (curvW4 (us (r ^ 4) u) * usD (r ^ 4) u) u :=
    (hasDerivAt_gpsi1 continuousOn_curvW4 hs ⟨hr0, hr1⟩).comp u hS
  have h := (((((hasDerivAt_uB hu0 hu1).sub_const (logOdds r)).const_mul 2).sub hJ).add
    hP).add_const κ
  unfold gap4D
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.sub_apply]
  · ring

/-- `G` is continuous on `(0,1]`. -/
theorem continuousAt_gap4D {r κ u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hs : us (r ^ 4) u ∈ Ioo (0:ℝ) 1) : ContinuousAt (gap4D r κ) u := by
  have hSc := continuousAt_us (r ^ 4) hu0.le
  have hJ : ContinuousAt (fun y => Jp' r (us (r ^ 4) y)) u :=
    (hasDerivAt_Jp' hr0 hr1 hs.1 hs.2).continuousAt.comp hSc
  have hP : ContinuousAt (fun y => gpsi1 curvW4 r (us (r ^ 4) y)) u :=
    (hasDerivAt_gpsi1 continuousOn_curvW4 hs ⟨hr0, hr1⟩).continuousAt.comp hSc
  have hB := continuousAt_uB hu0 hu1
  unfold gap4D
  fun_prop

/-- `F` is continuous on `(0,1]`. -/
theorem continuousAt_gap4 {r κ u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu0 : 0 < u) (hu1 : u ≤ 1)
    (hs : us (r ^ 4) u ∈ Ioo (0:ℝ) 1) : ContinuousAt (gap4 r κ) u := by
  have hSc := continuousAt_us (r ^ 4) hu0.le
  have hJ : ContinuousAt (fun y => Jp r (us (r ^ 4) y)) u :=
    (hasDerivAt_Jp hr0 hr1 hs.1 hs.2).continuousAt.comp hSc
  have hP : ContinuousAt (fun y => gpsi curvW4 r (us (r ^ 4) y)) u :=
    (hasDerivAt_gpsi continuousOn_curvW4 hs ⟨hr0, hr1⟩).continuousAt.comp hSc
  have hA := continuousAt_uA hu0 hu1
  have hB := continuousAt_uB hu0 hu1
  have hL := continuousAt_uLam hu0 hu1
  unfold gap4
  fun_prop

/-- `G' > 0` below the contact parameter: `lem:K14-B-bound`, `lem:K14-C-curvature`,
`lem:K14-low` and `lem:K14-high`. -/
theorem gap4D_deriv_pos {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu0 : 0 < u) (hu1 : u < 1)
    (has : ua u ≤ us (r ^ 4) u) (hsb : us (r ^ 4) u ≤ ub u) :
    0 < 2 * uBD u - usD (r ^ 4) u * (Jp'' (us (r ^ 4) u) - curvW4 (us (r ^ 4) u)) := by
  have hR1 : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  have hκ : 0 < usD (r ^ 4) u := usD_pos hR1 hu0 hu1
  have hD := usD_eq (r ^ 4) hu0.le
  obtain ⟨s, hs⟩ : ∃ s, s = us (r ^ 4) u := ⟨_, rfl⟩
  rw [← hs] at has hsb hD ⊢
  have hs0 : 0 < s := (ua_pos hu0).trans_le has
  have hs1 : s < 1 := hsb.trans_lt (ub_lt_one hu0)
  have hB := uBD_ge hu0 hu1
  have hp := cub_pos hu0.le
  have hq := uq_pos hu0.le
  have h1u : 0 < 1 - u := by linarith
  have h1s : 0 < 1 - s := by linarith
  have h1s' : (1 - s) ≠ 0 := h1s.ne'
  rcases le_total s (1 / 2) with hhalf | hhalf
  · have hW := curvW4_nonneg hs0.le hs1
    have hlow := k14_low hu0 hu1 has hhalf
    have hle : usD (r ^ 4) u * (Jp'' s - curvW4 s) ≤ usD (r ^ 4) u * Jp'' s :=
      mul_le_mul_of_nonneg_left (by linarith) hκ.le
    have hid : 2 * ((1 - u) * (1 + 3 * u) / (u * (1 + u + u ^ 2))) - usD (r ^ 4) u * Jp'' s
        = (1 - u) * lowH u s
          / (u * (1 + u + u ^ 2) * (1 + u + u ^ 2 + u ^ 3) ^ 3 * (s * (1 - s))) := by
      rw [hD]
      unfold Jp'' lowH
      field_simp
    have : 0 < (1 - u) * lowH u s
        / (u * (1 + u + u ^ 2) * (1 + u + u ^ 2 + u ^ 3) ^ 3 * (s * (1 - s))) := by positivity
    linarith
  · have hW := curvW4_of_half hhalf
    have hhigh := k14_high hu0 hu1 has hsb hhalf
    have hid : 2 * ((1 - u) * (1 + 3 * u) / (u * (1 + u + u ^ 2)))
          - usD (r ^ 4) u * (Jp'' s - curvW4 s)
        = (1 - u) * highH u s
          / (81 * u * (1 + u + u ^ 2) * (1 + u + u ^ 2 + u ^ 3) ^ 3 * (s * (1 - s))) := by
      rw [hD, hW]
      unfold Jp'' highH
      field_simp
    have : 0 < (1 - u) * highH u s
        / (81 * u * (1 + u + u ^ 2) * (1 + u + u ^ 2 + u ^ 3) ^ 3 * (s * (1 - s))) := by
      positivity
    linarith

/-! ### Positivity of `F` -/

/-- `F > 0` below the contact parameter: `G` increases to `G(u_r) = 0`, so `F' = s'G < 0`
and `F` decreases to `F(u_r) = 0`. -/
theorem gap4_pos {r κ ur u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hur0 : 0 < ur) (hur1 : ur ≤ 1)
    (hur : r = ua ur ∨ r = ub ur) (hκ : κ = 2 * (logOdds r - uB ur)) (hu0 : 0 < u)
    (hu : u < ur) : 0 < gap4 r κ u := by
  have hmem : ∀ x ∈ Ioc 0 ur,
      ua x ≤ us (r ^ 4) x ∧ us (r ^ 4) x ≤ ub x ∧ us (r ^ 4) x ∈ Ioo (0:ℝ) 1 :=
    fun x hx => us_mem hr0 hx.1 hx.2 hur1 hur
  have hsr : us (r ^ 4) ur = r := us_contact hur0.le hur
  -- `G` is strictly increasing and vanishes at `u_r`
  have hGmono : StrictMonoOn (gap4D r κ) (Ioc 0 ur) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 ur) ?_ ?_
    · intro x hx
      exact (continuousAt_gap4D hr0 hr1 hx.1 (hx.2.trans hur1)
        (hmem x hx).2.2).continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hur1
      have hm := hmem x ⟨hx.1, hx.2.le⟩
      rw [(hasDerivAt_gap4D hr0 hr1 hx.1 hx1 hm.2.2).deriv]
      exact gap4D_deriv_pos hr0 hr1 hx.1 hx1 hm.1 hm.2.1
  have hG0 : gap4D r κ ur = 0 := by
    unfold gap4D
    rw [hsr, Jp'_self hr0 hr1, gpsi1_self, hκ]
    ring
  have hGneg : ∀ x ∈ Ioo 0 ur, gap4D r κ x < 0 := by
    intro x hx
    have := hGmono ⟨hx.1, hx.2.le⟩ ⟨hur0, le_rfl⟩ hx.2
    rwa [hG0] at this
  -- hence `F` is strictly decreasing and vanishes at `u_r`
  have hFanti : StrictAntiOn (gap4 r κ) (Ioc 0 ur) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc 0 ur) ?_ ?_
    · intro x hx
      exact (continuousAt_gap4 hr0 hr1 hx.1 (hx.2.trans hur1)
        (hmem x hx).2.2).continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      have hx1 : x < 1 := lt_of_lt_of_le hx.2 hur1
      have hm := hmem x ⟨hx.1, hx.2.le⟩
      rw [(hasDerivAt_gap4 hr0 hr1 hx.1 hx1 hm.2.2).deriv]
      have hR1 : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
      exact mul_neg_of_pos_of_neg (usD_pos hR1 hx.1 hx1) (hGneg x hx)
  have hF0 : gap4 r κ ur = 0 := by
    unfold gap4
    rw [hsr, upoly_contact hr0 hr1 hur0 hur1 hur, Jp_self hr0 hr1, gpsi_self]
    ring
  have := hFanti ⟨hu0, hu.le⟩ ⟨hur0, le_rfl⟩ hu
  rwa [hF0] at this

/-! ### The input of `active_of_key` for `k = 4` -/

/-- **`prop:star-strict` for `k = 4`, one-variable form.**  If `κ = 2(ℓ(r) - 𝖡)` at the touching
pair through `r`, then for every `s ∈ (r⁴, r)` and every `α` solving `eq:alpha-definition` there is
a touching pair whose envelope bound, together with the variance term, beats `κ(r - s)`. -/
theorem key_four {r κ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hκ : ∀ u : ℝ, 0 < u → u ≤ 1 → (r = ua u ∨ r = ub u) → κ = 2 * (logOdds r - uB u))
    (s α : ℝ) (hRs : r ^ 4 < s) (hsr : s < r) (hα0 : 0 ≤ α) (hαs : α ≤ s)
    (hrel : (α + α ^ 2 + α ^ 3) * (1 - s) = s - r ^ 4) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ b ≠ a ∧ phiFun 2 b = phiFun 2 a ∧
      κ * (r - s) < 2 * (envA 2 a b + envB 2 a b * s + envLam 2 a b * r ^ 4
            - logOdds r * s - Real.log (1 - r))
          - Jp r s + 8 * (s - α) ^ 2 * (1 - s) / (9 * s) := by
  obtain ⟨ur, hur0, hur1, hur⟩ := exists_contact4 hr0 hr1
  -- the parameter `u` with `s(u) = s`
  obtain ⟨u, hu, hus⟩ := intermediate_value_Icc hur0.le
    ((continuousOn_us (r ^ 4)).mono (Icc_subset_Icc le_rfl hur1))
    (show s ∈ Icc (us (r ^ 4) 0) (us (r ^ 4) ur) by
      rw [us_zero, us_contact hur0.le hur]; exact ⟨hRs.le, hsr.le⟩)
  have hu0 : 0 < u := lt_of_le_of_ne hu.1 fun h => by
    rw [← h, us_zero] at hus; linarith
  have hu_lt : u < ur := lt_of_le_of_ne hu.2 fun h => by
    rw [h, us_contact hur0.le hur] at hus; linarith
  have hu1 : u < 1 := lt_of_lt_of_le hu_lt hur1
  refine ⟨ua u, ub u, ua_pos hu0, ua_lt_one hu0.le, ub_pos hu0.le, ub_lt_one hu0,
    ub_ne_ua hu0.le hu1, u_level hu0.le, ?_⟩
  rw [envA_u hu0 hu1, envB_u hu0 hu1, envLam_u hu0 hu1]
  have hF := gap4_pos hr0 hr1 hur0 hur1 hur (hκ ur hur0 hur1 hur) hu0 hu_lt
  unfold gap4 at hF
  rw [hus] at hF
  -- the variance term dominates `Ψ_{W₄}`
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hRs
  have hsOf : sOf4 (r ^ 4) α = s := by
    unfold sOf4
    rw [div_eq_iff (quart4_pos hα0).ne']
    linarith
  have hαr : α ≤ r := hαs.trans hsr.le
  have hpsi := psi4_le_alV4 hr0 hr1 hα0 hαr
  rw [hsOf] at hpsi
  have hV : alV4 (r ^ 4) α = 8 * (s - α) ^ 2 * (1 - s) / (9 * s) := by
    rw [← hsOf]
    unfold alV4 sOf4
    have hq := (quart4_pos hα0).ne'
    have hR0 : (0:ℝ) < r ^ 4 := by positivity
    have h1 : (α + α ^ 2 + α ^ 3 + r ^ 4) ≠ 0 := by positivity
    field_simp
    ring
  linarith

end UpperTailPhaseBoundaries.Stars
