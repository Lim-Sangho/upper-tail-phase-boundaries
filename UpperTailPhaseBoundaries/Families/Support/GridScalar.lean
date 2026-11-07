import UpperTailPhaseBoundaries.Preliminaries.AnalyticInequalities

/-!
# `lem:grid-scalar`: the scalar inequality of `thm:grids`

This file proves the scalar inequality `lem:grid-scalar` of `app:families`.  Throughout,
`s = n - 3 ≥ 0` and `t = k - 3 ≥ 0` are real parameters, and

* `M = s + t + 2 = n + k - 4`, `D = (s+1)(t+1) = (n-2)(k-2)`, `N = (s+3)(t+3) = nk`,
* `E = 2st + s + t = (k-3) + (2k-5)(n-3)`.

The inequality is proved in the variables `x = A^{1/2}`, `y = B^{1/3}` and `Z = C` (so that the
paper's `z` is `Z^{1/4}`), for the logarithm `gridLogF s t x y Z` of the right-hand side of
`eq:grid-moment-bound`, following the three cases of the paper.

## Contents

* `grid_poly_case1`, `grid_poly_case2a`, `grid_poly_case2b`, `grid_poly_case3_amgm`,
  `grid_poly_case3` — the polynomial inequalities of the proof (the Bernstein coefficients of
  `P`, the two differences in `ϱ`, and the polynomial `Ξ`);
* `gridLogF_diag_nonpos` — the case `x = y`, through the monotone function `gridQ`;
* `gridLogF_case3_nonpos` — the case `y³ = xz²`, through the function `gridG` of
  `w = z⁴/y³`.  The term `(M/2) log((1+ϱ⁴)/2)` is first replaced by the larger
  `(M/3) log((1+ϱ⁶)/2)` (the power-mean inequality `grid_power_mean`); the derivative of the
  resulting function is exactly the lower bound `H₀ + 2(M+8)/(1+R)` used in the paper;
* `gridLogF_case2_nonpos` — the case `x < y` on the constraint surface: for fixed `y`,
  `gridH` is nondecreasing in `x` (`grid_case2_core`) up to the first point where `x = y` or
  `y³ = xz²` (found by the intermediate value theorem);
* `gridLogF_nonpos` and `grid_scalar` — `lem:grid-scalar`, in the variables `x, y, Z` and in
  the moments `A, B, C`.
-/

namespace UpperTailPhaseBoundaries.Families

open Real Set

/-! ## Polynomial inequalities -/

/-- The first inequality of the case `x < y` of `lem:grid-scalar`:
`2D/ϱ² ≥ E + 2M/(1+ϱ⁴)`, with `r = ϱ²`. -/
theorem grid_poly_case2a {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr1 : r ≤ 1) :
    r * ((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2))
      ≤ 2 * ((s + 1) * (t + 1)) * (1 + r ^ 2) := by
  have key : 2 * ((s + 1) * (t + 1)) * (1 + r ^ 2)
      - r * ((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2))
      = (1 - r) * (2 * s * t * (r ^ 2 + 1) + (s + t) * (r ^ 2 - r + 2) + 2 * (1 - r)) := by
    ring
  have h1 : 0 ≤ 1 - r := by linarith
  have h2 : 0 ≤ r ^ 2 - r + 2 := by nlinarith
  have h3 : 0 ≤ 2 * s * t * (r ^ 2 + 1) + (s + t) * (r ^ 2 - r + 2) + 2 * (1 - r) := by
    positivity
  nlinarith [mul_nonneg h1 h3]

/-- The second inequality of the case `x < y` of `lem:grid-scalar`:
`4D/(1+ϱ⁶) ≥ E + 2M/(1+ϱ⁴)`, with `r = ϱ²`. -/
theorem grid_poly_case2b {s t r : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2)) * (1 + r ^ 3)
      ≤ 4 * ((s + 1) * (t + 1)) * (1 + r ^ 2) := by
  have key : 4 * ((s + 1) * (t + 1)) * (1 + r ^ 2)
      - ((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2)) * (1 + r ^ 3)
      = (1 - r) * ((2 * s * t + s + t) * (r ^ 4 + r ^ 3 + r + 1)
          + 4 * (s * t + s + t + 1) * r ^ 2) := by
    ring
  have h1 : 0 ≤ 1 - r := by linarith
  have h3 : 0 ≤ (2 * s * t + s + t) * (r ^ 4 + r ^ 3 + r + 1)
      + 4 * (s * t + s + t + 1) * r ^ 2 := by positivity
  nlinarith [mul_nonneg h1 h3]

/-- **The case `x < y` of `lem:grid-scalar`, in the variables `r = ϱ²` and `a = x/y`.**
For `0 < r ≤ a ≤ 1`, `(E + 2M/(1+r²)) r (1+a³) ≤ 4 D a`, written without denominators. -/
theorem grid_poly_case2 {s t r a : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hr0 : 0 < r) (hra : r ≤ a)
    (ha1 : a ≤ 1) :
    ((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2)) * r * (1 + a ^ 3)
      ≤ 4 * ((s + 1) * (t + 1)) * a * (1 + r ^ 2) := by
  have hr1 : r ≤ 1 := hra.trans ha1
  have ha0 : 0 < a := lt_of_lt_of_le hr0 hra
  have hP : 0 ≤ (2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2) := by positivity
  by_cases hcase : a * r * (a + r) ≤ 1
  · -- `a/(1+a³) ≥ r/(1+r³)`
    have hmono : r * (1 + a ^ 3) ≤ a * (1 + r ^ 3) := by
      have e : a * (1 + r ^ 3) - r * (1 + a ^ 3) = (a - r) * (1 - a * r * (a + r)) := by ring
      nlinarith [mul_nonneg (sub_nonneg.mpr hra) (sub_nonneg.mpr hcase)]
    have hb := grid_poly_case2b hs ht hr0.le hr1
    calc ((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2)) * r * (1 + a ^ 3)
        = ((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2)) * (r * (1 + a ^ 3)) := by ring
      _ ≤ ((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2)) * (a * (1 + r ^ 3)) :=
          mul_le_mul_of_nonneg_left hmono hP
      _ = a * (((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2)) * (1 + r ^ 3)) := by ring
      _ ≤ a * (4 * ((s + 1) * (t + 1)) * (1 + r ^ 2)) := mul_le_mul_of_nonneg_left hb ha0.le
      _ = 4 * ((s + 1) * (t + 1)) * a * (1 + r ^ 2) := by ring
  · -- `a/(1+a³) ≥ 1/2`
    replace hcase : 1 < a * r * (a + r) := lt_of_not_ge hcase
    have haa : 1 < a * (a + 1) := by
      have : a * r * (a + r) ≤ a * (a + 1) := by
        have h1 : r * (a + r) ≤ a + 1 := by nlinarith
        nlinarith
      linarith
    have hhalf : 1 + a ^ 3 ≤ 2 * a := by
      have e : 2 * a - (1 + a ^ 3) = (1 - a) * (a ^ 2 + a - 1) := by ring
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (by nlinarith : (0:ℝ) ≤ a ^ 2 + a - 1)]
    have ha := grid_poly_case2a hs ht hr1
    calc ((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2)) * r * (1 + a ^ 3)
        ≤ ((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2)) * r * (2 * a) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = 2 * a * (r * ((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2))) := by ring
      _ ≤ 2 * a * (2 * ((s + 1) * (t + 1)) * (1 + r ^ 2)) :=
          mul_le_mul_of_nonneg_left ha (by positivity)
      _ = 4 * ((s + 1) * (t + 1)) * a * (1 + r ^ 2) := by ring

/-- The power-mean inequality `(1+u²)³ ≤ 2(1+u³)²` for `u ≥ 0`, i.e.
`((1+u²)/2)^{1/2} ≤ ((1+u³)/2)^{1/3}`. -/
theorem grid_power_mean {u : ℝ} (hu : 0 ≤ u) : (1 + u ^ 2) ^ 3 ≤ 2 * (1 + u ^ 3) ^ 2 := by
  have e : 2 * (1 + u ^ 3) ^ 2 - (1 + u ^ 2) ^ 3
      = (u - 1) ^ 2 * (u ^ 4 + 2 * u ^ 3 + 2 * u + 1) := by ring
  have : 0 ≤ (u - 1) ^ 2 * (u ^ 4 + 2 * u ^ 3 + 2 * u + 1) := by positivity
  linarith

/-- The arithmetic–geometric mean step of the case `y³ = xz²`:
`N P₂(w) ≤ (N + Λ(w-1))²` with `Λ = M + D`. -/
theorem grid_poly_case3_amgm (s t w : ℝ) :
    (s + 3) * (t + 3) * (4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2)
      ≤ ((s + 3) * (t + 3) + (s * t + 2 * s + 2 * t + 3) * (w - 1)) ^ 2 := by
  have e : ((s + 3) * (t + 3) + (s * t + 2 * s + 2 * t + 3) * (w - 1)) ^ 2
      - (s + 3) * (t + 3) * (4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2)
      = ((s - t) * (w - 1)) ^ 2 := by ring
  nlinarith [sq_nonneg ((s - t) * (w - 1))]

/-- **The polynomial `Ξ` of the case `y³ = xz²`.**  With `R̄ = w(N + Λ(w-1))/N`,
`(1 + R̄)(12 L P₂(w) - K Γ(w)) ≤ 2(M+8) Γ(w)`, multiplied by `N`. -/
theorem grid_poly_case3 {s t w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 1 ≤ w) :
    ((s + 3) * (t + 3) + w * ((s + 3) * (t + 3) + (s * t + 2 * s + 2 * t + 3) * (w - 1))) *
        (12 * (4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2) *
            (2 * s * t + 5 * s + 5 * t + 12)
          - (8 + 6 * (s + t + 2) * w + 4 * (s + 1) * (t + 1) * w ^ 2) *
            (6 * s * t + 17 * s + 17 * t + 44))
      ≤ 2 * ((s + 3) * (t + 3)) * (8 + 6 * (s + t + 2) * w + 4 * (s + 1) * (t + 1) * w ^ 2) *
          (s + t + 10) := by
  obtain ⟨v, rfl⟩ : ∃ v, w = v + 1 := ⟨w - 1, by ring⟩
  have hv : 0 ≤ v := by linarith
  have e : 2 * ((s + 3) * (t + 3)) *
        (8 + 6 * (s + t + 2) * (v + 1) + 4 * (s + 1) * (t + 1) * (v + 1) ^ 2) * (s + t + 10)
      - ((s + 3) * (t + 3) + (v + 1) * ((s + 3) * (t + 3)
          + (s * t + 2 * s + 2 * t + 3) * (v + 1 - 1))) *
        (12 * (4 + 2 * (s + t + 2) * (v + 1) + (s + 1) * (t + 1) * (v + 1) ^ 2) *
            (2 * s * t + 5 * s + 5 * t + 12)
          - (8 + 6 * (s + t + 2) * (v + 1) + 4 * (s + 1) * (t + 1) * (v + 1) ^ 2) *
            (6 * s * t + 17 * s + 17 * t + 44))
      = 2 * v * ((504 + 924 * (s + t) + 278 * (s + t) ^ 2 + 11 * (s + t) ^ 3
            + (816 + 400 * (s + t) + 28 * (s + t) ^ 2) * (s * t) + (80 + 8 * (s + t)) * (s * t) ^ 2)
          + (384 + 706 * (s + t) + 259 * (s + t) ^ 2 + 21 * (s + t) ^ 3
            + (796 + 444 * (s + t) + 47 * (s + t) ^ 2) * (s * t) + (92 + 14 * (s + t)) * (s * t) ^ 2) * v
          + (216 + 366 * (s + t) + 165 * (s + t) ^ 2 + 18 * (s + t) ^ 3
            + (292 + 224 * (s + t) + 31 * (s + t) ^ 2) * (s * t) + (52 + 10 * (s + t)) * (s * t) ^ 2)
              * v ^ 2
          + (48 + 92 * (s + t) + 52 * (s + t) ^ 2 + 8 * (s + t) ^ 3
            + (64 + 64 * (s + t) + 12 * (s + t) ^ 2) * (s * t) + (16 + 4 * (s + t)) * (s * t) ^ 2)
              * v ^ 3) := by
    ring
  have hpos : 0 ≤ 2 * v * ((504 + 924 * (s + t) + 278 * (s + t) ^ 2 + 11 * (s + t) ^ 3
            + (816 + 400 * (s + t) + 28 * (s + t) ^ 2) * (s * t) + (80 + 8 * (s + t)) * (s * t) ^ 2)
          + (384 + 706 * (s + t) + 259 * (s + t) ^ 2 + 21 * (s + t) ^ 3
            + (796 + 444 * (s + t) + 47 * (s + t) ^ 2) * (s * t) + (92 + 14 * (s + t)) * (s * t) ^ 2) * v
          + (216 + 366 * (s + t) + 165 * (s + t) ^ 2 + 18 * (s + t) ^ 3
            + (292 + 224 * (s + t) + 31 * (s + t) ^ 2) * (s * t) + (52 + 10 * (s + t)) * (s * t) ^ 2)
              * v ^ 2
          + (48 + 92 * (s + t) + 52 * (s + t) ^ 2 + 8 * (s + t) ^ 3
            + (64 + 64 * (s + t) + 12 * (s + t) ^ 2) * (s * t) + (16 + 4 * (s + t)) * (s * t) ^ 2)
              * v ^ 3) := by positivity
  linarith

/-- **The polynomial `P` of the case `x = y`**, in the Bernstein basis: with
`W = N - 4y² - 2My³`, `V = W + Dy⁴`, the numerator of `q'/q` is `(1-y) P(y) ≥ 0`. -/
theorem grid_poly_case1 {s t y : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 ≤ (2 * (s + t) + 8) * 2 * ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3) *
          ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3 + (s + 1) * (t + 1) * y ^ 4)
      + (2 * s * t + s + t) / 4 * (-8 * y - 6 * (s + t + 2) * y ^ 2) * 2 * y *
          ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3 + (s + 1) * (t + 1) * y ^ 4)
      + (s + t + 2) / 2 * (-8 * y - 6 * (s + t + 2) * y ^ 2 + 4 * ((s + 1) * (t + 1)) * y ^ 3) *
          2 * y * ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3) := by
  obtain ⟨u, hu⟩ : ∃ u, u = 1 - y := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; linarith
  have hy : y = 1 - u := by rw [hu]; ring
  subst hy
  have e : (2 * (s + t) + 8) * 2 * ((s + 3) * (t + 3) - 4 * (1 - u) ^ 2
          - 2 * (s + t + 2) * (1 - u) ^ 3) *
          ((s + 3) * (t + 3) - 4 * (1 - u) ^ 2 - 2 * (s + t + 2) * (1 - u) ^ 3
            + (s + 1) * (t + 1) * (1 - u) ^ 4)
      + (2 * s * t + s + t) / 4 * (-8 * (1 - u) - 6 * (s + t + 2) * (1 - u) ^ 2) * 2 * (1 - u) *
          ((s + 3) * (t + 3) - 4 * (1 - u) ^ 2 - 2 * (s + t + 2) * (1 - u) ^ 3
            + (s + 1) * (t + 1) * (1 - u) ^ 4)
      + (s + t + 2) / 2 * (-8 * (1 - u) - 6 * (s + t + 2) * (1 - u) ^ 2
          + 4 * ((s + 1) * (t + 1)) * (1 - u) ^ 3) *
          2 * (1 - u) * ((s + 3) * (t + 3) - 4 * (1 - u) ^ 2 - 2 * (s + t + 2) * (1 - u) ^ 3)
      = u * ((4*s^3*t^2 + 24*s^3*t + 36*s^3 + 4*s^2*t^3 + 64*s^2*t^2 + 276*s^2*t + 360*s^2
              + 24*s*t^3 + 276*s*t^2 + 1008*s*t + 1188*s + 36*t^3 + 360*t^2 + 1188*t + 1296)
              * u ^ 6
          + (28*s^3*t^2 + 168*s^3*t + 252*s^3 + 28*s^2*t^3 + 448*s^2*t^2 + 1932*s^2*t
              + 2520*s^2 + 168*s*t^3 + 1932*s*t^2 + 7056*s*t + 8316*s + 252*t^3 + 2520*t^2
              + 8316*t + 9072) * (1 - u) * u ^ 5
          + (84*s^3*t^2 + 504*s^3*t + 756*s^3 + 84*s^2*t^3 + 1336*s^2*t^2 + 5728*s^2*t
              + 7428*s^2 + 504*s*t^3 + 5728*s*t^2 + 20688*s*t + 24120*s + 756*t^3 + 7428*t^2
              + 24120*t + 25920) * (1 - u) ^ 2 * u ^ 4
          + (134*s^3*t^2 + 797*s^3*t + 1185*s^3 + 134*s^2*t^3 + 2102*s^2*t^2 + 8879*s^2*t
              + 11337*s^2 + 797*s*t^3 + 8879*s*t^2 + 31414*s*t + 35850*s + 1185*t^3
              + 11337*t^2 + 35850*t + 37512) * (1 - u) ^ 3 * u ^ 3
          + (124*s^3*t^2 + 700*s^3*t + 984*s^3 + 124*s^2*t^3 + 1856*s^2*t^2 + 7464*s^2*t
              + 9036*s^2 + 700*s*t^3 + 7464*s*t^2 + 25224*s*t + 27412*s + 984*t^3 + 9036*t^2
              + 27412*t + 27464) * (1 - u) ^ 4 * u ^ 2
          + (72*s^3*t^2 + 342*s^3*t + 378*s^3 + 72*s^2*t^3 + 940*s^2*t^2 + 3254*s^2*t
              + 3250*s^2 + 342*s*t^3 + 3254*s*t^2 + 9724*s*t + 9128*s + 378*t^3 + 3250*t^2
              + 9128*t + 8328) * (1 - u) ^ 5 * u
          + (28*s^3*t^2 + 104*s^3*t + 58*s^3 + 28*s^2*t^3 + 296*s^2*t^2 + 758*s^2*t + 388*s^2
              + 104*s*t^3 + 758*s*t^2 + 1592*s*t + 756*s + 58*t^3 + 388*t^2 + 756*t + 328)
              * (1 - u) ^ 6) := by
    ring
  rw [e]
  have h1u : 0 ≤ 1 - u := hy0
  positivity

/-! ## The function `gridLogF` and the case `x = y` -/


/-- The logarithm of the right-hand side of `eq:grid-moment-bound`, in the variables
`x = A^{1/2}`, `y = B^{1/3}`, `Z = C`. -/
noncomputable def gridLogF (s t x y Z : ℝ) : ℝ :=
  2 * (s + t) * Real.log y + (2 * s * t + s + t) / 4 * Real.log Z
    + 8 / 3 * Real.log ((x ^ 3 + y ^ 3) / 2) + (s + t + 2) / 2 * Real.log ((Z + y ^ 4) / 2)

/-- `gridLogF` is nondecreasing in `x`. -/
theorem gridLogF_mono_x (s t : ℝ) {x x' y Z : ℝ} (hx : 0 ≤ x) (hy : 0 < y) (hxx' : x ≤ x') :
    gridLogF s t x y Z ≤ gridLogF s t x' y Z := by
  unfold gridLogF
  have h1 : Real.log ((x ^ 3 + y ^ 3) / 2) ≤ Real.log ((x' ^ 3 + y ^ 3) / 2) := by
    apply Real.log_le_log (by positivity)
    have := pow_le_pow_left₀ hx hxx' 3
    linarith
  nlinarith

/-- `gridLogF` is nondecreasing in `Z`. -/
theorem gridLogF_mono_Z {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {x y Z Z' : ℝ} (hZ : 0 < Z)
    (hZZ' : Z ≤ Z') :
    gridLogF s t x y Z ≤ gridLogF s t x y Z' := by
  unfold gridLogF
  have h1 : Real.log Z ≤ Real.log Z' := Real.log_le_log hZ hZZ'
  have h2 : Real.log ((Z + y ^ 4) / 2) ≤ Real.log ((Z' + y ^ 4) / 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have h3 : 0 ≤ (2 * s * t + s + t) / 4 := by positivity
  have h4 : 0 ≤ (s + t + 2) / 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h1 h3, mul_le_mul_of_nonneg_left h2 h4]

/-! ## The case `x = y` -/

/-- `q(y)`, the logarithm of the function `q` of the case `x = y`, written through
`W = N - 4y² - 2My³` and `V = W + Dy⁴`. -/
noncomputable def gridQ (s t y : ℝ) : ℝ :=
  (2 * (s + t) + 8) * Real.log y
    + (2 * s * t + s + t) / 4 *
      (Real.log ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3)
        - Real.log ((s + 1) * (t + 1)))
    + (s + t + 2) / 2 *
      (Real.log ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3
          + (s + 1) * (t + 1) * y ^ 4)
        - Real.log ((s + 1) * (t + 1)) - Real.log 2)

/-- The derivative of `gridQ`. -/
noncomputable def gridQ' (s t y : ℝ) : ℝ :=
  (2 * (s + t) + 8) / y
    + (2 * s * t + s + t) / 4 * ((-8 * y - 6 * (s + t + 2) * y ^ 2) /
      ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3))
    + (s + t + 2) / 2 * ((-8 * y - 6 * (s + t + 2) * y ^ 2 + 4 * ((s + 1) * (t + 1)) * y ^ 3) /
      ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3 + (s + 1) * (t + 1) * y ^ 4))

/-- The derivative of `gridQ`. -/
theorem gridQ_hasDerivAt (s t : ℝ) {y : ℝ} (hy : 0 < y)
    (hW : 0 < (s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3)
    (hV : 0 < (s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3
      + (s + 1) * (t + 1) * y ^ 4) :
    HasDerivAt (gridQ s t) (gridQ' s t y) y := by
  have hW' : HasDerivAt (fun y : ℝ => (s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3)
      (-8 * y - 6 * (s + t + 2) * y ^ 2) y := by
    have h := (((hasDerivAt_pow 2 y).const_mul 4).const_sub ((s + 3) * (t + 3))).sub
      ((hasDerivAt_pow 3 y).const_mul (2 * (s + t + 2)))
    refine h.congr_deriv ?_
    norm_num; ring
  have hV' : HasDerivAt (fun y : ℝ => (s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3
      + (s + 1) * (t + 1) * y ^ 4)
      (-8 * y - 6 * (s + t + 2) * y ^ 2 + 4 * ((s + 1) * (t + 1)) * y ^ 3) y := by
    have h := hW'.add ((hasDerivAt_pow 4 y).const_mul ((s + 1) * (t + 1)))
    refine h.congr_deriv ?_
    norm_num; ring
  have h := (((Real.hasDerivAt_log hy.ne').const_mul (2 * (s + t) + 8)).add
    (((hW'.log hW.ne').sub_const (Real.log ((s + 1) * (t + 1)))).const_mul
      ((2 * s * t + s + t) / 4))).add
    ((((hV'.log hV.ne').sub_const (Real.log ((s + 1) * (t + 1)))).sub_const (Real.log 2)).const_mul
      ((s + t + 2) / 2))
  refine h.congr_deriv ?_
  unfold gridQ'
  field_simp


/-- `W(y) = N - 4y² - 2My³ ≥ D` on `[0,1]`. -/
theorem grid_W_ge {s t y : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    (s + 1) * (t + 1) ≤ (s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3 := by
  have h2 : y ^ 2 ≤ 1 := pow_le_one₀ hy0 hy1
  have h3 : y ^ 3 ≤ 1 := pow_le_one₀ hy0 hy1
  nlinarith

/-- `q' ≥ 0` on `(0,1)`. -/
theorem gridQ'_nonneg {s t y : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 ≤ gridQ' s t y := by
  have hW := grid_W_ge hs ht hy0.le hy1
  have hD : 0 < (s + 1) * (t + 1) := by positivity
  have hW0 : 0 < (s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3 := by linarith
  have hV0 : 0 < (s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3
      + (s + 1) * (t + 1) * y ^ 4 := by positivity
  have hnum := grid_poly_case1 hs ht hy0.le hy1
  have hgen : ∀ W V W' V' : ℝ, W ≠ 0 → V ≠ 0 →
      (2 * (s + t) + 8) / y + (2 * s * t + s + t) / 4 * (W' / W) + (s + t + 2) / 2 * (V' / V)
        = ((2 * (s + t) + 8) * 2 * W * V + (2 * s * t + s + t) / 4 * W' * 2 * y * V
            + (s + t + 2) / 2 * V' * 2 * y * W) / (2 * y * W * V) := by
    intro W V W' V' hW hV
    field_simp
  have e := hgen ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3)
    ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3 + (s + 1) * (t + 1) * y ^ 4)
    (-8 * y - 6 * (s + t + 2) * y ^ 2)
    (-8 * y - 6 * (s + t + 2) * y ^ 2 + 4 * ((s + 1) * (t + 1)) * y ^ 3) hW0.ne' hV0.ne'
  unfold gridQ'
  rw [e]
  positivity

/-- `q(1) = 0`. -/
theorem gridQ_one (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : gridQ s t 1 = 0 := by
  have hD : 0 < (s + 1) * (t + 1) := by positivity
  have e1 : (s + 3) * (t + 3) - 4 * (1:ℝ) ^ 2 - 2 * (s + t + 2) * (1:ℝ) ^ 3
      = (s + 1) * (t + 1) := by ring
  have e2 : (s + 3) * (t + 3) - 4 * (1:ℝ) ^ 2 - 2 * (s + t + 2) * (1:ℝ) ^ 3
      + (s + 1) * (t + 1) * (1:ℝ) ^ 4 = (s + 1) * (t + 1) * 2 := by ring
  unfold gridQ
  rw [e2, e1, Real.log_mul hD.ne' two_ne_zero, Real.log_one]
  ring

/-- **The case `x = y` of `lem:grid-scalar`**: `q ≤ q(1) = 0` on `(0,1]`. -/
theorem gridQ_nonpos {s t y : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    gridQ s t y ≤ 0 := by
  have hD : 0 < (s + 1) * (t + 1) := by positivity
  have hder : ∀ z ∈ Icc y 1, HasDerivAt (gridQ s t) (gridQ' s t z) z := by
    intro z hz
    have hz0 : 0 < z := lt_of_lt_of_le hy0 hz.1
    have hW := grid_W_ge hs ht hz0.le hz.2
    have hW0 : 0 < (s + 3) * (t + 3) - 4 * z ^ 2 - 2 * (s + t + 2) * z ^ 3 := by linarith
    exact gridQ_hasDerivAt s t hz0 hW0 (by positivity)
  have hmono : MonotoneOn (gridQ s t) (Icc y 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc y 1) ?_ ?_ ?_
    · exact fun z hz => (hder z hz).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      exact (hder z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(hder z (Ioo_subset_Icc_self hz)).deriv]
      exact gridQ'_nonneg hs ht (lt_trans hy0 hz.1) hz.2.le
  have := hmono (left_mem_Icc.mpr hy1) (right_mem_Icc.mpr hy1) hy1
  rwa [gridQ_one s t hs ht] at this

/-- **The case `x = y` of `lem:grid-scalar`.** -/
theorem gridLogF_diag_nonpos {s t y Z : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hy0 : 0 < y)
    (hyZ : y ^ 4 ≤ Z)
    (hcon : 4 * y ^ 2 + 2 * (s + t + 2) * y ^ 3 + (s + 1) * (t + 1) * Z ≤ (s + 3) * (t + 3)) :
    gridLogF s t y y Z ≤ 0 := by
  have hD : 0 < (s + 1) * (t + 1) := by positivity
  have hZ0 : 0 < Z := lt_of_lt_of_le (by positivity) hyZ
  -- `y ≤ 1`
  have hy1 : y ≤ 1 := by
    by_contra h
    replace h : 1 < y := lt_of_not_ge h
    have h2 : 1 < y ^ 2 := one_lt_pow₀ h (by norm_num)
    have h3 : 1 < y ^ 3 := one_lt_pow₀ h (by norm_num)
    have h4 : 1 < y ^ 4 := one_lt_pow₀ h (by norm_num)
    have h5 : (s + 1) * (t + 1) * 1 ≤ (s + 1) * (t + 1) * Z :=
      mul_le_mul_of_nonneg_left (by linarith) hD.le
    nlinarith
  have hW := grid_W_ge hs ht hy0.le hy1
  have hW0 : 0 < (s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3 := by linarith
  -- increase `Z`
  have hZle : Z ≤ ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3) / ((s + 1) * (t + 1)) := by
    rw [le_div_iff₀ hD]; linarith
  refine (gridLogF_mono_Z hs ht hZ0 hZle).trans (le_of_eq_of_le ?_ (gridQ_nonpos hs ht hy0 hy1))
  unfold gridLogF gridQ
  have e1 : (y ^ 3 + y ^ 3) / 2 = y ^ 3 := by ring
  have e2 : (((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3) / ((s + 1) * (t + 1))
      + y ^ 4) / 2 = ((s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3
      + (s + 1) * (t + 1) * y ^ 4) / ((s + 1) * (t + 1)) / 2 := by
    field_simp
  have hV0 : 0 < (s + 3) * (t + 3) - 4 * y ^ 2 - 2 * (s + t + 2) * y ^ 3
      + (s + 1) * (t + 1) * y ^ 4 := by positivity
  rw [e1, e2, Real.log_pow, Real.log_div hW0.ne' hD.ne', Real.log_div (by positivity) two_ne_zero,
    Real.log_div hV0.ne' hD.ne']
  push_cast
  ring

/-! ## The case `y³ = x z²` -/

/-- `Q(w) = w² P₂(w) = w² (4 + 2Mw + Dw²)`. -/
noncomputable def gridQw (s t w : ℝ) : ℝ := w ^ 2 * (4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2)

/-- `R(w) = ϱ^{-6} = (Q(w)/N)^{1/2}`. -/
noncomputable def gridR (s t w : ℝ) : ℝ := Real.sqrt (gridQw s t w / ((s + 3) * (t + 3)))

/-- The function whose monotonicity settles the case `y³ = xz²`:
`G(w) = L log w - κ log R(w) + ((M+8)/3) log((1 + R(w))/2)`, with `L = E + 4M + 4` and
`κ = K/6 + (M+8)/3`, `K = 3E + 14M + 16`. -/
noncomputable def gridG (s t w : ℝ) : ℝ :=
  (2 * s * t + 5 * s + 5 * t + 12) * Real.log w
    - (6 * s * t + 19 * s + 19 * t + 64) / 6 * Real.log (gridR s t w)
    + (s + t + 10) / 3 * Real.log ((1 + gridR s t w) / 2)

/-- The derivative of `gridG`. -/
noncomputable def gridG' (s t w : ℝ) : ℝ :=
  (2 * s * t + 5 * s + 5 * t + 12) / w
    - (6 * s * t + 19 * s + 19 * t + 64) / 6 *
      ((w * (8 + 6 * (s + t + 2) * w + 4 * ((s + 1) * (t + 1)) * w ^ 2) / ((s + 3) * (t + 3)))
        / (2 * gridR s t w) / gridR s t w)
    + (s + t + 10) / 3 *
      ((w * (8 + 6 * (s + t + 2) * w + 4 * ((s + 1) * (t + 1)) * w ^ 2) / ((s + 3) * (t + 3)))
        / (2 * gridR s t w) / 2 / ((1 + gridR s t w) / 2))

/-- `Q(w) > 0` for `w > 0`. -/
theorem gridQw_pos {s t w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 < w) : 0 < gridQw s t w := by
  unfold gridQw; positivity

/-- `R(w) > 0` for `w > 0`. -/
theorem gridR_pos {s t w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 < w) : 0 < gridR s t w := by
  unfold gridR
  exact Real.sqrt_pos.mpr (div_pos (gridQw_pos hs ht hw) (by positivity))

/-- `R(w)² = Q(w)/N`. -/
theorem gridR_sq {s t w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 < w) :
    gridR s t w ^ 2 = gridQw s t w / ((s + 3) * (t + 3)) := by
  unfold gridR
  exact Real.sq_sqrt (div_pos (gridQw_pos hs ht hw) (by positivity)).le

/-- The derivative of `gridG`. -/
theorem gridG_hasDerivAt {s t w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 0 < w) :
    HasDerivAt (gridG s t) (gridG' s t w) w := by
  have hN : 0 < (s + 3) * (t + 3) := by positivity
  have hQ : HasDerivAt (gridQw s t)
      (w * (8 + 6 * (s + t + 2) * w + 4 * ((s + 1) * (t + 1)) * w ^ 2)) w := by
    have h := (((hasDerivAt_pow 2 w).const_mul 4).add
      ((hasDerivAt_pow 3 w).const_mul (2 * (s + t + 2)))).add
      ((hasDerivAt_pow 4 w).const_mul ((s + 1) * (t + 1)))
    have hfun : gridQw s t = fun w => 4 * w ^ 2 + 2 * (s + t + 2) * w ^ 3
        + (s + 1) * (t + 1) * w ^ 4 := by
      funext w; unfold gridQw; ring
    rw [hfun]
    refine h.congr_deriv ?_
    norm_num; ring
  have hR : HasDerivAt (gridR s t)
      ((w * (8 + 6 * (s + t + 2) * w + 4 * ((s + 1) * (t + 1)) * w ^ 2) / ((s + 3) * (t + 3)))
        / (2 * gridR s t w)) w := by
    have h := (hQ.div_const ((s + 3) * (t + 3))).sqrt
      (div_pos (gridQw_pos hs ht hw) hN).ne'
    exact h
  have hRpos := gridR_pos hs ht hw
  have h := (((Real.hasDerivAt_log hw.ne').const_mul (2 * s * t + 5 * s + 5 * t + 12)).sub
    ((hR.log hRpos.ne').const_mul ((6 * s * t + 19 * s + 19 * t + 64) / 6))).add
    ((((hR.const_add 1).div_const 2).log (by positivity)).const_mul ((s + t + 10) / 3))
  refine h.congr_deriv ?_
  unfold gridG'
  ring


/-- `R(w) ≤ R̄(w) = w(N + Λ(w-1))/N` for `w ≥ 1`, by `grid_poly_case3_amgm`. -/
theorem gridR_le {s t w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 1 ≤ w) :
    gridR s t w ≤ w * ((s + 3) * (t + 3) + (s * t + 2 * s + 2 * t + 3) * (w - 1))
      / ((s + 3) * (t + 3)) := by
  have hN : 0 < (s + 3) * (t + 3) := by positivity
  have hv : 0 ≤ w - 1 := by linarith
  have hRb : 0 ≤ w * ((s + 3) * (t + 3) + (s * t + 2 * s + 2 * t + 3) * (w - 1))
      / ((s + 3) * (t + 3)) := by positivity
  unfold gridR
  rw [Real.sqrt_le_iff]
  refine ⟨hRb, ?_⟩
  have ham := grid_poly_case3_amgm s t w
  rw [div_pow, le_div_iff₀ (by positivity)]
  unfold gridQw
  have hw2 : 0 ≤ w ^ 2 := by positivity
  calc w ^ 2 * (4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2) / ((s + 3) * (t + 3)) *
        ((s + 3) * (t + 3)) ^ 2
      = w ^ 2 * ((s + 3) * (t + 3) * (4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2)) := by
        field_simp
    _ ≤ w ^ 2 * (((s + 3) * (t + 3) + (s * t + 2 * s + 2 * t + 3) * (w - 1)) ^ 2) :=
        mul_le_mul_of_nonneg_left ham hw2
    _ = (w * ((s + 3) * (t + 3) + (s * t + 2 * s + 2 * t + 3) * (w - 1))) ^ 2 := by ring

/-- The algebra of `G' ≤ 0`: with `N R² = w² P`, the sign of `G'` is that of
`(1+R)(12 L P - K Γ) - 6 c Γ`. -/
theorem grid_case3_deriv_alg {w R P Γ N L K c : ℝ} (hw : 0 < w) (hR : 0 < R) (hP : 0 < P)
    (hNR : N * R ^ 2 = w ^ 2 * P)
    (hkey : (1 + R) * (12 * L * P - K * Γ) ≤ 6 * c * Γ) :
    L / w - (K / 6 + c) * ((w * Γ / N) / (2 * R) / R)
      + c * ((w * Γ / N) / (2 * R) / 2 / ((1 + R) / 2)) ≤ 0 := by
  have hN' : N = w ^ 2 * P / R ^ 2 := by
    rw [eq_div_iff (by positivity)]; exact hNR
  have e : L / w - (K / 6 + c) * ((w * Γ / N) / (2 * R) / R)
      + c * ((w * Γ / N) / (2 * R) / 2 / ((1 + R) / 2))
      = ((1 + R) * (12 * L * P - K * Γ) - 6 * c * Γ) / (12 * w * P * (1 + R)) := by
    rw [hN']
    field_simp
    ring
  rw [e]
  apply div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- `G' ≤ 0` on `[1, ∞)`. -/
theorem gridG'_nonpos {s t w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 1 ≤ w) :
    gridG' s t w ≤ 0 := by
  have hw0 : 0 < w := by linarith
  have hN : 0 < (s + 3) * (t + 3) := by positivity
  have hRpos := gridR_pos hs ht hw0
  have hRsq := gridR_sq hs ht hw0
  have hRle := gridR_le hs ht hw
  have hpoly := grid_poly_case3 hs ht hw
  have hP : 0 < 4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2 := by positivity
  have hΓ : 0 < 8 + 6 * (s + t + 2) * w + 4 * ((s + 1) * (t + 1)) * w ^ 2 := by positivity
  have hNR : (s + 3) * (t + 3) * gridR s t w ^ 2
      = w ^ 2 * (4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2) := by
    rw [hRsq]; unfold gridQw; field_simp
  have hkey : (1 + gridR s t w) *
      (12 * (2 * s * t + 5 * s + 5 * t + 12) * (4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2)
        - (6 * s * t + 17 * s + 17 * t + 44) *
          (8 + 6 * (s + t + 2) * w + 4 * ((s + 1) * (t + 1)) * w ^ 2))
      ≤ 6 * ((s + t + 10) / 3) * (8 + 6 * (s + t + 2) * w + 4 * ((s + 1) * (t + 1)) * w ^ 2) := by
    obtain ⟨X, hX⟩ : ∃ X, X = 12 * (2 * s * t + 5 * s + 5 * t + 12) *
        (4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2)
        - (6 * s * t + 17 * s + 17 * t + 44) *
          (8 + 6 * (s + t + 2) * w + 4 * ((s + 1) * (t + 1)) * w ^ 2) := ⟨_, rfl⟩
    rw [← hX]
    have hpoly' : ((s + 3) * (t + 3) + w * ((s + 3) * (t + 3)
        + (s * t + 2 * s + 2 * t + 3) * (w - 1))) * X
        ≤ 2 * ((s + 3) * (t + 3)) * (8 + 6 * (s + t + 2) * w + 4 * ((s + 1) * (t + 1)) * w ^ 2) *
          (s + t + 10) := by
      rw [hX]; linarith [hpoly]
    rcases le_or_gt 0 X with hX0 | hX0
    · have h1 : (s + 3) * (t + 3) * (1 + gridR s t w)
          ≤ (s + 3) * (t + 3) + w * ((s + 3) * (t + 3) + (s * t + 2 * s + 2 * t + 3) * (w - 1)) := by
        have := mul_le_mul_of_nonneg_left hRle hN.le
        rw [mul_div_cancel₀ _ hN.ne'] at this
        linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hX0
      have h3 : (s + 3) * (t + 3) * ((1 + gridR s t w) * X)
          ≤ (s + 3) * (t + 3) * (6 * ((s + t + 10) / 3) *
            (8 + 6 * (s + t + 2) * w + 4 * ((s + 1) * (t + 1)) * w ^ 2)) := by
        nlinarith
      exact le_of_mul_le_mul_left h3 hN
    · have : (1 + gridR s t w) * X ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hX0.le
      have : 0 ≤ 6 * ((s + t + 10) / 3) *
          (8 + 6 * (s + t + 2) * w + 4 * ((s + 1) * (t + 1)) * w ^ 2) := by positivity
      linarith
  have h := grid_case3_deriv_alg (L := 2 * s * t + 5 * s + 5 * t + 12)
    (K := 6 * s * t + 17 * s + 17 * t + 44) (c := (s + t + 10) / 3) hw0 hRpos hP hNR hkey
  unfold gridG'
  have e : (6 * s * t + 19 * s + 19 * t + 64) / 6
      = (6 * s * t + 17 * s + 17 * t + 44) / 6 + (s + t + 10) / 3 := by ring
  rw [e]
  exact h

/-- `G(1) = 0`. -/
theorem gridG_one (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t) : gridG s t 1 = 0 := by
  have hN : 0 < (s + 3) * (t + 3) := by positivity
  have hR : gridR s t 1 = 1 := by
    unfold gridR gridQw
    rw [show (1:ℝ) ^ 2 * (4 + 2 * (s + t + 2) * 1 + (s + 1) * (t + 1) * 1 ^ 2)
      = (s + 3) * (t + 3) by ring, div_self hN.ne', Real.sqrt_one]
  unfold gridG
  rw [hR]
  norm_num

/-- **The case `y³ = xz²` of `lem:grid-scalar`, in the variable `w`**: `G(w) ≤ 0` for `w ≥ 1`. -/
theorem gridG_nonpos {s t w : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hw : 1 ≤ w) : gridG s t w ≤ 0 := by
  have hder : ∀ z ∈ Icc 1 w, HasDerivAt (gridG s t) (gridG' s t z) z :=
    fun z hz => gridG_hasDerivAt hs ht (by linarith [hz.1])
  have hanti : AntitoneOn (gridG s t) (Icc 1 w) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 1 w) ?_ ?_ ?_
    · exact fun z hz => (hder z hz).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      exact (hder z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(hder z (Ioo_subset_Icc_self hz)).deriv]
      exact gridG'_nonpos hs ht hz.1.le
  have := hanti (left_mem_Icc.mpr hw) (right_mem_Icc.mpr hw) hw
  rwa [gridG_one s t hs ht] at this


/-- **The case `y³ = xz²` of `lem:grid-scalar`.**  On the constraint surface
`4x² + 2My³ + DZ = N` with `y⁶ = x²Z` (that is, `y³ = xz²`), `gridLogF ≤ 0`. -/
theorem gridLogF_case3_nonpos {s t x y Z : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 < x) (hy : 0 < y)
    (hyZ : y ^ 4 ≤ Z) (hcone : y ^ 6 = x ^ 2 * Z)
    (heq : 4 * x ^ 2 + 2 * (s + t + 2) * y ^ 3 + (s + 1) * (t + 1) * Z = (s + 3) * (t + 3)) :
    gridLogF s t x y Z ≤ 0 := by
  have hN : 0 < (s + 3) * (t + 3) := by positivity
  have hZ : 0 < Z := lt_of_lt_of_le (by positivity) hyZ
  obtain ⟨w, hw⟩ : ∃ w, w = Z / y ^ 3 := ⟨_, rfl⟩
  have hw0 : 0 < w := by rw [hw]; positivity
  have hx2 : x ^ 2 = y ^ 6 / Z := by rw [hcone]; field_simp
  -- `Q(w)/N = Z³/y¹²`
  have hQ : gridQw s t w / ((s + 3) * (t + 3)) = Z ^ 3 / y ^ 12 := by
    rw [← heq, hx2, hw]
    unfold gridQw
    field_simp
  obtain ⟨R, hR⟩ : ∃ R, R = gridR s t w := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hR]; exact gridR_pos hs ht hw0
  have hR2 : R ^ 2 = Z ^ 3 / y ^ 12 := by rw [hR, gridR_sq hs ht hw0, hQ]
  have hR1 : 1 ≤ R := by
    have h1 : y ^ 12 ≤ Z ^ 3 := by
      calc y ^ 12 = (y ^ 4) ^ 3 := by ring
        _ ≤ Z ^ 3 := pow_le_pow_left₀ (by positivity) hyZ 3
    have h2 : 1 ≤ R ^ 2 := by rw [hR2, le_div_iff₀ (by positivity)]; linarith
    nlinarith
  -- `w ≥ 1`
  have hw1 : 1 ≤ w := by
    by_contra hlt
    replace hlt : w < 1 := lt_of_not_ge hlt
    have hQN : (s + 3) * (t + 3) ≤ gridQw s t w := by
      have h := gridR_sq hs ht hw0
      rw [← hR] at h
      have : 1 ≤ gridQw s t w / ((s + 3) * (t + 3)) := by rw [← h]; nlinarith
      rwa [le_div_iff₀ hN, one_mul] at this
    have h1 : w ^ 2 < 1 := by nlinarith
    have h2 : 4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2 ≤ (s + 3) * (t + 3) := by
      have : (s + 1) * (t + 1) * w ^ 2 ≤ (s + 1) * (t + 1) :=
        mul_le_of_le_one_right (by positivity) h1.le
      nlinarith
    have h3 : 0 < 4 + 2 * (s + t + 2) * w + (s + 1) * (t + 1) * w ^ 2 := by positivity
    unfold gridQw at hQN
    nlinarith
  -- the ratios `x³/y³ = 1/R` and `τ³ = 1/R` with `τ² = y⁴/Z`
  have hxy3 : x ^ 3 / y ^ 3 = 1 / R := by
    have h1 : (x ^ 3 / y ^ 3) ^ 2 = (1 / R) ^ 2 := by
      rw [div_pow, one_div_pow, hR2]
      have : (x ^ 3) ^ 2 = (x ^ 2) ^ 3 := by ring
      rw [this, hx2]
      field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h1
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = Real.sqrt (y ^ 4 / Z) := ⟨_, rfl⟩
  have hτ0 : 0 ≤ τ := by rw [hτ]; exact Real.sqrt_nonneg _
  have hτ2 : τ ^ 2 = y ^ 4 / Z := by rw [hτ]; exact Real.sq_sqrt (by positivity)
  have hτ3 : τ ^ 3 = 1 / R := by
    have h1 : (τ ^ 3) ^ 2 = (1 / R) ^ 2 := by
      rw [one_div_pow, hR2, show (τ ^ 3) ^ 2 = (τ ^ 2) ^ 3 by ring, hτ2]
      field_simp
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp h1
  -- logarithmic identities
  have hlog1 : Real.log ((x ^ 3 + y ^ 3) / 2)
      = 3 * Real.log y + (Real.log ((1 + R) / 2) - Real.log R) := by
    have e : (x ^ 3 + y ^ 3) / 2 = y ^ 3 * ((1 + R) / 2 / R) := by
      have : x ^ 3 = y ^ 3 / R := by
        field_simp at hxy3 ⊢; linarith
      rw [this]; field_simp
    rw [e, Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_div (by positivity) hR0.ne']
    push_cast; ring
  have hlog2 : Real.log ((Z + y ^ 4) / 2) = Real.log Z + Real.log ((1 + τ ^ 2) / 2) := by
    rw [← Real.log_mul hZ.ne' (by positivity), hτ2]
    congr 1
    field_simp
  have hlogZ : Real.log Z = Real.log w + 3 * Real.log y := by
    have e : Z = w * y ^ 3 := by rw [hw]; field_simp
    rw [e, Real.log_mul hw0.ne' (by positivity), Real.log_pow]
    push_cast; ring
  have hlogR : 2 * Real.log R = 3 * Real.log w - 3 * Real.log y := by
    have e : R ^ 2 * y ^ 3 = w ^ 3 := by
      rw [hR2, hw]; field_simp
    have := congrArg Real.log e
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Real.log_pow] at this
    push_cast at this
    linarith
  have hpm : 3 * Real.log ((1 + τ ^ 2) / 2) ≤ 2 * (Real.log ((1 + R) / 2) - Real.log R) := by
    have h1 : ((1 + τ ^ 2) / 2) ^ 3 ≤ ((1 + τ ^ 3) / 2) ^ 2 := by
      have := grid_power_mean hτ0
      rw [div_pow, div_pow]
      linarith
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow, hτ3] at h2
    have e : (1 + 1 / R) / 2 = (1 + R) / 2 / R := by field_simp; ring
    rw [e, Real.log_div (by positivity) hR0.ne'] at h2
    push_cast at h2
    linarith
  -- assemble
  have hG := gridG_nonpos hs ht hw1
  unfold gridG at hG
  rw [← hR] at hG
  unfold gridLogF
  rw [hlog1, hlog2, hlogZ]
  have hM : 0 ≤ (s + t + 2) / 2 := by positivity
  have hstep : (s + t + 2) / 2 * Real.log ((1 + τ ^ 2) / 2)
      ≤ (s + t + 2) / 2 * (2 / 3 * (Real.log ((1 + R) / 2) - Real.log R)) := by
    apply mul_le_mul_of_nonneg_left _ hM
    linarith
  nlinarith [hstep, hG, hlogR]

/-! ## The case `x < y` -/

/-- **The derivative inequality of the case `x < y`**: `z ∂_z log F ≤ 0` along the constraint
surface, i.e. `(E + 2MZ/(Z+y⁴))(x³+y³) ≤ 4DxZ`, written without denominators. -/
theorem grid_case2_core {s t x y Z : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 < x) (hxy : x ≤ y)
    (hcone : y ^ 6 ≤ x ^ 2 * Z) (hZ1 : 1 ≤ Z) :
    ((2 * s * t + s + t) * (Z + y ^ 4) + 2 * (s + t + 2) * Z) * (x ^ 3 + y ^ 3)
      ≤ 4 * ((s + 1) * (t + 1)) * x * Z * (Z + y ^ 4) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  obtain ⟨ζ, hζ⟩ : ∃ ζ, ζ = Real.sqrt Z := ⟨_, rfl⟩
  have hζ1 : 1 ≤ ζ := by rw [hζ]; exact Real.one_le_sqrt.mpr hZ1
  have hζ0 : 0 < ζ := by linarith
  have hζ2 : ζ ^ 2 = Z := by rw [hζ]; exact Real.sq_sqrt (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = y ^ 2 / ζ := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = x / y := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrζ : r * ζ = y ^ 2 := by rw [hr]; field_simp
  have hay : a * y = x := by rw [ha]; field_simp
  have ha1 : a ≤ 1 := by rw [ha, div_le_one hy]; exact hxy
  have hra : r ≤ a := by
    -- `y³ ≤ x ζ`
    have h1 : y ^ 3 ≤ x * ζ := by
      have h2 : (y ^ 3) ^ 2 ≤ (x * ζ) ^ 2 := by
        rw [mul_pow, hζ2]; nlinarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h2
    rw [hr, ha, div_le_div_iff₀ hζ0 hy]
    nlinarith
  have hpoly := grid_poly_case2 hs ht hr0 hra ha1
  rw [← hζ2, ← hay]
  have hy4 : y ^ 4 = r ^ 2 * ζ ^ 2 := by
    have e : y ^ 4 = (y ^ 2) ^ 2 := by ring
    rw [e, ← hrζ]; ring
  rw [hy4]
  have hy3 : y ^ 3 = y * (r * ζ) := by rw [hrζ]; ring
  rw [hy3]
  have hP : 0 ≤ (2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2) := by positivity
  have hD : 0 ≤ 4 * ((s + 1) * (t + 1)) * a * (1 + r ^ 2) := by
    have : 0 ≤ a := le_trans hr0.le hra
    positivity
  calc ((2 * s * t + s + t) * (ζ ^ 2 + r ^ 2 * ζ ^ 2) + 2 * (s + t + 2) * ζ ^ 2) *
        ((a * y) ^ 3 + y * (r * ζ))
      = ζ ^ 3 * y * (((2 * s * t + s + t) * (1 + r ^ 2) + 2 * (s + t + 2)) * r * (1 + a ^ 3)) := by
        have e : y ^ 2 = r * ζ := hrζ.symm
        have e3 : (a * y) ^ 3 = a ^ 3 * y * (r * ζ) := by
          rw [← e]; ring
        rw [e3]; ring
    _ ≤ ζ ^ 3 * y * (4 * ((s + 1) * (t + 1)) * a * (1 + r ^ 2)) :=
        mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ ≤ ζ ^ 4 * y * (4 * ((s + 1) * (t + 1)) * a * (1 + r ^ 2)) := by
        apply mul_le_mul_of_nonneg_right _ hD
        apply mul_le_mul_of_nonneg_right _ hy.le
        have : ζ ^ 3 ≤ ζ ^ 4 := pow_le_pow_right₀ hζ1 (by norm_num)
        exact this
    _ = 4 * ((s + 1) * (t + 1)) * (a * y) * ζ ^ 2 * (ζ ^ 2 + r ^ 2 * ζ ^ 2) := by ring


/-- The logarithm of `F` along the constraint surface for fixed `y`, as a function of `x`:
`Z = (c - 4x²)/D` with `c = N - 2My³`. -/
noncomputable def gridH (s t y x : ℝ) : ℝ :=
  2 * (s + t) * Real.log y
    + (2 * s * t + s + t) / 4 *
      (Real.log ((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2)
        - Real.log ((s + 1) * (t + 1)))
    + 8 / 3 * (Real.log (x ^ 3 + y ^ 3) - Real.log 2)
    + (s + t + 2) / 2 *
      (Real.log ((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2
          + (s + 1) * (t + 1) * y ^ 4)
        - Real.log ((s + 1) * (t + 1)) - Real.log 2)

/-- The derivative of `gridH` in `x`. -/
noncomputable def gridH' (s t y x : ℝ) : ℝ :=
  (2 * s * t + s + t) / 4 * ((-(4 * (2 * x))) /
      ((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2))
    + 8 / 3 * ((3 * x ^ 2) / (x ^ 3 + y ^ 3))
    + (s + t + 2) / 2 * ((-(4 * (2 * x))) /
      ((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2 + (s + 1) * (t + 1) * y ^ 4))

/-- The derivative of `gridH`. -/
theorem gridH_hasDerivAt (s t : ℝ) {y x : ℝ} (hy : 0 < y) (hx : 0 < x)
    (hW : 0 < (s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    HasDerivAt (gridH s t y) (gridH' s t y x) x := by
  have hW' : HasDerivAt (fun x : ℝ => (s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2)
      (-(4 * (2 * x))) x := by
    have h := ((hasDerivAt_pow 2 x).const_mul 4).const_sub ((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3)
    refine h.congr_deriv ?_
    norm_num
  have hV' : HasDerivAt (fun x : ℝ => (s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2
      + (s + 1) * (t + 1) * y ^ 4) (-(4 * (2 * x))) x := hW'.add_const _
  have hC' : HasDerivAt (fun x : ℝ => x ^ 3 + y ^ 3) (3 * x ^ 2) x := by
    have h := (hasDerivAt_pow 3 x).add_const (y ^ 3)
    refine h.congr_deriv ?_
    norm_num
  have hV0 : 0 < (s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2
      + (s + 1) * (t + 1) * y ^ 4 := by positivity
  have h := (((hasDerivAt_const x (2 * (s + t) * Real.log y)).add
    (((hW'.log hW.ne').sub_const (Real.log ((s + 1) * (t + 1)))).const_mul
      ((2 * s * t + s + t) / 4))).add
    (((hC'.log (by positivity)).sub_const (Real.log 2)).const_mul (8 / 3))).add
    ((((hV'.log hV0.ne').sub_const (Real.log ((s + 1) * (t + 1)))).sub_const (Real.log 2)).const_mul
      ((s + t + 2) / 2))
  refine h.congr_deriv ?_
  unfold gridH'
  ring

/-- `gridH' ≥ 0` where `grid_case2_core` applies. -/
theorem gridH'_nonneg {s t x y : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 < x) (hxy : x ≤ y)
    (hcone : y ^ 6 ≤ x ^ 2 * (((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2)
      / ((s + 1) * (t + 1))))
    (hZ1 : 1 ≤ ((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2) / ((s + 1) * (t + 1))) :
    0 ≤ gridH' s t y x := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hD : 0 < (s + 1) * (t + 1) := by positivity
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2)
      / ((s + 1) * (t + 1)) := ⟨_, rfl⟩
  rw [← hZ] at hcone hZ1
  have hcore := grid_case2_core hs ht hx hxy hcone hZ1
  have hW : (s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2 = (s + 1) * (t + 1) * Z := by
    rw [hZ]; field_simp
  have hZ0 : 0 < Z := by linarith
  unfold gridH'
  rw [hW]
  have e : (2 * s * t + s + t) / 4 * ((-(4 * (2 * x))) / ((s + 1) * (t + 1) * Z))
      + 8 / 3 * ((3 * x ^ 2) / (x ^ 3 + y ^ 3))
      + (s + t + 2) / 2 * ((-(4 * (2 * x))) / ((s + 1) * (t + 1) * Z + (s + 1) * (t + 1) * y ^ 4))
      = 2 * x * (4 * ((s + 1) * (t + 1)) * x * Z * (Z + y ^ 4)
          - ((2 * s * t + s + t) * (Z + y ^ 4) + 2 * (s + t + 2) * Z) * (x ^ 3 + y ^ 3))
        / ((s + 1) * (t + 1) * Z * (Z + y ^ 4) * (x ^ 3 + y ^ 3)) := by
    field_simp
    ring
  rw [e]
  apply div_nonneg
  · have : 0 ≤ 4 * ((s + 1) * (t + 1)) * x * Z * (Z + y ^ 4)
        - ((2 * s * t + s + t) * (Z + y ^ 4) + 2 * (s + t + 2) * Z) * (x ^ 3 + y ^ 3) := by
      linarith
    positivity
  · positivity


/-- `gridLogF` along the constraint surface is `gridH`. -/
theorem gridLogF_eq_gridH {s t x y : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 < x) (hy : 0 < y)
    (hW : 0 < (s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2) :
    gridLogF s t x y (((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2)
      / ((s + 1) * (t + 1))) = gridH s t y x := by
  have hD : 0 < (s + 1) * (t + 1) := by positivity
  have hV0 : 0 < (s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2
      + (s + 1) * (t + 1) * y ^ 4 := by positivity
  unfold gridLogF gridH
  have e2 : (((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2) / ((s + 1) * (t + 1))
      + y ^ 4) / 2 = ((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2
      + (s + 1) * (t + 1) * y ^ 4) / ((s + 1) * (t + 1)) / 2 := by
    field_simp
  have hC0 : 0 < x ^ 3 + y ^ 3 := by positivity
  have hVD : 0 < ((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - 4 * x ^ 2
      + (s + 1) * (t + 1) * y ^ 4) / ((s + 1) * (t + 1)) := by positivity
  rw [e2, Real.log_div hW.ne' hD.ne', Real.log_div hC0.ne' two_ne_zero,
    Real.log_div hVD.ne' two_ne_zero, Real.log_div hV0.ne' hD.ne']

/-- **The case `x < y` of `lem:grid-scalar`.**  On the constraint surface, moving `x` up for
fixed `y` does not decrease `F`, until `x = y` or `y³ = xz²`. -/
theorem gridLogF_case2_nonpos {s t x y Z : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 < x)
    (hxy : x ≤ y) (hcone : y ^ 6 ≤ x ^ 2 * Z)
    (heq : 4 * x ^ 2 + 2 * (s + t + 2) * y ^ 3 + (s + 1) * (t + 1) * Z = (s + 3) * (t + 3)) :
    gridLogF s t x y Z ≤ 0 := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hD : 0 < (s + 1) * (t + 1) := by positivity
  obtain ⟨c, hc⟩ : ∃ c, c = (s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 := ⟨_, rfl⟩
  have hZeq : Z = (c - 4 * x ^ 2) / ((s + 1) * (t + 1)) := by
    rw [eq_div_iff hD.ne', hc]; linarith
  -- `p(x') = x'²(c - 4x'²) - D y⁶`
  obtain ⟨p, hp⟩ : ∃ p : ℝ → ℝ, p = fun x' => x' ^ 2 * (c - 4 * x' ^ 2) - (s + 1) * (t + 1) * y ^ 6 :=
    ⟨_, rfl⟩
  have hpcont : Continuous p := by rw [hp]; fun_prop
  have hpx : 0 ≤ p x := by
    rw [hp]
    have : c - 4 * x ^ 2 = (s + 1) * (t + 1) * Z := by rw [hZeq]; field_simp
    show 0 ≤ x ^ 2 * (c - 4 * x ^ 2) - (s + 1) * (t + 1) * y ^ 6
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_left hcone hD.le]
  -- the end point `x*`
  obtain ⟨xs, hxs1, hxs2, hpxs, hcase⟩ : ∃ xs, x ≤ xs ∧ xs ≤ y ∧ 0 ≤ p xs ∧ (xs = y ∨ p xs = 0) := by
    by_cases hpy : 0 ≤ p y
    · exact ⟨y, hxy, le_rfl, hpy, Or.inl rfl⟩
    · replace hpy : p y < 0 := lt_of_not_ge hpy
      have hivt := intermediate_value_Icc' hxy hpcont.continuousOn
      obtain ⟨xs, hxs, hpxs⟩ := hivt (show (0:ℝ) ∈ Icc (p y) (p x) from ⟨hpy.le, hpx⟩)
      exact ⟨xs, hxs.1, hxs.2, hpxs.ge, Or.inr hpxs⟩
  -- admissibility along `[x, x*]`
  have hadm : ∀ x' ∈ Icc x xs, 0 ≤ p x' := by
    intro x' hx'
    rw [hp] at hpx hpxs ⊢
    simp only at hpx hpxs ⊢
    have h1 : x ^ 2 ≤ x' ^ 2 := pow_le_pow_left₀ hx.le hx'.1 2
    have h2 : x' ^ 2 ≤ xs ^ 2 := pow_le_pow_left₀ (hx.le.trans hx'.1) hx'.2 2
    have key : (xs ^ 2 - x ^ 2) * (x' ^ 2 * (c - 4 * x' ^ 2) - (s + 1) * (t + 1) * y ^ 6)
        = (xs ^ 2 - x' ^ 2) * (x ^ 2 * (c - 4 * x ^ 2) - (s + 1) * (t + 1) * y ^ 6)
          + (x' ^ 2 - x ^ 2) * (xs ^ 2 * (c - 4 * xs ^ 2) - (s + 1) * (t + 1) * y ^ 6)
          + 4 * (x' ^ 2 - x ^ 2) * (xs ^ 2 - x' ^ 2) * (xs ^ 2 - x ^ 2) := by ring
    rcases eq_or_lt_of_le (h1.trans h2) with hq | hq
    · have : x' ^ 2 = x ^ 2 := le_antisymm (hq ▸ h2) h1
      rw [this]; exact hpx
    · have hpos : 0 < xs ^ 2 - x ^ 2 := by linarith
      have hrhs : 0 ≤ (xs ^ 2 - x' ^ 2) * (x ^ 2 * (c - 4 * x ^ 2) - (s + 1) * (t + 1) * y ^ 6)
          + (x' ^ 2 - x ^ 2) * (xs ^ 2 * (c - 4 * xs ^ 2) - (s + 1) * (t + 1) * y ^ 6)
          + 4 * (x' ^ 2 - x ^ 2) * (xs ^ 2 - x' ^ 2) * (xs ^ 2 - x ^ 2) := by
        have a1 : 0 ≤ xs ^ 2 - x' ^ 2 := by linarith
        have a2 : 0 ≤ x' ^ 2 - x ^ 2 := by linarith
        positivity
      rw [← key] at hrhs
      exact (mul_nonneg_iff_of_pos_left hpos).mp hrhs
  have hpath : ∀ x' ∈ Icc x xs, 0 < x' ∧ x' ≤ y ∧
      y ^ 6 ≤ x' ^ 2 * ((c - 4 * x' ^ 2) / ((s + 1) * (t + 1))) ∧
      y ^ 4 ≤ (c - 4 * x' ^ 2) / ((s + 1) * (t + 1)) ∧
      1 ≤ (c - 4 * x' ^ 2) / ((s + 1) * (t + 1)) ∧
      0 < c - 4 * x' ^ 2 := by
    intro x' hx'
    have hx'0 : 0 < x' := lt_of_lt_of_le hx hx'.1
    have hx'y : x' ≤ y := hx'.2.trans hxs2
    have hp' := hadm x' hx'
    rw [hp] at hp'
    simp only at hp'
    have hcone' : y ^ 6 ≤ x' ^ 2 * ((c - 4 * x' ^ 2) / ((s + 1) * (t + 1))) := by
      rw [mul_div_assoc', le_div_iff₀ hD]; linarith
    have hW0 : 0 < c - 4 * x' ^ 2 := by
      by_contra hneg
      replace hneg : c - 4 * x' ^ 2 ≤ 0 := le_of_not_gt hneg
      have : x' ^ 2 * (c - 4 * x' ^ 2) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      have : 0 < (s + 1) * (t + 1) * y ^ 6 := by positivity
      linarith
    have hZ0 : 0 < (c - 4 * x' ^ 2) / ((s + 1) * (t + 1)) := by positivity
    have hyZ' : y ^ 4 ≤ (c - 4 * x' ^ 2) / ((s + 1) * (t + 1)) := by
      have h1 : x' ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ hx'0.le hx'y 2
      have h2 : y ^ 2 * y ^ 4 ≤ y ^ 2 * ((c - 4 * x' ^ 2) / ((s + 1) * (t + 1))) := by
        calc y ^ 2 * y ^ 4 = y ^ 6 := by ring
          _ ≤ x' ^ 2 * ((c - 4 * x' ^ 2) / ((s + 1) * (t + 1))) := hcone'
          _ ≤ y ^ 2 * ((c - 4 * x' ^ 2) / ((s + 1) * (t + 1))) :=
              mul_le_mul_of_nonneg_right h1 hZ0.le
      exact le_of_mul_le_mul_left h2 (by positivity)
    have hZ1 : 1 ≤ (c - 4 * x' ^ 2) / ((s + 1) * (t + 1)) := by
      by_contra hlt
      replace hlt : (c - 4 * x' ^ 2) / ((s + 1) * (t + 1)) < 1 := lt_of_not_ge hlt
      have hy1 : y < 1 := by
        by_contra hy1
        replace hy1 : 1 ≤ y := le_of_not_gt hy1
        have : 1 ≤ y ^ 4 := one_le_pow₀ hy1
        linarith
      have hx1 : x' < 1 := lt_of_le_of_lt hx'y hy1
      have h2 : x' ^ 2 < 1 := by nlinarith
      have h3 : y ^ 3 < 1 := pow_lt_one₀ hy.le hy1 (by norm_num)
      have h4 : c - 4 * x' ^ 2 < (s + 1) * (t + 1) := by
        rwa [div_lt_one hD] at hlt
      have h5 : 2 * (s + t + 2) * y ^ 3 ≤ 2 * (s + t + 2) :=
        mul_le_of_le_one_right (by positivity) h3.le
      rw [hc] at h4
      nlinarith
    exact ⟨hx'0, hx'y, hcone', hyZ', hZ1, hW0⟩
  -- monotonicity of `gridH` along `[x, x*]`
  have hder : ∀ x' ∈ Icc x xs, HasDerivAt (gridH s t y) (gridH' s t y x') x' := by
    intro x' hx'
    obtain ⟨h0, -, -, -, -, hW0⟩ := hpath x' hx'
    exact gridH_hasDerivAt s t hy h0 (by rw [← hc]; exact hW0) hs ht
  have hmono : MonotoneOn (gridH s t y) (Icc x xs) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc x xs) ?_ ?_ ?_
    · exact fun z hz => (hder z hz).continuousAt.continuousWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      exact (hder z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      rw [interior_Icc] at hz
      rw [(hder z (Ioo_subset_Icc_self hz)).deriv]
      obtain ⟨h0, hzy, hcone', -, hZ1, -⟩ := hpath z (Ioo_subset_Icc_self hz)
      rw [hc] at hcone' hZ1
      exact gridH'_nonneg hs ht h0 hzy hcone' hZ1
  have hxmem : x ∈ Icc x xs := left_mem_Icc.mpr hxs1
  have hxsmem : xs ∈ Icc x xs := right_mem_Icc.mpr hxs1
  have hle := hmono hxmem hxsmem hxs1
  obtain ⟨hx0', -, -, -, -, hWx⟩ := hpath x hxmem
  obtain ⟨hxs0, hxsy, hconexs, hyZxs, -, hWxs⟩ := hpath xs hxsmem
  have hLx : gridLogF s t x y Z = gridH s t y x := by
    rw [hZeq, hc]
    exact gridLogF_eq_gridH hs ht hx hy (by rw [← hc]; exact hWx)
  have hLxs : gridLogF s t xs y ((c - 4 * xs ^ 2) / ((s + 1) * (t + 1))) = gridH s t y xs := by
    rw [hc]
    exact gridLogF_eq_gridH hs ht hxs0 hy (by rw [← hc]; exact hWxs)
  have heqxs : 4 * xs ^ 2 + 2 * (s + t + 2) * y ^ 3
      + (s + 1) * (t + 1) * ((c - 4 * xs ^ 2) / ((s + 1) * (t + 1))) = (s + 3) * (t + 3) := by
    rw [mul_div_cancel₀ _ hD.ne', hc]; ring
  rw [hLx]
  refine hle.trans (le_of_eq_of_le hLxs.symm ?_)
  rcases hcase with hxsy' | hp0
  · subst hxsy'
    exact gridLogF_diag_nonpos hs ht hy hyZxs heqxs.le
  · have hcone3 : y ^ 6 = xs ^ 2 * ((c - 4 * xs ^ 2) / ((s + 1) * (t + 1))) := by
      rw [hp] at hp0
      simp only at hp0
      rw [mul_div_assoc']
      field_simp
      linarith
    exact gridLogF_case3_nonpos hs ht hxs0 hy hyZxs hcone3 heqxs


/-! ## `lem:grid-scalar` in the variables `x, y, Z` -/

/-- **`lem:grid-scalar`**, in the variables `x = A^{1/2}`, `y = B^{1/3}`, `Z = C`: under
`x ≤ y`, `y⁴ ≤ Z`, `y⁶ ≤ x²Z` (the three log-convexity relations) and
`4x² + 2My³ + DZ ≤ N`, the logarithm of the right-hand side of `eq:grid-moment-bound` is
nonpositive. -/
theorem gridLogF_nonpos {s t x y Z : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hx : 0 < x) (hxy : x ≤ y)
    (hyZ : y ^ 4 ≤ Z) (hcone : y ^ 6 ≤ x ^ 2 * Z)
    (hcon : 4 * x ^ 2 + 2 * (s + t + 2) * y ^ 3 + (s + 1) * (t + 1) * Z ≤ (s + 3) * (t + 3)) :
    gridLogF s t x y Z ≤ 0 := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  obtain ⟨xe, hxe⟩ : ∃ xe, xe = Real.sqrt (((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3
      - (s + 1) * (t + 1) * Z) / 4) := ⟨_, rfl⟩
  have hxe2 : xe ^ 2 = ((s + 3) * (t + 3) - 2 * (s + t + 2) * y ^ 3 - (s + 1) * (t + 1) * Z) / 4 := by
    rw [hxe]; exact Real.sq_sqrt (by nlinarith)
  have hxxe : x ≤ xe := by
    rw [hxe]
    apply Real.le_sqrt_of_sq_le
    linarith
  by_cases hcase : y ≤ xe
  · refine (gridLogF_mono_x s t hx.le hy hxy).trans ?_
    have h1 : y ^ 2 ≤ xe ^ 2 := pow_le_pow_left₀ hy.le hcase 2
    exact gridLogF_diag_nonpos hs ht hy hyZ (by linarith)
  · replace hcase : xe < y := lt_of_not_ge hcase
    refine (gridLogF_mono_x s t hx.le hy hxxe).trans ?_
    have hxe0 : 0 < xe := lt_of_lt_of_le hx hxxe
    have hcone' : y ^ 6 ≤ xe ^ 2 * Z := by
      have h1 : x ^ 2 ≤ xe ^ 2 := pow_le_pow_left₀ hx.le hxxe 2
      have hZ0 : 0 ≤ Z := le_trans (by positivity) hyZ
      nlinarith [mul_le_mul_of_nonneg_right h1 hZ0]
    exact gridLogF_case2_nonpos hs ht hxe0 hcase.le hcone' (by linarith)

/-! ## `lem:grid-scalar` in the moments `A = M_2`, `B = M_3`, `C = M_4` -/


/-- **`lem:grid-scalar`.**  Let `i = n - 3`, `j = k - 3`, and let `A, B, C ≥ 0` satisfy
`A^{3/2} ≤ B`, `B^{4/3} ≤ C`, `B² ≤ AC` and `4A + 2(n+k-4)B + (n-2)(k-2)C ≤ nk`.  With
`Ŝ = (B + A^{3/2})/2`, `R̂ = (C + B^{4/3})/2` and `X = B^{4/3} C^{1/2} R̂`, the right-hand side
of `eq:grid-moment-bound`, written as `(C^j X)^{i/2} X^{j/2} Ŝ^{8/3} R̂`, is at most one. -/
theorem grid_scalar {i j : ℕ} {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A ^ (3/2:ℝ) ≤ B) (hBC : B ^ (4/3:ℝ) ≤ C) (hABC : B ^ 2 ≤ A * C)
    (hcon : 4 * A + 2 * ((i:ℝ) + j + 2) * B + ((i:ℝ) + 1) * ((j:ℝ) + 1) * C
      ≤ ((i:ℝ) + 3) * ((j:ℝ) + 3)) :
    Real.sqrt (C ^ j * (B ^ (4/3:ℝ) * C ^ (1/2:ℝ) * ((C + B ^ (4/3:ℝ)) / 2))) ^ i *
      (Real.sqrt (B ^ (4/3:ℝ) * C ^ (1/2:ℝ) * ((C + B ^ (4/3:ℝ)) / 2)) ^ j *
        (((B + A ^ (3/2:ℝ)) / 2) ^ (8/3:ℝ) * ((C + B ^ (4/3:ℝ)) / 2))) ≤ 1 := by
  rcases eq_or_lt_of_le hB with hB0 | hB0
  · -- `B = 0` forces `A = 0`, and the factor `Ŝ^{8/3}` vanishes
    subst hB0
    have hA0 : A = 0 := by
      rcases eq_or_lt_of_le hA with h | h
      · exact h.symm
      · have := Real.rpow_pos_of_pos h (3/2:ℝ); linarith
    subst hA0
    have hz : ((0:ℝ) + (0:ℝ) ^ (3/2:ℝ)) / 2 = 0 := by
      rw [Real.zero_rpow (by norm_num)]; norm_num
    rw [hz, Real.zero_rpow (by norm_num)]
    simp
  have hB43 : 0 < B ^ (4/3:ℝ) := Real.rpow_pos_of_pos hB0 _
  have hC0 : 0 < C := lt_of_lt_of_le hB43 hBC
  have hA0 : 0 < A := by
    rcases eq_or_lt_of_le hA with h | h
    · subst h
      have : 0 < B ^ 2 := by positivity
      simp at hABC; linarith
    · exact h
  -- the variables `x = A^{1/2}`, `y = B^{1/3}`, `Z = C`
  obtain ⟨x, hx⟩ : ∃ x, x = Real.sqrt A := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = B ^ (1/3:ℝ) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hx]; exact Real.sqrt_pos.mpr hA0
  have hy0 : 0 < y := by rw [hy]; exact Real.rpow_pos_of_pos hB0 _
  have hx2 : x ^ 2 = A := by rw [hx]; exact Real.sq_sqrt hA
  have hx3 : x ^ 3 = A ^ (3/2:ℝ) := by
    rw [hx, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hA]; norm_num
  have hy3 : y ^ 3 = B := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hB]; norm_num
  have hy4 : y ^ 4 = B ^ (4/3:ℝ) := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hB]; norm_num
  have hy6 : y ^ 6 = B ^ 2 := by rw [← hy3]; ring
  have hxy : x ≤ y := by
    have h : x ^ 3 ≤ y ^ 3 := by rw [hx3, hy3]; exact hAB
    exact le_of_pow_le_pow_left₀ (by norm_num) hy0.le h
  have hcore := gridLogF_nonpos (s := (i:ℝ)) (t := (j:ℝ)) (Nat.cast_nonneg i) (Nat.cast_nonneg j)
    hx0 hxy (hy4 ▸ hBC) (by rw [hy6, hx2]; exact hABC)
    (by rw [hx2, hy3]; linarith)
  -- the logarithm of the left-hand side
  have hR0 : 0 < (C + B ^ (4/3:ℝ)) / 2 := by positivity
  have hS0 : 0 < (B + A ^ (3/2:ℝ)) / 2 := by positivity
  have hX0 : 0 < B ^ (4/3:ℝ) * C ^ (1/2:ℝ) * ((C + B ^ (4/3:ℝ)) / 2) := by positivity
  have hCX0 : 0 < C ^ j * (B ^ (4/3:ℝ) * C ^ (1/2:ℝ) * ((C + B ^ (4/3:ℝ)) / 2)) := by positivity
  have hP0 : 0 < Real.sqrt (C ^ j * (B ^ (4/3:ℝ) * C ^ (1/2:ℝ) * ((C + B ^ (4/3:ℝ)) / 2))) ^ i *
      (Real.sqrt (B ^ (4/3:ℝ) * C ^ (1/2:ℝ) * ((C + B ^ (4/3:ℝ)) / 2)) ^ j *
        (((B + A ^ (3/2:ℝ)) / 2) ^ (8/3:ℝ) * ((C + B ^ (4/3:ℝ)) / 2))) := by
    have h1 := Real.sqrt_pos.mpr hCX0
    have h2 := Real.sqrt_pos.mpr hX0
    have h3 := Real.rpow_pos_of_pos hS0 (8/3:ℝ)
    positivity
  have hlogB : Real.log B = 3 * Real.log y := by
    rw [← hy3, Real.log_pow]; push_cast; ring
  have hlogX : Real.log (B ^ (4/3:ℝ) * C ^ (1/2:ℝ) * ((C + B ^ (4/3:ℝ)) / 2))
      = 4 / 3 * Real.log B + 1 / 2 * Real.log C + Real.log ((C + B ^ (4/3:ℝ)) / 2) := by
    rw [Real.log_mul (by positivity) hR0.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_rpow hB0, Real.log_rpow hC0]
  have hlogP : Real.log (Real.sqrt (C ^ j * (B ^ (4/3:ℝ) * C ^ (1/2:ℝ) * ((C + B ^ (4/3:ℝ)) / 2))) ^ i *
      (Real.sqrt (B ^ (4/3:ℝ) * C ^ (1/2:ℝ) * ((C + B ^ (4/3:ℝ)) / 2)) ^ j *
        (((B + A ^ (3/2:ℝ)) / 2) ^ (8/3:ℝ) * ((C + B ^ (4/3:ℝ)) / 2))))
      = gridLogF i j x y C := by
    have h1 := Real.sqrt_pos.mpr hCX0
    have h2 := Real.sqrt_pos.mpr hX0
    have h3 := Real.rpow_pos_of_pos hS0 (8/3:ℝ)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hR0.ne', Real.log_pow, Real.log_pow, Real.log_sqrt hCX0.le,
      Real.log_sqrt hX0.le, Real.log_mul (by positivity) hX0.ne', Real.log_pow, hlogX,
      Real.log_rpow hS0]
    unfold gridLogF
    rw [hlogB, hx3, hy3, hy4, add_comm (A ^ (3/2:ℝ)) B]
    ring
  rw [← hlogP] at hcore
  exact (Real.log_nonpos_iff hP0.le).mp hcore

end UpperTailPhaseBoundaries.Families
