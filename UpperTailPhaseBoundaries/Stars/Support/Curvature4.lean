import UpperTailPhaseBoundaries.Stars.Support.PolyDeriv
import UpperTailPhaseBoundaries.Stars.Support.PsiGen

/-!
# The curvature of the variance term for `K_{1,4}` (`lem:K14-C-curvature`)

For `k = 4` the variance bound of `lem:star-variance` contributes
`𝒱₄(s) = 8(s - α₄(s))²(1-s)/(9s)` to `eq:star-reduction`.  Writing `𝖬(α) = 1 + 2α + 3α²`,
the second derivative of `𝒱₄` is `𝔠₄(s, α₄(s))`, where

`𝔠₄(s,α) = 16N(s,α)/(9s³(1-s)𝖬(α)³)`

for an explicit polynomial `N` (the right-hand side of `eq:K14-C-second-raw` with the implicit
derivatives `α'`, `α''` of `eq:alpha-definition` inserted).  This file proves:

* `curvW4_le`: `𝔠₄(s,α) ≥ W₄(s)` for `0 ≤ α ≤ s < 1`, where
  `W₄(s) = 64s³/(81(1-s)) · min(1, max(0, 6s-2))`.  For `s ≥ 1/2` this is the bound
  `𝒱₄'' ≥ 64s³/(81(1-s))` of `lem:K14-C-curvature`, and for `s ≤ 1/3` it is `𝒱₄'' ≥ 0`.
  Unlike the piecewise bound of the paper, `W₄` is continuous, so that it can serve as the
  second derivative of a bridge function (`PsiGen.lean`); on `[1/3,1/2]` it interpolates
  between the two regimes.  The two polynomial inequalities behind it, `N ≥ 0` and
  `9N ≥ 4s⁶𝖬(α)³` for `s ≥ 1/3`, are proved by explicit Bernstein-type expansions in `α` and
  `s - α` (and, for the second one, in `3s - 1` and `1 - s`).
* `psi4_le_alV4`: in the parametrization of `eq:alpha-definition` by `α`, the variance term
  dominates the bridge function `Ψ_{W₄}`.
-/

namespace UpperTailPhaseBoundaries.Stars

open Set

/-! ### The polynomial `N` and its two lower bounds -/

/-- The polynomial `N(s,α)` with `𝔠₄(s,α) = 16N(s,α)/(9s³(1-s)𝖬(α)³)`. -/
noncomputable def c4N (s a : ℝ) : ℝ :=
  (s ^ 4 + s ^ 3 + s ^ 2) * a ^ 0
    + (6 * s ^ 4 + 4 * s ^ 3 + 4 * s ^ 2 - 2 * s) * a ^ 1
    + (21 * s ^ 4 - 3 * s ^ 3 + 10 * s ^ 2 - 11 * s + 1) * a ^ 2
    + (44 * s ^ 4 - 18 * s ^ 3 + 28 * s ^ 2 - 36 * s + 6) * a ^ 3
    + (63 * s ^ 4 - 33 * s ^ 3 + 48 * s ^ 2 - 75 * s + 21) * a ^ 4
    + (54 * s ^ 4 - 32 * s ^ 3 + 60 * s ^ 2 - 114 * s + 44) * a ^ 5
    + (27 * s ^ 4 - 13 * s ^ 3 + 54 * s ^ 2 - 125 * s + 63) * a ^ 6
    + (6 * s ^ 3 + 36 * s ^ 2 - 96 * s + 54) * a ^ 7
    + (15 * s ^ 2 - 45 * s + 27) * a ^ 8

/-- `N(s,α) ≥ 0` for `0 ≤ α ≤ s`, from an expansion in `α` and `s - α` with nonnegative
coefficients. -/
theorem c4N_nonneg {s a : ℝ} (hs : 0 < s) (ha : 0 ≤ a) (has : a ≤ s) : 0 ≤ c4N s a := by
  have h3 : 0 ≤ s - a := by linarith
  have key : 0 ≤ c4N s a * (4 * s ^ 6) := by
    rw [show c4N s a * (4 * s ^ 6) =
        (4 * s ^ 2 + 4 * s + 4) * (s - a) ^ 8
        + (24 * s ^ 3 + 48 * s ^ 2 + 48 * s + 24) * (a * (s - a) ^ 7)
        + (84 * s ^ 4 + 156 * s ^ 3 + 264 * s ^ 2 + 180 * s + 60) * (a ^ 2 * (s - a) ^ 6)
        + (176 * s ^ 5 + 432 * s ^ 4 + 544 * s ^ 3 + 656 * s ^ 2 + 320 * s + 80)
          * (a ^ 3 * (s - a) ^ 5)
        + (252 * s ^ 6 + 748 * s ^ 5 + 1092 * s ^ 4 + 920 * s ^ 3 + 804 * s ^ 2 + 300 * s + 60)
          * (a ^ 4 * (s - a) ^ 4)
        + (216 * s ^ 7 + 880 * s ^ 6 + 1472 * s ^ 5 + 1272 * s ^ 4 + 696 * s ^ 3 + 480 * s ^ 2
          + 144 * s + 24) * (a ^ 5 * (s - a) ^ 3)
        + a ^ 6 * ((108 * s ^ 8 + 596 * s ^ 7 + 1344 * s ^ 6 + 1188 * s ^ 5 + 573 * s ^ 4
            + 164 * s ^ 3 + 104 * s ^ 2 + 24 * s + 3) * (s - a) ^ 2
          + 4 * (1 + 2 * s + 3 * s ^ 2) * ((1 + s) * (s - a) / 2 - 4 * s ^ 3 * a) ^ 2
          + 16 * s ^ 3 * (1 + s) * (1 + 2 * s + 3 * s ^ 2) * (5 * s ^ 2 + 6 * s)
            * (a * (s - a))) by unfold c4N; ring]
    positivity
  exact (mul_nonneg_iff_of_pos_right (by positivity)).mp key

/-- Coefficient `0` of the Bernstein expansion of `9N - 4s⁶𝖬(α)³` in `α/s`. -/
noncomputable def c4G0 (s : ℝ) : ℝ := -4 * s ^ 4 + 9 * s ^ 2 + 9 * s + 9
/-- Coefficient `1` of the Bernstein expansion of `9N - 4s⁶𝖬(α)³` in `α/s`. -/
noncomputable def c4G1 (s : ℝ) : ℝ :=
  -24 * s ^ 5 - 32 * s ^ 4 + 54 * s ^ 3 + 108 * s ^ 2 + 108 * s + 54
/-- Coefficient `2` of the Bernstein expansion of `9N - 4s⁶𝖬(α)³` in `α/s`. -/
noncomputable def c4G2 (s : ℝ) : ℝ :=
  -84 * s ^ 6 - 168 * s ^ 5 + 77 * s ^ 4 + 351 * s ^ 3 + 594 * s ^ 2 + 405 * s + 135
/-- Coefficient `3` of the Bernstein expansion of `9N - 4s⁶𝖬(α)³` in `α/s`. -/
noncomputable def c4G3 (s : ℝ) : ℝ :=
  -176 * s ^ 7 - 504 * s ^ 6 - 108 * s ^ 5 + 748 * s ^ 4 + 1224 * s ^ 3 + 1476 * s ^ 2 + 720 * s
    + 180
/-- Coefficient `4` of the Bernstein expansion of `9N - 4s⁶𝖬(α)³` in `α/s`. -/
noncomputable def c4G4 (s : ℝ) : ℝ :=
  -252 * s ^ 8 - 880 * s ^ 7 - 693 * s ^ 6 + 843 * s ^ 5 + 2177 * s ^ 4 + 2070 * s ^ 3
    + 1809 * s ^ 2 + 675 * s + 135
/-- Coefficient `5` of the Bernstein expansion of `9N - 4s⁶𝖬(α)³` in `α/s`. -/
noncomputable def c4G5 (s : ℝ) : ℝ :=
  -216 * s ^ 9 - 1008 * s ^ 8 - 1274 * s ^ 7 + 300 * s ^ 6 + 2472 * s ^ 5 + 2638 * s ^ 4
    + 1566 * s ^ 3 + 1080 * s ^ 2 + 324 * s + 54
/-- Coefficient `6` of the Bernstein expansion of `9N - 4s⁶𝖬(α)³` in `α/s`. -/
noncomputable def c4G6 (s : ℝ) : ℝ :=
  -108 * s ^ 10 - 648 * s ^ 9 - 1269 * s ^ 8 - 419 * s ^ 7 + 1764 * s ^ 6 + 2169 * s ^ 5
    + 1184 * s ^ 4 + 387 * s ^ 3 + 252 * s ^ 2 + 63 * s + 9
/-- Coefficient `7` of the Bernstein expansion of `9N - 4s⁶𝖬(α)³` in `α/s`. -/
noncomputable def c4G7 (s : ℝ) : ℝ :=
  -216 * s ^ 10 - 648 * s ^ 9 - 468 * s ^ 8 + 668 * s ^ 7 + 1008 * s ^ 6 + 480 * s ^ 5 + 76 * s ^ 4
    - 36 * s ^ 3
/-- Coefficient `8` of the Bernstein expansion of `9N - 4s⁶𝖬(α)³` in `α/s`. -/
noncomputable def c4G8 (s : ℝ) : ℝ :=
  -108 * s ^ 10 - 216 * s ^ 9 + 180 * s ^ 8 + 112 * s ^ 7 + 60 * s ^ 6 - 24 * s ^ 5 - 4 * s ^ 4

/-- Coefficient `0` is nonnegative for `1/3 ≤ s ≤ 1` (Bernstein form in `3s-1`, `1-s`). -/
theorem c4G0_nonneg {s : ℝ} (h1 : 0 ≤ 3 * s - 1) (h2 : 0 ≤ 1 - s) : 0 ≤ c4G0 s := by
  have key : 0 ≤ 16 * c4G0 s := by
    rw [show 16 * c4G0 s
      = 1049 * ((3 * s - 1) ^ 0 * (1 - s) ^ 4)
        + 1658 * ((3 * s - 1) ^ 1 * (1 - s) ^ 3)
        + 984 * ((3 * s - 1) ^ 2 * (1 - s) ^ 2)
        + 254 * ((3 * s - 1) ^ 3 * (1 - s) ^ 1)
        + 23 * ((3 * s - 1) ^ 4 * (1 - s) ^ 0) by
      unfold c4G0; ring]
    positivity
  linarith

/-- Coefficient `1` is nonnegative for `1/3 ≤ s ≤ 1` (Bernstein form in `3s-1`, `1-s`). -/
theorem c4G1_nonneg {s : ℝ} (h1 : 0 ≤ 3 * s - 1) (h2 : 0 ≤ 1 - s) : 0 ≤ c4G1 s := by
  have key : 0 ≤ 8 * c4G1 s := by
    rw [show 8 * c4G1 s
      = 6288 * ((3 * s - 1) ^ 0 * (1 - s) ^ 5)
        + 13069 * ((3 * s - 1) ^ 1 * (1 - s) ^ 4)
        + 10834 * ((3 * s - 1) ^ 2 * (1 - s) ^ 3)
        + 4440 * ((3 * s - 1) ^ 3 * (1 - s) ^ 2)
        + 886 * ((3 * s - 1) ^ 4 * (1 - s) ^ 1)
        + 67 * ((3 * s - 1) ^ 5 * (1 - s) ^ 0) by
      unfold c4G1; ring]
    positivity
  linarith

/-- Coefficient `2` is nonnegative for `1/3 ≤ s ≤ 1` (Bernstein form in `3s-1`, `1-s`). -/
theorem c4G2_nonneg {s : ℝ} (h1 : 0 ≤ 3 * s - 1) (h2 : 0 ≤ 1 - s) : 0 ≤ c4G2 s := by
  have key : 0 ≤ 32 * c4G2 s := by
    rw [show 32 * c4G2 s
      = 127263 * ((3 * s - 1) ^ 0 * (1 - s) ^ 6)
        + 328800 * ((3 * s - 1) ^ 1 * (1 - s) ^ 5)
        + 352429 * ((3 * s - 1) ^ 2 * (1 - s) ^ 4)
        + 199660 * ((3 * s - 1) ^ 3 * (1 - s) ^ 3)
        + 62613 * ((3 * s - 1) ^ 4 * (1 - s) ^ 2)
        + 10180 * ((3 * s - 1) ^ 5 * (1 - s) ^ 1)
        + 655 * ((3 * s - 1) ^ 6 * (1 - s) ^ 0) by
      unfold c4G2; ring]
    positivity
  linarith

/-- Coefficient `3` is nonnegative for `1/3 ≤ s ≤ 1` (Bernstein form in `3s-1`, `1-s`). -/
theorem c4G3_nonneg {s : ℝ} (h1 : 0 ≤ 3 * s - 1) (h2 : 0 ≤ 1 - s) : 0 ≤ c4G3 s := by
  have key : 0 ≤ 16 * c4G3 s := by
    rw [show 16 * c4G3 s
      = 174236 * ((3 * s - 1) ^ 0 * (1 - s) ^ 7)
        + 540323 * ((3 * s - 1) ^ 1 * (1 - s) ^ 6)
        + 715272 * ((3 * s - 1) ^ 2 * (1 - s) ^ 5)
        + 522399 * ((3 * s - 1) ^ 3 * (1 - s) ^ 4)
        + 226404 * ((3 * s - 1) ^ 4 * (1 - s) ^ 3)
        + 57825 * ((3 * s - 1) ^ 5 * (1 - s) ^ 2)
        + 7960 * ((3 * s - 1) ^ 6 * (1 - s) ^ 1)
        + 445 * ((3 * s - 1) ^ 7 * (1 - s) ^ 0) by
      unfold c4G3; ring]
    positivity
  linarith

/-- Coefficient `4` is nonnegative for `1/3 ≤ s ≤ 1` (Bernstein form in `3s-1`, `1-s`). -/
theorem c4G4_nonneg {s : ℝ} (h1 : 0 ≤ 3 * s - 1) (h2 : 0 ≤ 1 - s) : 0 ≤ c4G4 s := by
  have key : 0 ≤ 64 * c4G4 s := by
    rw [show 64 * c4G4 s
      = 1093425 * ((3 * s - 1) ^ 0 * (1 - s) ^ 8)
        + 3979802 * ((3 * s - 1) ^ 1 * (1 - s) ^ 7)
        + 6324146 * ((3 * s - 1) ^ 2 * (1 - s) ^ 6)
        + 5719170 * ((3 * s - 1) ^ 3 * (1 - s) ^ 5)
        + 3210048 * ((3 * s - 1) ^ 4 * (1 - s) ^ 4)
        + 1139526 * ((3 * s - 1) ^ 5 * (1 - s) ^ 3)
        + 247806 * ((3 * s - 1) ^ 6 * (1 - s) ^ 2)
        + 29758 * ((3 * s - 1) ^ 7 * (1 - s) ^ 1)
        + 1471 * ((3 * s - 1) ^ 8 * (1 - s) ^ 0) by
      unfold c4G4; ring]
    positivity
  linarith

/-- Coefficient `5` is nonnegative for `1/3 ≤ s ≤ 1` (Bernstein form in `3s-1`, `1-s`). -/
theorem c4G5_nonneg {s : ℝ} (h1 : 0 ≤ 3 * s - 1) (h2 : 0 ≤ 1 - s) : 0 ≤ c4G5 s := by
  have key : 0 ≤ 32 * c4G5 s := by
    rw [show 32 * c4G5 s
      = 470430 * ((3 * s - 1) ^ 0 * (1 - s) ^ 9)
        + 1985541 * ((3 * s - 1) ^ 1 * (1 - s) ^ 8)
        + 3730378 * ((3 * s - 1) ^ 2 * (1 - s) ^ 7)
        + 4088338 * ((3 * s - 1) ^ 3 * (1 - s) ^ 6)
        + 2872710 * ((3 * s - 1) ^ 4 * (1 - s) ^ 5)
        + 1336104 * ((3 * s - 1) ^ 5 * (1 - s) ^ 4)
        + 408486 * ((3 * s - 1) ^ 6 * (1 - s) ^ 3)
        + 78318 * ((3 * s - 1) ^ 7 * (1 - s) ^ 2)
        + 8396 * ((3 * s - 1) ^ 8 * (1 - s) ^ 1)
        + 371 * ((3 * s - 1) ^ 9 * (1 - s) ^ 0) by
      unfold c4G5; ring]
    positivity
  linarith

/-- Coefficient `6` is nonnegative for `1/3 ≤ s ≤ 1` (Bernstein form in `3s-1`, `1-s`). -/
theorem c4G6_nonneg {s : ℝ} (h1 : 0 ≤ 3 * s - 1) (h2 : 0 ≤ 1 - s) : 0 ≤ c4G6 s := by
  have key : 0 ≤ 128 * c4G6 s := by
    rw [show 128 * c4G6 s
      = 722439 * ((3 * s - 1) ^ 0 * (1 - s) ^ 10)
        + 3561624 * ((3 * s - 1) ^ 1 * (1 - s) ^ 9)
        + 7970067 * ((3 * s - 1) ^ 2 * (1 - s) ^ 8)
        + 10633244 * ((3 * s - 1) ^ 3 * (1 - s) ^ 7)
        + 9325934 * ((3 * s - 1) ^ 4 * (1 - s) ^ 6)
        + 5584236 * ((3 * s - 1) ^ 5 * (1 - s) ^ 5)
        + 2293766 * ((3 * s - 1) ^ 6 * (1 - s) ^ 4)
        + 631748 * ((3 * s - 1) ^ 7 * (1 - s) ^ 3)
        + 110091 * ((3 * s - 1) ^ 8 * (1 - s) ^ 2)
        + 10716 * ((3 * s - 1) ^ 9 * (1 - s) ^ 1)
        + 423 * ((3 * s - 1) ^ 10 * (1 - s) ^ 0) by
      unfold c4G6; ring]
    positivity
  linarith

/-- Coefficient `7` is nonnegative for `1/3 ≤ s ≤ 1` (Bernstein form in `3s-1`, `1-s`). -/
theorem c4G7_nonneg {s : ℝ} (h1 : 0 ≤ 3 * s - 1) (h2 : 0 ≤ 1 - s) : 0 ≤ c4G7 s := by
  have key : 0 ≤ 32 * c4G7 s := by
    rw [show 32 * c4G7 s
      = 5832 * ((3 * s - 1) ^ 0 * (1 - s) ^ 10)
        + 43011 * ((3 * s - 1) ^ 1 * (1 - s) ^ 9)
        + 136935 * ((3 * s - 1) ^ 2 * (1 - s) ^ 8)
        + 248188 * ((3 * s - 1) ^ 3 * (1 - s) ^ 7)
        + 283564 * ((3 * s - 1) ^ 4 * (1 - s) ^ 6)
        + 213030 * ((3 * s - 1) ^ 5 * (1 - s) ^ 5)
        + 106126 * ((3 * s - 1) ^ 6 * (1 - s) ^ 4)
        + 34324 * ((3 * s - 1) ^ 7 * (1 - s) ^ 3)
        + 6780 * ((3 * s - 1) ^ 8 * (1 - s) ^ 2)
        + 711 * ((3 * s - 1) ^ 9 * (1 - s) ^ 1)
        + 27 * ((3 * s - 1) ^ 10 * (1 - s) ^ 0) by
      unfold c4G7; ring]
    positivity
  linarith

/-- Coefficient `8` is nonnegative for `1/3 ≤ s ≤ 1` (Bernstein form in `3s-1`, `1-s`). -/
theorem c4G8_nonneg {s : ℝ} (h1 : 0 ≤ 3 * s - 1) (h2 : 0 ≤ 1 - s) : 0 ≤ c4G8 s := by
  have key : 0 ≤ 8 * c4G8 s := by
    rw [show 8 * c4G8 s
      = 81 * ((3 * s - 1) ^ 1 * (1 - s) ^ 9)
        + 513 * ((3 * s - 1) ^ 2 * (1 - s) ^ 8)
        + 1406 * ((3 * s - 1) ^ 3 * (1 - s) ^ 7)
        + 2177 * ((3 * s - 1) ^ 4 * (1 - s) ^ 6)
        + 2082 * ((3 * s - 1) ^ 5 * (1 - s) ^ 5)
        + 1259 * ((3 * s - 1) ^ 6 * (1 - s) ^ 4)
        + 470 * ((3 * s - 1) ^ 7 * (1 - s) ^ 3)
        + 99 * ((3 * s - 1) ^ 8 * (1 - s) ^ 2)
        + 9 * ((3 * s - 1) ^ 9 * (1 - s) ^ 1) by
      unfold c4G8; ring]
    positivity
  linarith

/-- `9N(s,α) ≥ 4s⁶𝖬(α)³` for `1/3 ≤ s ≤ 1` and `0 ≤ α ≤ s`; equivalently
`𝔠₄(s,α) ≥ 64s³/(81(1-s))`. -/
theorem c4N_ge {s a : ℝ} (hs : 1 / 3 ≤ s) (hs1 : s ≤ 1) (ha : 0 ≤ a) (has : a ≤ s) :
    4 * s ^ 6 * (1 + 2 * a + 3 * a ^ 2) ^ 3 ≤ 9 * c4N s a := by
  have h1 : 0 ≤ 3 * s - 1 := by linarith
  have h2 : 0 ≤ 1 - s := by linarith
  have h3 : 0 ≤ s - a := by linarith
  have g0 := c4G0_nonneg h1 h2
  have g1 := c4G1_nonneg h1 h2
  have g2 := c4G2_nonneg h1 h2
  have g3 := c4G3_nonneg h1 h2
  have g4 := c4G4_nonneg h1 h2
  have g5 := c4G5_nonneg h1 h2
  have g6 := c4G6_nonneg h1 h2
  have g7 := c4G7_nonneg h1 h2
  have g8 := c4G8_nonneg h1 h2
  have key : 0 ≤ (9 * c4N s a - 4 * s ^ 6 * (1 + 2 * a + 3 * a ^ 2) ^ 3) * s ^ 6 := by
    rw [show (9 * c4N s a - 4 * s ^ 6 * (1 + 2 * a + 3 * a ^ 2) ^ 3) * s ^ 6 =
        c4G0 s * (s - a) ^ 8 + c4G1 s * (a * (s - a) ^ 7) + c4G2 s * (a ^ 2 * (s - a) ^ 6)
        + c4G3 s * (a ^ 3 * (s - a) ^ 5) + c4G4 s * (a ^ 4 * (s - a) ^ 4)
        + c4G5 s * (a ^ 5 * (s - a) ^ 3) + c4G6 s * (a ^ 6 * (s - a) ^ 2)
        + c4G7 s * (a ^ 7 * (s - a)) + c4G8 s * a ^ 8 by
      unfold c4N c4G0 c4G1 c4G2 c4G3 c4G4 c4G5 c4G6 c4G7 c4G8; ring]
    positivity
  have := (mul_nonneg_iff_of_pos_right (by positivity : (0:ℝ) < s ^ 6)).mp key
  linarith

/-! ### The curvature `𝔠₄` and its continuous lower bound `W₄` -/

/-- **`𝔠₄(s,α)`**, the right-hand side of `eq:K14-C-second-raw` written in `(s,α)`. -/
noncomputable def curvC4 (s a : ℝ) : ℝ :=
  16 * c4N s a / (9 * s ^ 3 * (1 - s) * (1 + 2 * a + 3 * a ^ 2) ^ 3)

/-- The continuous lower bound `W₄(s) = 64s³/(81(1-s)) · min(1, max(0, 6s-2))` for `𝒱₄''`. -/
noncomputable def curvW4 (s : ℝ) : ℝ :=
  64 * s ^ 3 / (81 * (1 - s)) * min 1 (max 0 (6 * s - 2))

/-- For `s ≥ 1/2`, `W₄(s) = 64s³/(81(1-s))`, the bound of `lem:K14-C-curvature`. -/
theorem curvW4_of_half {s : ℝ} (hs : 1 / 2 ≤ s) : curvW4 s = 64 * s ^ 3 / (81 * (1 - s)) := by
  unfold curvW4
  rw [max_eq_right (by linarith), min_eq_left (by linarith), mul_one]

/-- `W₄ ≥ 0` on `[0,1)`. -/
theorem curvW4_nonneg {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : 0 ≤ curvW4 s := by
  unfold curvW4
  have : (0:ℝ) < 1 - s := by linarith
  have h1 : 0 ≤ min 1 (max 0 (6 * s - 2)) := le_min zero_le_one (le_max_left _ _)
  positivity

/-- `W₄` is continuous on `(0,1)`. -/
theorem continuousOn_curvW4 : ContinuousOn curvW4 (Ioo (0:ℝ) 1) := by
  intro x hx
  have hd : (81 * (1 - x)) ≠ 0 := by
    have : (0:ℝ) < 1 - x := by linarith [hx.2]
    positivity
  apply ContinuousAt.continuousWithinAt
  unfold curvW4
  apply ContinuousAt.mul
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) hd
  · exact (continuous_const.min (continuous_const.max (by fun_prop))).continuousAt

/-- **`lem:K14-C-curvature`**, in continuous form: `W₄(s) ≤ 𝔠₄(s,α)` for `0 ≤ α ≤ s < 1`. -/
theorem curvW4_le {s a : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (ha : 0 ≤ a) (has : a ≤ s) :
    curvW4 s ≤ curvC4 s a := by
  have h1s : (0:ℝ) < 1 - s := by linarith
  have hM : (0:ℝ) < 1 + 2 * a + 3 * a ^ 2 := by positivity
  have hden : (0:ℝ) < 9 * s ^ 3 * (1 - s) * (1 + 2 * a + 3 * a ^ 2) ^ 3 := by positivity
  rcases le_total s (1 / 3) with hs | hs
  · have hW : curvW4 s = 0 := by
      unfold curvW4
      rw [max_eq_left (by linarith), min_eq_right zero_le_one, mul_zero]
    rw [hW]
    unfold curvC4
    have := c4N_nonneg hs0 ha has
    positivity
  · have hclamp : min 1 (max 0 (6 * s - 2)) ≤ 1 := min_le_left _ _
    have hW : curvW4 s ≤ 64 * s ^ 3 / (81 * (1 - s)) := by
      unfold curvW4
      have : 0 ≤ 64 * s ^ 3 / (81 * (1 - s)) := by positivity
      calc 64 * s ^ 3 / (81 * (1 - s)) * min 1 (max 0 (6 * s - 2))
          ≤ 64 * s ^ 3 / (81 * (1 - s)) * 1 := mul_le_mul_of_nonneg_left hclamp this
        _ = _ := mul_one _
    refine hW.trans ?_
    unfold curvC4
    rw [div_le_div_iff₀ (by positivity) hden]
    have hN := c4N_ge hs hs1.le ha has
    have : 0 ≤ (1 - s) * (9 * c4N s a - 4 * s ^ 6 * (1 + 2 * a + 3 * a ^ 2) ^ 3) :=
      mul_nonneg h1s.le (by linarith)
    nlinarith [this]

/-! ### The `α`-parametrization of `eq:alpha-definition` for `k = 4` -/

/-- `s(α) = (α + α² + α³ + R)/(1 + α + α² + α³)`, the inverse of `eq:alpha-definition` for
`k = 4`. -/
noncomputable def sOf4 (R a : ℝ) : ℝ := (a + a ^ 2 + a ^ 3 + R) / (1 + a + a ^ 2 + a ^ 3)

/-- `s'(α)`. -/
noncomputable def sDer4 (R a : ℝ) : ℝ :=
  (1 - R) * (1 + 2 * a + 3 * a ^ 2) / (1 + a + a ^ 2 + a ^ 3) ^ 2

/-- `𝒱₄(s(α)) = 8(s-α)²(1-s)/(9s)` written in `α`. -/
noncomputable def alV4 (R a : ℝ) : ℝ :=
  8 * (R - a ^ 4) ^ 2 * (1 - R) / (9 * (a + a ^ 2 + a ^ 3 + R) * (1 + a + a ^ 2 + a ^ 3) ^ 2)

/-- A factor of the numerator of `𝒱₄'(s(α))`. -/
noncomputable def e4X (R a : ℝ) : ℝ :=
  (-2 * R ^ 2 - R) + (-4 * R ^ 2 - 5 * R) * a + (-6 * R ^ 2 - 12 * R) * a ^ 2
    + (-26 * R) * a ^ 3 + (-21 * R - 7) * a ^ 4 + (-13 * R - 11) * a ^ 5
    + (-2 * R - 12) * a ^ 6 + (-6) * a ^ 7 + (-1) * a ^ 8 + a ^ 9

/-- `𝒱₄'(s(α))` written in `α`. -/
noncomputable def alE14 (R a : ℝ) : ℝ :=
  8 * (R - a ^ 4) * e4X R a
    / (9 * (1 + a + a ^ 2 + a ^ 3) * (1 + 2 * a + 3 * a ^ 2) * (a + a ^ 2 + a ^ 3 + R) ^ 2)

/-- `c4T R α = N(s(α), α) · (1+α+α²+α³)⁴`, a polynomial in `(R, α)`. -/
noncomputable def c4T (R a : ℝ) : ℝ :=
  (-3 * a ^ 20 - 12 * a ^ 19 - 24 * a ^ 18 - 9 * a ^ 17 + 90 * a ^ 16 + 296 * a ^ 15
      + 567 * a ^ 14 + 756 * a ^ 13 + 748 * a ^ 12 + 552 * a ^ 11 + 297 * a ^ 10
      + 105 * a ^ 9 + 21 * a ^ 8)
    + (-15 * a ^ 17 - 51 * a ^ 16 - 56 * a ^ 15 + 66 * a ^ 14 + 456 * a ^ 13 + 1028 * a ^ 12
      + 1488 * a ^ 11 + 1500 * a ^ 10 + 1089 * a ^ 9 + 525 * a ^ 8 + 144 * a ^ 7 - 6 * a ^ 6
      - 18 * a ^ 5 - 6 * a ^ 4) * R
    + (15 * a ^ 14 + 84 * a ^ 13 + 330 * a ^ 12 + 864 * a ^ 11 + 1677 * a ^ 10
      + 2353 * a ^ 9 + 2535 * a ^ 8 + 2088 * a ^ 7 + 1375 * a ^ 6 + 738 * a ^ 5 + 342 * a ^ 4
      + 136 * a ^ 3 + 45 * a ^ 2 + 9 * a + 1) * R ^ 2
    + (6 * a ^ 10 + 101 * a ^ 9 + 285 * a ^ 8 + 504 * a ^ 7 + 548 * a ^ 6 + 426 * a ^ 5
      + 234 * a ^ 4 + 96 * a ^ 3 + 30 * a ^ 2 + 9 * a + 1) * R ^ 3
    + (27 * a ^ 6 + 54 * a ^ 5 + 63 * a ^ 4 + 44 * a ^ 3 + 21 * a ^ 2 + 6 * a + 1) * R ^ 4

/-- `1 + α + α² + α³ > 0` for `α ≥ 0`. -/
theorem quart4_pos {a : ℝ} (ha : 0 ≤ a) : (0:ℝ) < 1 + a + a ^ 2 + a ^ 3 := by positivity

/-- `s(α) > 0`. -/
theorem sOf4_pos {R a : ℝ} (ha : 0 ≤ a) (hR : 0 < R) : 0 < sOf4 R a := by
  unfold sOf4
  have := quart4_pos ha
  positivity

/-- `s(α) < 1`. -/
theorem sOf4_lt_one {R a : ℝ} (ha : 0 ≤ a) (hR : R < 1) : sOf4 R a < 1 := by
  unfold sOf4
  rw [div_lt_one (quart4_pos ha)]
  linarith

/-- `s(r) = r` when `R = r⁴`. -/
theorem sOf4_self {r : ℝ} (hr : 0 ≤ r) : sOf4 (r ^ 4) r = r := by
  unfold sOf4
  rw [div_eq_iff (quart4_pos hr).ne']
  ring

/-- `α ≤ s(α)` as soon as `α⁴ ≤ R`. -/
theorem le_sOf4 {R a : ℝ} (ha : 0 ≤ a) (h : a ^ 4 ≤ R) : a ≤ sOf4 R a := by
  unfold sOf4
  rw [le_div_iff₀ (quart4_pos ha)]
  nlinarith

/-- `s'(α) > 0`. -/
theorem sDer4_pos {R a : ℝ} (ha : 0 ≤ a) (hR : R < 1) : 0 < sDer4 R a := by
  unfold sDer4
  have := quart4_pos ha
  have h1 : (0:ℝ) < 1 - R := by linarith
  positivity

/-- The derivative of `s(α)`. -/
theorem hasDerivAt_sOf4 {R a : ℝ} (ha : 0 ≤ a) : HasDerivAt (sOf4 R) (sDer4 R a) a := by
  have hd := (quart4_pos ha).ne'
  have hN : HasDerivAt (fun y : ℝ => y + y ^ 2 + y ^ 3 + R) (1 + 2 * 1 * a + 3 * 1 * a ^ 2) a :=
    hasDerivAt_poly12' R 1 1 1 0 0 0 0 0 0 0 0 0 a (fun y => by ring) (by ring)
  have hD : HasDerivAt (fun y : ℝ => 1 + y + y ^ 2 + y ^ 3) (1 + 2 * 1 * a + 3 * 1 * a ^ 2) a :=
    hasDerivAt_poly12' 1 1 1 1 0 0 0 0 0 0 0 0 0 a (fun y => by ring) (by ring)
  unfold sOf4
  refine (hN.div hD hd).congr_deriv ?_
  unfold sDer4
  field_simp
  ring

/-- `d/dα 𝒱₄(s(α)) = 𝒱₄'(s(α)) s'(α)`. -/
theorem hasDerivAt_alV4 {R a : ℝ} (ha : 0 ≤ a) (hR : 0 < R) :
    HasDerivAt (alV4 R) (alE14 R a * sDer4 R a) a := by
  have hq := quart4_pos ha
  have hS : (0:ℝ) < a + a ^ 2 + a ^ 3 + R := by positivity
  have hM : (0:ℝ) < 1 + 2 * a + 3 * a ^ 2 := by positivity
  have hden : (0:ℝ) < 9 * (a + a ^ 2 + a ^ 3 + R) * (1 + a + a ^ 2 + a ^ 3) ^ 2 := by positivity
  have hN : HasDerivAt (fun y : ℝ => 8 * (R - y ^ 4) ^ 2 * (1 - R))
      (4 * (-16 * (1 - R) * R) * a ^ 3 + 8 * (8 * (1 - R)) * a ^ 7) a :=
    hasDerivAt_poly12' (8 * (1 - R) * R ^ 2) 0 0 0 (-16 * (1 - R) * R) 0 0 0 (8 * (1 - R))
      0 0 0 0 a (fun y => by ring) (by ring)
  have hD : HasDerivAt (fun y : ℝ => 9 * (y + y ^ 2 + y ^ 3 + R) * (1 + y + y ^ 2 + y ^ 3) ^ 2)
      (9 * (2 * R + 1) + 2 * (27 * (R + 1)) * a + 3 * (18 * (2 * R + 3)) * a ^ 2
        + 4 * (27 * (R + 3)) * a ^ 3 + 5 * (18 * (R + 5)) * a ^ 4 + 6 * (9 * (R + 9)) * a ^ 5
        + 7 * 54 * a ^ 6 + 8 * 27 * a ^ 7 + 9 * 9 * a ^ 8) a :=
    hasDerivAt_poly12' (9 * R) (9 * (2 * R + 1)) (27 * (R + 1)) (18 * (2 * R + 3))
      (27 * (R + 3)) (18 * (R + 5)) (9 * (R + 9)) 54 27 9 0 0 0 a (fun y => by ring) (by ring)
  unfold alV4
  refine (hN.div hD hden.ne').congr_deriv ?_
  unfold alE14 sDer4 e4X
  field_simp
  ring

/-- `N(s(α), α)` with its denominator cleared. -/
theorem c4N_sOf4 {R a : ℝ} (ha : 0 ≤ a) :
    c4N (sOf4 R a) a * (1 + a + a ^ 2 + a ^ 3) ^ 4 = c4T R a := by
  have hq := (quart4_pos ha).ne'
  unfold c4N sOf4 c4T
  field_simp
  ring

/-- `𝔠₄(s(α), α)` in closed form. -/
theorem curvC4_sOf4 {R a : ℝ} (ha : 0 ≤ a) (hR0 : 0 < R) (hR1 : R < 1) :
    curvC4 (sOf4 R a) a = 16 * c4T R a
      / (9 * (a + a ^ 2 + a ^ 3 + R) ^ 3 * (1 - R) * (1 + 2 * a + 3 * a ^ 2) ^ 3) := by
  have hq := quart4_pos ha
  have hS : (0:ℝ) < a + a ^ 2 + a ^ 3 + R := by positivity
  have hM : (0:ℝ) < 1 + 2 * a + 3 * a ^ 2 := by positivity
  have h1R : (0:ℝ) < 1 - R := by linarith
  have h1 : sOf4 R a ^ 3 * (1 - sOf4 R a)
      = (a + a ^ 2 + a ^ 3 + R) ^ 3 * (1 - R) / (1 + a + a ^ 2 + a ^ 3) ^ 4 := by
    unfold sOf4
    field_simp
    ring
  unfold curvC4
  rw [show 9 * sOf4 R a ^ 3 * (1 - sOf4 R a) * (1 + 2 * a + 3 * a ^ 2) ^ 3
      = 9 * (sOf4 R a ^ 3 * (1 - sOf4 R a)) * (1 + 2 * a + 3 * a ^ 2) ^ 3 by ring, h1,
    ← c4N_sOf4 ha]
  field_simp

/-- `d/dα 𝒱₄'(s(α)) = 𝔠₄(s(α), α) s'(α)`. -/
theorem hasDerivAt_alE14 {R a : ℝ} (ha : 0 ≤ a) (hR0 : 0 < R) (hR1 : R < 1) :
    HasDerivAt (alE14 R) (curvC4 (sOf4 R a) a * sDer4 R a) a := by
  have hq := quart4_pos ha
  have hS : (0:ℝ) < a + a ^ 2 + a ^ 3 + R := by positivity
  have hM : (0:ℝ) < 1 + 2 * a + 3 * a ^ 2 := by positivity
  have h1R : (0:ℝ) < 1 - R := by linarith
  have hA : HasDerivAt (fun y : ℝ => R - y ^ 4) (4 * (-1) * a ^ 3) a :=
    hasDerivAt_poly12' R 0 0 0 (-1) 0 0 0 0 0 0 0 0 a (fun y => by ring) (by ring)
  have hX : HasDerivAt (e4X R)
      ((-4 * R ^ 2 - 5 * R) + 2 * (-6 * R ^ 2 - 12 * R) * a + 3 * (-26 * R) * a ^ 2
        + 4 * (-21 * R - 7) * a ^ 3 + 5 * (-13 * R - 11) * a ^ 4 + 6 * (-2 * R - 12) * a ^ 5
        + 7 * (-6) * a ^ 6 + 8 * (-1) * a ^ 7 + 9 * 1 * a ^ 8) a :=
    hasDerivAt_poly12' (-2 * R ^ 2 - R) (-4 * R ^ 2 - 5 * R) (-6 * R ^ 2 - 12 * R) (-26 * R)
      (-21 * R - 7) (-13 * R - 11) (-2 * R - 12) (-6) (-1) 1 0 0 0 a
      (fun y => by unfold e4X; ring) (by ring)
  have hQM : HasDerivAt (fun y : ℝ => 9 * (1 + y + y ^ 2 + y ^ 3) * (1 + 2 * y + 3 * y ^ 2))
      (27 + 2 * 54 * a + 3 * 54 * a ^ 2 + 4 * 45 * a ^ 3 + 5 * 27 * a ^ 4) a :=
    hasDerivAt_poly12' 9 27 54 54 45 27 0 0 0 0 0 0 0 a (fun y => by ring) (by ring)
  have hS2 : HasDerivAt (fun y : ℝ => (y + y ^ 2 + y ^ 3 + R) ^ 2)
      (2 * R + 2 * (2 * R + 1) * a + 3 * (2 * R + 2) * a ^ 2 + 4 * 3 * a ^ 3
        + 5 * 2 * a ^ 4 + 6 * 1 * a ^ 5) a :=
    hasDerivAt_poly12' (R ^ 2) (2 * R) (2 * R + 1) (2 * R + 2) 3 2 1 0 0 0 0 0 0 a
      (fun y => by ring) (by ring)
  have hNum := (hA.const_mul 8).mul hX
  have hDen := hQM.mul hS2
  have hden : (0:ℝ) < 9 * (1 + a + a ^ 2 + a ^ 3) * (1 + 2 * a + 3 * a ^ 2)
      * (a + a ^ 2 + a ^ 3 + R) ^ 2 := by positivity
  unfold alE14
  refine (hNum.div hDen hden.ne').congr_deriv ?_
  simp only [Pi.mul_apply]
  have hkey : (8 * (4 * (-1) * a ^ 3) * e4X R a + 8 * (R - a ^ 4)
        * ((-4 * R ^ 2 - 5 * R) + 2 * (-6 * R ^ 2 - 12 * R) * a + 3 * (-26 * R) * a ^ 2
          + 4 * (-21 * R - 7) * a ^ 3 + 5 * (-13 * R - 11) * a ^ 4 + 6 * (-2 * R - 12) * a ^ 5
          + 7 * (-6) * a ^ 6 + 8 * (-1) * a ^ 7 + 9 * 1 * a ^ 8))
        * (9 * (1 + a + a ^ 2 + a ^ 3) * (1 + 2 * a + 3 * a ^ 2) * (a + a ^ 2 + a ^ 3 + R) ^ 2)
      - 8 * (R - a ^ 4) * e4X R a
        * ((27 + 2 * 54 * a + 3 * 54 * a ^ 2 + 4 * 45 * a ^ 3 + 5 * 27 * a ^ 4)
            * (a + a ^ 2 + a ^ 3 + R) ^ 2
          + 9 * (1 + a + a ^ 2 + a ^ 3) * (1 + 2 * a + 3 * a ^ 2)
            * (2 * R + 2 * (2 * R + 1) * a + 3 * (2 * R + 2) * a ^ 2 + 4 * 3 * a ^ 3
              + 5 * 2 * a ^ 4 + 6 * 1 * a ^ 5))
      = 144 * (a + a ^ 2 + a ^ 3 + R) * c4T R a := by
    unfold e4X c4T; ring
  rw [hkey, curvC4_sOf4 ha hR0 hR1]
  unfold sDer4
  field_simp
  ring

/-- `𝒱₄` vanishes at `α = r`, i.e. at `s = r`. -/
theorem alV4_self (r : ℝ) : alV4 (r ^ 4) r = 0 := by
  unfold alV4
  simp

/-- `𝒱₄'` vanishes at `α = r`, i.e. at `s = r`. -/
theorem alE14_self (r : ℝ) : alE14 (r ^ 4) r = 0 := by
  unfold alE14
  simp

/-- **The `α`-side of `prop:star-strict` for `k = 4`.**  With `R = r⁴`, the variance
contribution `𝒱₄(s(α))` dominates the bridge function `Ψ_{W₄}(s(α))` for `0 ≤ α ≤ r`. -/
theorem psi4_le_alV4 {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {a : ℝ} (ha : 0 ≤ a) (har : a ≤ r) :
    gpsi curvW4 r (sOf4 (r ^ 4) a) ≤ alV4 (r ^ 4) a := by
  have hR0 : (0:ℝ) < r ^ 4 := by positivity
  have hR1 : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  exact gpsi_le_of_curv continuousOn_curvW4 ⟨hr0, hr1⟩ (σ := sOf4 (r ^ 4))
    (σ' := sDer4 (r ^ 4)) (V := alV4 (r ^ 4)) (E := alE14 (r ^ 4))
    (C := fun x => curvC4 (sOf4 (r ^ 4) x) x)
    (fun x hx => ⟨sOf4_pos hx.1 hR0, sOf4_lt_one hx.1 hR1⟩) (sOf4_self hr0.le) (alV4_self r)
    (alE14_self r) (fun x hx => hasDerivAt_sOf4 hx.1) (fun x hx => (sDer4_pos hx.1 hR1).le)
    (fun x hx => hasDerivAt_alV4 hx.1 hR0) (fun x hx => hasDerivAt_alE14 hx.1 hR0 hR1)
    (fun x hx => curvW4_le (sOf4_pos hx.1 hR0) (sOf4_lt_one hx.1 hR1) hx.1
      (le_sOf4 hx.1 (pow_le_pow_left₀ hx.1 hx.2 4))) a ⟨ha, har⟩

end UpperTailPhaseBoundaries.Stars
