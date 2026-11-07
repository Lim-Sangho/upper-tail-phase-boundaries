import UpperTailPhaseBoundaries.Stars.Support.StarGraph

/-!
# The scalar inequalities behind `lem:mutual-information-variance`

With `g(t) = t - log(1+t)` and `σ = s(1-s)`:

* `Stars.entropy_gap_neg` — `g(t) ≥ (4/9)t²` on `(-1,0]`;
* `Stars.entropy_gap_pos` — `g(t) ≥ 8t²/(9(t+2))` on `[0,∞)`;
* `Stars.entropy_gap` — `g(t) ≥ (8/9)σt²` when `σ(t+2) ≤ 1`;
* `Stars.logsum_two` — the two-term log-sum inequality;
* `Stars.klSum_ge` — the resulting pointwise bound for the integrand of `I(Z₁;Z₂|ξ)`.
-/

namespace UpperTailPhaseBoundaries.Stars

open UpperTailPhaseBoundaries

/-- `log(1+t)` has derivative `1/(1+t)`. -/
theorem hasDerivAt_log_one_add {t : ℝ} (ht : (1:ℝ) + t ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + t)) t := by
  have h1 : HasDerivAt (fun y : ℝ => 1 + y) 1 t := by simpa using (hasDerivAt_id t).const_add 1
  simpa [div_eq_mul_inv] using h1.log ht

/-- **`t - log(1+t) ≥ (4/9)t²` on `(-1,0]`.** -/
theorem entropy_gap_neg {t : ℝ} (ht0 : -1 < t) (ht1 : t ≤ 0) :
    4 / 9 * t ^ 2 ≤ t - Real.log (1 + t) := by
  obtain ⟨h, hdef⟩ : ∃ h : ℝ → ℝ, h = fun y => y - Real.log (1 + y) - 4 / 9 * y ^ 2 := ⟨_, rfl⟩
  have hderiv : ∀ y ∈ Set.Ioo (-1:ℝ) 0, HasDerivAt h (y * (1 - 8 * y) / (9 * (1 + y))) y := by
    intro y hy
    have hy1 : (0:ℝ) < 1 + y := by linarith [hy.1]
    have hne : (1:ℝ) + y ≠ 0 := by linarith
    have hsq : HasDerivAt (fun z : ℝ => 4 / 9 * z ^ 2) (4 / 9 * (2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_mul (4 / 9 : ℝ)
    have hd := ((hasDerivAt_id' (x := y)).sub (hasDerivAt_log_one_add hne)).sub hsq
    have key : (1:ℝ) - 1 / (1 + y) - 4 / 9 * (2 * y) = y * (1 - 8 * y) / (9 * (1 + y)) := by
      field_simp
      ring
    rw [hdef, ← key]
    exact hd
  have hcont : ContinuousOn h (Set.Ioc (-1:ℝ) 0) := by
    rw [hdef]
    intro y hy
    have hy1 : (0:ℝ) < 1 + y := by linarith [hy.1]
    have hne : (1:ℝ) + y ≠ 0 := by linarith
    exact ((continuous_id.continuousAt.sub
      (hasDerivAt_log_one_add hne).continuousAt).sub
      (by fun_prop : ContinuousAt (fun z : ℝ => 4 / 9 * z ^ 2) y)).continuousWithinAt
  have hanti : StrictAntiOn h (Set.Ioc (-1:ℝ) 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) hcont ?_
    intro y hy
    rw [interior_Ioc] at hy
    rw [(hderiv y hy).deriv]
    have hy1 : (0:ℝ) < 1 + y := by linarith [hy.1]
    exact div_neg_of_neg_of_pos (by nlinarith [hy.1, hy.2]) (by linarith)
  have h0 : h 0 = 0 := by rw [hdef]; norm_num
  have hkey : 0 ≤ h t := by
    rcases eq_or_lt_of_le ht1 with heq | hlt
    · rw [heq, h0]
    · have := hanti ⟨ht0, ht1⟩ ⟨by norm_num, le_rfl⟩ hlt
      rw [h0] at this
      linarith
  rw [hdef] at hkey
  simp only at hkey
  linarith

/-- **`t - log(1+t) ≥ 8t²/(9(t+2))` for `t ≥ 0`.** -/
theorem entropy_gap_pos {t : ℝ} (ht : 0 ≤ t) :
    8 * t ^ 2 / (9 * (t + 2)) ≤ t - Real.log (1 + t) := by
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ → ℝ,
    F = fun y => y - Real.log (1 + y) - 8 * y ^ 2 / (9 * (y + 2)) := ⟨_, rfl⟩
  have hderiv : ∀ y : ℝ, 0 ≤ y →
      HasDerivAt F (y * (y - 2) ^ 2 / (9 * (1 + y) * (y + 2) ^ 2)) y := by
    intro y hy0
    have hy1 : (0:ℝ) < 1 + y := by linarith
    have hne : (1:ℝ) + y ≠ 0 := by linarith
    have hy2 : (9:ℝ) * (y + 2) ≠ 0 := by positivity
    have hnum : HasDerivAt (fun z : ℝ => 8 * z ^ 2) (8 * (2 * y)) y := by
      simpa using (hasDerivAt_pow 2 y).const_mul (8 : ℝ)
    have hden : HasDerivAt (fun z : ℝ => 9 * (z + 2)) 9 y := by
      simpa using ((hasDerivAt_id y).add_const (2:ℝ)).const_mul (9 : ℝ)
    have hd := ((hasDerivAt_id' (x := y)).sub (hasDerivAt_log_one_add hne)).sub
      (hnum.div hden hy2)
    have key : (1:ℝ) - 1 / (1 + y)
        - (8 * (2 * y) * (9 * (y + 2)) - 8 * y ^ 2 * 9) / (9 * (y + 2)) ^ 2
        = y * (y - 2) ^ 2 / (9 * (1 + y) * (y + 2) ^ 2) := by
      field_simp
      ring
    rw [hFdef, ← key]
    exact hd
  have hcont : ContinuousOn F (Set.Ici (0:ℝ)) := fun y hy =>
    (hderiv y hy).continuousAt.continuousWithinAt
  have hmono : MonotoneOn F (Set.Ici (0:ℝ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici _) hcont ?_ ?_
    · intro y hy
      rw [interior_Ici] at hy
      exact (hderiv y (le_of_lt hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      rw [interior_Ici] at hy
      have hy0 : (0:ℝ) < y := hy
      rw [(hderiv y hy0.le).deriv]
      positivity
  have hF0 : F 0 = 0 := by rw [hFdef]; norm_num
  have hkey := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  rw [hF0, hFdef] at hkey
  simp only at hkey
  linarith

/-- **The scalar bound behind `lem:mutual-information-variance`.** -/
theorem entropy_gap {σ t : ℝ} (hσ1 : σ ≤ 1 / 4) (ht : -1 < t)
    (hbd : σ * (t + 2) ≤ 1) :
    8 / 9 * σ * t ^ 2 ≤ t - Real.log (1 + t) := by
  rcases le_or_gt t 0 with ht0 | ht0
  · have h := entropy_gap_neg ht ht0
    nlinarith [sq_nonneg t, hσ1]
  · have h := entropy_gap_pos ht0.le
    have h2 : 8 / 9 * σ * t ^ 2 ≤ 8 * t ^ 2 / (9 * (t + 2)) := by
      rw [le_div_iff₀ (by positivity : (0:ℝ) < 9 * (t + 2))]
      nlinarith [mul_le_mul_of_nonneg_left hbd (sq_nonneg t)]
    linarith

/-! ### The log-sum inequality -/

/-- `x - y ≤ x log(x/y)` for `x ≥ 0`, `y > 0`. -/
theorem sub_le_mul_log_div {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    x - y ≤ x * Real.log (x / y) := by
  rcases hx.lt_or_eq with hx | hx
  · have hl := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < x / y by positivity)
    rw [inv_div] at hl
    have he : x * (1 - y / x) = x - y := by field_simp
    calc x - y = x * (1 - y / x) := he.symm
      _ ≤ x * Real.log (x / y) := mul_le_mul_of_nonneg_left hl hx.le
  · rw [← hx]
    simp
    linarith

/-- **Gibbs' inequality** for two-point distributions. -/
theorem gibbs_two {w p : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hp0 : 0 < p) (hp1 : p < 1) :
    0 ≤ w * Real.log (w / p) + (1 - w) * Real.log ((1 - w) / (1 - p)) := by
  have h1 := sub_le_mul_log_div hw0 hp0
  have h2 := sub_le_mul_log_div (show (0:ℝ) ≤ 1 - w by linarith) (show (0:ℝ) < 1 - p by linarith)
  linarith

/-- `x log(x/(π/Z)) = x log(x/π) + x log Z`. -/
theorem mul_log_div_div {x π Z : ℝ} (hx : 0 ≤ x) (hπ : 0 < π) (hZ : 0 < Z) :
    x * Real.log (x / (π / Z)) = x * Real.log (x / π) + x * Real.log Z := by
  rcases hx.lt_or_eq with hx | hx
  · rw [div_div_eq_mul_div, Real.log_div (by positivity) hπ.ne',
      Real.log_mul hx.ne' hZ.ne', Real.log_div hx.ne' hπ.ne']
    ring
  · rw [← hx]; ring

/-- **The two-term log-sum inequality.** -/
theorem logsum_two {w π₁ π₀ : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (h1 : 0 < π₁) (h0 : 0 < π₀) :
    -Real.log (π₁ + π₀) ≤ w * Real.log (w / π₁) + (1 - w) * Real.log ((1 - w) / π₀) := by
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = π₁ + π₀ := ⟨_, rfl⟩
  have hZ : 0 < Z := by rw [hZdef]; linarith
  have hp0 : 0 < π₁ / Z := by positivity
  have hp1 : π₁ / Z < 1 := by rw [div_lt_one hZ, hZdef]; linarith
  have h1mp : 1 - π₁ / Z = π₀ / Z := by rw [hZdef]; field_simp; ring
  have hg := gibbs_two hw0 hw1 hp0 hp1
  rw [h1mp] at hg
  rw [mul_log_div_div hw0 h1 hZ, mul_log_div_div (by linarith : (0:ℝ) ≤ 1 - w) h0 hZ] at hg
  rw [← hZdef]
  linarith

/-! ### The pointwise bound for the conditional mutual information -/

/-- **The pointwise bound.**  The integrand of `I(Z₁;Z₂|ξ)` dominates `-log(π₀+π₁)`. -/
theorem klPair_ge {s w d1 d2 : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hd10 : 0 ≤ d1) (hd11 : d1 ≤ 1) (hd20 : 0 ≤ d2) (hd21 : d2 ≤ 1)
    (hpos1 : 0 < w → 0 < d1) (hpos2 : 0 < w → 0 < d2)
    (hneg1 : w < 1 → d1 < 1) (hneg2 : w < 1 → d2 < 1) :
    -Real.log (d1 * d2 / s + (1 - d1) * (1 - d2) / (1 - s))
      ≤ w * Real.log (w * s / (d1 * d2))
        + (1 - w) * Real.log ((1 - w) * (1 - s) / ((1 - d1) * (1 - d2))) := by
  have h1s : (0:ℝ) < 1 - s := by linarith
  by_cases hA : d1 = 0
  · have hw : w = 0 := by
      by_contra hne
      have := hpos1 (lt_of_le_of_ne hw0 (Ne.symm hne))
      rw [hA] at this
      exact lt_irrefl 0 this
    have hd2 : d2 < 1 := hneg2 (by rw [hw]; norm_num)
    have h1d2 : (0:ℝ) < 1 - d2 := by linarith
    subst hA
    subst hw
    have hL : (0:ℝ) * d2 / s + (1 - 0) * (1 - d2) / (1 - s) = (1 - d2) / (1 - s) := by ring
    have hR : (1 - (0:ℝ)) * Real.log ((1 - 0) * (1 - s) / ((1 - 0) * (1 - d2)))
        = Real.log ((1 - s) / (1 - d2)) := by norm_num
    rw [hL, hR, zero_mul, zero_add,
      show Real.log ((1 - s) / (1 - d2)) = -Real.log ((1 - d2) / (1 - s)) by
        rw [← Real.log_inv, inv_div]]
  by_cases hB : d2 = 0
  · have hw : w = 0 := by
      by_contra hne
      have := hpos2 (lt_of_le_of_ne hw0 (Ne.symm hne))
      rw [hB] at this
      exact lt_irrefl 0 this
    have hd1 : d1 < 1 := hneg1 (by rw [hw]; norm_num)
    have h1d1 : (0:ℝ) < 1 - d1 := by linarith
    subst hB
    subst hw
    have hL : d1 * (0:ℝ) / s + (1 - d1) * (1 - 0) / (1 - s) = (1 - d1) / (1 - s) := by ring
    have hR : (1 - (0:ℝ)) * Real.log ((1 - 0) * (1 - s) / ((1 - d1) * (1 - 0)))
        = Real.log ((1 - s) / (1 - d1)) := by norm_num
    rw [hL, hR, zero_mul, zero_add,
      show Real.log ((1 - s) / (1 - d1)) = -Real.log ((1 - d1) / (1 - s)) by
        rw [← Real.log_inv, inv_div]]
  have hd1pos : 0 < d1 := lt_of_le_of_ne hd10 (Ne.symm hA)
  have hd2pos : 0 < d2 := lt_of_le_of_ne hd20 (Ne.symm hB)
  by_cases hC : d1 = 1
  · have hw : w = 1 := by
      by_contra hne
      have := hneg1 (lt_of_le_of_ne hw1 hne)
      rw [hC] at this
      exact lt_irrefl 1 this
    subst hC
    subst hw
    have hL : (1:ℝ) * d2 / s + (1 - 1) * (1 - d2) / (1 - s) = d2 / s := by ring
    have hR : (1:ℝ) * Real.log (1 * s / (1 * d2)) = Real.log (s / d2) := by norm_num
    rw [hL, hR, sub_self, zero_mul, add_zero,
      show Real.log (s / d2) = -Real.log (d2 / s) by rw [← Real.log_inv, inv_div]]
  by_cases hD : d2 = 1
  · have hw : w = 1 := by
      by_contra hne
      have := hneg2 (lt_of_le_of_ne hw1 hne)
      rw [hD] at this
      exact lt_irrefl 1 this
    subst hD
    subst hw
    have hL : d1 * (1:ℝ) / s + (1 - d1) * (1 - 1) / (1 - s) = d1 / s := by ring
    have hR : (1:ℝ) * Real.log (1 * s / (d1 * 1)) = Real.log (s / d1) := by norm_num
    rw [hL, hR, sub_self, zero_mul, add_zero,
      show Real.log (s / d1) = -Real.log (d1 / s) by rw [← Real.log_inv, inv_div]]
  -- the generic case
  have hd1lt : d1 < 1 := lt_of_le_of_ne hd11 hC
  have hd2lt : d2 < 1 := lt_of_le_of_ne hd21 hD
  have e1 : w / (d1 * d2 / s) = w * s / (d1 * d2) := div_div_eq_mul_div _ _ _
  have e2 : (1 - w) / ((1 - d1) * (1 - d2) / (1 - s))
      = (1 - w) * (1 - s) / ((1 - d1) * (1 - d2)) := div_div_eq_mul_div _ _ _
  rw [← e1, ← e2]
  have h1d1 : (0:ℝ) < 1 - d1 := by linarith
  have h1d2 : (0:ℝ) < 1 - d2 := by linarith
  exact logsum_two hw0 hw1 (by positivity) (by positivity)

/-- `(d₁-s)(d₂-s) + 2s(1-s) ≤ 1` for `d₁, d₂, s ∈ [0,1]`. -/
theorem cross_bound {s d1 d2 : ℝ} (hd10 : 0 ≤ d1) (hd11 : d1 ≤ 1)
    (hd20 : 0 ≤ d2) (hd21 : d2 ≤ 1) :
    (d1 - s) * (d2 - s) + 2 * (s * (1 - s)) ≤ 1 := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hd11) (sub_nonneg.mpr hd21),
    mul_nonneg hd10 hd20, mul_nonneg (sub_nonneg.mpr hd11) hd20,
    mul_nonneg hd10 (sub_nonneg.mpr hd21),
    sq_nonneg (s - 1), sq_nonneg s]

/-- **The full pointwise bound of `lem:mutual-information-variance`.** -/
theorem klSum_ge {s w d1 d2 : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hd10 : 0 ≤ d1) (hd11 : d1 ≤ 1) (hd20 : 0 ≤ d2) (hd21 : d2 ≤ 1)
    (hpos1 : 0 < w → 0 < d1) (hpos2 : 0 < w → 0 < d2)
    (hneg1 : w < 1 → d1 < 1) (hneg2 : w < 1 → d2 < 1) :
    8 / 9 * (s * (1 - s)) * ((d1 - s) * (d2 - s) / (s * (1 - s))) ^ 2
        - (d1 - s) * (d2 - s) / (s * (1 - s))
      ≤ w * Real.log (w * s / (d1 * d2))
        + (1 - w) * Real.log ((1 - w) * (1 - s) / ((1 - d1) * (1 - d2))) := by
  have h1s : (0:ℝ) < 1 - s := by linarith
  obtain ⟨σ, hσdef⟩ : ∃ σ : ℝ, σ = s * (1 - s) := ⟨_, rfl⟩
  have hσ0 : 0 < σ := by rw [hσdef]; positivity
  have hσ1 : σ ≤ 1 / 4 := by rw [hσdef]; nlinarith [sq_nonneg (s - 1 / 2)]
  obtain ⟨t, htdef⟩ : ∃ t : ℝ, t = (d1 - s) * (d2 - s) / σ := ⟨_, rfl⟩
  have hσt : σ * t = (d1 - s) * (d2 - s) := by rw [htdef]; field_simp
  -- `π₁ + π₀ = 1 + t`
  have hZ : d1 * d2 / s + (1 - d1) * (1 - d2) / (1 - s) = 1 + t := by
    rw [htdef, hσdef]
    field_simp
    ring
  -- positivity of `π₁ + π₀`
  have hZpos : 0 < d1 * d2 / s + (1 - d1) * (1 - d2) / (1 - s) := by
    rcases lt_or_ge w 1 with hlt | hge
    · have ha := hneg1 hlt
      have hb := hneg2 hlt
      have h1 : (0:ℝ) < (1 - d1) * (1 - d2) / (1 - s) := by
        have : (0:ℝ) < 1 - d1 := by linarith
        have : (0:ℝ) < 1 - d2 := by linarith
        positivity
      have h2 : (0:ℝ) ≤ d1 * d2 / s := by positivity
      linarith
    · have hwpos : 0 < w := by linarith
      have ha := hpos1 hwpos
      have hb := hpos2 hwpos
      have h1 : (0:ℝ) < d1 * d2 / s := by positivity
      have h2 : (0:ℝ) ≤ (1 - d1) * (1 - d2) / (1 - s) := by
        have : (0:ℝ) ≤ 1 - d1 := by linarith
        have : (0:ℝ) ≤ 1 - d2 := by linarith
        positivity
      linarith
  have ht1 : -1 < t := by rw [hZ] at hZpos; linarith
  have hbd : σ * (t + 2) ≤ 1 := by
    have := cross_bound (s := s) hd10 hd11 hd20 hd21
    rw [← hσdef] at this
    nlinarith [hσt]
  have hgap := entropy_gap hσ1 ht1 hbd
  have hklp := klPair_ge hs0 hs1 hw0 hw1 hd10 hd11 hd20 hd21 hpos1 hpos2 hneg1 hneg2
  rw [hZ] at hklp
  rw [← hσdef, ← htdef]
  linarith


open MeasureTheory

/-- **`lem:mutual-information-variance`, pointwise form.** -/
theorem integrand_ge {s w d1 d2 : ℝ} (hs0 : 0 < s) (hs1 : s < 1) (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hd1 : d1 ∈ Set.Icc (0:ℝ) 1) (hd2 : d2 ∈ Set.Icc (0:ℝ) 1)
    (hpos : 0 < w → 0 < d1 ∧ 0 < d2) (hneg : w < 1 → d1 < 1 ∧ d2 < 1) :
    8 / 9 * (s * (1 - s)) * ((d1 - s) * (d2 - s) / (s * (1 - s))) ^ 2
        - (d1 - s) * (d2 - s) / (s * (1 - s))
      ≤ w * Real.log (w * s / (d1 * d2))
        + (1 - w) * Real.log ((1 - w) * (1 - s) / ((1 - d1) * (1 - d2))) :=
  klSum_ge hs0 hs1 hw0 hw1 hd1.1 hd1.2 hd2.1 hd2.2 (fun h => (hpos h).1) (fun h => (hpos h).2)
    (fun h => (hneg h).1) (fun h => (hneg h).2)

end UpperTailPhaseBoundaries.Stars
