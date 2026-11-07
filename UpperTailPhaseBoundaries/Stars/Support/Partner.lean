import UpperTailPhaseBoundaries.Paths.Main

/-!
# The partner density `q_{k,r}` (`sec:stars`)

The function `φ_n(x) = x^{n+1}(1-x)` (with `k = n+2`) is unimodal on `[0,1]` with maximum at
`ρ_n = (n+1)/(n+2) = r_k`.  For `r ∈ (0,1)`, `r ≠ ρ_n`, the level set `{φ_n = φ_n(r)}` in
`(0,1)` consists of `r` and one further point, the partner `q_{k,r}` of `eq:star-partner`.

This file also proves the key analytic inequality behind `lem:star-polynomial-bound`,

`k(k-1) a^{k-1}(1-a) log(b/a) < b^{k-1} - a^{k-1}`  for `0 < a < b < 1` on a level set,

which is `k(k-1) λ_{k,r} r^{k-1}(1-r) < 1` in the notation of the paper.
-/

namespace UpperTailPhaseBoundaries.Stars

open UpperTailPhaseBoundaries


/-- `φ_n(x) = x^{n+1}(1-x)`, the function of `eq:star-partner` for `k = n+2`. -/
noncomputable def phiFun (n : ℕ) (x : ℝ) : ℝ := x ^ (n + 1) * (1 - x)

/-- `ρ_n = (n+1)/(n+2) = r_k` for `k = n+2`, the maximizer of `φ_n`. -/
noncomputable def rho (n : ℕ) : ℝ := ((n : ℝ) + 1) / ((n : ℝ) + 2)

theorem rho_pos (n : ℕ) : 0 < rho n := by unfold rho; positivity

theorem rho_lt_one (n : ℕ) : rho n < 1 := by
  unfold rho
  rw [div_lt_one (by positivity)]
  linarith

theorem continuous_phiFun (n : ℕ) : Continuous (phiFun n) := by
  unfold phiFun; fun_prop

theorem hasDerivAt_phiFun (n : ℕ) (x : ℝ) :
    HasDerivAt (phiFun n) (x ^ n * (((n : ℝ) + 1) - ((n : ℝ) + 2) * x)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ (n + 1)) (((n : ℝ) + 1) * x ^ n) x := by
    simpa using (hasDerivAt_pow (n + 1) x)
  have h2 : HasDerivAt (fun y : ℝ => 1 - y) (-1) x := by
    simpa using (hasDerivAt_id x).const_sub (1:ℝ)
  have key : x ^ n * (((n : ℝ) + 1) - ((n : ℝ) + 2) * x)
      = ((n : ℝ) + 1) * x ^ n * (1 - x) + x ^ (n + 1) * (-1) := by ring
  rw [key]
  exact h1.mul h2

theorem strictMonoOn_phiFun (n : ℕ) : StrictMonoOn (phiFun n) (Set.Icc 0 (rho n)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (continuous_phiFun n).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_phiFun n x).deriv]
  have hx0 : 0 < x := hx.1
  have hx2 : x < rho n := hx.2
  have : ((n : ℝ) + 1) - ((n : ℝ) + 2) * x > 0 := by
    unfold rho at hx2
    rw [lt_div_iff₀ (by positivity)] at hx2
    linarith
  positivity

theorem strictAntiOn_phiFun (n : ℕ) : StrictAntiOn (phiFun n) (Set.Icc (rho n) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuous_phiFun n).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_phiFun n x).deriv]
  have hx0 : 0 < x := (rho_pos n).trans hx.1
  have hlin : ((n : ℝ) + 1) - ((n : ℝ) + 2) * x < 0 := by
    have hx1 := hx.1
    unfold rho at hx1
    rw [div_lt_iff₀ (by positivity)] at hx1
    linarith
  have hpow : (0:ℝ) < x ^ n := by positivity
  nlinarith

theorem phiFun_zero (n : ℕ) : phiFun n 0 = 0 := by unfold phiFun; simp

theorem phiFun_one (n : ℕ) : phiFun n 1 = 0 := by unfold phiFun; simp

theorem phiFun_pos {n : ℕ} {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < phiFun n x := by
  unfold phiFun; positivity

/-- `φ_n` is maximized on `[0,1]` at `ρ_n`, strictly. -/
theorem phiFun_lt_rho {n : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hne : x ≠ rho n) :
    phiFun n x < phiFun n (rho n) := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact strictMonoOn_phiFun n ⟨hx0, h.le⟩ ⟨(rho_pos n).le, le_rfl⟩ h
  · exact strictAntiOn_phiFun n ⟨le_rfl, (rho_lt_one n).le⟩ ⟨h.le, hx1⟩ h

theorem phiFun_le_rho {n : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    phiFun n x ≤ phiFun n (rho n) := by
  by_cases h : x = rho n
  · rw [h]
  · exact (phiFun_lt_rho hx0 hx1 h).le

/-- A point of `[0,1]` at the same level as `r < ρ_n` and different from `r` lies above `ρ_n`. -/
theorem gt_rho_of_level {n : ℕ} {r q : ℝ} (hr0 : 0 ≤ r) (hrρ : r < rho n) (hq0 : 0 ≤ q)
    (hlev : phiFun n q = phiFun n r) (hqr : q ≠ r) : rho n < q := by
  by_contra hcon
  push Not at hcon
  exact hqr (strictMonoOn_phiFun n |>.injOn ⟨hq0, hcon⟩ ⟨hr0, hrρ.le⟩ hlev)

theorem lt_rho_of_level {n : ℕ} {r q : ℝ} (hr1 : r ≤ 1) (hρr : rho n < r)
    (hq1 : q ≤ 1) (hlev : phiFun n q = phiFun n r) (hqr : q ≠ r) : q < rho n := by
  by_contra hcon
  push Not at hcon
  exact hqr (strictAntiOn_phiFun n |>.injOn ⟨hcon, hq1⟩ ⟨hρr.le, hr1⟩ hlev)

/-- **`eq:star-partner`.**  For `r ∈ (0,1)` with `r ≠ ρ_n` there is a unique
`q ∈ (0,1) ∖ {r}` with `φ_n(q) = φ_n(r)`. -/
theorem exists_unique_partner {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hrρ : r ≠ rho n) :
    ∃! q : ℝ, q ∈ Set.Ioo (0:ℝ) 1 ∧ q ≠ r ∧ phiFun n q = phiFun n r := by
  have hφr : 0 < phiFun n r := phiFun_pos hr0 hr1
  rcases lt_or_gt_of_ne hrρ with hlt | hgt
  · -- `r < ρ_n`: the partner lies in `(ρ_n, 1)`
    have hmax : phiFun n r < phiFun n (rho n) :=
      strictMonoOn_phiFun n ⟨hr0.le, hlt.le⟩ ⟨(rho_pos n).le, le_rfl⟩ hlt
    have hmem : phiFun n r ∈ Set.Icc (phiFun n 1) (phiFun n (rho n)) := by
      rw [phiFun_one]; exact ⟨hφr.le, hmax.le⟩
    obtain ⟨q, hq, hqval⟩ := intermediate_value_Icc' (rho_lt_one n).le (continuous_phiFun n).continuousOn hmem
    have hqρ : rho n < q := by
      rcases lt_or_eq_of_le hq.1 with h | h
      · exact h
      · exact absurd (h ▸ hqval) hmax.ne'
    have hq1 : q < 1 := by
      rcases lt_or_eq_of_le hq.2 with h | h
      · exact h
      · rw [h, phiFun_one] at hqval; exact absurd hqval.symm hφr.ne'
    refine ⟨q, ⟨⟨(rho_pos n).trans hqρ, hq1⟩, by linarith, hqval⟩, ?_⟩
    rintro y ⟨⟨hy0, hy1⟩, hyr, hyval⟩
    have hyρ : rho n < y := gt_rho_of_level hr0.le hlt hy0.le hyval hyr
    exact strictAntiOn_phiFun n |>.injOn ⟨hyρ.le, hy1.le⟩ ⟨hqρ.le, hq1.le⟩ (hyval.trans hqval.symm)
  · -- `r > ρ_n`: the partner lies in `(0, ρ_n)`
    have hmax : phiFun n r < phiFun n (rho n) :=
      strictAntiOn_phiFun n ⟨le_rfl, (rho_lt_one n).le⟩ ⟨hgt.le, hr1.le⟩ hgt
    have hmem : phiFun n r ∈ Set.Icc (phiFun n 0) (phiFun n (rho n)) := by
      rw [phiFun_zero]; exact ⟨hφr.le, hmax.le⟩
    obtain ⟨q, hq, hqval⟩ := intermediate_value_Icc (rho_pos n).le (continuous_phiFun n).continuousOn hmem
    have hqρ : q < rho n := by
      rcases lt_or_eq_of_le hq.2 with h | h
      · exact h
      · exact absurd (h ▸ hqval) hmax.ne'
    have hq0 : 0 < q := by
      rcases lt_or_eq_of_le hq.1 with h | h
      · exact h
      · rw [← h, phiFun_zero] at hqval; exact absurd hqval.symm hφr.ne'
    refine ⟨q, ⟨⟨hq0, hqρ.trans (rho_lt_one n)⟩, by linarith, hqval⟩, ?_⟩
    rintro y ⟨⟨hy0, hy1⟩, hyr, hyval⟩
    have hyρ : y < rho n := lt_rho_of_level hr1.le hgt hy1.le hyval hyr
    exact strictMonoOn_phiFun n |>.injOn ⟨hy0.le, hyρ.le⟩ ⟨hq0.le, hqρ.le⟩ (hyval.trans hqval.symm)

/-- `m sinh w ≤ sinh (m w)` for `w ≥ 0`. -/
theorem nat_mul_sinh_le {w : ℝ} (hw : 0 ≤ w) (m : ℕ) :
    (m : ℝ) * Real.sinh w ≤ Real.sinh (m * w) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsw : 0 ≤ Real.sinh w := Real.sinh_nonneg_iff.mpr hw
    have hsmw : 0 ≤ Real.sinh (m * w) := Real.sinh_nonneg_iff.mpr (by positivity)
    have hc1 : (1:ℝ) ≤ Real.cosh w := Real.one_le_cosh w
    have hc2 : (1:ℝ) ≤ Real.cosh (m * w) := Real.one_le_cosh _
    have : ((m : ℝ) + 1) * w = m * w + w := by ring
    rw [Nat.cast_succ, this, Real.sinh_add]
    nlinarith

/-- The key inequality `k(k-1) w sinh w < sinh((k-1)w) sinh(kw)` for `w > 0`, `k ≥ 2`. -/
theorem sinh_key {n : ℕ} {w : ℝ} (hw : 0 < w) :
    ((n:ℝ) + 2) * ((n:ℝ) + 1) * w * Real.sinh w
      < Real.sinh (((n:ℝ) + 1) * w) * Real.sinh (((n:ℝ) + 2) * w) := by
  have h1 : ((n:ℝ) + 1) * Real.sinh w ≤ Real.sinh (((n:ℝ) + 1) * w) := by
    have := nat_mul_sinh_le hw.le (n + 1)
    push_cast at this
    exact this
  have h2 : ((n:ℝ) + 2) * Real.sinh w ≤ Real.sinh (((n:ℝ) + 2) * w) := by
    have := nat_mul_sinh_le hw.le (n + 2)
    push_cast at this
    exact this
  have hsw : 0 < Real.sinh w := Real.sinh_pos_iff.mpr hw
  have hws : w < Real.sinh w := Real.self_lt_sinh_iff.mpr hw
  have hn1 : (0:ℝ) < (n:ℝ) + 1 := by positivity
  have hn2 : (0:ℝ) < (n:ℝ) + 2 := by positivity
  have hstep1 : ((n:ℝ) + 2) * ((n:ℝ) + 1) * w * Real.sinh w
      < ((n:ℝ) + 2) * ((n:ℝ) + 1) * Real.sinh w * Real.sinh w := by
    have := mul_lt_mul_of_pos_left hws
      (show (0:ℝ) < ((n:ℝ) + 2) * ((n:ℝ) + 1) * Real.sinh w by positivity)
    nlinarith [this]
  have hstep2 : (((n:ℝ) + 1) * Real.sinh w) * (((n:ℝ) + 2) * Real.sinh w)
      ≤ Real.sinh (((n:ℝ) + 1) * w) * Real.sinh (((n:ℝ) + 2) * w) :=
    mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  nlinarith [hstep1, hstep2]

/-- **The key bound** `k(k-1) λ_{k,r} r^{k-1}(1-r) < 1` in the form
`k(k-1) a^{k-1}(1-a) log(b/a) < b^{k-1} - a^{k-1}`, for `0 < a < b < 1` with
`a^{k-1}(1-a) = b^{k-1}(1-b)` and `k = n + 2`. -/
theorem lambda_bound {n : ℕ} {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1)
    (hrel : a ^ (n + 1) * (1 - a) = b ^ (n + 1) * (1 - b)) :
    ((n:ℝ) + 2) * ((n:ℝ) + 1) * (a ^ (n + 1) * (1 - a)) * Real.log (b / a)
      < b ^ (n + 1) - a ^ (n + 1) := by
  have hb0 : 0 < b := ha0.trans hab
  have hba : 1 < b / a := (one_lt_div ha0).mpr hab
  obtain ⟨w, hwdef⟩ : ∃ w, w = Real.log (b / a) / 2 := ⟨_, rfl⟩
  have hw : 0 < w := by rw [hwdef]; exact half_pos (Real.log_pos hba)
  have hlog : Real.log (b / a) = 2 * w := by rw [hwdef]; ring
  obtain ⟨u, hudef⟩ : ∃ u, u = Real.exp w := ⟨_, rfl⟩
  have hu0 : 0 < u := by rw [hudef]; exact Real.exp_pos _
  have hu1 : 1 < u := by rw [hudef]; exact Real.one_lt_exp_iff.mpr hw
  have hu2 : u ^ 2 = b / a := by
    rw [hudef, sq, ← Real.exp_add, show w + w = Real.log (b / a) by rw [hwdef]; ring,
      Real.exp_log (by positivity)]
  have hba' : b = a * u ^ 2 := by rw [hu2]; field_simp
  -- `sinh (m w) = (u^m u^m - 1)/(2 u^m)`
  have hsinh : ∀ m : ℕ, Real.sinh ((m : ℝ) * w) = (u ^ m * u ^ m - 1) / (2 * u ^ m) := by
    intro m
    have h1 : Real.exp ((m : ℝ) * w) = u ^ m := by rw [hudef]; exact Real.exp_nat_mul w m
    have h2 : (0:ℝ) < u ^ m := by positivity
    rw [Real.sinh_eq, Real.exp_neg, h1]
    field_simp
  obtain ⟨A, hAdef⟩ : ∃ A, A = u ^ (n + 1) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = u ^ (n + 2) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hAdef]; positivity
  have hB0 : 0 < B := by rw [hBdef]; positivity
  have hBA : B = A * u := by rw [hAdef, hBdef]; ring
  have hA1 : 1 < A := by rw [hAdef]; exact one_lt_pow₀ hu1 (by omega)
  have hB1 : 1 < B := by rw [hBdef]; exact one_lt_pow₀ hu1 (by omega)
  -- the sinh inequality, rewritten in terms of `u`, `A`, `B`
  have hkey := sinh_key (n := n) hw
  have e1 : Real.sinh (((n:ℝ) + 1) * w) = (A * A - 1) / (2 * A) := by
    rw [hAdef, ← hsinh (n + 1)]; push_cast; ring_nf
  have e2 : Real.sinh (((n:ℝ) + 2) * w) = (B * B - 1) / (2 * B) := by
    rw [hBdef, ← hsinh (n + 2)]; push_cast; ring_nf
  have e0 : Real.sinh w = (u * u - 1) / (2 * u) := by
    have := hsinh 1
    simpa using this
  rw [e0, e1, e2] at hkey
  -- clear denominators
  have hmain : 2 * (((n:ℝ) + 2) * ((n:ℝ) + 1)) * w * (B * B - A * A)
      < (A * A - 1) * (B * B - 1) := by
    have hL : ((n:ℝ) + 2) * ((n:ℝ) + 1) * w * ((u * u - 1) / (2 * u)) * (4 * A * B * u)
        = u * (2 * (((n:ℝ) + 2) * ((n:ℝ) + 1)) * w * (B * B - A * A)) := by
      rw [hBA]; field_simp; ring
    have hR : (A * A - 1) / (2 * A) * ((B * B - 1) / (2 * B)) * (4 * A * B * u)
        = u * ((A * A - 1) * (B * B - 1)) := by
      field_simp; ring
    have h5 := mul_lt_mul_of_pos_right hkey (show (0:ℝ) < 4 * A * B * u by positivity)
    rw [hL, hR] at h5
    exact lt_of_mul_lt_mul_left h5 hu0.le
  -- translate back to `a` and `b`
  have hbpow : b ^ (n + 1) = a ^ (n + 1) * (A * A) := by
    rw [hba', hAdef, mul_pow]
    ring
  have hane : (0:ℝ) < a ^ (n + 1) := by positivity
  have ha_eq : a * (B * B - 1) = A * A - 1 := by
    have h : a ^ (n + 1) * (1 - a) = a ^ (n + 1) * (A * A * (1 - a * u ^ 2)) := by
      rw [hrel, hbpow, hba']; ring
    have h' : 1 - a = A * A * (1 - a * u ^ 2) := mul_left_cancel₀ hane.ne' h
    have hB2 : B * B = A * A * (u * u) := by rw [hBA]; ring
    rw [hB2]
    linear_combination h'
  have h1ma : (1 - a) * (B * B - 1) = B * B - A * A := by linear_combination -ha_eq
  have hBB1 : (0:ℝ) < B * B - 1 := by nlinarith [hB1]
  rw [hlog, hbpow]
  have hrw : ((n:ℝ) + 2) * ((n:ℝ) + 1) * (a ^ (n + 1) * (1 - a)) * (2 * w)
      = a ^ (n + 1) * (2 * (((n:ℝ) + 2) * ((n:ℝ) + 1)) * w * (1 - a)) := by ring
  rw [hrw]
  have hgoal : 2 * (((n:ℝ) + 2) * ((n:ℝ) + 1)) * w * (1 - a) < A * A - 1 := by
    refine lt_of_mul_lt_mul_right ?_ hBB1.le
    calc 2 * (((n:ℝ) + 2) * ((n:ℝ) + 1)) * w * (1 - a) * (B * B - 1)
        = 2 * (((n:ℝ) + 2) * ((n:ℝ) + 1)) * w * ((1 - a) * (B * B - 1)) := by ring
      _ = 2 * (((n:ℝ) + 2) * ((n:ℝ) + 1)) * w * (B * B - A * A) := by rw [h1ma]
      _ < (A * A - 1) * (B * B - 1) := hmain
  calc a ^ (n + 1) * (2 * (((n:ℝ) + 2) * ((n:ℝ) + 1)) * w * (1 - a))
      < a ^ (n + 1) * (A * A - 1) := by exact mul_lt_mul_of_pos_left hgoal hane
    _ = a ^ (n + 1) * (A * A) - a ^ (n + 1) := by ring

end UpperTailPhaseBoundaries.Stars
