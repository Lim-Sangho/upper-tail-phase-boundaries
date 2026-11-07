import UpperTailPhaseBoundaries.Preliminaries.AnalyticInequalities

/-!
# The quadratic lower bound for the binary relative entropy (`lem:entropy-quadratic`)

For `r ∈ (0,1)` put `c_r = ℓ(r)/(2r-1)` (read as `2` when `r = 1/2`).  Then
`J_r(u) ≥ c_r (u - r)²` on `[0,1]`, with equality exactly at `u ∈ {r, 1-r}`.  When `r = 1/2` the
value `2` is the infimum of `J_r(u)/(u-r)²` but is not attained.

## Outline of the proof

Write `g = entIntegrand` and `ℓ = logOdds`.  With `Θ_c(u) = g(u) - (c/4)(2u-1)²` one has the
algebraic identity (`Jp_sub_quad`)

`J_r(u) - c_r (u-r)² = Θ_{c_r}(u) - Θ_{c_r}(r)`,

which uses only `Jp_eq_entIntegrand_sub` and `c_r (2r-1) = ℓ(r)`.  The function `Θ_c` is symmetric
about `1/2`, and its derivative `Θ_c'(u) = ℓ(u) - c(2u-1)` is *convex* on `[1/2,1)` and vanishes at
`u = 1/2` and at `u = r`.  Hence `Θ_c'` is negative on `(1/2, r)` and positive on `(r, 1)`, so
`Θ_{c_r}` attains its minimum over `[0,1]` exactly at `r` and at `1-r`.
-/

namespace UpperTailPhaseBoundaries.Paths

open UpperTailPhaseBoundaries MeasureTheory

/-! ### Step 0: `J_r` as an increment of the entropy integrand -/

/-- `J_r(u) = g(u) - g(r) - ℓ(r)(u-r)`, where `g = entIntegrand`. -/
theorem Jp_eq_entIntegrand_sub {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Jp r u = entIntegrand u - entIntegrand r - logOdds r * (u - r) := by
  have h1r : (0:ℝ) < 1 - r := by linarith
  have hlog : logOdds r = Real.log r - Real.log (1 - r) := by
    unfold logOdds
    exact Real.log_div (ne_of_gt hr0) (ne_of_gt h1r)
  rw [Jp_eq_entIntegrand hr0 hr1 hu.1 hu.2, hlog]
  unfold entIntegrand
  ring

/-- **`c_r = ℓ(r)/(2r-1)`**, read as `2` when `r = 1/2`. -/
noncomputable def quadCoeff (r : ℝ) : ℝ := if r = 1 / 2 then 2 else logOdds r / (2 * r - 1)

/-! ### Elementary properties of the log-odds and of `quadCoeff` -/

/-- The log-odds vanish at `1/2`. -/
private theorem logOdds_half : logOdds (1 / 2 : ℝ) = 0 := by
  unfold logOdds
  norm_num

/-- `ℓ(1-r) = -ℓ(r)`. -/
private theorem logOdds_one_sub (r : ℝ) : logOdds (1 - r) = -logOdds r := by
  unfold logOdds
  rw [show (1:ℝ) - (1 - r) = r by ring, ← Real.log_inv, inv_div]

/-- `ℓ(r) > 0` for `r > 1/2`. -/
private theorem logOdds_pos {r : ℝ} (hr : 1 / 2 < r) (hr1 : r < 1) : 0 < logOdds r := by
  have h1r : (0:ℝ) < 1 - r := by linarith
  unfold logOdds
  apply Real.log_pos
  rw [lt_div_iff₀ h1r]
  linarith

/-- `ℓ(r) < 0` for `0 < r < 1/2`. -/
private theorem logOdds_neg {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) : logOdds r < 0 := by
  have h1r : (0:ℝ) < 1 - r := by linarith
  unfold logOdds
  apply Real.log_neg (div_pos hr0 h1r)
  rw [div_lt_one h1r]
  linarith

/-- `quadCoeff (1/2) = 2`. -/
private theorem quadCoeff_half : quadCoeff (1 / 2 : ℝ) = 2 := by
  unfold quadCoeff
  rw [if_pos rfl]

/-- The defining relation `c_r (2r-1) = ℓ(r)`, valid also at `r = 1/2`. -/
private theorem quadCoeff_mul_two_sub_one (r : ℝ) : quadCoeff r * (2 * r - 1) = logOdds r := by
  unfold quadCoeff
  split_ifs with h
  · subst h
    rw [logOdds_half]
    ring
  · have hne : 2 * r - 1 ≠ 0 := by
      intro hz
      exact h (by linarith)
    field_simp

/-- `c_r` is invariant under `r ↦ 1-r`. -/
private theorem quadCoeff_one_sub {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    quadCoeff (1 - r) = quadCoeff r := by
  by_cases h : r = 1 / 2
  · subst h
    norm_num
  · have h' : (1:ℝ) - r ≠ 1 / 2 := fun hc => h (by linarith)
    unfold quadCoeff
    rw [if_neg h', if_neg h, logOdds_one_sub,
      show 2 * (1 - r) - 1 = -(2 * r - 1) by ring, neg_div_neg_eq]

/-- `c_r > 0` for `r ∈ (0,1)`. -/
theorem quadCoeff_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < quadCoeff r := by
  rcases lt_trichotomy r (1 / 2) with h | h | h
  · unfold quadCoeff
    rw [if_neg (by intro hc; linarith)]
    exact div_pos_of_neg_of_neg (logOdds_neg hr0 h) (by linarith)
  · rw [h, quadCoeff_half]; norm_num
  · unfold quadCoeff
    rw [if_neg (by intro hc; linarith)]
    exact div_pos (logOdds_pos h hr1) (by linarith)

/-! ### The shape function `Θ_c` and its derivative -/

/-- The shape function `Θ_c(u) = g(u) - (c/4)(2u-1)²`, where `g = entIntegrand`. -/
private noncomputable def Theta (c u : ℝ) : ℝ := entIntegrand u - c / 4 * (2 * u - 1) ^ 2

/-- The derivative of the shape function, `Θ_c'(u) = ℓ(u) - c(2u-1)`. -/
private noncomputable def dTheta (c u : ℝ) : ℝ := logOdds u - c * (2 * u - 1)

/-- The entropy integrand is symmetric about `1/2`. -/
private theorem entIntegrand_one_sub (t : ℝ) : entIntegrand (1 - t) = entIntegrand t := by
  unfold entIntegrand
  rw [show (1:ℝ) - (1 - t) = t by ring]
  ring

/-- `Θ_c` is symmetric about `1/2`. -/
private theorem Theta_one_sub (c u : ℝ) : Theta c (1 - u) = Theta c u := by
  unfold Theta
  rw [entIntegrand_one_sub]
  ring

/-- `Θ_c` is continuous. -/
private theorem continuous_Theta (c : ℝ) : Continuous (Theta c) := by
  unfold Theta
  exact continuous_entIntegrand.sub (by fun_prop)

/-- `g' = ℓ` on `(0,1)`. -/
private theorem hasDerivAt_entIntegrand {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt entIntegrand (logOdds u) u := by
  have hune : u ≠ 0 := ne_of_gt hu0
  have h1u : (0:ℝ) < 1 - u := by linarith
  have h1une : (1:ℝ) - u ≠ 0 := ne_of_gt h1u
  have hA : HasDerivAt (fun t : ℝ => t * Real.log t) (Real.log u + 1) u :=
    ((hasDerivAt_id u).mul (Real.hasDerivAt_log hune)).congr_deriv
      (by simp only [id_eq]; field_simp)
  have hs : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 1
  have hB : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t))
      (-(Real.log (1 - u) + 1)) u :=
    (hs.mul (hs.log h1une)).congr_deriv (by field_simp; ring)
  have hsum := hA.add hB
  have hval : Real.log u + 1 + -(Real.log (1 - u) + 1) = logOdds u := by
    unfold logOdds
    rw [Real.log_div hune h1une]
    ring
  rw [← hval]
  exact hsum

/-- `ℓ'(u) = 1/(u(1-u))` on `(0,1)`. -/
private theorem hasDerivAt_logOdds {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt logOdds (1 / (u * (1 - u))) u := by
  have hune : u ≠ 0 := ne_of_gt hu0
  have h1u : (0:ℝ) < 1 - u := by linarith
  have h1une : (1:ℝ) - u ≠ 0 := ne_of_gt h1u
  have hden : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
    simpa using (hasDerivAt_id u).const_sub 1
  have hd : HasDerivAt (fun t : ℝ => t / (1 - t)) (1 / (1 - u) ^ 2) u :=
    ((hasDerivAt_id u).div hden h1une).congr_deriv (by simp only [id_eq]; field_simp; ring)
  exact (hd.log (ne_of_gt (div_pos hu0 h1u))).congr_deriv (by field_simp)

/-- `Θ_c'(u) = ℓ(u) - c(2u-1)` on `(0,1)`. -/
private theorem hasDerivAt_Theta (c : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (Theta c) (dTheta c u) u := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul (2:ℝ)).sub_const 1
  have hq : HasDerivAt (fun t : ℝ => c / 4 * (2 * t - 1) ^ 2) (c * (2 * u - 1)) u :=
    ((h1.pow 2).const_mul (c / 4)).congr_deriv (by push_cast; ring)
  exact (hasDerivAt_entIntegrand hu0 hu1).sub hq

/-- `Θ_c''(u) = 1/(u(1-u)) - 2c` on `(0,1)`. -/
private theorem hasDerivAt_dTheta (c : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (dTheta c) (1 / (u * (1 - u)) - 2 * c) u := by
  have h1 : HasDerivAt (fun t : ℝ => 2 * t - 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul (2:ℝ)).sub_const 1
  have h2 : HasDerivAt (fun t : ℝ => c * (2 * t - 1)) (2 * c) u :=
    (h1.const_mul c).congr_deriv (by ring)
  exact (hasDerivAt_logOdds hu0 hu1).sub h2

/-! ### The sign of `Θ_c'` -/

/-- `u ↦ 1/(u(1-u))` is strictly increasing on `[1/2, 1)`. -/
private theorem one_div_mul_one_sub_lt {a b : ℝ} (ha : 1 / 2 ≤ a) (hab : a < b) (hb : b < 1) :
    1 / (a * (1 - a)) < 1 / (b * (1 - b)) := by
  have ha0 : (0:ℝ) < a := by linarith
  have hb0 : (0:ℝ) < b := by linarith
  have h1a : (0:ℝ) < 1 - a := by linarith
  have h1b : (0:ℝ) < 1 - b := by linarith
  have hlt : b * (1 - b) < a * (1 - a) := by
    nlinarith [mul_pos (sub_pos.mpr hab) (show (0:ℝ) < a + b - 1 by linarith)]
  exact one_div_lt_one_div_of_lt (mul_pos hb0 h1b) hlt

/-- `Θ_c'` vanishes at `1/2`. -/
private theorem dTheta_half (c : ℝ) : dTheta c (1 / 2) = 0 := by
  unfold dTheta
  rw [logOdds_half]
  ring

/-- `Θ_{c_r}'` vanishes at `r`: this is the defining relation for `c_r`. -/
private theorem dTheta_self (r : ℝ) : dTheta (quadCoeff r) r = 0 := by
  unfold dTheta
  rw [quadCoeff_mul_two_sub_one]
  ring

/-- Rolle's theorem applied to `Θ_{c_r}'` on `[1/2, r]`: there is an interior critical point. -/
private theorem exists_crit {r : ℝ} (hr : 1 / 2 < r) (hr1 : r < 1) :
    ∃ ξ ∈ Set.Ioo (1/2 : ℝ) r, 1 / (ξ * (1 - ξ)) - 2 * quadCoeff r = 0 := by
  have hcont : ContinuousOn (dTheta (quadCoeff r)) (Set.Icc (1/2 : ℝ) r) := by
    intro x hx
    exact ContinuousAt.continuousWithinAt
      (hasDerivAt_dTheta _ (by linarith [hx.1]) (by linarith [hx.2])).continuousAt
  have hends : dTheta (quadCoeff r) (1 / 2) = dTheta (quadCoeff r) r := by
    rw [dTheta_half, dTheta_self]
  exact exists_hasDerivAt_eq_zero hr hcont hends
    (fun x hx => hasDerivAt_dTheta _ (by linarith [hx.1]) (by linarith [hx.2]))

/-- A point `ξ ∈ [1/2, r]` to the left of which `Θ_c''` is negative and to the right of which it
is positive. -/
private theorem exists_split {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) :
    ∃ ξ : ℝ, 1 / 2 ≤ ξ ∧ ξ ≤ r ∧
      (∀ x, 1 / 2 < x → x < ξ → 1 / (x * (1 - x)) - 2 * quadCoeff r < 0) ∧
      (∀ x, ξ < x → x < 1 → 0 < 1 / (x * (1 - x)) - 2 * quadCoeff r) := by
  rcases eq_or_lt_of_le hr with h | h
  · -- `r = 1/2`, where `c_r = 2` and `Θ_c''(x) = 1/(x(1-x)) - 4 > 0` for `x > 1/2`
    have hq : quadCoeff r = 2 := by rw [← h, quadCoeff_half]
    refine ⟨1 / 2, le_refl _, h.le, fun x hx1 hx2 => absurd hx2 (not_lt.mpr hx1.le), ?_⟩
    intro x hx1 hx2
    have hp : 0 < x * (1 - x) := mul_pos (by linarith) (by linarith)
    have hlt : x * (1 - x) < 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
    rw [hq, sub_pos, lt_div_iff₀ hp]
    linarith
  · obtain ⟨ξ, hξ, hξ0⟩ := exists_crit h hr1
    refine ⟨ξ, hξ.1.le, hξ.2.le, ?_, ?_⟩
    · intro x hx1 hx2
      have := one_div_mul_one_sub_lt hx1.le hx2 (by linarith [hξ.2])
      linarith
    · intro x hx1 hx2
      have := one_div_mul_one_sub_lt hξ.1.le hx1 hx2
      linarith

/-- **The sign of `Θ_{c_r}'` on `(1/2, 1)`** for `r ≥ 1/2`: negative before `r`, positive after. -/
private theorem dTheta_sign {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) {u : ℝ} (hu0 : 1 / 2 < u)
    (hu1 : u < 1) :
    (u < r → dTheta (quadCoeff r) u < 0) ∧ (r < u → 0 < dTheta (quadCoeff r) u) := by
  obtain ⟨ξ, hξ12, hξr, hξneg, hξpos⟩ := exists_split hr hr1
  have hξ1 : ξ < 1 := lt_of_le_of_lt hξr hr1
  have hdec : StrictAntiOn (dTheta (quadCoeff r)) (Set.Icc (1/2 : ℝ) ξ) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (f' := fun x => 1 / (x * (1 - x))
      - 2 * quadCoeff r) (convex_Icc _ _) ?_ ?_ ?_
    · intro x hx
      exact ContinuousAt.continuousWithinAt
        (hasDerivAt_dTheta _ (by linarith [hx.1]) (by linarith [hx.2])).continuousAt
    · intro x hx
      rw [interior_Icc] at hx
      exact (hasDerivAt_dTheta _ (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact hξneg x hx.1 hx.2
  have hinc : StrictMonoOn (dTheta (quadCoeff r)) (Set.Ico ξ 1) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (f' := fun x => 1 / (x * (1 - x))
      - 2 * quadCoeff r) (convex_Ico _ _) ?_ ?_ ?_
    · intro x hx
      exact ContinuousAt.continuousWithinAt
        (hasDerivAt_dTheta _ (by linarith [hx.1]) (by linarith [hx.2])).continuousAt
    · intro x hx
      rw [interior_Ico] at hx
      exact (hasDerivAt_dTheta _ (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      exact hξpos x hx.1 hx.2
  constructor
  · intro hur
    rcases le_or_gt u ξ with h | h
    · have hlt := hdec ⟨le_refl _, hξ12⟩ ⟨hu0.le, h⟩ hu0
      rwa [dTheta_half] at hlt
    · have hlt := hinc ⟨h.le, hu1⟩ ⟨hξr, hr1⟩ hur
      rwa [dTheta_self] at hlt
  · intro hru
    have hlt := hinc ⟨hξr, hr1⟩ ⟨le_trans hξr hru.le, hu1⟩ hru
    rwa [dTheta_self] at hlt

/-! ### `Θ_{c_r}` attains its minimum at `r` and at `1-r` -/

/-- `Θ_{c_r}` is strictly decreasing on `[1/2, r]` when `r ≥ 1/2`. -/
private theorem Theta_strictAntiOn {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) :
    StrictAntiOn (Theta (quadCoeff r)) (Set.Icc (1/2 : ℝ) r) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (f' := dTheta (quadCoeff r)) (convex_Icc _ _)
    (continuous_Theta _).continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_Theta _ (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (dTheta_sign hr hr1 hx.1 (by linarith [hx.2])).1 hx.2

/-- `Θ_{c_r}` is strictly increasing on `[r, 1]` when `r ≥ 1/2`. -/
private theorem Theta_strictMonoOn {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) :
    StrictMonoOn (Theta (quadCoeff r)) (Set.Icc r 1) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (f' := dTheta (quadCoeff r)) (convex_Icc _ _)
    (continuous_Theta _).continuousOn ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_Theta _ (by linarith [hx.1]) (by linarith [hx.2])).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    exact (dTheta_sign hr hr1 (by linarith [hx.1]) hx.2).2 hx.1

/-- For `r ≥ 1/2`, the minimum of `Θ_{c_r}` over `[0,1]` is attained exactly at `r` and `1-r`. -/
private theorem Theta_ge_of_half_le {r : ℝ} (hr : 1 / 2 ≤ r) (hr1 : r < 1) {u : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Theta (quadCoeff r) r ≤ Theta (quadCoeff r) u ∧
      (Theta (quadCoeff r) u = Theta (quadCoeff r) r → u = r ∨ u = 1 - r) := by
  have key : ∀ v : ℝ, 1 / 2 ≤ v → v ≤ 1 →
      Theta (quadCoeff r) r ≤ Theta (quadCoeff r) v ∧
        (Theta (quadCoeff r) v = Theta (quadCoeff r) r → v = r) := by
    intro v hv0 hv1
    rcases lt_trichotomy v r with h | h | h
    · have hlt := Theta_strictAntiOn hr hr1 ⟨hv0, h.le⟩ ⟨hr, le_refl _⟩ h
      exact ⟨hlt.le, fun he => absurd he (by linarith)⟩
    · exact ⟨le_of_eq (by rw [h]), fun _ => h⟩
    · have hlt := Theta_strictMonoOn hr hr1 ⟨le_refl _, hr1.le⟩ ⟨h.le, hv1⟩ h
      exact ⟨hlt.le, fun he => absurd he (by linarith)⟩
  rcases le_or_gt (1 / 2 : ℝ) u with h | h
  · obtain ⟨h1, h2⟩ := key u h hu.2
    exact ⟨h1, fun he => Or.inl (h2 he)⟩
  · obtain ⟨h1, h2⟩ := key (1 - u) (by linarith) (by linarith [hu.1])
    rw [Theta_one_sub] at h1 h2
    exact ⟨h1, fun he => Or.inr (by have := h2 he; linarith)⟩

/-- The minimum of `Θ_{c_r}` over `[0,1]` is attained exactly at `r` and `1-r`. -/
private theorem Theta_ge {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {u : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Theta (quadCoeff r) r ≤ Theta (quadCoeff r) u ∧
      (Theta (quadCoeff r) u = Theta (quadCoeff r) r → u = r ∨ u = 1 - r) := by
  rcases le_or_gt (1 / 2 : ℝ) r with h | h
  · exact Theta_ge_of_half_le h hr1 hu
  · obtain ⟨h1, h2⟩ := Theta_ge_of_half_le (r := 1 - r) (by linarith) (by linarith) hu
    rw [quadCoeff_one_sub hr0 hr1, Theta_one_sub] at h1 h2
    refine ⟨h1, fun he => ?_⟩
    rcases h2 he with h' | h'
    · exact Or.inr h'
    · exact Or.inl (by linarith)

/-- **The key algebraic identity.**  `J_r(u) - c_r (u-r)² = Θ_{c_r}(u) - Θ_{c_r}(r)`. -/
private theorem Jp_sub_quad {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Jp r u - quadCoeff r * (u - r) ^ 2 = Theta (quadCoeff r) u - Theta (quadCoeff r) r := by
  have h0 := Jp_eq_entIntegrand_sub hr0 hr1 hu
  have hc := quadCoeff_mul_two_sub_one r
  unfold Theta
  rw [h0, ← hc]
  ring

/-! ### The main statements -/

/-- **`lem:entropy-quadratic`, the inequality.**  `J_r(u) ≥ c_r (u-r)²` on `[0,1]`. -/
theorem quad_le_Jp {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    quadCoeff r * (u - r) ^ 2 ≤ Jp r u := by
  have h := Jp_sub_quad hr0 hr1 hu
  have h2 := (Theta_ge hr0 hr1 hu).1
  linarith

/-- **`lem:entropy-quadratic`, the equality case.**  Equality holds exactly at `u ∈ {r, 1-r}`. -/
theorem Jp_eq_quad_iff {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Jp r u = quadCoeff r * (u - r) ^ 2 ↔ u = r ∨ u = 1 - r := by
  have h := Jp_sub_quad hr0 hr1 hu
  constructor
  · intro heq
    refine (Theta_ge hr0 hr1 hu).2 ?_
    rw [heq] at h
    linarith
  · rintro (h' | h')
    · subst h'
      linarith
    · subst h'
      rw [Theta_one_sub] at h
      linarith

/-- For `r = 1/2` the constant `2` is the infimum of `J_{1/2}(u)/(u-1/2)²`: it is approached
as `u → 1/2`. -/
theorem exists_near_half {ε : ℝ} (hε : 0 < ε) :
    ∃ u ∈ Set.Icc (0:ℝ) 1, u ≠ 1 / 2 ∧ Jp (1 / 2) u < (2 + ε) * (u - 1 / 2) ^ 2 := by
  have h16 : (0:ℝ) < 16 + 8 * ε := by linarith
  have h16ne : (16:ℝ) + 8 * ε ≠ 0 := ne_of_gt h16
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = ε / (16 + 8 * ε) := ⟨_, rfl⟩
  have ht0 : 0 < t := by rw [ht]; positivity
  have ht4 : t < 1 / 4 := by rw [ht, div_lt_iff₀ h16]; linarith
  have hkey : (16 + 8 * ε) * t = ε := by rw [ht]; field_simp
  have h8t : 8 * t < ε := by nlinarith [mul_pos hε ht0]
  have hA1 : (0:ℝ) < 1 + 2 * t := by linarith
  have hB1 : (0:ℝ) < 1 - 2 * t := by linarith
  -- `J_{1/2}(1/2+t) = (1/2+t) log(1+2t) + (1/2-t) log(1-2t)`
  have e1 : (1 / 2 + t) / (1 / 2 : ℝ) = 1 + 2 * t := by norm_num; ring
  have e2 : (1 - (1 / 2 + t)) / (1 - 1 / 2 : ℝ) = 1 - 2 * t := by norm_num; ring
  have hJ : Jp (1 / 2) (1 / 2 + t)
      = (1 / 2 + t) * Real.log (1 + 2 * t) + (1 / 2 - t) * Real.log (1 - 2 * t) := by
    unfold Jp
    rw [e1, e2]
    ring
  -- `log(1+x) ≤ x`
  have hlogA : Real.log (1 + 2 * t) ≤ 2 * t := by
    have := Real.log_le_sub_one_of_pos hA1
    linarith
  -- `-log(1-x) ≤ x + 2x²` for `0 < x ≤ 1/2`, here with `x = 2t`
  have hinv : 1 / (1 - 2 * t) ≤ 1 + 2 * t + 8 * t ^ 2 := by
    rw [div_le_iff₀ hB1]
    nlinarith [mul_nonneg (mul_nonneg ht0.le ht0.le) (show (0:ℝ) ≤ 1 - 4 * t by linarith)]
  have hlogB : -Real.log (1 - 2 * t) ≤ 2 * t + 8 * t ^ 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 1 / (1 - 2 * t) by positivity)
    rw [one_div, Real.log_inv, ← one_div] at h
    linarith
  -- `log(1-x²) ≤ -x²`
  have hlogAB : Real.log (1 + 2 * t) + Real.log (1 - 2 * t) ≤ -(4 * t ^ 2) := by
    have hm : Real.log ((1 + 2 * t) * (1 - 2 * t))
        = Real.log (1 + 2 * t) + Real.log (1 - 2 * t) := Real.log_mul hA1.ne' hB1.ne'
    have h := Real.log_le_sub_one_of_pos (mul_pos hA1 hB1)
    rw [hm] at h
    nlinarith [h]
  -- `J_{1/2}(1/2+t) ≤ 2t² + 8t³`
  have hbound : Jp (1 / 2) (1 / 2 + t) ≤ 2 * t ^ 2 + 8 * t ^ 3 := by
    have hmul : t * (Real.log (1 + 2 * t) - Real.log (1 - 2 * t))
        ≤ t * (2 * t + (2 * t + 8 * t ^ 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) ht0.le
    rw [hJ]
    linarith [hlogAB, hmul]
  refine ⟨1 / 2 + t, ⟨by linarith, by linarith⟩, by intro hc; linarith, ?_⟩
  have hsq : (1 / 2 + t - 1 / 2 : ℝ) ^ 2 = t ^ 2 := by ring
  rw [hsq]
  linarith [mul_lt_mul_of_pos_right h8t (pow_pos ht0 2)]

end UpperTailPhaseBoundaries.Paths
