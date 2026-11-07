import UpperTailPhaseBoundaries.Stars.Support.Envelope3
import UpperTailPhaseBoundaries.Stars.Support.Curvature3
import UpperTailPhaseBoundaries.Stars.Support.StrictReduction

/-!
# `prop:star-strict` for `K_{1,3}` (`app:stars`, three leaves)

With `R = r³`, the touching pairs `(a(z), b(z))` of `Envelope3.lean` and the bridge function
`Ψ` of `PsiBridge.lean`, the proof of `prop:star-strict` for `k = 3` reduces to the positivity of

`F(z) = 2(𝖠 + 𝖡s + ΛR - ℓ(r)s - log(1-r)) - J_r(s) + Ψ(s) - κ(r - s)`,  `s = s(z)`,

for `z` between the contact parameter `z_r` (where `r ∈ {a(z_r), b(z_r)}` and `s(z_r) = r`) and
`1` (where `s(1) = R`).  By the envelope identity `eq:J-envelope-derivative`,
`F'(z) = s'(z) G(z)` with `G = 2(𝖡 - ℓ(r)) - J_r'(s) + Ψ'(s) + κ`, and
`G'(z) = 2𝖡'(z) - s'(z) R₃(s)`, which is negative by `lem:K13-B-bound` and the polynomial
inequality of the proof of `prop:star-strict` for `k = 3`.  Since `F(z_r) = G(z_r) = 0` and
`s' < 0`, `F > 0` on `(z_r, 1)`.  Combined with `𝒱₃ ≥ Ψ` (`psi_le_alV`, from
`lem:K13-C-curvature`) this is the input `key` of `active_of_key`.
-/

namespace UpperTailPhaseBoundaries.Stars

/-! ### The contact parameter -/

/-- `a(z) ≤ b(z)` for `z ≥ 0`. -/
theorem za_le_zb {z : ℝ} (hz : 0 ≤ z) : za z ≤ zb z := by
  unfold za zb
  exact div_le_div_of_nonneg_right (by linarith) (quad3_pos z).le

/-- `b(z)` is nondecreasing on `[0,1]`. -/
theorem zb_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) : zb x ≤ zb y := by
  unfold zb
  rw [div_le_div_iff₀ (quad3_pos x) (quad3_pos y)]
  nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (by nlinarith : (0:ℝ) ≤ 3 - x - y - x * y)]

/-- `s(z) - b(z) = (R - b(z)³)(3+z²)/4`. -/
theorem zs_sub_zb (R z : ℝ) : zs R z - zb z = (R - zb z ^ 3) * (3 + z ^ 2) / 4 := by
  unfold zs zb
  have h := (quad3_pos z).ne'
  field_simp
  ring

/-- The mean lies below `b(z)` as soon as `R ≤ b(z)³`. -/
theorem zs_le_zb {R z : ℝ} (h : R ≤ zb z ^ 3) : zs R z ≤ zb z := by
  have := zs_sub_zb R z
  have hq := quad3_pos z
  have : (R - zb z ^ 3) * (3 + z ^ 2) / 4 ≤ 0 := by
    have : R - zb z ^ 3 ≤ 0 := by linarith
    have : (R - zb z ^ 3) * (3 + z ^ 2) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hq.le
    linarith
  linarith

/-- Every `r ∈ (0,1)` belongs to the touching pair `(a(z_r), b(z_r))` for some `z_r ∈ [0,1)`. -/
theorem exists_contact {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ z : ℝ, 0 ≤ z ∧ z < 1 ∧ (r = za z ∨ r = zb z) := by
  rcases le_total r (2 / 3) with h | h
  · obtain ⟨z, hz, hval⟩ := intermediate_value_Icc' (zero_le_one' ℝ)
      continuous_za.continuousOn (show r ∈ Set.Icc (za 1) (za 0) by
        rw [za_one, za_zero]; exact ⟨hr0.le, h⟩)
    refine ⟨z, hz.1, lt_of_le_of_ne hz.2 fun h1 => ?_, Or.inl hval.symm⟩
    rw [h1, za_one] at hval
    linarith
  · obtain ⟨z, hz, hval⟩ := intermediate_value_Icc (zero_le_one' ℝ)
      continuous_zb.continuousOn (show r ∈ Set.Icc (zb 0) (zb 1) by
        rw [zb_one, zb_zero]; exact ⟨h, hr1.le⟩)
    refine ⟨z, hz.1, lt_of_le_of_ne hz.2 fun h1 => ?_, Or.inr hval.symm⟩
    rw [h1, zb_one] at hval
    linarith

/-- Beyond the contact parameter, `r` stays between `a(z)` and `b(z)`. -/
theorem za_le_le_zb {r zr z : ℝ} (hzr0 : 0 ≤ zr) (hzr : r = za zr ∨ r = zb zr) (hz : zr ≤ z)
    (hz1 : z ≤ 1) : za z ≤ r ∧ r ≤ zb z := by
  have ha := za_anti hzr0 hz hz1
  have hb := zb_mono hzr0 hz hz1
  have hab := za_le_zb hzr0
  rcases hzr with rfl | rfl
  · exact ⟨ha, hab.trans hb⟩
  · exact ⟨ha.trans hab, hb⟩

/-- At the contact parameter the mean is `r`. -/
theorem zs_contact {r z : ℝ} (hr : r = za z ∨ r = zb z) : zs (r ^ 3) z = r := by
  rcases hr with rfl | rfl
  · exact zs_za z
  · exact zs_zb z

/-- For `z ∈ [z_r, 1)`, the mean `s(z)` lies in `[a(z), b(z)] ⊆ (0,1)`. -/
theorem zs_mem {r zr z : ℝ} (hr0 : 0 < r) (hzr0 : 0 ≤ zr) (hzr : r = za zr ∨ r = zb zr)
    (hz : zr ≤ z) (hz1 : z < 1) :
    za z ≤ zs (r ^ 3) z ∧ zs (r ^ 3) z ∈ Set.Ioo (0:ℝ) 1 := by
  obtain ⟨h1, h2⟩ := za_le_le_zb hzr0 hzr hz hz1.le
  have hlo : za z ≤ zs (r ^ 3) z := za_le_zs (pow_le_pow_left₀ (za_pos hz1).le h1 3)
  have hhi : zs (r ^ 3) z ≤ zb z := zs_le_zb (pow_le_pow_left₀ hr0.le h2 3)
  exact ⟨hlo, (za_pos hz1).trans_le hlo, hhi.trans_lt (zb_lt_one hz1)⟩

/-- At a contact point the support polynomial meets the entropy integrand:
`𝖠 + 𝖡r + Λr³ = ℓ(r)r + log(1-r)`. -/
theorem zpoly_contact {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hr : r = za z ∨ r = zb z) :
    zA z + zB z * r + zLam z * r ^ 3 = logOdds r * r + Real.log (1 - r) := by
  have hent : entIntegrand r = logOdds r * r + Real.log (1 - r) := by
    rw [entIntegrand, logOdds, Real.log_div hr0.ne' (by linarith)]
    ring
  rcases hz0.lt_or_eq with hz | hz
  · have hpoly : envPoly 1 (za z) (zb z) r = entIntegrand r := by
      rcases hr with rfl | rfl
      · exact envPoly_self (za_pos hz1) (za_lt_one hz)
      · exact envPoly_partner (za_pos hz1) (za_lt_one hz) (zb_pos hz) (zb_lt_one hz1)
          (zb_ne_za hz) (z_level z)
    rw [envPoly, envA_z hz hz1, envB_z hz hz1, envLam_z hz hz1] at hpoly
    rw [← hent, ← hpoly]
  · subst hz
    have hr23 : r = 2 / 3 := by rcases hr with h | h <;> simpa using h
    subst hr23
    have hl : logOdds (2 / 3 : ℝ) = Real.log 2 := by
      unfold logOdds; norm_num
    rw [hl]
    unfold zA zB zLam
    simp only [zellq_zero]
    have h3 : Real.log (1 - 2 / 3 : ℝ) = -Real.log 3 := by
      rw [show (1 - 2 / 3 : ℝ) = 3⁻¹ by norm_num, Real.log_inv]
    rw [h3]
    norm_num
    ring

/-! ### The two functions `F` and `G` -/

/-- `G(z) = 2(𝖡(z) - ℓ(r)) - J_r'(s(z)) + Ψ'(s(z)) + κ`. -/
noncomputable def gap3D (r κ z : ℝ) : ℝ :=
  2 * (zB z - logOdds r) - Jp' r (zs (r ^ 3) z) + psi1 r (zs (r ^ 3) z) + κ

/-- `F(z) = 2(𝖠 + 𝖡s + ΛR - ℓ(r)s - log(1-r)) - J_r(s) + Ψ(s) - κ(r-s)` at `s = s(z)`. -/
noncomputable def gap3 (r κ z : ℝ) : ℝ :=
  2 * (zA z + zB z * zs (r ^ 3) z + zLam z * r ^ 3 - logOdds r * zs (r ^ 3) z
      - Real.log (1 - r))
    - Jp r (zs (r ^ 3) z) + psi r (zs (r ^ 3) z) - κ * (r - zs (r ^ 3) z)

/-- `F' = s'G`, by the envelope identity `eq:J-envelope-derivative`. -/
theorem hasDerivAt_gap3 {r κ z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hs : zs (r ^ 3) z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (gap3 r κ) (zsD (r ^ 3) z * gap3D r κ z) z := by
  have hS := hasDerivAt_zs (r ^ 3) z
  have hJ : HasDerivAt (fun y => Jp r (zs (r ^ 3) y)) (Jp' r (zs (r ^ 3) z) * zsD (r ^ 3) z) z :=
    (hasDerivAt_Jp hr0 hr1 hs.1 hs.2).comp z hS
  have hP : HasDerivAt (fun y => psi r (zs (r ^ 3) y)) (psi1 r (zs (r ^ 3) z) * zsD (r ^ 3) z) z :=
    (hasDerivAt_psi hs ⟨hr0, hr1⟩).comp z hS
  have h := ((((((((hasDerivAt_zA hz0 hz1).add ((hasDerivAt_zB hz0 hz1).mul hS)).add
    ((hasDerivAt_zLam hz0 hz1).mul_const (r ^ 3))).sub (hS.const_mul (logOdds r))).sub_const
    (Real.log (1 - r))).const_mul 2).sub hJ).add hP).sub ((hS.const_sub r).const_mul κ)
  unfold gap3
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  · unfold gap3D
    linear_combination 2 * envelope_identity_three (r ^ 3) hz0 hz1

/-- `G' = 2𝖡' - s'R₃(s)`. -/
theorem hasDerivAt_gap3D {r κ z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz0 : 0 < z) (hz1 : z < 1)
    (hs : zs (r ^ 3) z ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (gap3D r κ) (2 * zBD z - zsD (r ^ 3) z * R3fun (zs (r ^ 3) z)) z := by
  have hS := hasDerivAt_zs (r ^ 3) z
  have hJ : HasDerivAt (fun y => Jp' r (zs (r ^ 3) y)) (Jp'' (zs (r ^ 3) z) * zsD (r ^ 3) z) z :=
    (hasDerivAt_Jp' hr0 hr1 hs.1 hs.2).comp z hS
  have hP : HasDerivAt (fun y => psi1 r (zs (r ^ 3) y))
      (curvW (zs (r ^ 3) z) * zsD (r ^ 3) z) z :=
    (hasDerivAt_psi1 hs ⟨hr0, hr1⟩).comp z hS
  have h := (((((hasDerivAt_zB hz0 hz1).sub_const (logOdds r)).const_mul 2).sub hJ).add
    hP).add_const κ
  unfold gap3D
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)).congr_deriv ?_
  · simp only [Pi.add_apply, Pi.sub_apply]
  · rw [R3fun_eq hs.1 hs.2]
    unfold Jp'' curvW
    ring

/-- `G` is continuous on `[0,1)`. -/
theorem continuousAt_gap3D {r κ z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hs : zs (r ^ 3) z ∈ Set.Ioo (0:ℝ) 1) : ContinuousAt (gap3D r κ) z := by
  have hSc := (continuous_zs (r ^ 3)).continuousAt (x := z)
  have hJ : ContinuousAt (fun y => Jp' r (zs (r ^ 3) y)) z :=
    (hasDerivAt_Jp' hr0 hr1 hs.1 hs.2).continuousAt.comp hSc
  have hP : ContinuousAt (fun y => psi1 r (zs (r ^ 3) y)) z :=
    (hasDerivAt_psi1 hs ⟨hr0, hr1⟩).continuousAt.comp hSc
  have hB := continuousAt_zB hz0 hz1
  unfold gap3D
  fun_prop

/-- `F` is continuous on `[0,1)`. -/
theorem continuousAt_gap3 {r κ z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz0 : 0 ≤ z) (hz1 : z < 1)
    (hs : zs (r ^ 3) z ∈ Set.Ioo (0:ℝ) 1) : ContinuousAt (gap3 r κ) z := by
  have hSc := (continuous_zs (r ^ 3)).continuousAt (x := z)
  have hJ : ContinuousAt (fun y => Jp r (zs (r ^ 3) y)) z :=
    (hasDerivAt_Jp hr0 hr1 hs.1 hs.2).continuousAt.comp hSc
  have hP : ContinuousAt (fun y => psi r (zs (r ^ 3) y)) z :=
    (hasDerivAt_psi hs ⟨hr0, hr1⟩).continuousAt.comp hSc
  have hA := continuousAt_zA hz0 hz1
  have hB := continuousAt_zB hz0 hz1
  have hL := continuousAt_zLam hz0 hz1
  unfold gap3
  fun_prop

/-- `G' < 0` beyond the contact parameter: `lem:K13-B-bound` and the polynomial inequality. -/
theorem gap3D_deriv_neg {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz0 : 0 < z) (hz1 : z < 1)
    (has : za z ≤ zs (r ^ 3) z) :
    2 * zBD z - zsD (r ^ 3) z * R3fun (zs (r ^ 3) z) < 0 := by
  have hq := quad3_pos z
  have hR0 : (0:ℝ) ≤ r ^ 3 := by positivity
  have hR1 : r ^ 3 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = 8 * z / (3 + z ^ 2) ^ 2 := ⟨_, rfl⟩
  have hc : 0 < c := by rw [hcdef]; positivity
  have hD : zsD (r ^ 3) z = -c * zkap z (zs (r ^ 3) z) := by
    rw [zsD_eq, hcdef]; ring
  have hk : 0 < zkap z (zs (r ^ 3) z) := by
    have hneg := zsD_neg hR0 hR1 hz0 hz1
    rw [hD] at hneg
    nlinarith
  have hB := two_zBD_le hz0 hz1
  have hL : -2 * z * (9 - z ^ 2) / ((3 + z ^ 2) * (1 - z ^ 2)) = -c * zL3 z := by
    rw [hcdef]
    unfold zL3
    have h3 : (1 - z ^ 2) ≠ 0 := by nlinarith
    field_simp
    ring
  have hpoly := zkap_R3_lt hz0 hz1 has hk
  have hmul := mul_lt_mul_of_pos_left hpoly hc
  rw [hD]
  nlinarith [hB, hL, hmul]

/-! ### Positivity of `F` -/

/-- `F > 0` beyond the contact parameter: `G` decreases from `G(z_r) = 0`, so `F' = s'G > 0`
and `F` increases from `F(z_r) = 0`. -/
theorem gap3_pos {r κ zr z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hzr0 : 0 ≤ zr) (hzr1 : zr < 1)
    (hzr : r = za zr ∨ r = zb zr) (hκ : κ = 2 * (logOdds r - zB zr)) (hz : zr < z)
    (hz1 : z < 1) : 0 < gap3 r κ z := by
  have hmem : ∀ x ∈ Set.Ico zr 1, za x ≤ zs (r ^ 3) x ∧ zs (r ^ 3) x ∈ Set.Ioo (0:ℝ) 1 :=
    fun x hx => zs_mem hr0 hzr0 hzr hx.1 hx.2
  have hsr : zs (r ^ 3) zr = r := zs_contact hzr
  -- `G` is strictly decreasing and vanishes at `z_r`
  have hGanti : StrictAntiOn (gap3D r κ) (Set.Ico zr 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ico zr 1) ?_ ?_
    · intro x hx
      exact (continuousAt_gap3D hr0 hr1 (hzr0.trans hx.1) hx.2 (hmem x hx).2).continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hx0 : 0 < x := lt_of_le_of_lt hzr0 hx.1
      have hm := hmem x ⟨hx.1.le, hx.2⟩
      rw [(hasDerivAt_gap3D hr0 hr1 hx0 hx.2 hm.2).deriv]
      exact gap3D_deriv_neg hr0 hr1 hx0 hx.2 hm.1
  have hG0 : gap3D r κ zr = 0 := by
    unfold gap3D
    rw [hsr, Jp'_self hr0 hr1, psi1_self, hκ]
    ring
  have hGneg : ∀ x ∈ Set.Ioo zr 1, gap3D r κ x < 0 := by
    intro x hx
    have := hGanti ⟨le_rfl, hzr1⟩ ⟨hx.1.le, hx.2⟩ hx.1
    rwa [hG0] at this
  -- hence `F` is strictly increasing and vanishes at `z_r`
  have hFmono : StrictMonoOn (gap3 r κ) (Set.Ico zr 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico zr 1) ?_ ?_
    · intro x hx
      exact (continuousAt_gap3 hr0 hr1 (hzr0.trans hx.1) hx.2 (hmem x hx).2).continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      have hx0 : 0 < x := lt_of_le_of_lt hzr0 hx.1
      have hm := hmem x ⟨hx.1.le, hx.2⟩
      rw [(hasDerivAt_gap3 hr0 hr1 hx0 hx.2 hm.2).deriv]
      have hR0 : (0:ℝ) ≤ r ^ 3 := by positivity
      have hR1 : r ^ 3 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
      exact mul_pos_of_neg_of_neg (zsD_neg hR0 hR1 hx0 hx.2) (hGneg x hx)
  have hF0 : gap3 r κ zr = 0 := by
    unfold gap3
    rw [hsr, zpoly_contact hr0 hr1 hzr0 hzr1 hzr, Jp_self hr0 hr1, psi_self]
    ring
  have := hFmono ⟨le_rfl, hzr1⟩ ⟨hz.le, hz1⟩ hz
  rwa [hF0] at this

/-! ### The input of `active_of_key` for `k = 3` -/

/-- **`prop:star-strict` for `k = 3`, one-variable form.**  If `κ = 2(ℓ(r) - 𝖡)` at the touching
pair through `r`, then for every `s ∈ (r³, r)` and every `α` solving `eq:alpha-definition` there is
a touching pair whose envelope bound, together with the variance term, beats `κ(r - s)`. -/
theorem key_three {r κ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hκ : ∀ z : ℝ, 0 ≤ z → z < 1 → (r = za z ∨ r = zb z) → κ = 2 * (logOdds r - zB z))
    (s α : ℝ) (hRs : r ^ 3 < s) (hsr : s < r) (hα0 : 0 ≤ α) (hαs : α ≤ s)
    (hrel : (α + α ^ 2) * (1 - s) = s - r ^ 3) :
    ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ b ≠ a ∧ phiFun 1 b = phiFun 1 a ∧
      κ * (r - s) < 2 * (envA 1 a b + envB 1 a b * s + envLam 1 a b * r ^ 3
            - logOdds r * s - Real.log (1 - r))
          - Jp r s + 8 * (s - α) ^ 2 * (1 - s) / (9 * s) := by
  obtain ⟨zr, hzr0, hzr1, hzr⟩ := exists_contact hr0 hr1
  -- the parameter `z` with `s(z) = s`
  obtain ⟨z, hz, hzs⟩ := intermediate_value_Icc' hzr1.le (continuous_zs (r ^ 3)).continuousOn
    (show s ∈ Set.Icc (zs (r ^ 3) 1) (zs (r ^ 3) zr) by
      rw [zs_one, zs_contact hzr]; exact ⟨hRs.le, hsr.le⟩)
  have hzr_lt : zr < z := lt_of_le_of_ne hz.1 fun h => by
    rw [← h, zs_contact hzr] at hzs; linarith
  have hz1 : z < 1 := lt_of_le_of_ne hz.2 fun h => by
    rw [h, zs_one] at hzs; linarith
  have hz0 : 0 < z := lt_of_le_of_lt hzr0 hzr_lt
  refine ⟨za z, zb z, za_pos hz1, za_lt_one hz0, zb_pos hz0, zb_lt_one hz1, zb_ne_za hz0,
    z_level z, ?_⟩
  rw [envA_z hz0 hz1, envB_z hz0 hz1, envLam_z hz0 hz1]
  have hF := gap3_pos hr0 hr1 hzr0 hzr1 hzr (hκ zr hzr0 hzr1 hzr) hzr_lt hz1
  unfold gap3 at hF
  rw [hzs] at hF
  -- the variance term dominates `Ψ`
  have hs0 : 0 < s := lt_of_le_of_lt (by positivity) hRs
  have hsOf : sOf (r ^ 3) α = s := by
    unfold sOf
    rw [div_eq_iff (quad_pos α).ne']
    linarith
  have hαr : α ≤ r := hαs.trans hsr.le
  have hpsi := psi_le_alV hr0 hr1 hα0 hαr
  rw [hsOf] at hpsi
  have hV : alV (r ^ 3) α = (s - α) ^ 2 * (1 - s) / (2 * s) := by
    rw [← hsOf]
    unfold alV sOf
    have hq := (quad_pos α).ne'
    have hR0 : (0:ℝ) < r ^ 3 := by positivity
    have h1 : (α + α ^ 2 + r ^ 3) ≠ 0 := by positivity
    field_simp
    ring
  have hV' : (s - α) ^ 2 * (1 - s) / (2 * s) ≤ 8 * (s - α) ^ 2 * (1 - s) / (9 * s) := by
    have h1s : (0:ℝ) ≤ 1 - s := by linarith
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ (s - α) ^ 2 * (1 - s) * s := by positivity
    nlinarith
  linarith

end UpperTailPhaseBoundaries.Stars
