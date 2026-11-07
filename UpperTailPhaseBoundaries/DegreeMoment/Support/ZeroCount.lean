import UpperTailPhaseBoundaries.DegreeMoment.Support.Unimodal
import UpperTailPhaseBoundaries.DegreeMoment.Support.DegreePolynomial

/-!
# Zeros of `Z = J_r - (κ/2) D_{H,r}` (`lem:at-most-two-zeros`)

* `DHrDeriv`, `DHrDeriv2` — the first two derivatives of `D_{H,r}`;
* `hasDerivAt_boundaryZeroFunction`, `hasDerivAt_boundaryZeroDeriv` — `Z'` and `Z''` on `(0,1)`;
* `tendsto_Jp'_nhdsGT_zero`, `tendsto_Jp'_nhdsLT_one` — `J_r'(u) → -∞` as `u ↓ 0` and
  `J_r'(u) → +∞` as `u ↑ 1`;
* `boundaryZeroFunction_zero_ne`, `boundaryZeroFunction_one_ne` — a nonnegative `Z` does not
  vanish at the endpoints;
* `no_three_zeros` — under `eq:degree-condition`, a nonnegative `Z` has no three zeros.
-/

namespace UpperTailPhaseBoundaries

open Set Filter Topology

variable {V : Type*} [Fintype V]

/-- The derivative `D_{H,r}'(u) = (1/m) ∑_v r^{1-d_v} (d_v u^{d_v-1} - d_v r^{d_v-1})`. -/
noncomputable def DHrDeriv (H : SimpleGraph V) [DecidableRel H.Adj] (r u : ℝ) : ℝ :=
  (1 / (H.edgeFinset.card : ℝ)) * ∑ v, r ^ (1 - (H.degree v : ℤ)) *
    ((H.degree v : ℝ) * u ^ (H.degree v - 1) - H.degree v * r ^ (H.degree v - 1))

/-- The second derivative `D_{H,r}''(u) = (1/m) ∑_v r^{1-d_v} d_v (d_v - 1) u^{d_v-2}`. -/
noncomputable def DHrDeriv2 (H : SimpleGraph V) [DecidableRel H.Adj] (r u : ℝ) : ℝ :=
  (1 / (H.edgeFinset.card : ℝ)) * ∑ v, r ^ (1 - (H.degree v : ℤ)) *
    ((H.degree v : ℝ) * (((H.degree v - 1 : ℕ) : ℝ) * u ^ (H.degree v - 1 - 1)))

/-- `D_{H,r}` is differentiable, with derivative `D_{H,r}'`. -/
theorem hasDerivAt_DHr (H : SimpleGraph V) [DecidableRel H.Adj] (r u : ℝ) :
    HasDerivAt (DHr H r) (DHrDeriv H r u) u := by
  unfold DHr DHrDeriv tangentRemainder
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun v _ => HasDerivAt.const_mul _ ?_)
  exact (((hasDerivAt_pow (H.degree v) u).sub_const _).fun_sub
    (((hasDerivAt_id' u).sub_const r).const_mul _)).congr_deriv (by ring)

/-- `D_{H,r}'` is differentiable, with derivative `D_{H,r}''`. -/
theorem hasDerivAt_DHrDeriv (H : SimpleGraph V) [DecidableRel H.Adj] (r u : ℝ) :
    HasDerivAt (DHrDeriv H r) (DHrDeriv2 H r u) u := by
  unfold DHrDeriv DHrDeriv2
  refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun v _ => HasDerivAt.const_mul _ ?_)
  exact (((hasDerivAt_pow (H.degree v - 1) u).const_mul _).sub_const _).congr_deriv (by ring)

/-- `D_{H,r}'` is continuous. -/
theorem continuous_DHrDeriv (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ) :
    Continuous (DHrDeriv H r) :=
  continuous_iff_continuousAt.mpr fun u => (hasDerivAt_DHrDeriv H r u).continuousAt

/-- `Z'(u) = J_r'(u) - (κ/2) D_{H,r}'(u)` on `(0,1)`. -/
theorem hasDerivAt_boundaryZeroFunction (H : SimpleGraph V) [DecidableRel H.Adj] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (κ : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (boundaryZeroFunction H r κ) (Jp' r u - κ / 2 * DHrDeriv H r u) u := by
  unfold boundaryZeroFunction
  exact (hasDerivAt_Jp hr0 hr1 hu0 hu1).fun_sub ((hasDerivAt_DHr H r u).const_mul _)

/-- `Z''(u) = J_r''(u) - (κ/2) D_{H,r}''(u)` on `(0,1)`. -/
theorem hasDerivAt_boundaryZeroDeriv (H : SimpleGraph V) [DecidableRel H.Adj] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (κ : ℝ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun y => Jp' r y - κ / 2 * DHrDeriv H r y)
      (Jp'' u - κ / 2 * DHrDeriv2 H r u) u :=
  (hasDerivAt_Jp' hr0 hr1 hu0 hu1).fun_sub ((hasDerivAt_DHrDeriv H r u).const_mul _)

/-- `J_r'(u) → -∞` as `u ↓ 0`. -/
theorem tendsto_Jp'_nhdsGT_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (Jp' r) (𝓝[>] 0) atBot := by
  have hg : Tendsto (fun u : ℝ => u * (1 - r) / ((1 - u) * r)) (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun u : ℝ => u * (1 - r) / ((1 - u) * r)) 0 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hr0.ne')
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with u hu
      exact div_pos (mul_pos hu.1 (by linarith)) (mul_pos (by linarith [hu.2]) hr0)
  exact Real.tendsto_log_nhdsGT_zero.comp hg

/-- `J_r'(u) → +∞` as `u ↑ 1`. -/
theorem tendsto_Jp'_nhdsLT_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (Jp' r) (𝓝[<] 1) atTop := by
  have heq : Jp' r = fun u => -Real.log ((1 - u) * r / (u * (1 - r))) := by
    funext u
    unfold Jp'
    rw [← Real.log_inv, inv_div]
  have hg : Tendsto (fun u : ℝ => (1 - u) * r / (u * (1 - r))) (𝓝[<] 1) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun u : ℝ => (1 - u) * r / (u * (1 - r))) 1 :=
        ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using (by linarith : (1 - r) ≠ 0))
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with u hu
      exact div_pos (mul_pos (by linarith [hu.2]) hr0) (mul_pos hu.1 (by linarith))
  rw [heq]
  exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hg)

omit [Fintype V] in
/-- `Z` is continuous on `[0,1]`. -/
theorem continuousOn_boundaryZeroFunction [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (κ : ℝ) :
    ContinuousOn (boundaryZeroFunction H r κ) (Icc 0 1) := by
  unfold boundaryZeroFunction
  exact (continuousOn_Jp_Icc hr0 hr1).sub
    (continuousOn_const.mul (continuous_DHr H r).continuousOn)

/-- A nonnegative `Z` does not vanish at `0`, because `Z'(u) → -∞` as `u ↓ 0`. -/
theorem boundaryZeroFunction_zero_ne (H : SimpleGraph V) [DecidableRel H.Adj] {r κ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hnonneg : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ boundaryZeroFunction H r κ u) :
    boundaryZeroFunction H r κ 0 ≠ 0 := by
  intro h0
  have hlim : Tendsto (fun u => Jp' r u - κ / 2 * DHrDeriv H r u) (𝓝[>] 0) atBot := by
    have h2 : Tendsto (fun u => -(κ / 2 * DHrDeriv H r u)) (𝓝[>] 0)
        (𝓝 (-(κ / 2 * DHrDeriv H r 0))) :=
      (((continuous_DHrDeriv H r).continuousAt.tendsto.const_mul (κ / 2)).neg).mono_left
        nhdsWithin_le_nhds
    simpa [sub_eq_add_neg] using (tendsto_Jp'_nhdsGT_zero hr0 hr1).atBot_add h2
  obtain ⟨ε, hε, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hlim.eventually (eventually_lt_atBot 0))
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = min ε 1 / 2 := ⟨_, rfl⟩
  have hε' : (0:ℝ) < ε := hε
  have hb0 : 0 < b := by rw [hb]; positivity
  have hbε : b < ε := by rw [hb]; linarith [min_le_left ε 1]
  have hb1 : b < 1 := by rw [hb]; linarith [min_le_right ε 1]
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (boundaryZeroFunction H r κ)
    (fun u => Jp' r u - κ / 2 * DHrDeriv H r u) hb0
    ((continuousOn_boundaryZeroFunction H hr0 hr1 κ).mono (Icc_subset_Icc le_rfl hb1.le))
    fun x hx => hasDerivAt_boundaryZeroFunction H hr0 hr1 κ hx.1 (hx.2.trans hb1)
  have hneg : Jp' r ξ - κ / 2 * DHrDeriv H r ξ < 0 := hsub ⟨hξ.1, hξ.2.trans hbε⟩
  rw [hξeq, h0, sub_zero, sub_zero, div_neg_iff] at hneg
  have := hnonneg b ⟨hb0.le, hb1.le⟩
  rcases hneg with h | h <;> linarith [h.1, h.2]

/-- A nonnegative `Z` does not vanish at `1`, because `Z'(u) → +∞` as `u ↑ 1`. -/
theorem boundaryZeroFunction_one_ne (H : SimpleGraph V) [DecidableRel H.Adj] {r κ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hnonneg : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ boundaryZeroFunction H r κ u) :
    boundaryZeroFunction H r κ 1 ≠ 0 := by
  intro h1
  have hlim : Tendsto (fun u => Jp' r u - κ / 2 * DHrDeriv H r u) (𝓝[<] 1) atTop := by
    have h2 : Tendsto (fun u => -(κ / 2 * DHrDeriv H r u)) (𝓝[<] 1)
        (𝓝 (-(κ / 2 * DHrDeriv H r 1))) :=
      (((continuous_DHrDeriv H r).continuousAt.tendsto.const_mul (κ / 2)).neg).mono_left
        nhdsWithin_le_nhds
    simpa [sub_eq_add_neg] using (tendsto_Jp'_nhdsLT_one hr0 hr1).atTop_add h2
  obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp
    (hlim.eventually (eventually_gt_atTop 0))
  have hl' : l < 1 := hl
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = (max l 0 + 1) / 2 := ⟨_, rfl⟩
  have hb0 : 0 < b := by rw [hb]; linarith [le_max_right l 0]
  have hlb : l < b := by rw [hb]; linarith [le_max_left l 0, max_lt hl' zero_lt_one]
  have hb1 : b < 1 := by rw [hb]; linarith [max_lt hl' zero_lt_one]
  obtain ⟨ξ, hξ, hξeq⟩ := exists_hasDerivAt_eq_slope (boundaryZeroFunction H r κ)
    (fun u => Jp' r u - κ / 2 * DHrDeriv H r u) hb1
    ((continuousOn_boundaryZeroFunction H hr0 hr1 κ).mono (Icc_subset_Icc hb0.le le_rfl))
    fun x hx => hasDerivAt_boundaryZeroFunction H hr0 hr1 κ (hb0.trans hx.1) hx.2
  have hpos : 0 < Jp' r ξ - κ / 2 * DHrDeriv H r ξ := hsub ⟨hlb.trans hξ.1, hξ.2⟩
  rw [hξeq, h1, zero_sub, div_pos_iff] at hpos
  have := hnonneg b ⟨hb0.le, hb1.le⟩
  rcases hpos with h | h <;> linarith [h.1, h.2]

/-- An interior zero of a nonnegative `Z` is a critical point. -/
theorem boundaryZeroDeriv_eq_zero (H : SimpleGraph V) [DecidableRel H.Adj] {r κ : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1)
    (hnonneg : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ boundaryZeroFunction H r κ u) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u < 1) (hz : boundaryZeroFunction H r κ u = 0) :
    Jp' r u - κ / 2 * DHrDeriv H r u = 0 := by
  have hmin : IsLocalMin (boundaryZeroFunction H r κ) u := by
    filter_upwards [Icc_mem_nhds hu0 hu1] with y hy
    rw [hz]
    exact hnonneg y hy
  exact hmin.hasDerivAt_eq_zero (hasDerivAt_boundaryZeroFunction H hr0 hr1 κ hu0 hu1)

/-- A zero `η ∈ (0,1)` of `Z''` solves `(1-η) ∑_v a_v η^{d_v - 1} = 2m/κ`, where
`a_v = r^{1-d_v} d_v (d_v - 1)`. -/
theorem boundaryZeroDeriv2_eq_zero_imp (H : SimpleGraph V) [DecidableRel H.Adj] {r κ : ℝ}
    (hm : 1 ≤ H.edgeFinset.card) (hκ : 0 < κ) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hz : Jp'' η - κ / 2 * DHrDeriv2 H r η = 0) :
    (1 - η) * weightedPowerSum (fun v => r ^ (1 - (H.degree v : ℤ)) * H.degree v *
        ((H.degree v - 1 : ℕ) : ℝ)) (fun v => H.degree v - 1) 0 η =
      2 * H.edgeFinset.card / κ := by
  have hm' : (0:ℝ) < H.edgeFinset.card := by exact_mod_cast hm
  have h1η : 0 < 1 - η := by linarith
  have hsum : η * DHrDeriv2 H r η = (1 / (H.edgeFinset.card : ℝ)) *
      weightedPowerSum (fun v => r ^ (1 - (H.degree v : ℤ)) * H.degree v *
        ((H.degree v - 1 : ℕ) : ℝ)) (fun v => H.degree v - 1) 0 η := by
    unfold DHrDeriv2 weightedPowerSum
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun v _ => ?_
    have h := mul_natCast_mul_pow_sub_one (H.degree v - 1) η
    calc η * (r ^ (1 - (H.degree v : ℤ)) *
          ((H.degree v : ℝ) * (((H.degree v - 1 : ℕ) : ℝ) * η ^ (H.degree v - 1 - 1))))
        = r ^ (1 - (H.degree v : ℤ)) * H.degree v *
          (η * (((H.degree v - 1 : ℕ) : ℝ) * η ^ (H.degree v - 1 - 1))) := by ring
      _ = _ := by rw [h]; ring
  unfold Jp'' at hz
  have hz' : 1 = κ / 2 * (η * DHrDeriv2 H r η) * (1 - η) := by
    have : 1 / (η * (1 - η)) = κ / 2 * DHrDeriv2 H r η := by linarith
    field_simp at this
    linarith
  rw [hsum] at hz'
  generalize weightedPowerSum (fun v => r ^ (1 - (H.degree v : ℤ)) * H.degree v *
    ((H.degree v - 1 : ℕ) : ℝ)) (fun v => H.degree v - 1) 0 η = S at hz' ⊢
  rw [eq_div_iff hκ.ne']
  have hre : κ / 2 * (1 / (H.edgeFinset.card : ℝ) * S) * (1 - η) =
      (1 - η) * S * κ / (2 * H.edgeFinset.card) := by
    ring
  rw [hre, eq_div_iff (mul_ne_zero two_ne_zero hm'.ne')] at hz'
  linarith

/-- A graph satisfying `eq:degree-condition` has `Δ(H) ≥ 2`. -/
theorem DegreeCondition.two_le_maxDegree {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : DegreeCondition H) : 2 ≤ H.maxDegree :=
  hdeg.1

/-- A graph satisfying `eq:degree-condition` has a vertex of degree at least two. -/
theorem DegreeCondition.exists_two_le_degree {H : SimpleGraph V}
    [DecidableRel H.Adj] (hdeg : DegreeCondition H) : ∃ v, 2 ≤ H.degree v := by
  obtain ⟨v, hv⟩ := exists_degree_eq_maxDegree H hdeg.1
  exact ⟨v, hv ▸ hdeg.1⟩

/-- A graph satisfying `eq:degree-condition` has a vertex. -/
theorem DegreeCondition.nonempty {H : SimpleGraph V} [DecidableRel H.Adj]
    (hdeg : DegreeCondition H) : Nonempty V :=
  ⟨hdeg.exists_two_le_degree.choose⟩

/-- A set of reals without three distinct elements is contained in a pair. -/
theorem exists_subset_pair_of_no_three {S : Set ℝ}
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z → False) : ∃ a b : ℝ, S ⊆ {a, b} := by
  by_contra hcon
  push Not at hcon
  obtain ⟨x, hx, -⟩ := Set.not_subset.mp (hcon 0 0)
  obtain ⟨y, hy, hyx⟩ := Set.not_subset.mp (hcon x x)
  obtain ⟨z, hz, hzxy⟩ := Set.not_subset.mp (hcon x y)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, or_self, not_or] at hyx hzxy
  rcases lt_or_gt_of_ne hyx with h1 | h1 <;> rcases lt_or_gt_of_ne hzxy.1 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hzxy.2 with h3 | h3 <;>
    first
    | exact h x hx y hy z hz ‹_› ‹_›
    | exact h x hx z hz y hy ‹_› ‹_›
    | exact h y hy x hx z hz ‹_› ‹_›
    | exact h y hy z hz x hx ‹_› ‹_›
    | exact h z hz x hx y hy ‹_› ‹_›
    | exact h z hz y hy x hx ‹_› ‹_›

/-- **No three zeros.**  Under `eq:degree-condition`, if `κ > 0` and `Z ≥ 0` on `[0,1]`, then
`Z` has no three distinct zeros in `[0,1]`. -/
theorem no_three_zeros [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdeg : DegreeCondition H) {r κ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hκ : 0 < κ)
    (hnonneg : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ boundaryZeroFunction H r κ u)
    {u₁ u₂ u₃ : ℝ} (h₁ : u₁ ∈ Icc (0:ℝ) 1) (h₃ : u₃ ∈ Icc (0:ℝ) 1) (h12 : u₁ < u₂)
    (h23 : u₂ < u₃) (hz₁ : boundaryZeroFunction H r κ u₁ = 0)
    (hz₂ : boundaryZeroFunction H r κ u₂ = 0) (hz₃ : boundaryZeroFunction H r κ u₃ = 0) :
    False := by
  have hne := hdeg.nonempty
  have hm := one_le_card_edges_of_maxDegree H (by have := hdeg.two_le_maxDegree; omega)
  have htwo := hdeg.exists_two_le_degree
  obtain ⟨-, hΔδ⟩ := hdeg
  -- all three zeros are interior
  have hu₁0 : 0 < u₁ := lt_of_le_of_ne h₁.1 fun h => boundaryZeroFunction_zero_ne H hr0 hr1
    hnonneg (h ▸ hz₁)
  have hu₃1 : u₃ < 1 := lt_of_le_of_ne h₃.2 fun h => boundaryZeroFunction_one_ne H hr0 hr1
    hnonneg (h ▸ hz₃)
  have hu₂0 : 0 < u₂ := hu₁0.trans h12
  have hu₂1 : u₂ < 1 := h23.trans hu₃1
  have hu₁1 : u₁ < 1 := h12.trans hu₂1
  have hu₃0 : 0 < u₃ := hu₂0.trans h23
  -- the zeros are critical points; Rolle gives two more critical points
  have hZcont : ContinuousOn (boundaryZeroFunction H r κ) (Icc u₁ u₃) :=
    (continuousOn_boundaryZeroFunction H hr0 hr1 κ).mono (Icc_subset_Icc h₁.1 h₃.2)
  obtain ⟨ξ₁, hξ₁, hξ₁0⟩ := exists_hasDerivAt_eq_zero h12
    (hZcont.mono (Icc_subset_Icc le_rfl h23.le)) (hz₁.trans hz₂.symm)
    fun x hx => hasDerivAt_boundaryZeroFunction H hr0 hr1 κ (hu₁0.trans hx.1)
      (hx.2.trans hu₂1)
  obtain ⟨ξ₂, hξ₂, hξ₂0⟩ := exists_hasDerivAt_eq_zero h23
    (hZcont.mono (Icc_subset_Icc h12.le le_rfl)) (hz₂.trans hz₃.symm)
    fun x hx => hasDerivAt_boundaryZeroFunction H hr0 hr1 κ (hu₂0.trans hx.1)
      (hx.2.trans hu₃1)
  have hc₁ := boundaryZeroDeriv_eq_zero H hr0 hr1 hnonneg hu₁0 hu₁1 hz₁
  have hc₂ := boundaryZeroDeriv_eq_zero H hr0 hr1 hnonneg hu₂0 hu₂1 hz₂
  -- Rolle for `Z'` on `[u₁, ξ₁]`, `[ξ₁, u₂]`, `[u₂, ξ₂]`
  have hZ'cont : ∀ a b, 0 < a → b < 1 →
      ContinuousOn (fun y => Jp' r y - κ / 2 * DHrDeriv H r y) (Icc a b) :=
    fun a b ha hb x hx => (hasDerivAt_boundaryZeroDeriv H hr0 hr1 κ (ha.trans_le hx.1)
      (hx.2.trans_lt hb)).continuousAt.continuousWithinAt
  have hZ'deriv : ∀ a b, 0 < a → b < 1 → ∀ x ∈ Ioo a b,
      HasDerivAt (fun y => Jp' r y - κ / 2 * DHrDeriv H r y)
        (Jp'' x - κ / 2 * DHrDeriv2 H r x) x :=
    fun a b ha hb x hx => hasDerivAt_boundaryZeroDeriv H hr0 hr1 κ (ha.trans hx.1)
      (hx.2.trans hb)
  have hξ₁1 : ξ₁ < 1 := hξ₁.2.trans hu₂1
  have hξ₂1 : ξ₂ < 1 := hξ₂.2.trans hu₃1
  obtain ⟨η₁, hη₁, hη₁0⟩ := exists_hasDerivAt_eq_zero hξ₁.1 (hZ'cont _ _ hu₁0 hξ₁1)
    (by rw [hc₁, hξ₁0]) (hZ'deriv _ _ hu₁0 hξ₁1)
  obtain ⟨η₂, hη₂, hη₂0⟩ := exists_hasDerivAt_eq_zero hξ₁.2
    (hZ'cont _ _ (hu₁0.trans hξ₁.1) hu₂1)
    (by rw [hc₂, hξ₁0]) (hZ'deriv _ _ (hu₁0.trans hξ₁.1) hu₂1)
  obtain ⟨η₃, hη₃, hη₃0⟩ := exists_hasDerivAt_eq_zero hξ₂.1 (hZ'cont _ _ hu₂0 hξ₂1)
    (by rw [hc₂, hξ₂0]) (hZ'deriv _ _ hu₂0 hξ₂1)
  -- the three zeros of `Z''` are three equal values of `(1-u) ∑_v a_v u^{d_v - 1}`
  have hη₁0' : 0 < η₁ := hu₁0.trans hη₁.1
  have hη₂0' : 0 < η₂ := hη₁0'.trans (hη₁.2.trans hη₂.1)
  have hη₃1 : η₃ < 1 := hη₃.2.trans hξ₂1
  have hη₂1 : η₂ < 1 := hη₂.2.trans hu₂1
  have hη₁1 : η₁ < 1 := hη₁.2.trans hξ₁1
  have hη₃0' : 0 < η₃ := hu₂0.trans hη₃.1
  have he₁ := boundaryZeroDeriv2_eq_zero_imp H hm hκ hη₁0' hη₁1 hη₁0
  have he₂ := boundaryZeroDeriv2_eq_zero_imp H hm hκ hη₂0' hη₂1 hη₂0
  have he₃ := boundaryZeroDeriv2_eq_zero_imp H hm hκ hη₃0' hη₃1 hη₃0
  -- vertices of degree at most one contribute nothing to `D_{H,r}''`; restrict to the others
  let a : V → ℝ := fun v => r ^ (1 - (H.degree v : ℤ)) * H.degree v * ((H.degree v - 1 : ℕ) : ℝ)
  let k : V → ℕ := fun v => H.degree v - 1
  let ι := {v : V // 2 ≤ H.degree v}
  have hsum : ∀ u : ℝ, weightedPowerSum a k 0 u =
      weightedPowerSum (fun i : ι => a i.1) (fun i : ι => k i.1) 0 u := by
    intro u
    unfold weightedPowerSum
    rw [← Finset.sum_filter_of_ne (p := fun v => 2 ≤ H.degree v) fun v _ hv => ?_]
    · exact Finset.sum_subtype _ (fun v => by simp) (fun v => a v * (k v : ℝ) ^ 0 * u ^ k v)
    · by_contra hlt
      have h1 : H.degree v - 1 = 0 := by omega
      simp [a, h1] at hv
  have hne : Nonempty ι := ⟨⟨htwo.choose, htwo.choose_spec⟩⟩
  obtain ⟨-, -, hsharp⟩ := exists_degree_eq_dSharp H htwo
  rw [hsum] at he₁ he₂ he₃
  refine no_three_level_points (fun i : ι => a i.1) (fun i : ι => k i.1) (dSharp H - 1)
    (fun i => ?_) (by omega) (fun i => ?_) (fun i => ?_) hη₁0' (hη₁.2.trans hη₂.1)
    (hη₂.2.trans hη₃.1) hη₃1 (he₁.trans he₂.symm) (he₂.trans he₃.symm)
  · have h2 := i.2
    have hd : (0:ℝ) < H.degree i.1 := by exact_mod_cast (by omega : 0 < H.degree i.1)
    have hd1 : (0:ℝ) < ((H.degree i.1 - 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < H.degree i.1 - 1)
    have hrz : 0 < r ^ (1 - (H.degree i.1 : ℤ)) := zpow_pos hr0 _
    simp only [a]
    positivity
  · have := dSharp_le_degree H i.2
    simp only [k]
    omega
  · have := H.degree_le_maxDegree i.1
    simp only [k]
    omega

end UpperTailPhaseBoundaries
