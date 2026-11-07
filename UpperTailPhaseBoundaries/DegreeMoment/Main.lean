import UpperTailPhaseBoundaries.DegreeMoment.Defs
import UpperTailPhaseBoundaries.DegreeMoment.Support.Decomposition
import UpperTailPhaseBoundaries.DegreeMoment.Support.Regular
import UpperTailPhaseBoundaries.DegreeMoment.Support.ZeroCount

/-!
# The degree-moment inequality and the equality of the boundaries (`sec:degree-moment`)

`lem:scaling`, `lem:degree-moment-density`, `lem:degree-polynomial-identity`,
`thm:degree-moment-equality`, `prop:one-sided-zeros`, `lem:at-most-two-zeros`,
`thm:degree-moment-uniqueness`, `prop:regular-degree-moment` and `prop:lz-agreement`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory Filter Topology
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`lem:scaling`.**  If every nonnegative kernel with `(1/N) ∑_v M_{d_v}(U) ≤ 1` satisfies
`t(H,U) ≤ 1`, then `H` satisfies the degree-moment inequality. -/
theorem scaling (H : SimpleGraph V) [DecidableRel H.Adj] (hm : 1 ≤ H.edgeFinset.card)
    (h : ∀ U : Kernel, (∀ x y, 0 ≤ U.toFun x y) →
      (1 / (Fintype.card V : ℝ)) * ∑ v, U.moment (H.degree v) ≤ 1 → U.tDensity H ≤ 1) :
    DegreeMomentInequality H := by
  intro U hU ht
  by_contra hlt
  rw [not_le] at hlt
  -- the averaged moment of `cU`, as a function of `c`
  obtain ⟨f, hf⟩ : ∃ f : ℝ → ℝ, f = fun c =>
      (1 / (Fintype.card V : ℝ)) * ∑ v, c ^ H.degree v * U.moment (H.degree v) := ⟨_, rfl⟩
  have hfc : Continuous f := by rw [hf]; fun_prop
  have hf1 : f 1 < 1 := by simpa [hf] using hlt
  have hev : ∀ᶠ c in 𝓝 (1:ℝ), f c < 1 := hfc.continuousAt.eventually (eventually_lt_nhds hf1)
  obtain ⟨c, hfc1, hc1⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (1:ℝ)))).exists
  have hc0 : (0:ℝ) ≤ c := zero_le_one.trans (le_of_lt hc1)
  have hcU : ∀ x y, 0 ≤ (c • U).toFun x y := fun x y => mul_nonneg hc0 (hU x y)
  have havg : (1 / (Fintype.card V : ℝ)) * ∑ v, (c • U).moment (H.degree v) ≤ 1 := by
    have : (1 / (Fintype.card V : ℝ)) * ∑ v, (c • U).moment (H.degree v) = f c := by
      rw [hf]
      simp only [Kernel.moment_smul U hU hc0, Real.rpow_natCast]
    rw [this]; exact hfc1.le
  have hle := h (c • U) hcU havg
  rw [Kernel.tDensity_smul, ht, mul_one] at hle
  exact absurd hle (not_le.mpr (one_lt_pow₀ hc1 (by omega)))

/-- **`lem:degree-moment-density`.**  Under the degree-moment inequality, every graphon with
`t(H,W) ≥ r^m` satisfies `∫∫ π_{H,r}(W) ≥ 1`. -/
theorem degree_moment_density (H : SimpleGraph V) [DecidableRel H.Adj]
    (hm : 1 ≤ H.edgeFinset.card) (hdm : DegreeMomentInequality H) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {W : Graphon} (hW : Feasible H r W) :
    1 ≤ ∫ z, degreePolynomial H r (W.toFun z.1 z.2) ∂gμ := by
  -- the hypothesis `r < 1` is not needed
  have _ := hr1
  have hm0 : H.edgeFinset.card ≠ 0 := by omega
  have hWnn : ∀ x y, 0 ≤ (Kernel.ofGraphon W).toFun x y := fun x y => W.nonneg' x y
  have ht_pos : 0 < W.tDensity H := lt_of_lt_of_le (pow_pos hr0 _) hW
  -- `q = t(H,W)^{1/m} ≥ r`
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = W.tDensity H ^ ((H.edgeFinset.card : ℝ)⁻¹) := ⟨_, rfl⟩
  have hq_pow : q ^ H.edgeFinset.card = W.tDensity H := by
    rw [hq]; exact Real.rpow_inv_natCast_pow ht_pos.le hm0
  have hq_pos : 0 < q := by rw [hq]; exact Real.rpow_pos_of_pos ht_pos _
  have hrq : r ≤ q := by
    have h := hW
    unfold Feasible at h
    rw [← hq_pow] at h
    exact (pow_le_pow_iff_left₀ hr0.le hq_pos.le hm0).mp h
  -- `U = W/q` has `t(H,U) = 1`
  have hU : ∀ x y, 0 ≤ ((1 / q) • Kernel.ofGraphon W).toFun x y :=
    fun x y => mul_nonneg (by positivity) (W.nonneg' x y)
  have htU : ((1 / q) • Kernel.ofGraphon W).tDensity H = 1 := by
    rw [Kernel.tDensity_smul, Kernel.tDensity_ofGraphon, div_pow, one_pow, hq_pow,
      one_div_mul_cancel ht_pos.ne']
  refine (hdm _ hU htU).trans ?_
  rw [integral_degreePolynomial]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by positivity)
  rw [Kernel.moment_smul _ hWnn (by positivity), Real.rpow_natCast]
  refine mul_le_mul_of_nonneg_right ?_ (Kernel.moment_nonneg _ hWnn _)
  exact pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le hr0 hrq) _

/-- **`lem:degree-polynomial-identity`**, `eq:DH-pi-identity`:
`D_{H,r}(u) = 2((π_{H,r}(u) - 1)/π'_{H,r}(r) - (u - r))`, where `π'_{H,r}(r) = 2m/(Nr)`. -/
theorem degree_polynomial_identity (H : SimpleGraph V) [DecidableRel H.Adj]
    (hm : 1 ≤ H.edgeFinset.card) {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    HasDerivAt (degreePolynomial H r)
        (2 * H.edgeFinset.card / (Fintype.card V * r)) r ∧
      DHr H r u = 2 * ((degreePolynomial H r u - 1) /
        (2 * H.edgeFinset.card / (Fintype.card V * r)) - (u - r)) := by
  -- the hypothesis `r < 1` is not needed
  have _ := hr1
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_one_le_card_edges H hm
  have hm' : (0:ℝ) < H.edgeFinset.card := by exact_mod_cast hm
  refine ⟨?_, ?_⟩
  · convert hasDerivAt_degreePolynomial H r r using 1
    simp only [div_self hr0.ne', one_pow, mul_one]
    rw [← Finset.sum_mul, sum_degrees_real]
    field_simp
  · rw [DHr_eq_degreePolynomial H hm hr0]
    field_simp

/-- **`thm:degree-moment-equality`.**  If `Δ(H) ≥ 2` and `H` satisfies the degree-moment
inequality, then `κ_H(r) = κ*_H(r)`, equivalently `p_H(r) = p*_H(r)`, for every `r ∈ (0,1)`. -/
theorem degree_moment_equality (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : 2 ≤ H.maxDegree) (hdm : DegreeMomentInequality H) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    kappaH H r = ENNReal.ofReal (kappaStar H r) ∧ pH H r = pStar H r := by
  obtain ⟨-, hle, -⟩ := local_boundary H hΔ hr0 hr1
  have hm := one_le_card_edges_of_maxDegree H (by omega)
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_one_le_card_edges H hm
  have hκ0 := (kappaStar_pos H hΔ hr0 hr1).2.1
  have hZnn := boundaryZeroFunction_kappaStar_nonneg H hΔ hr0 hr1
  -- `κ_H(r) ≥ κ*_H(r)`: every feasible `W` with `e(W) < r` has `I_r(W) ≥ κ*(r - e(W))`
  have hge : ENNReal.ofReal (kappaStar H r) ≤ kappaH H r := by
    unfold kappaH
    refine le_iInf₂ fun W hW => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hWf, hWe⟩ := hW
    rw [le_div_iff₀ (by linarith)]
    have hdec := Ip_sub_eq_decomposition H hm hr0 hr1 (kappaStar H r) W
    have hZ : 0 ≤ ∫ z, boundaryZeroFunction H r (kappaStar H r) (W.toFun z.1 z.2) ∂gμ :=
      integral_nonneg fun z => hZnn _ (W.mem_Icc z.1 z.2)
    have hπ := degree_moment_density H hm hdm hr0 hr1 hWf
    have hcoef : 0 ≤ kappaStar H r / (2 * H.edgeFinset.card / (Fintype.card V * r)) := by
      positivity
    have := mul_nonneg hcoef (sub_nonneg.mpr hπ)
    linarith
  have hkeq : kappaH H r = ENNReal.ofReal (kappaStar H r) := le_antisymm hle hge
  refine ⟨hkeq, ?_⟩
  unfold pH pStar
  rw [if_neg (by rw [hkeq]; exact ENNReal.ofReal_ne_top), hkeq, ENNReal.toReal_ofReal hκ0.le]

/-- **`prop:one-sided-zeros`.**  If the zeros of `Z_{H,r}` other than `r` all lie in `[0,r)`
or all lie in `(r,1]`, then `W ≡ r` is the unique minimizer at `p = p_H(r)`. -/
theorem one_sided_zeros (H : SimpleGraph V) [DecidableRel H.Adj] (hΔ : 2 ≤ H.maxDegree)
    (hdm : DegreeMomentInequality H) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hzeros : (∀ u ∈ Set.Icc (0:ℝ) 1, u ≠ r →
        boundaryZeroFunction H r (kappaStar H r) u = 0 → u < r) ∨
      (∀ u ∈ Set.Icc (0:ℝ) 1, u ≠ r →
        boundaryZeroFunction H r (kappaStar H r) u = 0 → r < u)) :
    ∀ W : Graphon, IsMinimizer H (pH H r) r W → W.IsConst r := by
  intro W hWmin
  by_contra hWc
  have hΔ1 : 1 ≤ H.maxDegree := by omega
  have hm := one_le_card_edges_of_maxDegree H hΔ1
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_one_le_card_edges H hm
  obtain ⟨hkeq, -⟩ := degree_moment_equality H hΔ hdm hr0 hr1
  have hκ0 := (kappaStar_pos H hΔ hr0 hr1).2.1
  have hpH_lt : pH H r < r := ((kappa_positive H hm hr0 hr1).2 hΔ).2
  have hpH_pos : 0 < pH H r := by
    unfold pH
    rw [if_neg (by rw [hkeq]; exact ENNReal.ofReal_ne_top)]
    exact (sigmoid_mem_Ioo _).1
  -- a nonconstant minimizer at `p = p_H(r)` has `e(W) < r` and `I_r(W) = κ*(r - e(W))`
  obtain ⟨-, hc⟩ := (phase_characterization H hm hpH_pos hpH_lt hr1).2.2 rfl
  obtain ⟨he, hratio⟩ := hc W hWmin hWc
  have hre : 0 < r - W.edgeDensity := by linarith
  have hratio' : W.Ip r / (r - W.edgeDensity) = kappaStar H r := by
    rw [hkeq] at hratio
    exact (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (Ip_nonneg W hr0 hr1) hre.le) hκ0.le).mp
      hratio
  have hIp : W.Ip r - kappaStar H r * (r - W.edgeDensity) = 0 := by
    rw [← hratio', div_mul_cancel₀ _ hre.ne']
    ring
  -- both terms of the decomposition vanish
  rw [Ip_sub_eq_decomposition H hm hr0 hr1] at hIp
  have hZnn := boundaryZeroFunction_kappaStar_nonneg H hΔ hr0 hr1
  have hZint : 0 ≤ ∫ z, boundaryZeroFunction H r (kappaStar H r) (W.toFun z.1 z.2) ∂gμ :=
    integral_nonneg fun z => hZnn _ (W.mem_Icc z.1 z.2)
  have hπ := degree_moment_density H hm hdm hr0 hr1 hWmin.1
  have hcoef : 0 < kappaStar H r / (2 * H.edgeFinset.card / (Fintype.card V * r)) := by
    have : (0:ℝ) < H.edgeFinset.card := by exact_mod_cast hm
    positivity
  have hsecond := mul_nonneg hcoef.le (sub_nonneg.mpr hπ)
  have hZ0 : ∫ z, boundaryZeroFunction H r (kappaStar H r) (W.toFun z.1 z.2) ∂gμ = 0 := by
    linarith
  have hπ1 : ∫ z, degreePolynomial H r (W.toFun z.1 z.2) ∂gμ = 1 := by
    have h0 : kappaStar H r / (2 * H.edgeFinset.card / (Fintype.card V * r)) *
        ((∫ z, degreePolynomial H r (W.toFun z.1 z.2) ∂gμ) - 1) = 0 := by linarith
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd h hcoef.ne'
    · linarith
  have hZae : ∀ᵐ z ∂gμ, boundaryZeroFunction H r (kappaStar H r) (W.toFun z.1 z.2) = 0 := by
    have h := (integral_eq_zero_iff_of_nonneg (fun z : ℝ × ℝ => hZnn _ (W.mem_Icc z.1 z.2))
      (integrable_boundaryZeroFunction H hr0 hr1 _ W)).mp hZ0
    filter_upwards [h] with z hz
    exact hz
  have hπint := integrable_degreePolynomial H r W
  apply hWc
  rcases hzeros with hleft | hright
  · -- all zeros other than `r` lie below `r`, so `W ≤ r` a.e.
    have hle : ∀ᵐ z ∂gμ, W.toFun z.1 z.2 ≤ r := hZae.mono fun z hz => by
      by_cases hne : W.toFun z.1 z.2 = r
      · exact hne.le
      · exact (hleft _ (W.mem_Icc _ _) hne hz).le
    have hnn : 0 ≤ᵐ[gμ] fun z => 1 - degreePolynomial H r (W.toFun z.1 z.2) :=
      hle.mono fun z hz => by
        rcases hz.lt_or_eq with h | h
        · exact sub_nonneg.mpr (degreePolynomial_lt_one H hΔ1 hr0 (W.nonneg' _ _) h).le
        · simp only [Pi.zero_apply]
          rw [h, degreePolynomial_self H hm hr0, sub_self]
    have hint : ∫ z, (1 - degreePolynomial H r (W.toFun z.1 z.2)) ∂gμ = 0 := by
      rw [integral_sub (integrable_const 1) hπint, hπ1]
      simp
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
      ((integrable_const 1).sub hπint)).mp hint
    filter_upwards [hae, hle] with z hz hzle
    by_contra hne
    have := degreePolynomial_lt_one H hΔ1 hr0 (W.nonneg' _ _) (lt_of_le_of_ne hzle hne)
    simp only [Pi.zero_apply] at hz
    linarith
  · -- all zeros other than `r` lie above `r`, so `W ≥ r` a.e.
    have hge : ∀ᵐ z ∂gμ, r ≤ W.toFun z.1 z.2 := hZae.mono fun z hz => by
      by_cases hne : W.toFun z.1 z.2 = r
      · exact hne.ge
      · exact (hright _ (W.mem_Icc _ _) hne hz).le
    have hnn : 0 ≤ᵐ[gμ] fun z => degreePolynomial H r (W.toFun z.1 z.2) - 1 :=
      hge.mono fun z hz => by
        rcases hz.lt_or_eq with h | h
        · exact sub_nonneg.mpr (one_lt_degreePolynomial H hΔ1 hr0 h).le
        · simp only [Pi.zero_apply]
          rw [← h, degreePolynomial_self H hm hr0, sub_self]
    have hint : ∫ z, (degreePolynomial H r (W.toFun z.1 z.2) - 1) ∂gμ = 0 := by
      rw [integral_sub hπint (integrable_const 1), hπ1]
      simp
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
      (hπint.sub (integrable_const 1))).mp hint
    filter_upwards [hae, hge] with z hz hzge
    by_contra hne
    have := one_lt_degreePolynomial H hΔ1 hr0 (lt_of_le_of_ne hzge (Ne.symm hne))
    simp only [Pi.zero_apply] at hz
    linarith

/-- **`lem:at-most-two-zeros`.**  Under `eq:degree-condition`, if `κ > 0` and
`Z = J_r - (κ/2)D_{H,r}` is nonnegative on `[0,1]`, then `Z` has at most two zeros in `[0,1]`. -/
theorem at_most_two_zeros (H : SimpleGraph V) [DecidableRel H.Adj] (hdeg : DegreeCondition H)
    {r κ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hκ : 0 < κ)
    (hnonneg : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 ≤ boundaryZeroFunction H r κ u) :
    ∃ a b : ℝ, {u ∈ Set.Icc (0:ℝ) 1 | boundaryZeroFunction H r κ u = 0} ⊆ {a, b} :=
  exists_subset_pair_of_no_three fun _ hx _ hy _ hz hxy hyz =>
    no_three_zeros H hdeg hr0 hr1 hκ hnonneg hx.1 hz.1 hxy hyz hx.2 hy.2 hz.2

/-- **`thm:degree-moment-uniqueness`.**  Under the degree-moment inequality and
`eq:degree-condition`, `W ≡ r` is the unique minimizer at `p = p_H(r)` for every `r ∈ (0,1)`;
consequently minimizers at `p_j ↑ p_H(r)` converge to `r` in cut distance. -/
theorem degree_moment_uniqueness (H : SimpleGraph V) [DecidableRel H.Adj]
    (hdm : DegreeMomentInequality H) (hdeg : DegreeCondition H) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    (∀ W : Graphon, IsMinimizer H (pH H r) r W → W.IsConst r) ∧
      ∀ (ps : ℕ → ℝ) (Ws : ℕ → Graphon), (∀ j, 0 < ps j ∧ ps j < pH H r) →
        Tendsto ps atTop (𝓝 (pH H r)) → (∀ j, IsMinimizer H (ps j) r (Ws j)) →
          Tendsto (fun j => cutDist (Ws j) (constGraphon r ⟨hr0.le, hr1.le⟩)) atTop (𝓝 0) := by
  have hΔ := hdeg.two_le_maxDegree
  have hκ0 := (kappaStar_pos H hΔ hr0 hr1).2.1
  have hZnn := boundaryZeroFunction_kappaStar_nonneg H hΔ hr0 hr1
  obtain ⟨a, b, hab⟩ := at_most_two_zeros H hdeg hr0 hr1 hκ0 hZnn
  have hmem : ∀ u ∈ Set.Icc (0:ℝ) 1, boundaryZeroFunction H r (kappaStar H r) u = 0 →
      u = a ∨ u = b := fun u hu hz => by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hab ⟨hu, hz⟩
  -- the zero set of `Z_{H,r}` is `r` together with at most one other point `c`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ u ∈ Set.Icc (0:ℝ) 1, u ≠ r →
      boundaryZeroFunction H r (kappaStar H r) u = 0 → u = c := by
    rcases hmem r ⟨hr0.le, hr1.le⟩ (boundaryZeroFunction_self H hr0 hr1 _) with hra | hrb
    · refine ⟨b, fun u hu hur hz => ?_⟩
      rcases hmem u hu hz with h | h
      · exact absurd (h.trans hra.symm) hur
      · exact h
    · refine ⟨a, fun u hu hur hz => ?_⟩
      rcases hmem u hu hz with h | h
      · exact h
      · exact absurd (h.trans hrb.symm) hur
  have hzeros : (∀ u ∈ Set.Icc (0:ℝ) 1, u ≠ r →
        boundaryZeroFunction H r (kappaStar H r) u = 0 → u < r) ∨
      (∀ u ∈ Set.Icc (0:ℝ) 1, u ≠ r →
        boundaryZeroFunction H r (kappaStar H r) u = 0 → r < u) := by
    rcases lt_or_ge c r with hcr | hcr
    · exact Or.inl fun u hu hur hz => (hc u hu hur hz).trans_lt hcr
    · refine Or.inr fun u hu hur hz => ?_
      have huc := hc u hu hur hz
      exact lt_of_le_of_ne (huc ▸ hcr) (Ne.symm hur)
  have huniq := one_sided_zeros H hΔ hdm hr0 hr1 hzeros
  exact ⟨huniq, (uniqueness_implies_equality H hΔ hr0 hr1 huniq).2⟩

/-- The degree-moment half of `prop:regular-degree-moment`: a `d`-regular graph with `d ≥ 2`
satisfies the degree-moment inequality.  This uses only `lem:finner`. -/
theorem regular_degreeMomentInequality (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ}
    (hd : 2 ≤ d) (hreg : ∀ v, H.degree v = d) (hne : Nonempty V) :
    DegreeMomentInequality H := by
  have hΔeq := maxDegree_of_regular H hreg
  have hhand : (Fintype.card V : ℝ) * d = 2 * H.edgeFinset.card := by
    exact_mod_cast regular_handshake H hreg
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  intro U hU ht
  have hF := finner_max_degree_bound H (by omega) U hU
  rw [ht, hΔeq] at hF
  have hM0 := Kernel.moment_nonneg U hU d
  have hexp : (0:ℝ) < (H.edgeFinset.card : ℝ) / d := by
    have : (0:ℝ) < H.edgeFinset.card := by nlinarith
    positivity
  have hMd : 1 ≤ U.moment d := by
    by_contra hlt
    rw [not_le] at hlt
    have := Real.rpow_lt_one hM0 hlt hexp
    linarith
  simp only [hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rwa [← mul_assoc, one_div_mul_cancel hN.ne', one_mul]

/-- **`prop:regular-degree-moment`.**  Every `d`-regular graph with `d ≥ 2` satisfies the
degree-moment inequality and `eq:degree-condition`; for every `r ∈ (0,1)`,
`κ_H(r) = κ*_H(r) = inf_{u ≠ r} d r^{d-1} J_r(u)/C_d(u,r)`, `eq:regular-boundary`, and `W ≡ r` is
the unique minimizer at `p = p_H(r)`. -/
theorem regular_degree_moment (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hreg : ∀ v, H.degree v = d) (hne : Nonempty V) :
    DegreeMomentInequality H ∧ DegreeCondition H ∧
      ∀ r : ℝ, 0 < r → r < 1 →
        kappaH H r = ENNReal.ofReal (kappaStar H r) ∧
        kappaStar H r = sInf ((fun u => d * r ^ (d - 1) * Jp r u / tangentRemainder d u r) ''
          (Set.Icc (0:ℝ) 1 \ {r})) ∧
        ∀ W : Graphon, IsMinimizer H (pH H r) r W → W.IsConst r := by
  have hΔeq := maxDegree_of_regular H hreg
  have hΔ : 2 ≤ H.maxDegree := hΔeq ▸ hd
  have hhand : (Fintype.card V : ℝ) * d = 2 * H.edgeFinset.card := by
    exact_mod_cast regular_handshake H hreg
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hd' : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hdm : DegreeMomentInequality H := regular_degreeMomentInequality H hd hreg hne
  have hsharp : dSharp H = d := by
    have htwo : ∃ v, 2 ≤ H.degree v := ⟨hne.some, (hreg hne.some).symm ▸ hd⟩
    obtain ⟨v, hv, -⟩ := exists_degree_eq_dSharp H htwo
    rw [← hv, hreg v]
  have hdeg : DegreeCondition H := ⟨hΔeq ▸ hd, by rw [hΔeq, hsharp]; omega⟩
  refine ⟨hdm, hdeg, fun r hr0 hr1 => ⟨(degree_moment_equality H hΔ hdm hr0 hr1).1, ?_,
    (degree_moment_uniqueness H hdm hdeg hr0 hr1).1⟩⟩
  -- `2J_r(u)/D_{H,r}(u) = d r^{d-1} J_r(u)/C_d(u,r)`
  unfold kappaStar
  congr 1
  refine Set.image_congr fun u _ => ?_
  rw [DHr_of_regular H (by omega) hreg]
  have hz : r ^ (1 - (d : ℤ)) * r ^ (d - 1) = 1 := by
    rw [← zpow_natCast, ← zpow_add₀ hr0.ne', Nat.cast_sub (by omega : 1 ≤ d)]
    simp
  have hz' : r ^ (1 - (d : ℤ)) = (r ^ (d - 1))⁻¹ := eq_inv_of_mul_eq_one_left hz
  have hrd : r ^ (d - 1) ≠ 0 := pow_ne_zero _ hr0.ne'
  rcases eq_or_ne (tangentRemainder d u r) 0 with hC | hC
  · simp [hC]
  · rw [hz']
    field_simp

/-- **`prop:lz-agreement`.**  For a `d`-regular `H` with `d ≥ 2` and `0 < p < r < 1`, the point
`(r^d, J_p(r))` lies on the convex minorant of `x ↦ J_p(x^{1/d})` on `[0,1]` (equivalently, an
affine function below this function on `[0,1]` touches it at `x = r^d`) if and only if
`ℓ(r) - ℓ(p) ≤ κ*_H(r)`, if and only if `p ≥ p_H(r)`. -/
theorem lz_agreement (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (hd : 2 ≤ d)
    (hreg : ∀ v, H.degree v = d) (hne : Nonempty V) {p r : ℝ} (hp0 : 0 < p) (hpr : p < r)
    (hr1 : r < 1) :
    ((∃ a : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1, Jp p r + a * (x - r ^ d) ≤ Jp p (x ^ (1 / (d : ℝ)))) ↔
        logOdds r - logOdds p ≤ kappaStar H r) ∧
      (logOdds r - logOdds p ≤ kappaStar H r ↔ pH H r ≤ p) := by
  have hr0 : 0 < r := hp0.trans hpr
  have hp1 : p < 1 := hpr.trans hr1
  obtain ⟨-, -, hreg'⟩ := regular_degree_moment H hd hreg hne
  obtain ⟨hkeq, hκform, -⟩ := hreg' r hr0 hr1
  have hκ0 := (kappaStar_pos H ((maxDegree_of_regular H hreg).symm ▸ hd) hr0 hr1).2.1
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = logOdds r - logOdds p := ⟨_, rfl⟩
  rw [← hL]
  have hdr : (0:ℝ) < d * r ^ (d - 1) := by
    have : (0:ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    positivity
  -- the set defining `κ*` in the form `eq:regular-boundary`
  have hne' : ((fun u => d * r ^ (d - 1) * Jp r u / tangentRemainder d u r) ''
      (Set.Icc (0:ℝ) 1 \ {r})).Nonempty := ⟨_, 0, ⟨⟨le_rfl, zero_le_one⟩, hr0.ne⟩, rfl⟩
  have hbdd : BddBelow ((fun u => d * r ^ (d - 1) * Jp r u / tangentRemainder d u r) ''
      (Set.Icc (0:ℝ) 1 \ {r})) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, ⟨hu, hur⟩, rfl⟩
    exact div_nonneg (mul_nonneg hdr.le (Ip_nonneg (constGraphon u hu) hr0 hr1 |>.trans_eq
      (by unfold Graphon.Ip; simp))) (tangentRemainder_pos hd hu.1 hr0 hur).le
  -- the tangency condition, pointwise
  have hpoint : ∀ u ∈ Set.Icc (0:ℝ) 1, u ≠ r →
      (Jp p r + L / (d * r ^ (d - 1)) * (u ^ d - r ^ d) ≤ Jp p u ↔
        L ≤ d * r ^ (d - 1) * Jp r u / tangentRemainder d u r) := by
    intro u hu hur
    have hC := tangentRemainder_pos hd hu.1 hr0 hur
    rw [pointwise_change_of_reference hp0 hp1 hr0 hr1 hu.1 hu.2, ← hL, le_div_iff₀ hC]
    have hCdef : tangentRemainder d u r = u ^ d - r ^ d - d * r ^ (d - 1) * (u - r) := rfl
    constructor
    · intro h
      have h2 : L / (d * r ^ (d - 1)) * (u ^ d - r ^ d) - L * (u - r) ≤ Jp r u := by linarith
      have h3 := mul_le_mul_of_nonneg_left h2 hdr.le
      rw [hCdef]
      calc L * (u ^ d - r ^ d - d * r ^ (d - 1) * (u - r))
          = d * r ^ (d - 1) * (L / (d * r ^ (d - 1)) * (u ^ d - r ^ d) - L * (u - r)) := by
            field_simp
        _ ≤ d * r ^ (d - 1) * Jp r u := h3
    · intro h
      rw [hCdef] at h
      have h2 : d * r ^ (d - 1) * (L / (d * r ^ (d - 1)) * (u ^ d - r ^ d) - L * (u - r)) ≤
          d * r ^ (d - 1) * Jp r u := by
        calc d * r ^ (d - 1) * (L / (d * r ^ (d - 1)) * (u ^ d - r ^ d) - L * (u - r))
            = L * (u ^ d - r ^ d - d * r ^ (d - 1) * (u - r)) := by field_simp
          _ ≤ d * r ^ (d - 1) * Jp r u := h
      have h3 := le_of_mul_le_mul_left h2 hdr
      linarith
  refine ⟨?_, ?_⟩
  · rw [exists_supporting_line_iff (by omega)]
    constructor
    · rintro ⟨a, ha⟩
      -- tangency at the interior point `r` identifies the slope
      have hmin : IsLocalMin (fun u => Jp p u - (Jp p r + a * (u ^ d - r ^ d))) r := by
        filter_upwards [Icc_mem_nhds hr0 hr1] with u hu
        have := ha u hu
        simp only [sub_self, mul_zero, add_zero]
        linarith
      have hderiv : HasDerivAt (fun u => Jp p u - (Jp p r + a * (u ^ d - r ^ d)))
          (Jp' p r - a * (d * r ^ (d - 1))) r :=
        (hasDerivAt_Jp hp0 hp1 hr0 hr1).fun_sub
          ((((hasDerivAt_pow d r).sub_const (r ^ d)).const_mul a).const_add (Jp p r))
      have hslope := hmin.hasDerivAt_eq_zero hderiv
      rw [Jp'_eq_logOdds_sub hp0 hp1 hr0 hr1, ← hL] at hslope
      have ha_eq : a = L / (d * r ^ (d - 1)) := by
        field_simp
        linarith
      rw [hκform]
      refine le_csInf hne' ?_
      rintro _ ⟨u, ⟨hu, hur⟩, rfl⟩
      exact (hpoint u hu hur).mp (ha_eq ▸ ha u hu)
    · intro hLκ
      refine ⟨L / (d * r ^ (d - 1)), fun u hu => ?_⟩
      rcases eq_or_ne u r with rfl | hur
      · simp
      · refine (hpoint u hu hur).mpr (hLκ.trans ?_)
        rw [hκform]
        exact csInf_le hbdd ⟨u, ⟨hu, hur⟩, rfl⟩
  · rw [← not_lt (a := p), lt_pH_iff H hp0 hpr hr1, ← hL, hkeq, not_lt,
      ENNReal.ofReal_le_ofReal_iff hκ0.le]

end UpperTailPhaseBoundaries
