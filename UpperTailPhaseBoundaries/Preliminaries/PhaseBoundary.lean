import UpperTailPhaseBoundaries.Preliminaries.LogOdds
import UpperTailPhaseBoundaries.Preliminaries.Support.JpBounds
import UpperTailPhaseBoundaries.Preliminaries.Support.Finner

/-!
# The variational problem and the phase boundary (`sec:phase-boundary`)

* `IsMinimizer H p r W` — `W ∈ 𝒲_H(p,r)`: `W` is feasible and attains `Φ_H(p,r)`;
* `change_of_reference` — `lem:change-of-reference`;
* `kappaH H r` — `κ_H(r) ∈ [0,∞]`, `eq:kappa-definition`, the least cost per unit of
  edge-density deficit;
* `pH H r` — the phase boundary `p_H(r)`, `def:phase-boundary`;
* `phase_characterization` — `prop:phase-characterization`;
* `kappa_positive` — `lem:kappa-positive`;
* `limits_of_minimizers` — `lem:limits-of-minimizers`.

"`W ≡ r` is the unique minimizer" is expressed as: every minimizer equals `r` almost
everywhere.  A graphon that equals `r` almost everywhere is identified with the constant graphon,
so this is uniqueness up to relabeling.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory Filter Topology
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`𝒲_H(p,r)`.**  `W` is a minimizer of `eq:graphon-variational-problem`. -/
def IsMinimizer (H : SimpleGraph V) [DecidableRel H.Adj] (p r : ℝ) (W : Graphon) : Prop :=
  Feasible H r W ∧ W.Ip p = phiVar H p r

/-- `W` equals the constant `r` almost everywhere. -/
def Graphon.IsConst (W : Graphon) (r : ℝ) : Prop := ∀ᵐ z ∂gμ, W.toFun z.1 z.2 = r

/-- **`lem:change-of-reference`, `eq:pointwise-change-of-reference`.** -/
theorem pointwise_change_of_reference {p r z : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r)
    (hr1 : r < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Jp p z = Jp r z + Jp p r + (logOdds r - logOdds p) * (z - r) := by
  have hp1' : (1 - p) ≠ 0 := by linarith
  have hr1' : (1 - r) ≠ 0 := by linarith
  rw [Jp_eq_entIntegrand hp0 hp1 hz0 hz1, Jp_eq_entIntegrand hr0 hr1 hz0 hz1,
    Jp_eq_entIntegrand hp0 hp1 hr0.le hr1.le, logOdds, logOdds,
    Real.log_div hr0.ne' hr1', Real.log_div hp0.ne' hp1']
  unfold entIntegrand
  ring

/-- **`lem:change-of-reference`, `eq:change-of-reference`.** -/
theorem change_of_reference (W : Graphon) {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r)
    (hr1 : r < 1) :
    W.Ip p - Jp p r = W.Ip r - (logOdds r - logOdds p) * (r - W.edgeDensity) := by
  obtain ⟨c, hc⟩ : ∃ c, c = logOdds r - logOdds p := ⟨_, rfl⟩
  rw [← hc]
  have hpt : ∀ z : ℝ × ℝ, Jp p (W.toFun z.1 z.2)
      = Jp r (W.toFun z.1 z.2) + (Jp p r + c * W.toFun z.1 z.2 - c * r) := fun z => by
    rw [pointwise_change_of_reference hp0 hp1 hr0 hr1 (W.nonneg' _ _) (W.le_one' _ _), hc]; ring
  have hIr : Integrable (fun z : ℝ × ℝ => Jp r (W.toFun z.1 z.2)) gμ :=
    W.integrable_comp (measurable_Jp r) (continuousOn_Jp_Icc hr0 hr1)
  have hlin1 : Integrable (fun z : ℝ × ℝ => Jp p r + c * W.toFun z.1 z.2) gμ :=
    (integrable_const _).add (W.integrable_self.const_mul c)
  have h1 : W.Ip p = W.Ip r + (Jp p r + c * W.edgeDensity - c * r) := by
    have e1 : ∫ z, (Jp r (W.toFun z.1 z.2) + (Jp p r + c * W.toFun z.1 z.2 - c * r)) ∂gμ
        = (∫ z, Jp r (W.toFun z.1 z.2) ∂gμ) + ∫ z, (Jp p r + c * W.toFun z.1 z.2 - c * r) ∂gμ :=
      integral_add hIr (hlin1.sub (integrable_const _))
    have e2 : ∫ z, (Jp p r + c * W.toFun z.1 z.2 - c * r) ∂gμ
        = (∫ z, (Jp p r + c * W.toFun z.1 z.2) ∂gμ) - ∫ _z, c * r ∂gμ :=
      integral_sub hlin1 (integrable_const _)
    have e3 : ∫ z, (Jp p r + c * W.toFun z.1 z.2) ∂gμ
        = (∫ _z, Jp p r ∂gμ) + ∫ z, c * W.toFun z.1 z.2 ∂gμ :=
      integral_add (integrable_const _) (W.integrable_self.const_mul c)
    have e4 : ∫ z, c * W.toFun z.1 z.2 ∂gμ = c * W.edgeDensity := integral_const_mul c _
    unfold Graphon.Ip
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), e1, e2, e3, e4]
    simp
  rw [h1]
  ring

/-- **`κ_H(r)`, `eq:kappa-definition`.**  The infimum of `I_r(W)/(r - e(W))` over feasible
graphons with `e(W) < r`, with `inf ∅ = ∞`. -/
noncomputable def kappaH (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ) : ℝ≥0∞ :=
  ⨅ (W : Graphon) (_ : Feasible H r W ∧ W.edgeDensity < r),
    ENNReal.ofReal (W.Ip r / (r - W.edgeDensity))

/-- **The phase boundary `p_H(r)`, `def:phase-boundary`.**  `ℓ(p_H(r)) = ℓ(r) - κ_H(r)` if
`κ_H(r) < ∞`, and `p_H(r) = 0` otherwise. -/
noncomputable def pH (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ) : ℝ :=
  if kappaH H r = ⊤ then 0 else sigmoid (logOdds r - (kappaH H r).toReal)

/-- For `0 < p < r < 1`, `p > p_H(r)` if and only if `ℓ(r) - ℓ(p) < κ_H(r)`. -/
theorem pH_lt_iff (H : SimpleGraph V) [DecidableRel H.Adj] {p r : ℝ} (hp0 : 0 < p)
    (hpr : p < r) (hr1 : r < 1) :
    pH H r < p ↔ ENNReal.ofReal (logOdds r - logOdds p) < kappaH H r := by
  have hp1 : p < 1 := hpr.trans hr1
  have hr0 : 0 < r := hp0.trans hpr
  have hμ : 0 < logOdds r - logOdds p :=
    sub_pos.mpr (strictMonoOn_logOdds ⟨hp0, hp1⟩ ⟨hr0, hr1⟩ hpr)
  unfold pH
  split_ifs with hk
  · rw [hk]
    exact ⟨fun _ => ENNReal.ofReal_lt_top, fun _ => hp0⟩
  · rw [ENNReal.ofReal_lt_iff_lt_toReal hμ.le hk]
    have key : sigmoid (logOdds r - (kappaH H r).toReal) < p
        ↔ logOdds r - (kappaH H r).toReal < logOdds p := by
      conv_lhs => rw [← sigmoid_logOdds hp0 hp1]
      exact strictMono_sigmoid.lt_iff_lt
    rw [key]
    constructor <;> intro h <;> linarith

/-- For `0 < p < r < 1`, `p < p_H(r)` if and only if `κ_H(r) < ℓ(r) - ℓ(p)`. -/
theorem lt_pH_iff (H : SimpleGraph V) [DecidableRel H.Adj] {p r : ℝ} (hp0 : 0 < p)
    (hpr : p < r) (hr1 : r < 1) :
    p < pH H r ↔ kappaH H r < ENNReal.ofReal (logOdds r - logOdds p) := by
  have hp1 : p < 1 := hpr.trans hr1
  unfold pH
  split_ifs with hk
  · rw [hk]
    exact ⟨fun h => absurd h (not_lt.mpr hp0.le), fun h => absurd h (not_lt.mpr le_top)⟩
  · rw [ENNReal.lt_ofReal_iff_toReal_lt hk]
    have key : p < sigmoid (logOdds r - (kappaH H r).toReal)
        ↔ logOdds p < logOdds r - (kappaH H r).toReal := by
      conv_lhs => rw [← sigmoid_logOdds hp0 hp1]
      exact strictMono_sigmoid.lt_iff_lt
    rw [key]
    constructor <;> intro h <;> linarith

/-! ### Auxiliary facts about the variational problem -/

/-- The constant graphon `W ≡ r` is feasible. -/
private theorem feasible_constGraphon (H : SimpleGraph V) [DecidableRel H.Adj] {r : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) : Feasible H r (constGraphon r hr) :=
  le_of_eq (tDensity_constGraphon hr H).symm

/-- `I_p(W ≡ r) = J_p(r)`. -/
private theorem Ip_constGraphon {p r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (constGraphon r hr).Ip p = Jp p r := by
  unfold Graphon.Ip; simp only [constGraphon_apply]; rw [integral_const]; simp

/-- `e(W ≡ r) = r`. -/
private theorem edgeDensity_constGraphon {r : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) :
    (constGraphon r hr).edgeDensity = r := by
  unfold Graphon.edgeDensity; simp only [constGraphon_apply]; rw [integral_const]; simp

/-- `Φ_H(p,r) ≤ I_p(W)` for every feasible `W`. -/
private theorem phiVar_le_Ip (H : SimpleGraph V) [DecidableRel H.Adj] {p r : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) {W : Graphon} (hW : Feasible H r W) : phiVar H p r ≤ W.Ip p :=
  csInf_le (phiVar_bddBelow H hp0 hp1) ⟨W, hW, rfl⟩

/-- A lower bound for all feasible costs is a lower bound for `Φ_H(p,r)`. -/
private theorem le_phiVar (H : SimpleGraph V) [DecidableRel H.Adj] {p r c : ℝ}
    (hr : r ∈ Set.Icc (0:ℝ) 1) (h : ∀ W, Feasible H r W → c ≤ W.Ip p) : c ≤ phiVar H p r :=
  le_csInf ⟨_, constGraphon r hr, feasible_constGraphon H hr, rfl⟩
    (by rintro y ⟨W, hW, rfl⟩; exact h W hW)

/-- `J_p ≥ 0` on `[0,1]`. -/
private theorem Jp_nonneg {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ Jp p u :=
  (by positivity : (0:ℝ) ≤ 2 * (u - p) ^ 2).trans (two_sq_le_Jp hp0 hp1 hu0 hu1)

/-- If `I_r(W) ≤ 0` then `W ≡ r` almost everywhere. -/
private theorem isConst_of_Ip_nonpos (W : Graphon) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : W.Ip r ≤ 0) : W.IsConst r := by
  have hint : Integrable (fun z : ℝ × ℝ => Jp r (W.toFun z.1 z.2)) gμ :=
    W.integrable_comp (measurable_Jp r) (continuousOn_Jp_Icc hr0 hr1)
  have hnn : 0 ≤ fun z : ℝ × ℝ => Jp r (W.toFun z.1 z.2) :=
    fun z => Jp_nonneg hr0 hr1 (W.nonneg' _ _) (W.le_one' _ _)
  have h0 : W.Ip r = 0 := le_antisymm h (Ip_nonneg W hr0 hr1)
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).mp h0
  filter_upwards [hae] with z hz
  exact Jp_eq_zero_imp hr0 hr1 (W.nonneg' _ _) (W.le_one' _ _) hz

/-- A graphon that is not below the target density costs at least `J_p(r) + I_r(W)`. -/
private theorem Ip_ge_of_le_edgeDensity (W : Graphon) {p r : ℝ} (hp0 : 0 < p) (hpr : p < r)
    (hr1 : r < 1) (he : r ≤ W.edgeDensity) : Jp p r + W.Ip r ≤ W.Ip p := by
  have hp1 : p < 1 := hpr.trans hr1
  have hr0 : 0 < r := hp0.trans hpr
  have hμ : 0 < logOdds r - logOdds p :=
    sub_pos.mpr (strictMonoOn_logOdds ⟨hp0, hp1⟩ ⟨hr0, hr1⟩ hpr)
  have h := change_of_reference W hp0 hp1 hr0 hr1
  nlinarith

/-- The cost-ratio form `eq:cost-ratio-form` of `lem:change-of-reference`. -/
private theorem Ip_sub_eq_ratio (W : Graphon) {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r)
    (hr1 : r < 1) (he : W.edgeDensity < r) :
    W.Ip p - Jp p r
      = (r - W.edgeDensity) * (W.Ip r / (r - W.edgeDensity) - (logOdds r - logOdds p)) := by
  have hpos : 0 < r - W.edgeDensity := sub_pos.mpr he
  rw [change_of_reference W hp0 hp1 hr0 hr1, mul_sub (r - W.edgeDensity),
    mul_div_cancel₀ _ hpos.ne']
  ring

/-- `κ_H(r)` is at most the ratio of any feasible graphon with `e(W) < r`. -/
private theorem kappaH_le (H : SimpleGraph V) [DecidableRel H.Adj] {r : ℝ} {W : Graphon}
    (hW : Feasible H r W) (he : W.edgeDensity < r) :
    kappaH H r ≤ ENNReal.ofReal (W.Ip r / (r - W.edgeDensity)) :=
  iInf₂_le W ⟨hW, he⟩

/-- **`prop:phase-characterization`.**  Let `0 < p < r < 1`.
(a) If `p > p_H(r)`, then `W ≡ r` is the unique minimizer.
(b) If `p < p_H(r)`, then `W ≡ r` is not a minimizer, and every minimizer has `e(W) < r`.
(c) If `p = p_H(r)`, then `W ≡ r` is a minimizer, and every other minimizer has `e(W) < r` and
attains the infimum defining `κ_H(r)`. -/
theorem phase_characterization (H : SimpleGraph V) [DecidableRel H.Adj]
    (hm : 1 ≤ H.edgeFinset.card) {p r : ℝ} (hp0 : 0 < p) (hpr : p < r) (hr1 : r < 1) :
    (pH H r < p →
        IsMinimizer H p r (constGraphon r ⟨by linarith, hr1.le⟩) ∧
          ∀ W, IsMinimizer H p r W → W.IsConst r) ∧
      (p < pH H r →
        ¬ IsMinimizer H p r (constGraphon r ⟨by linarith, hr1.le⟩) ∧
          ∀ W, IsMinimizer H p r W → W.edgeDensity < r) ∧
      (p = pH H r →
        IsMinimizer H p r (constGraphon r ⟨by linarith, hr1.le⟩) ∧
          ∀ W, IsMinimizer H p r W → ¬ W.IsConst r →
            W.edgeDensity < r ∧
              ENNReal.ofReal (W.Ip r / (r - W.edgeDensity)) = kappaH H r) := by
  -- `hm` (the paper's standing assumption `m ≥ 1`) is not needed for this statement
  have _ := hm
  have hp1 : p < 1 := hpr.trans hr1
  have hr0 : 0 < r := hp0.trans hpr
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr0.le, hr1.le⟩
  obtain ⟨μ, hμdef⟩ : ∃ μ, μ = logOdds r - logOdds p := ⟨_, rfl⟩
  have hμ : 0 < μ := hμdef ▸ sub_pos.mpr (strictMonoOn_logOdds ⟨hp0, hp1⟩ ⟨hr0, hr1⟩ hpr)
  have hconstIp : (constGraphon r hr).Ip p = Jp p r := Ip_constGraphon hr
  have hconstF : Feasible H r (constGraphon r hr) := feasible_constGraphon H hr
  have hratio_nonneg : ∀ W : Graphon, W.edgeDensity < r → 0 ≤ W.Ip r / (r - W.edgeDensity) :=
    fun W he => div_nonneg (Ip_nonneg W hr0 hr1) (sub_pos.mpr he).le
  -- the cost of a feasible graphon below the target density, in ratio form
  have hsub : ∀ W : Graphon, W.edgeDensity < r →
      W.Ip p - Jp p r = (r - W.edgeDensity) * (W.Ip r / (r - W.edgeDensity) - μ) :=
    fun W he => hμdef ▸ Ip_sub_eq_ratio W hp0 hp1 hr0 hr1 he
  -- a graphon at or above the target density costs at least `J_p(r)`, with equality only for
  -- `W ≡ r`
  have habove : ∀ W : Graphon, r ≤ W.edgeDensity → Jp p r ≤ W.Ip p ∧
      (W.Ip p ≤ Jp p r → W.IsConst r) := by
    intro W he
    have h := Ip_ge_of_le_edgeDensity W hp0 hpr hr1 he
    have h0 := Ip_nonneg W hr0 hr1
    exact ⟨by linarith, fun hle => isConst_of_Ip_nonpos W hr0 hr1 (by linarith)⟩
  -- if every feasible cost is at least `J_p(r)`, then `W ≡ r` is a minimizer
  have hconst_min : (∀ W, Feasible H r W → Jp p r ≤ W.Ip p) →
      IsMinimizer H p r (constGraphon r hr) ∧ phiVar H p r = Jp p r := by
    intro h
    have hphi : phiVar H p r = Jp p r :=
      le_antisymm (hconstIp ▸ phiVar_le_Ip H hp0 hp1 hconstF) (le_phiVar H hr h)
    exact ⟨⟨hconstF, hconstIp.trans hphi.symm⟩, hphi⟩
  refine ⟨fun hlt => ?_, fun hlt => ?_, fun heq => ?_⟩
  · -- (a)
    have hκ : ENNReal.ofReal μ < kappaH H r := hμdef ▸ (pH_lt_iff H hp0 hpr hr1).mp hlt
    have hbelow : ∀ W, Feasible H r W → W.edgeDensity < r → Jp p r < W.Ip p := by
      intro W hW he
      have h1 : ENNReal.ofReal μ < ENNReal.ofReal (W.Ip r / (r - W.edgeDensity)) :=
        hκ.trans_le (kappaH_le H hW he)
      rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hμ.le] at h1
      have h2 := hsub W he
      have h3 : 0 < (r - W.edgeDensity) * (W.Ip r / (r - W.edgeDensity) - μ) :=
        mul_pos (sub_pos.mpr he) (sub_pos.mpr h1)
      linarith
    have hge : ∀ W, Feasible H r W → Jp p r ≤ W.Ip p := by
      intro W hW
      rcases lt_or_ge W.edgeDensity r with he | he
      · exact (hbelow W hW he).le
      · exact (habove W he).1
    obtain ⟨hmin, hphi⟩ := hconst_min hge
    refine ⟨hmin, fun W hW => ?_⟩
    have hWp : W.Ip p = Jp p r := hW.2.trans hphi
    rcases lt_or_ge W.edgeDensity r with he | he
    · exact absurd hWp (hbelow W hW.1 he).ne'
    · exact (habove W he).2 hWp.le
  · -- (b)
    have hκ : kappaH H r < ENNReal.ofReal μ := hμdef ▸ (lt_pH_iff H hp0 hpr hr1).mp hlt
    obtain ⟨W₀, hW₀, hlt₀⟩ : ∃ W₀ : Graphon, (Feasible H r W₀ ∧ W₀.edgeDensity < r) ∧
        ENNReal.ofReal (W₀.Ip r / (r - W₀.edgeDensity)) < ENNReal.ofReal μ := by
      unfold kappaH at hκ
      simpa only [iInf_lt_iff, exists_prop] using hκ
    rw [ENNReal.ofReal_lt_ofReal_iff hμ] at hlt₀
    have hW₀cost : W₀.Ip p < Jp p r := by
      have h2 := hsub W₀ hW₀.2
      have h3 : (r - W₀.edgeDensity) * (W₀.Ip r / (r - W₀.edgeDensity) - μ) < 0 :=
        mul_neg_of_pos_of_neg (sub_pos.mpr hW₀.2) (sub_neg.mpr hlt₀)
      linarith
    have hphi : phiVar H p r < Jp p r := (phiVar_le_Ip H hp0 hp1 hW₀.1).trans_lt hW₀cost
    refine ⟨fun hmin => ?_, fun W hW => ?_⟩
    · rw [IsMinimizer, hconstIp] at hmin
      exact absurd hmin.2 hphi.ne'
    · by_contra he
      have h := (habove W (not_lt.mp he)).1
      rw [hW.2] at h
      exact absurd h (not_le.mpr hphi)
  · -- (c)
    have hκ : kappaH H r = ENNReal.ofReal μ := by
      apply le_antisymm
      · have h := mt (pH_lt_iff H hp0 hpr hr1).mpr (by rw [heq]; exact lt_irrefl _)
        rw [← hμdef] at h
        exact not_lt.mp h
      · have h := mt (lt_pH_iff H hp0 hpr hr1).mpr (by rw [← heq]; exact lt_irrefl _)
        rw [← hμdef] at h
        exact not_lt.mp h
    have hratio_ge : ∀ W, Feasible H r W → (he : W.edgeDensity < r) →
        μ ≤ W.Ip r / (r - W.edgeDensity) := by
      intro W hW he
      have h1 := kappaH_le H hW he
      rw [hκ, ENNReal.ofReal_le_ofReal_iff (hratio_nonneg W he)] at h1
      exact h1
    have hge : ∀ W, Feasible H r W → Jp p r ≤ W.Ip p := by
      intro W hW
      rcases lt_or_ge W.edgeDensity r with he | he
      · have h2 := hsub W he
        have h3 : 0 ≤ (r - W.edgeDensity) * (W.Ip r / (r - W.edgeDensity) - μ) :=
          mul_nonneg (sub_pos.mpr he).le (sub_nonneg.mpr (hratio_ge W hW he))
        linarith
      · exact (habove W he).1
    obtain ⟨hmin, hphi⟩ := hconst_min hge
    refine ⟨hmin, fun W hW hnc => ?_⟩
    have hWp : W.Ip p = Jp p r := hW.2.trans hphi
    have he : W.edgeDensity < r := by
      by_contra he
      exact hnc ((habove W (not_lt.mp he)).2 hWp.le)
    refine ⟨he, ?_⟩
    have h2 := hsub W he
    rw [hWp, sub_self] at h2
    have h3 : W.Ip r / (r - W.edgeDensity) - μ = 0 :=
      (mul_eq_zero.mp h2.symm).resolve_left (sub_pos.mpr he).ne'
    rw [hκ, show W.Ip r / (r - W.edgeDensity) = μ by linarith]

/-- **`lem:kappa-positive`.**  If `Δ(H) = 1`, then `κ_H(r) = ∞` and `p_H(r) = 0`.  If
`Δ := Δ(H) ≥ 2`, then `κ_H(r) ≥ 4r^{Δ-1}/(Δ-1) > 0`, and in particular `p_H(r) < r`. -/
theorem kappa_positive (H : SimpleGraph V) [DecidableRel H.Adj] (hm : 1 ≤ H.edgeFinset.card)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (H.maxDegree = 1 → kappaH H r = ⊤ ∧ pH H r = 0) ∧
      (2 ≤ H.maxDegree →
        ENNReal.ofReal (4 * r ^ (H.maxDegree - 1) / (H.maxDegree - 1 : ℕ)) ≤ kappaH H r ∧
          pH H r < r) := by
  have hr : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr0.le, hr1.le⟩
  refine ⟨fun hΔ => ?_, fun hΔ => ?_⟩
  · -- `Δ(H) = 1`: no feasible graphon has `e(W) < r`
    have hκ : kappaH H r = ⊤ := by
      unfold kappaH
      simp only [iInf_eq_top]
      rintro W ⟨hW, he⟩
      exfalso
      have hb := kernel_tDensity_le_moment_maxDegree H hΔ.ge (Kernel.ofGraphon W) W.nonneg'
      have hmom : (Kernel.ofGraphon W).moment (H.maxDegree : ℝ) = W.edgeDensity := by
        rw [hΔ, Nat.cast_one]
        simp [Kernel.moment, Graphon.edgeDensity]
      rw [hmom, hΔ, Nat.cast_one, div_one, Real.rpow_natCast, Kernel.tDensity_ofGraphon] at hb
      have h1 : r ^ H.edgeFinset.card ≤ W.edgeDensity ^ H.edgeFinset.card := hW.trans hb
      have h2 := (pow_le_pow_iff_left₀ hr0.le (edgeDensity_nonneg W) (by omega)).mp h1
      exact absurd he (not_lt.mpr h2)
    exact ⟨hκ, by simp [pH, hκ]⟩
  · -- `Δ(H) ≥ 2`
    obtain ⟨n, hn⟩ : ∃ n, H.maxDegree = n + 2 := ⟨H.maxDegree - 2, by omega⟩
    have hcast : ((H.maxDegree - 1 : ℕ) : ℝ) = n + 1 := by
      rw [hn, show n + 2 - 1 = n + 1 by omega]; push_cast; ring
    have hpow : r ^ (H.maxDegree - 1) = r ^ (n + 1) := by rw [hn, show n + 2 - 1 = n + 1 by omega]
    have hbound : ∀ W : Graphon, Feasible H r W → W.edgeDensity < r →
        4 * r ^ (n + 1) / (n + 1) ≤ W.Ip r / (r - W.edgeDensity) := by
      intro W hW he
      have hpos : 0 < r - W.edgeDensity := sub_pos.mpr he
      -- `M_Δ(W) ≥ r^Δ`
      have hM := moment_maxDegree_ge H hm (by omega) W hr0.le hW
      have hMeq : (Kernel.ofGraphon W).moment (H.maxDegree : ℝ)
          = ∫ z, W.toFun z.1 z.2 ^ (n + 2) ∂gμ := by
        simp only [Kernel.moment, Kernel.ofGraphon_apply, hn, Real.rpow_natCast]
      rw [hMeq, hn] at hM
      -- the pointwise bound `J_r(u) ≥ (4/(Δ(Δ-1))) C_Δ(u,r)`
      obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 4 / ((n + 2) * (n + 1)) := ⟨_, rfl⟩
      have hK0 : 0 < K := by rw [hK]; positivity
      have hpt : ∀ z : ℝ × ℝ, K * (W.toFun z.1 z.2 ^ (n + 2) - r ^ (n + 2)
          - (n + 2) * r ^ (n + 1) * (W.toFun z.1 z.2 - r)) ≤ Jp r (W.toFun z.1 z.2) := by
        intro z
        have hu0 := W.nonneg' z.1 z.2
        have hu1 := W.le_one' z.1 z.2
        have hC := (tangentRemainder_bounds (n + 1) hu0 hu1 hr0.le hr1.le).2
        have hJ := two_sq_le_Jp hr0 hr1 hu0 hu1
        have hC' : W.toFun z.1 z.2 ^ (n + 2) - r ^ (n + 2)
            - (n + 2) * r ^ (n + 1) * (W.toFun z.1 z.2 - r)
            ≤ (n + 2) * (n + 1) / 2 * (W.toFun z.1 z.2 - r) ^ 2 := by
          have e1 : ((n + 1 : ℕ) : ℝ) + 1 = n + 2 := by push_cast; ring
          rw [e1] at hC
          simpa [show ((n + 1 : ℕ) : ℝ) = n + 1 by push_cast; ring] using hC
        calc K * (W.toFun z.1 z.2 ^ (n + 2) - r ^ (n + 2)
              - (n + 2) * r ^ (n + 1) * (W.toFun z.1 z.2 - r))
            ≤ K * ((n + 2) * (n + 1) / 2 * (W.toFun z.1 z.2 - r) ^ 2) :=
              mul_le_mul_of_nonneg_left hC' hK0.le
          _ = 2 * (W.toFun z.1 z.2 - r) ^ 2 := by rw [hK]; field_simp; ring
          _ ≤ _ := hJ
      -- integrate the pointwise bound
      have hpow_int : Integrable (fun z : ℝ × ℝ => W.toFun z.1 z.2 ^ (n + 2)) gμ :=
        W.integrable_comp (g := fun t => t ^ (n + 2)) (by fun_prop) (by fun_prop)
      have hlin_int : Integrable (fun z : ℝ × ℝ => (n + 2) * r ^ (n + 1) * (W.toFun z.1 z.2 - r))
          gμ := (W.integrable_self.sub (integrable_const r)).const_mul _
      have hint : Integrable (fun z : ℝ × ℝ => K * (W.toFun z.1 z.2 ^ (n + 2) - r ^ (n + 2)
          - (n + 2) * r ^ (n + 1) * (W.toFun z.1 z.2 - r))) gμ :=
        ((hpow_int.sub (integrable_const _)).sub hlin_int).const_mul K
      have hJint : Integrable (fun z : ℝ × ℝ => Jp r (W.toFun z.1 z.2)) gμ :=
        W.integrable_comp (measurable_Jp r) (continuousOn_Jp_Icc hr0 hr1)
      have hI := integral_mono hint hJint hpt
      have hval : ∫ z, K * (W.toFun z.1 z.2 ^ (n + 2) - r ^ (n + 2)
          - (n + 2) * r ^ (n + 1) * (W.toFun z.1 z.2 - r)) ∂gμ
          = K * ((∫ z, W.toFun z.1 z.2 ^ (n + 2) ∂gμ) - r ^ (n + 2)
            - (n + 2) * r ^ (n + 1) * (W.edgeDensity - r)) := by
        have e1 : ∫ z, (W.toFun z.1 z.2 ^ (n + 2) - r ^ (n + 2)
            - (n + 2) * r ^ (n + 1) * (W.toFun z.1 z.2 - r)) ∂gμ
            = (∫ z, (W.toFun z.1 z.2 ^ (n + 2) - r ^ (n + 2)) ∂gμ)
              - ∫ z, (n + 2) * r ^ (n + 1) * (W.toFun z.1 z.2 - r) ∂gμ :=
          integral_sub (hpow_int.sub (integrable_const _)) hlin_int
        have e2 : ∫ z, (W.toFun z.1 z.2 ^ (n + 2) - r ^ (n + 2)) ∂gμ
            = (∫ z, W.toFun z.1 z.2 ^ (n + 2) ∂gμ) - ∫ _z, r ^ (n + 2) ∂gμ :=
          integral_sub hpow_int (integrable_const _)
        have e3 : ∫ z, (n + 2) * r ^ (n + 1) * (W.toFun z.1 z.2 - r) ∂gμ
            = (n + 2) * r ^ (n + 1) * ∫ z, (W.toFun z.1 z.2 - r) ∂gμ := integral_const_mul _ _
        have e4 : ∫ z, (W.toFun z.1 z.2 - r) ∂gμ = W.edgeDensity - ∫ _z, r ∂gμ :=
          integral_sub W.integrable_self (integrable_const r)
        rw [integral_const_mul, e1, e2, e3, e4]
        simp
      rw [hval] at hI
      change _ ≤ W.Ip r at hI
      have hK' : K * ((n + 2) * r ^ (n + 1)) = 4 * r ^ (n + 1) / (n + 1) := by
        rw [hK]; field_simp
      have hfinal : 4 * r ^ (n + 1) / (n + 1) * (r - W.edgeDensity) ≤ W.Ip r := by
        have h1 : K * (r ^ (n + 2) - r ^ (n + 2) - (n + 2) * r ^ (n + 1) * (W.edgeDensity - r))
            ≤ K * ((∫ z, W.toFun z.1 z.2 ^ (n + 2) ∂gμ) - r ^ (n + 2)
              - (n + 2) * r ^ (n + 1) * (W.edgeDensity - r)) := by
          gcongr
        have h2 : K * (r ^ (n + 2) - r ^ (n + 2) - (n + 2) * r ^ (n + 1) * (W.edgeDensity - r))
            = 4 * r ^ (n + 1) / (n + 1) * (r - W.edgeDensity) := by
          rw [← hK']; ring
        linarith
      rw [le_div_iff₀ hpos]
      exact hfinal
    have hc0 : 0 < 4 * r ^ (n + 1) / (n + 1) := by positivity
    have hκ : ENNReal.ofReal (4 * r ^ (H.maxDegree - 1) / (H.maxDegree - 1 : ℕ)) ≤ kappaH H r := by
      rw [hcast, hpow]
      unfold kappaH
      refine le_iInf₂ fun W hW => ?_
      exact ENNReal.ofReal_le_ofReal (hbound W hW.1 hW.2)
    refine ⟨hκ, ?_⟩
    rw [hcast, hpow] at hκ
    unfold pH
    split_ifs with htop
    · exact hr0
    · have ht : 4 * r ^ (n + 1) / (n + 1) ≤ (kappaH H r).toReal :=
        (ENNReal.ofReal_le_iff_le_toReal htop).mp hκ
      calc sigmoid (logOdds r - (kappaH H r).toReal) < sigmoid (logOdds r) :=
            strictMono_sigmoid (by linarith)
        _ = r := sigmoid_logOdds hr0 hr1

/-- **`lem:limits-of-minimizers`.**  If `p_j → p ∈ (0,r)`, `W_j ∈ 𝒲_H(p_j,r)` and
`δ_□(W_j, W) → 0`, then `W ∈ 𝒲_H(p,r)`. -/
theorem limits_of_minimizers (H : SimpleGraph V) [DecidableRel H.Adj] {p r : ℝ} (hp0 : 0 < p)
    (hpr : p < r) (hr1 : r < 1) {ps : ℕ → ℝ} (hps : Tendsto ps atTop (𝓝 p))
    {Ws : ℕ → Graphon} (hmin : ∀ j, IsMinimizer H (ps j) r (Ws j)) {W : Graphon}
    (hcut : CutTendsto Ws W) :
    IsMinimizer H p r W := by
  have hp1 : p < 1 := hpr.trans hr1
  have hr0 : 0 < r := hp0.trans hpr
  -- the limit is feasible, by continuity of `t(H,·)`
  have hfeas : Feasible H r W :=
    ge_of_tendsto' (tDensity_cutContinuous H hcut) fun j => (hmin j).1
  refine ⟨hfeas, le_antisymm ?_ (phiVar_le_Ip H hp0 hp1 hfeas)⟩
  -- the uniform modulus `η_j` of `|I_{p_j} - I_p|`
  obtain ⟨η, hηdef⟩ : ∃ η : ℕ → ℝ, η = fun j => |Real.log (1 - p) - Real.log (1 - ps j)|
      + |Real.log ((1 - p) / p) - Real.log ((1 - ps j) / ps j)| := ⟨_, rfl⟩
  have hη : Tendsto η atTop (𝓝 0) := by
    have h1 : Tendsto (fun j => Real.log (1 - ps j)) atTop (𝓝 (Real.log (1 - p))) :=
      (Real.continuousAt_log (by linarith)).tendsto.comp (tendsto_const_nhds.sub hps)
    have h2 : Tendsto (fun j => Real.log ((1 - ps j) / ps j)) atTop
        (𝓝 (Real.log ((1 - p) / p))) :=
      (Real.continuousAt_log (div_pos (by linarith) hp0).ne').tendsto.comp
        ((tendsto_const_nhds.sub hps).div hps hp0.ne')
    have h := ((h1.const_sub (Real.log (1 - p))).abs).add
      ((h2.const_sub (Real.log ((1 - p) / p))).abs)
    rw [hηdef]
    simpa using h
  have hev : ∀ᶠ j in atTop, ps j ∈ Set.Ioo (0:ℝ) 1 := hps.eventually (Ioo_mem_nhds hp0 hp1)
  obtain ⟨V₀, hV₀, hV₀eq⟩ := feasible_attains H hp0 hp1 hr0 hr1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hηev : ∀ᶠ j in atTop, η j < ε / 2 := hη.eventually (eventually_lt_nhds (by linarith))
  refine Ip_cut_lowerSemicontinuous hp0 hp1 hcut ?_
  filter_upwards [hev, hηev] with j hj hjη
  have hA := abs_Ip_sub_le (Ws j) hp0 hp1 hj.1 hj.2
  have hB := abs_Ip_sub_le V₀ hp0 hp1 hj.1 hj.2
  have hC := phiVar_le_Ip H hj.1 hj.2 hV₀
  have hηj : η j = |Real.log (1 - p) - Real.log (1 - ps j)|
      + |Real.log ((1 - p) / p) - Real.log ((1 - ps j) / ps j)| := by rw [hηdef]
  rw [← hηj] at hA hB
  have hA' := (abs_le.mp hA).2
  have hB' := (abs_le.mp hB).1
  have hWj := (hmin j).2
  linarith

end UpperTailPhaseBoundaries
