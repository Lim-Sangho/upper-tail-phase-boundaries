import UpperTailPhaseBoundaries.Preliminaries.AnalyticInequalities
import UpperTailPhaseBoundaries.Preliminaries.Graphons.BipodalBridge

/-!
# The local boundary: definitions (`sec:local-boundary`)

* `tangentRemainder d u r` — `C_d(u,r) = u^d - r^d - d r^{d-1}(u-r)`, `eq:tangent-remainder`;
* `DHr H r u` — `D_{H,r}(u) = (1/m) ∑_v r^{1-d_v} C_{d_v}(u,r)`, `eq:DH-definition`;
* `kappaStar H r` and `pStar H r` — `κ*_H(r)` and the local boundary `p*_H(r)`,
  `eq:kstar-definition`;
* `kappaLoc H r` — `κ^loc_H(r)`, `eq:kloc-definition`;
* `smallBlockGraphon ε s u` — the bipodal graphon `W^{(u)}_{ε,s}`, `eq:small-block-graphon`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory
open scoped ENNReal

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`C_d(u,r) = u^d - r^d - d r^{d-1}(u-r)`**, `eq:tangent-remainder`. -/
noncomputable def tangentRemainder (d : ℕ) (u r : ℝ) : ℝ :=
  u ^ d - r ^ d - d * r ^ (d - 1) * (u - r)

/-- **`D_{H,r}(u)`**, `eq:DH-definition`. -/
noncomputable def DHr (H : SimpleGraph V) [DecidableRel H.Adj] (r u : ℝ) : ℝ :=
  (1 / (H.edgeFinset.card : ℝ)) *
    ∑ v, r ^ (1 - (H.degree v : ℤ)) * tangentRemainder (H.degree v) u r

/-- **`κ*_H(r) = inf_{u ∈ [0,1] ∖ {r}} 2J_r(u)/D_{H,r}(u)`**, `eq:kstar-definition`. -/
noncomputable def kappaStar (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ) : ℝ :=
  sInf ((fun u => 2 * Jp r u / DHr H r u) '' (Set.Icc (0:ℝ) 1 \ {r}))

/-- **The local boundary `p*_H(r)`**: `ℓ(p*_H(r)) = ℓ(r) - κ*_H(r)`. -/
noncomputable def pStar (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ) : ℝ :=
  sigmoid (logOdds r - kappaStar H r)

/-- **`κ^loc_H(r)`**, `eq:kloc-definition`: the limit as `η ↓ 0` of the infimum of
`I_r(W)/(r - e(W))` over feasible graphons with `0 < r - e(W) ≤ η`.  The infimum is
nondecreasing as `η` decreases, so the limit is the supremum over `η > 0`. -/
noncomputable def kappaLoc (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ) : ℝ≥0∞ :=
  ⨆ (η : ℝ) (_ : 0 < η),
    ⨅ (W : Graphon) (_ : Feasible H r W ∧ 0 < r - W.edgeDensity ∧ r - W.edgeDensity ≤ η),
      ENNReal.ofReal (W.Ip r / (r - W.edgeDensity))

/-- Clamping to `[0,1]`. -/
noncomputable def clamp01 (x : ℝ) : ℝ := max 0 (min 1 x)

theorem clamp01_mem (x : ℝ) : clamp01 x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem clamp01_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : clamp01 x = x := by
  unfold clamp01; rw [min_eq_right hx.2, max_eq_right hx.1]

/-- **`W^{(u)}_{ε,s}`**, `eq:small-block-graphon`: the bipodal graphon with first block
`S_ε = [0,ε]`, within-block densities `s` and cross-block density `u` (values clamped to
`[0,1]`, which does not change them when `s, u ∈ [0,1]`). -/
noncomputable def smallBlockGraphon (ε s u : ℝ) : Graphon :=
  bipodalGraphon (Set.Icc 0 ε) measurableSet_Icc (clamp01 s) (clamp01 u) (clamp01 s)
    (clamp01_mem s) (clamp01_mem u) (clamp01_mem s)

end UpperTailPhaseBoundaries
