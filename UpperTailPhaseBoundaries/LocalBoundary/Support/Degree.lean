import UpperTailPhaseBoundaries.LocalBoundary.Support.Scalar

/-!
# The degree function of a graphon

* `Graphon.integrable_comp_degree_of_continuousOn` — `g ∘ d_W` is integrable for `g` measurable
  and continuous on `[0,1]`;
* `continuous_DHr` — `D_{H,r}` is continuous.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory

namespace Graphon

/-- `g ∘ d_W` is integrable when `g` is measurable and continuous on `[0,1]`. -/
theorem integrable_comp_degree_of_continuousOn (W : Graphon) {g : ℝ → ℝ} (hgm : Measurable g)
    (hgc : ContinuousOn g (Set.Icc 0 1)) : Integrable (fun x => g (W.degree x)) unitμ := by
  obtain ⟨t₀, _, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr (by norm_num : (0:ℝ) ≤ 1)) hgc.abs
  exact integrable_of_abs_le (hgm.comp W.measurable_degree) |g t₀|
    fun x => hmax (W.degree_mem_Icc x)

end Graphon

/-- `D_{H,r}` is continuous. -/
theorem continuous_DHr {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (r : ℝ) : Continuous (DHr H r) := by
  unfold DHr tangentRemainder
  fun_prop

end UpperTailPhaseBoundaries
