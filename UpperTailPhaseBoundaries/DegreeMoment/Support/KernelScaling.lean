import UpperTailPhaseBoundaries.DegreeMoment.Defs

/-!
# Scaling a kernel by a constant

For a nonnegative kernel `U` and `c ≥ 0`:

* `Kernel.moment_smul` — `M_q(cU) = c^q M_q(U)`;
* `Kernel.tDensity_smul` — `t(H,cU) = c^m t(H,U)`;
* `Graphon.moment_natCast` — for a graphon, `M_d(W) = ∫∫ W^d`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace Kernel

/-- `M_q(cU) = c^q M_q(U)` for a nonnegative kernel and `c ≥ 0`. -/
theorem moment_smul (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {c : ℝ} (hc : 0 ≤ c) (q : ℝ) :
    (c • U).moment q = c ^ q * U.moment q := by
  unfold moment
  simp only [smul_apply]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact Real.mul_rpow hc (hU z.1 z.2)

omit [Fintype V] [DecidableEq V] in
/-- The edge factor of `cU` is `c` times the edge factor of `U`. -/
theorem edgeVal_smul (U : Kernel) (c : ℝ) (x : V → ℝ) (e : Sym2 V) :
    edgeVal (c • U).toFun (c • U).symm' x e = c * edgeVal U.toFun U.symm' x e := by
  induction e using Sym2.ind with
  | _ a b => rfl

/-- `t(H,cU) = c^m t(H,U)`. -/
theorem tDensity_smul (U : Kernel) (c : ℝ) (H : SimpleGraph V) [DecidableRel H.Adj] :
    (c • U).tDensity H = c ^ H.edgeFinset.card * U.tDensity H := by
  unfold tDensity
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [edgeVal_smul, Finset.prod_mul_distrib, Finset.prod_const]

end Kernel

/-- For a graphon, `M_d(W) = ∫∫ W^d` for a natural exponent `d`. -/
theorem Graphon.moment_natCast (W : Graphon) (d : ℕ) :
    (Kernel.ofGraphon W).moment d = ∫ z, W.toFun z.1 z.2 ^ d ∂gμ := by
  unfold Kernel.moment
  simp only [Kernel.ofGraphon_apply, Real.rpow_natCast]

end UpperTailPhaseBoundaries
