import UpperTailPhaseBoundaries.Families.Support.Marginal

/-!
# `lem:marginal` for the power kernel `U^r`

`lem:identification-scalar` and `lem:edge-joining-scalar` are applied to `∫ d_{U,d}^q` rather than
to `∫ d_{U,1}^q`.  The two are related by the substitution `U ↦ U^d`:

* `Families.kernelPow U hU r hr` — the kernel `U^r` of a nonnegative kernel `U` and `r ≥ 0`;
* `Families.integral_degreeMoment_rpow_le` — **`lem:marginal` (Lemma 6.2) for `U^r`**:
  `∫ d_{U,r}(x)^q dx ≤ (M_{rq}(U) + M_r(U)^q)/2` for `1 < q ≤ 2`.
-/

namespace UpperTailPhaseBoundaries

namespace Families

open MeasureTheory Real

/-- **The kernel `U^r`** of a nonnegative kernel `U` and an exponent `r ≥ 0`. -/
noncomputable def kernelPow (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {r : ℝ} (hr : 0 ≤ r) :
    Kernel where
  toFun x y := U.toFun x y ^ r
  symm' x y := by rw [U.symm']
  meas' := U.meas'.pow_const r
  bdd' := by
    obtain ⟨C, hC0, hC⟩ := kernel_exists_bound U
    refine ⟨C ^ r, fun x y => ?_⟩
    rw [abs_of_nonneg (Real.rpow_nonneg (hU x y) r)]
    exact Real.rpow_le_rpow (hU x y) ((le_abs_self _).trans (hC x y)) hr

@[simp] theorem kernelPow_apply (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {r : ℝ} (hr : 0 ≤ r)
    (x y : ℝ) : (kernelPow U hU hr).toFun x y = U.toFun x y ^ r := rfl

theorem kernelPow_nonneg (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {r : ℝ} (hr : 0 ≤ r) :
    ∀ x y, 0 ≤ (kernelPow U hU hr).toFun x y := fun x y => Real.rpow_nonneg (hU x y) r

/-- `M_q(U^r) = M_{rq}(U)`. -/
theorem kernelPow_moment (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {r : ℝ} (hr : 0 ≤ r)
    (q : ℝ) : (kernelPow U hU hr).moment q = U.moment (r * q) := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  exact (Real.rpow_mul (hU z.1 z.2) r q).symm

/-- `d_{U^r,1} = d_{U,r}`. -/
theorem kernelPow_degreeMoment_one (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {r : ℝ}
    (hr : 0 ≤ r) (x : ℝ) : (kernelPow U hU hr).degreeMoment 1 x = U.degreeMoment r x := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  exact Real.rpow_one _

/-! `lem:marginal` for a power kernel is
`UpperTailPhaseBoundaries.Families.integral_degreeMoment_rpow_le` in
[Marginal.lean](UpperTailPhaseBoundaries/Families/Support/Marginal.lean); the `kernelPow` API above is
an equivalent packaging of the `kernelRpow` API used there. -/

/-- The integral `∫ d_{U,r}^q` is nonnegative. -/
theorem integral_degreeMoment_rpow_nonneg (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (r q : ℝ) :
    0 ≤ ∫ x, U.degreeMoment r x ^ q ∂unitμ :=
  integral_nonneg fun x => Real.rpow_nonneg (kernel_degreeMoment_nonneg U hU r x) q

end Families

end UpperTailPhaseBoundaries
