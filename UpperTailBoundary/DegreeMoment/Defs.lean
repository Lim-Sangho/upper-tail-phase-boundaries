import UpperTailBoundary.LocalBoundary.Main

/-!
# The degree-moment inequality: definitions (`sec:degree-moment`)

* `DegreeMomentInequality H` — `def:degree-moment`, `eq:degree-moment`;
* `DegreeCondition H` — `eq:degree-condition`, `2 ≤ δ(H) ≤ Δ(H) ≤ 2δ(H)`;
* `degreePolynomial H r u` — `π_{H,r}(u) = (1/N) ∑_v (u/r)^{d_v}`;
* `boundaryZeroFunction H r κ u` — `Z(u) = J_r(u) - (κ/2) D_{H,r}(u)`; with `κ = κ*_H(r)` this is
  `Z_{H,r}`.
-/

namespace UpperTailBoundary

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`def:degree-moment`.**  Every nonnegative kernel with `t(H,U) = 1` satisfies
`(1/N) ∑_v M_{d_v}(U) ≥ 1`. -/
def DegreeMomentInequality (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∀ U : Kernel, (∀ x y, 0 ≤ U.toFun x y) → U.tDensity H = 1 →
    1 ≤ (1 / (Fintype.card V : ℝ)) * ∑ v, U.moment (H.degree v)

/-- **`eq:degree-condition`.**  `2 ≤ δ(H) ≤ Δ(H) ≤ 2δ(H)`. -/
def DegreeCondition (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  2 ≤ H.minDegree ∧ H.maxDegree ≤ 2 * H.minDegree

/-- **The degree polynomial `π_{H,r}(u) = (1/N) ∑_v (u/r)^{d_v}`.** -/
noncomputable def degreePolynomial (H : SimpleGraph V) [DecidableRel H.Adj] (r u : ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ v, (u / r) ^ H.degree v

/-- `Z(u) = J_r(u) - (κ/2) D_{H,r}(u)`. -/
noncomputable def boundaryZeroFunction (H : SimpleGraph V) [DecidableRel H.Adj] (r κ u : ℝ) : ℝ :=
  Jp r u - κ / 2 * DHr H r u

end UpperTailBoundary
