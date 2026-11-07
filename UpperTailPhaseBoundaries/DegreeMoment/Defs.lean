import UpperTailPhaseBoundaries.LocalBoundary.Main

/-!
# The degree-moment inequality: definitions (`sec:degree-moment`)

* `DegreeMomentInequality H` — `def:degree-moment`, `eq:degree-moment`;
* `dSharp H` — `d_♯(H) = min {d_v : d_v ≥ 2}`, the smallest degree that is at least two;
* `DegreeCondition H` — `eq:degree-condition`, `Δ(H) ≥ 2` and `Δ(H) ≤ 2 d_♯(H)`;
* `degreePolynomial H r u` — `π_{H,r}(u) = (1/N) ∑_v (u/r)^{d_v}`;
* `boundaryZeroFunction H r κ u` — `Z(u) = J_r(u) - (κ/2) D_{H,r}(u)`; with `κ = κ*_H(r)` this is
  `Z_{H,r}`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`def:degree-moment`.**  Every nonnegative kernel with `t(H,U) = 1` satisfies
`(1/N) ∑_v M_{d_v}(U) ≥ 1`. -/
def DegreeMomentInequality (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  ∀ U : Kernel, (∀ x y, 0 ≤ U.toFun x y) → U.tDensity H = 1 →
    1 ≤ (1 / (Fintype.card V : ℝ)) * ∑ v, U.moment (H.degree v)

/-- **`d_♯(H) = min {d_v : d_v ≥ 2}`**, the smallest degree of `H` that is at least two.  It is
`0` when `H` has no vertex of degree at least two, a case in which it is never used. -/
noncomputable def dSharp (H : SimpleGraph V) [DecidableRel H.Adj] : ℕ :=
  sInf {d : ℕ | ∃ v, H.degree v = d ∧ 2 ≤ d}

/-- **`eq:degree-condition`.**  `Δ(H) ≥ 2` and `Δ(H) ≤ 2 d_♯(H)`: the degrees that are at least
two vary by at most a factor of two.  Vertices of degree one are allowed. -/
def DegreeCondition (H : SimpleGraph V) [DecidableRel H.Adj] : Prop :=
  2 ≤ H.maxDegree ∧ H.maxDegree ≤ 2 * dSharp H

omit [DecidableEq V] in
/-- Every degree that is at least two is at least `d_♯(H)`. -/
theorem dSharp_le_degree (H : SimpleGraph V) [DecidableRel H.Adj] {v : V}
    (hv : 2 ≤ H.degree v) : dSharp H ≤ H.degree v :=
  Nat.sInf_le ⟨v, rfl, hv⟩

omit [DecidableEq V] in
/-- If some degree is at least two, then `d_♯(H)` is a degree, and it is at least two. -/
theorem exists_degree_eq_dSharp (H : SimpleGraph V) [DecidableRel H.Adj]
    (h : ∃ v, 2 ≤ H.degree v) : ∃ v, H.degree v = dSharp H ∧ 2 ≤ dSharp H := by
  obtain ⟨v, hv⟩ := h
  exact Nat.sInf_mem (s := {d : ℕ | ∃ v, H.degree v = d ∧ 2 ≤ d}) ⟨_, v, rfl, hv⟩

omit [DecidableEq V] in
/-- A lower bound for all degrees that are at least two is a lower bound for `d_♯(H)`. -/
theorem le_dSharp (H : SimpleGraph V) [DecidableRel H.Adj] {d : ℕ} (h : ∃ v, 2 ≤ H.degree v)
    (hle : ∀ v, 2 ≤ H.degree v → d ≤ H.degree v) : d ≤ dSharp H := by
  obtain ⟨v, hv, -⟩ := exists_degree_eq_dSharp H h
  obtain ⟨w, hw⟩ := h
  have hne : ({d : ℕ | ∃ v, H.degree v = d ∧ 2 ≤ d} : Set ℕ).Nonempty := ⟨_, w, rfl, hw⟩
  refine le_csInf hne ?_
  rintro _ ⟨u, rfl, hu⟩
  exact hle u hu

omit [DecidableEq V] in
/-- `Δ(H) ≥ 2` gives a vertex of degree `Δ(H)`. -/
theorem exists_degree_eq_maxDegree (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : 2 ≤ H.maxDegree) : ∃ v, H.degree v = H.maxDegree := by
  have : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [SimpleGraph.maxDegree_of_subsingleton] at hΔ
  obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
  exact ⟨v, hv.symm⟩

/-- **The degree polynomial `π_{H,r}(u) = (1/N) ∑_v (u/r)^{d_v}`.** -/
noncomputable def degreePolynomial (H : SimpleGraph V) [DecidableRel H.Adj] (r u : ℝ) : ℝ :=
  (1 / (Fintype.card V : ℝ)) * ∑ v, (u / r) ^ H.degree v

/-- `Z(u) = J_r(u) - (κ/2) D_{H,r}(u)`. -/
noncomputable def boundaryZeroFunction (H : SimpleGraph V) [DecidableRel H.Adj] (r κ u : ℝ) : ℝ :=
  Jp r u - κ / 2 * DHr H r u

end UpperTailPhaseBoundaries
