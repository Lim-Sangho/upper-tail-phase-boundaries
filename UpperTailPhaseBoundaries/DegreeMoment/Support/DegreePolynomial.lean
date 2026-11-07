import UpperTailPhaseBoundaries.DegreeMoment.Support.KernelScaling
import UpperTailPhaseBoundaries.Preliminaries.Graphons.RegularGraph

/-!
# Elementary facts about the degree polynomial and `D_{H,r}`

* `one_le_card_edges_of_maxDegree`, `card_pos_of_one_le_card_edges` — counting facts;
* `sum_degrees_real` — `∑_v d_v = 2m` in `ℝ`;
* `degreePolynomial_self`, `hasDerivAt_degreePolynomial` — `π_{H,r}(r) = 1`, and its derivative;
* `zpow_mul_tangentRemainder` — `r^{1-d} C_d(u,r) = r (u/r)^d - r - d(u-r)`;
* `DHr_eq_degreePolynomial` — `D_{H,r}(u) = (rN/m)(π_{H,r}(u) - 1) - 2(u - r)`;
* `degreePolynomial_lt_one`, `one_lt_degreePolynomial` — strict comparison with `π_{H,r}(r) = 1`;
* `integral_degreePolynomial` — `∫∫ π_{H,r}(W) = (1/N) ∑_v r^{-d_v} M_{d_v}(W)`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory

variable {V : Type*} [Fintype V]

/-- A graph with `Δ(H) ≥ 1` has an edge. -/
theorem one_le_card_edges_of_maxDegree (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : 1 ≤ H.maxDegree) : 1 ≤ H.edgeFinset.card := by
  by_contra h
  have h0 : H.edgeFinset.card = 0 := by omega
  have hsum := H.sum_degrees_eq_twice_card_edges
  rw [h0, mul_zero, Finset.sum_eq_zero_iff] at hsum
  have hle : H.maxDegree ≤ 0 :=
    H.maxDegree_le_of_forall_degree_le 0 fun v => (hsum v (Finset.mem_univ v)).le
  omega

/-- A graph with an edge has at least one vertex. -/
theorem card_pos_of_one_le_card_edges [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hm : 1 ≤ H.edgeFinset.card) : 0 < Fintype.card V := by
  have := nonempty_of_edge H hm
  exact Fintype.card_pos

/-- The handshake lemma in `ℝ`: `∑_v d_v = 2m`. -/
theorem sum_degrees_real (H : SimpleGraph V) [DecidableRel H.Adj] :
    ∑ v, (H.degree v : ℝ) = 2 * H.edgeFinset.card := by
  have h := H.sum_degrees_eq_twice_card_edges
  exact_mod_cast h

/-- `π_{H,r}(r) = 1`. -/
theorem degreePolynomial_self [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hm : 1 ≤ H.edgeFinset.card) {r : ℝ} (hr0 : 0 < r) : degreePolynomial H r r = 1 := by
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_one_le_card_edges H hm
  unfold degreePolynomial
  simp only [div_self hr0.ne', one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one]
  field_simp

/-- The derivative of `π_{H,r}` at any point. -/
theorem hasDerivAt_degreePolynomial (H : SimpleGraph V) [DecidableRel H.Adj] (r u : ℝ) :
    HasDerivAt (degreePolynomial H r)
      ((1 / (Fintype.card V : ℝ)) *
        ∑ v, (H.degree v : ℝ) * (u / r) ^ (H.degree v - 1) * (1 / r)) u := by
  unfold degreePolynomial
  refine HasDerivAt.const_mul _ ?_
  have : ∀ v ∈ (Finset.univ : Finset V), HasDerivAt (fun y => (y / r) ^ H.degree v)
      ((H.degree v : ℝ) * (u / r) ^ (H.degree v - 1) * (1 / r)) u := by
    intro v _
    have h1 : HasDerivAt (fun y : ℝ => y / r) (1 / r) u := by
      simpa using (hasDerivAt_id u).div_const r
    exact h1.pow (H.degree v)
  have h := HasDerivAt.fun_sum this
  exact h

/-- `r^{1-d} C_d(u,r) = r (u/r)^d - r - d(u - r)` for `r ≠ 0`. -/
theorem zpow_mul_tangentRemainder (d : ℕ) {r : ℝ} (hr : r ≠ 0) (u : ℝ) :
    r ^ (1 - (d : ℤ)) * tangentRemainder d u r = r * (u / r) ^ d - r - d * (u - r) := by
  unfold tangentRemainder
  rw [zpow_sub₀ hr, zpow_one, zpow_natCast, div_pow]
  have hrd : r ^ d ≠ 0 := pow_ne_zero _ hr
  rcases d with _ | k
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    field_simp

/-- **`eq:DH-pi-identity`, unnormalized form.**
`D_{H,r}(u) = (rN/m)(π_{H,r}(u) - 1) - 2(u - r)`. -/
theorem DHr_eq_degreePolynomial [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hm : 1 ≤ H.edgeFinset.card) {r : ℝ} (hr0 : 0 < r) (u : ℝ) :
    DHr H r u = r * Fintype.card V / H.edgeFinset.card * (degreePolynomial H r u - 1)
      - 2 * (u - r) := by
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_one_le_card_edges H hm
  have hm' : (0:ℝ) < H.edgeFinset.card := by exact_mod_cast hm
  unfold DHr degreePolynomial
  simp only [zpow_mul_tangentRemainder _ hr0.ne']
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    sum_degrees_real, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- `J_r(r) - (κ/2) D_{H,r}(r) = 0`. -/
theorem boundaryZeroFunction_self (H : SimpleGraph V) [DecidableRel H.Adj] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (κ : ℝ) : boundaryZeroFunction H r κ r = 0 := by
  unfold boundaryZeroFunction
  rw [Jp_self hr0 hr1, DHr_self]
  ring

/-- `π_{H,r}(u) < 1` for `0 ≤ u < r`, provided some vertex has positive degree. -/
theorem degreePolynomial_lt_one [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : 1 ≤ H.maxDegree) {r u : ℝ} (hr0 : 0 < r) (hu0 : 0 ≤ u) (hur : u < r) :
    degreePolynomial H r u < 1 := by
  have hm := one_le_card_edges_of_maxDegree H hΔ
  have := nonempty_of_edge H hm
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_one_le_card_edges H hm
  obtain ⟨v₀, hv₀⟩ := H.exists_maximal_degree_vertex
  have hq0 : 0 ≤ u / r := div_nonneg hu0 hr0.le
  have hq1 : u / r < 1 := (div_lt_one hr0).mpr hur
  have hlt : ∑ v, (u / r) ^ H.degree v < ∑ _v : V, (1:ℝ) := by
    refine Finset.sum_lt_sum (fun v _ => pow_le_one₀ hq0 hq1.le) ⟨v₀, Finset.mem_univ _, ?_⟩
    exact pow_lt_one₀ hq0 hq1 (by omega)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlt
  unfold degreePolynomial
  rw [one_div, inv_mul_lt_iff₀ hN, mul_one]
  exact hlt

/-- `π_{H,r}(u) > 1` for `u > r`, provided some vertex has positive degree. -/
theorem one_lt_degreePolynomial [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : 1 ≤ H.maxDegree) {r u : ℝ} (hr0 : 0 < r) (hru : r < u) :
    1 < degreePolynomial H r u := by
  have hm := one_le_card_edges_of_maxDegree H hΔ
  have := nonempty_of_edge H hm
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_one_le_card_edges H hm
  obtain ⟨v₀, hv₀⟩ := H.exists_maximal_degree_vertex
  have hq1 : 1 < u / r := (one_lt_div hr0).mpr hru
  have hlt : ∑ _v : V, (1:ℝ) < ∑ v, (u / r) ^ H.degree v := by
    refine Finset.sum_lt_sum (fun v _ => one_le_pow₀ hq1.le) ⟨v₀, Finset.mem_univ _, ?_⟩
    exact one_lt_pow₀ hq1 (by omega)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hlt
  unfold degreePolynomial
  rw [one_div, lt_inv_mul_iff₀ hN, mul_one]
  exact hlt

/-- `π_{H,r}` is continuous. -/
theorem continuous_degreePolynomial (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ) :
    Continuous (degreePolynomial H r) := by
  unfold degreePolynomial
  fun_prop

/-- `u ↦ π_{H,r}(W(u))` is integrable for a graphon `W`. -/
theorem integrable_degreePolynomial (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ)
    (W : Graphon) : Integrable (fun z : ℝ × ℝ => degreePolynomial H r (W.toFun z.1 z.2)) gμ :=
  W.integrable_comp (continuous_degreePolynomial H r).measurable
    (continuous_degreePolynomial H r).continuousOn

/-- `∫∫ π_{H,r}(W) = (1/N) ∑_v r^{-d_v} M_{d_v}(W)`. -/
theorem integral_degreePolynomial (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ)
    (W : Graphon) :
    ∫ z, degreePolynomial H r (W.toFun z.1 z.2) ∂gμ =
      (1 / (Fintype.card V : ℝ)) *
        ∑ v, (1 / r) ^ H.degree v * (Kernel.ofGraphon W).moment (H.degree v) := by
  unfold degreePolynomial
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun v _ => ?_
    rw [Graphon.moment_natCast, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [div_eq_mul_one_div, mul_pow, mul_comm]
  · intro v _
    exact W.integrable_comp (g := fun t => (t / r) ^ H.degree v) (by fun_prop)
      (by fun_prop)

end UpperTailPhaseBoundaries
