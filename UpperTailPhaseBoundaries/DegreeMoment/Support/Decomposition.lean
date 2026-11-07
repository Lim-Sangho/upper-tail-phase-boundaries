import UpperTailPhaseBoundaries.DegreeMoment.Support.DegreePolynomial

/-!
# The boundary decomposition `eq:boundary-decomposition`

With `π'_{H,r}(r) = 2m/(Nr)`:

* `Jp_eq_decomposition` — pointwise,
  `J_r(u) = Z(u) + (κ/π'_{H,r}(r))(π_{H,r}(u) - 1) + κ(r - u)`;
* `Ip_sub_eq_decomposition` — integrated,
  `I_r(W) - κ(r - e(W)) = ∫∫ Z(W) + (κ/π'_{H,r}(r))(∫∫ π_{H,r}(W) - 1)`;
* `boundaryZeroFunction_kappaStar_nonneg` — `Z_{H,r} ≥ 0` on `[0,1]` by the definition of
  `κ*_H(r)`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`eq:boundary-decomposition`, pointwise.** -/
theorem Jp_eq_decomposition (H : SimpleGraph V) [DecidableRel H.Adj]
    (hm : 1 ≤ H.edgeFinset.card) {r : ℝ} (hr0 : 0 < r) (κ u : ℝ) :
    Jp r u = boundaryZeroFunction H r κ u +
      κ / (2 * H.edgeFinset.card / (Fintype.card V * r)) * (degreePolynomial H r u - 1) +
      κ * (r - u) := by
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast card_pos_of_one_le_card_edges H hm
  have hm' : (0:ℝ) < H.edgeFinset.card := by exact_mod_cast hm
  unfold boundaryZeroFunction
  rw [DHr_eq_degreePolynomial H hm hr0]
  field_simp
  ring

omit [DecidableEq V] in
/-- `u ↦ Z(W(u))` is integrable for a graphon `W`. -/
theorem integrable_boundaryZeroFunction (H : SimpleGraph V) [DecidableRel H.Adj] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (κ : ℝ) (W : Graphon) :
    Integrable (fun z : ℝ × ℝ => boundaryZeroFunction H r κ (W.toFun z.1 z.2)) gμ := by
  unfold boundaryZeroFunction
  exact W.integrable_comp ((measurable_Jp r).sub
      (measurable_const.mul (continuous_DHr H r).measurable))
    ((continuousOn_Jp_Icc hr0 hr1).sub
      (continuousOn_const.mul (continuous_DHr H r).continuousOn))

/-- **`eq:boundary-decomposition`.**
`I_r(W) - κ(r - e(W)) = ∫∫ Z(W) + (κ/π'_{H,r}(r))(∫∫ π_{H,r}(W) - 1)`. -/
theorem Ip_sub_eq_decomposition (H : SimpleGraph V) [DecidableRel H.Adj]
    (hm : 1 ≤ H.edgeFinset.card) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (κ : ℝ) (W : Graphon) :
    W.Ip r - κ * (r - W.edgeDensity) =
      (∫ z, boundaryZeroFunction H r κ (W.toFun z.1 z.2) ∂gμ) +
        κ / (2 * H.edgeFinset.card / (Fintype.card V * r)) *
          ((∫ z, degreePolynomial H r (W.toFun z.1 z.2) ∂gμ) - 1) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = κ / (2 * H.edgeFinset.card / (Fintype.card V * r)) :=
    ⟨_, rfl⟩
  rw [← hc]
  have hZ := integrable_boundaryZeroFunction H hr0 hr1 κ W
  have hπ := integrable_degreePolynomial H r W
  have hW := W.integrable_self
  have hsplit : W.Ip r = ∫ z, (boundaryZeroFunction H r κ (W.toFun z.1 z.2) +
      (c * (degreePolynomial H r (W.toFun z.1 z.2) - 1) + κ * (r - W.toFun z.1 z.2))) ∂gμ := by
    unfold Graphon.Ip
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only
    rw [Jp_eq_decomposition H hm hr0 κ, hc]
    ring
  have hi1 : Integrable (fun z : ℝ × ℝ => c * (degreePolynomial H r (W.toFun z.1 z.2) - 1)) gμ :=
    (hπ.sub (integrable_const 1)).const_mul c
  have hi2 : Integrable (fun z : ℝ × ℝ => κ * (r - W.toFun z.1 z.2)) gμ :=
    ((integrable_const r).sub hW).const_mul κ
  have hi12 : Integrable (fun z : ℝ × ℝ => c * (degreePolynomial H r (W.toFun z.1 z.2) - 1) +
      κ * (r - W.toFun z.1 z.2)) gμ := hi1.add hi2
  rw [hsplit, integral_add hZ hi12, integral_add hi1 hi2, integral_const_mul,
    integral_const_mul, integral_sub hπ (integrable_const 1), integral_sub (integrable_const r) hW]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  unfold Graphon.edgeDensity
  ring

/-- **`Z_{H,r} ≥ 0` on `[0,1]`**, by the definition of `κ*_H(r)` as an infimum. -/
theorem boundaryZeroFunction_kappaStar_nonneg (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : 2 ≤ H.maxDegree) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∀ u ∈ Set.Icc (0:ℝ) 1, 0 ≤ boundaryZeroFunction H r (kappaStar H r) u := by
  intro u hu
  rcases eq_or_ne u r with rfl | hne
  · rw [boundaryZeroFunction_self H hr0 hr1]
  obtain ⟨hD, -, hbdd⟩ := kappaStar_pos H hΔ hr0 hr1
  have hle : kappaStar H r ≤ 2 * Jp r u / DHr H r u :=
    csInf_le hbdd ⟨u, ⟨hu, hne⟩, rfl⟩
  have h2 := (le_div_iff₀ (hD u hu hne)).mp hle
  unfold boundaryZeroFunction
  linarith

end UpperTailPhaseBoundaries
