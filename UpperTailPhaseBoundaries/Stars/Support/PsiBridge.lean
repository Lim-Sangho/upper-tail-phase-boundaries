import Mathlib

/-!
# The bridge function `Ψ`

The proof of `prop:star-strict` for `k = 3` bounds the variance contribution `𝒱₃` from below by
the explicit function

`Ψ(s) = ∫_s^r (x - s) W(x) dx`,  `W(x) = 9x³/((1-x)(1+2x)²)`,

which satisfies `Ψ(r) = Ψ'(r) = 0` and `Ψ'' = W`.  The two halves of the argument — the bound
`𝒱₃ ≥ Ψ` coming from `lem:K13-C-curvature`, and the bound `S₃ + Ψ > 0` coming from
`lem:K13-B-bound` — are then carried out in their own parametrizations.  Only `Ψ(r) = Ψ'(r) = 0`
and `Ψ'' = W` are used, so `Ψ` is defined here through iterated interval integrals rather than
by an explicit antiderivative.
-/

namespace UpperTailPhaseBoundaries.Stars

/-- `W(x) = 9x³/((1-x)(1+2x)²)`, the lower bound for `𝒱₃''` of `lem:K13-C-curvature`. -/
noncomputable def curvW (x : ℝ) : ℝ := 9 * x ^ 3 / ((1 - x) * (1 + 2 * x) ^ 2)

theorem curvW_den_ne {x : ℝ} (_hx0 : 0 < x) (hx1 : x < 1) : (1 - x) * (1 + 2 * x) ^ 2 ≠ 0 := by
  have : (0:ℝ) < 1 - x := by linarith
  positivity

theorem continuousAt_curvW {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : ContinuousAt curvW x := by
  unfold curvW
  have hn : ContinuousAt (fun y : ℝ => 9 * y ^ 3) x := by fun_prop
  have hd : ContinuousAt (fun y : ℝ => (1 - y) * (1 + 2 * y) ^ 2) x := by fun_prop
  exact hn.div hd (curvW_den_ne hx0 hx1)

theorem continuousOn_curvW : ContinuousOn curvW (Set.Ioo (0:ℝ) 1) := fun _ hx =>
  (continuousAt_curvW hx.1 hx.2).continuousWithinAt

theorem curvW_nonneg {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ curvW x := by
  unfold curvW
  have : (0:ℝ) ≤ 1 - x := by linarith
  positivity

theorem uIcc_subset_unit {s r : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    Set.uIcc s r ⊆ Set.Ioo (0:ℝ) 1 :=
  (Set.ordConnected_Ioo).uIcc_subset hs hr

theorem intervalIntegrable_curvW {s r : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hr : r ∈ Set.Ioo (0:ℝ) 1) : IntervalIntegrable curvW MeasureTheory.volume s r :=
  ContinuousOn.intervalIntegrable (continuousOn_curvW.mono (uIcc_subset_unit hs hr))

/-- `Ψ'(s) = ∫_r^s W`. -/
noncomputable def psi1 (r s : ℝ) : ℝ := ∫ x in r..s, curvW x

/-- `Ψ(s) = ∫_r^s Ψ'`. -/
noncomputable def psi (r s : ℝ) : ℝ := ∫ x in r..s, psi1 r x

@[simp] theorem psi1_self (r : ℝ) : psi1 r r = 0 := by simp [psi1]

@[simp] theorem psi_self (r : ℝ) : psi r r = 0 := by simp [psi]

theorem hasDerivAt_psi1 {r s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (psi1 r) (curvW s) s := by
  have hmeas : StronglyMeasurableAtFilter curvW (nhds s) MeasureTheory.volume :=
    ⟨Set.Ioo (0:ℝ) 1, Ioo_mem_nhds hs.1 hs.2, (continuousOn_curvW.aestronglyMeasurable
      measurableSet_Ioo)⟩
  exact intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_curvW hs hr).symm) hmeas (continuousAt_curvW hs.1 hs.2)

theorem continuousOn_psi1 (r : ℝ) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    ContinuousOn (psi1 r) (Set.Ioo (0:ℝ) 1) := fun _ hx =>
  ((hasDerivAt_psi1 hx hr).continuousAt).continuousWithinAt

theorem hasDerivAt_psi {r s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (hr : r ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt (psi r) (psi1 r s) s := by
  have hint : IntervalIntegrable (psi1 r) MeasureTheory.volume r s :=
    ContinuousOn.intervalIntegrable ((continuousOn_psi1 r hr).mono (uIcc_subset_unit hr hs))
  have hmeas : StronglyMeasurableAtFilter (psi1 r) (nhds s) MeasureTheory.volume :=
    ⟨Set.Ioo (0:ℝ) 1, Ioo_mem_nhds hs.1 hs.2,
      ((continuousOn_psi1 r hr).aestronglyMeasurable measurableSet_Ioo)⟩
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    ((hasDerivAt_psi1 hs hr).continuousAt)

end UpperTailPhaseBoundaries.Stars
