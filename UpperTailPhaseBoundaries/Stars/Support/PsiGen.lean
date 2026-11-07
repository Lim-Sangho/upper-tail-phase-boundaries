import Mathlib

/-!
# Bridge functions with a general curvature

This is the general form of `PsiBridge.lean`.  For a function `w` continuous on `(0,1)` and
`r ∈ (0,1)`, the bridge function

`Ψ_w(s) = ∫_r^s ∫_r^x w`

satisfies `Ψ_w(r) = Ψ_w'(r) = 0` and `Ψ_w'' = w` on `(0,1)`.  The proof of `prop:star-strict`
for `k = 4` uses it with the lower bound `w` for `𝒱₄''` extracted from `lem:K14-C-curvature`.

The main result `gpsi_le_of_curv` is the comparison argument: if a function `V` is given in a
parametrization `x ↦ σ(x)` together with its first two derivatives with respect to `σ`, and the
second one dominates `w ∘ σ`, then `V ≥ Ψ_w ∘ σ` on `[0,r]`, provided `σ(r) = r` and
`V`, `V'` vanish at `r`.
-/

namespace UpperTailPhaseBoundaries.Stars

open Set

/-- `Ψ_w'(s) = ∫_r^s w`. -/
noncomputable def gpsi1 (w : ℝ → ℝ) (r s : ℝ) : ℝ := ∫ x in r..s, w x

/-- `Ψ_w(s) = ∫_r^s Ψ_w'`. -/
noncomputable def gpsi (w : ℝ → ℝ) (r s : ℝ) : ℝ := ∫ x in r..s, gpsi1 w r x

/-- `Ψ_w'(r) = 0`. -/
@[simp] theorem gpsi1_self (w : ℝ → ℝ) (r : ℝ) : gpsi1 w r r = 0 := by simp [gpsi1]

/-- `Ψ_w(r) = 0`. -/
@[simp] theorem gpsi_self (w : ℝ → ℝ) (r : ℝ) : gpsi w r r = 0 := by simp [gpsi]

section

variable {w : ℝ → ℝ}

/-- `Ψ_w'' = w` on `(0,1)`. -/
theorem hasDerivAt_gpsi1 (hw : ContinuousOn w (Ioo (0:ℝ) 1)) {r s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) 1) : HasDerivAt (gpsi1 w r) (w s) s := by
  have hint : IntervalIntegrable w MeasureTheory.volume r s :=
    ContinuousOn.intervalIntegrable (hw.mono ((ordConnected_Ioo).uIcc_subset hr hs))
  have hmeas : StronglyMeasurableAtFilter w (nhds s) MeasureTheory.volume :=
    ⟨Ioo (0:ℝ) 1, Ioo_mem_nhds hs.1 hs.2, hw.aestronglyMeasurable measurableSet_Ioo⟩
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    (hw.continuousAt (Ioo_mem_nhds hs.1 hs.2))

/-- `Ψ_w'` is continuous on `(0,1)`. -/
theorem continuousOn_gpsi1 (hw : ContinuousOn w (Ioo (0:ℝ) 1)) {r : ℝ}
    (hr : r ∈ Ioo (0:ℝ) 1) : ContinuousOn (gpsi1 w r) (Ioo (0:ℝ) 1) := fun _ hx =>
  ((hasDerivAt_gpsi1 hw hx hr).continuousAt).continuousWithinAt

/-- The derivative of `Ψ_w` is `Ψ_w'` on `(0,1)`. -/
theorem hasDerivAt_gpsi (hw : ContinuousOn w (Ioo (0:ℝ) 1)) {r s : ℝ} (hs : s ∈ Ioo (0:ℝ) 1)
    (hr : r ∈ Ioo (0:ℝ) 1) : HasDerivAt (gpsi w r) (gpsi1 w r s) s := by
  have hint : IntervalIntegrable (gpsi1 w r) MeasureTheory.volume r s :=
    ContinuousOn.intervalIntegrable
      ((continuousOn_gpsi1 hw hr).mono ((ordConnected_Ioo).uIcc_subset hr hs))
  have hmeas : StronglyMeasurableAtFilter (gpsi1 w r) (nhds s) MeasureTheory.volume :=
    ⟨Ioo (0:ℝ) 1, Ioo_mem_nhds hs.1 hs.2,
      ((continuousOn_gpsi1 hw hr).aestronglyMeasurable measurableSet_Ioo)⟩
  exact intervalIntegral.integral_hasDerivAt_right hint hmeas
    ((hasDerivAt_gpsi1 hw hs hr).continuousAt)

/-- **The comparison with the bridge function.**  Let `σ` map `[0,r]` into `(0,1)` with
`σ(r) = r` and `σ' ≥ 0`.  If `V' = E σ'`, `E' = C σ'`, `V(r) = E(r) = 0` and `C ≥ w ∘ σ` on
`[0,r]`, then `Ψ_w(σ(x)) ≤ V(x)` on `[0,r]`. -/
theorem gpsi_le_of_curv (hw : ContinuousOn w (Ioo (0:ℝ) 1)) {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1)
    {σ σ' V E C : ℝ → ℝ} (hσmem : ∀ x ∈ Icc 0 r, σ x ∈ Ioo (0:ℝ) 1) (hσr : σ r = r)
    (hVr : V r = 0) (hEr : E r = 0)
    (hσ : ∀ x ∈ Icc 0 r, HasDerivAt σ (σ' x) x) (hσ' : ∀ x ∈ Icc 0 r, 0 ≤ σ' x)
    (hV : ∀ x ∈ Icc 0 r, HasDerivAt V (E x * σ' x) x)
    (hE : ∀ x ∈ Icc 0 r, HasDerivAt E (C x * σ' x) x)
    (hC : ∀ x ∈ Icc 0 r, w (σ x) ≤ C x) :
    ∀ a ∈ Icc 0 r, gpsi w r (σ a) ≤ V a := by
  have hr0 : 0 ≤ r := hr.1.le
  -- `E - Ψ_w' ∘ σ` is nondecreasing and vanishes at `r`
  have hEderiv : ∀ x ∈ Icc 0 r, HasDerivAt (fun y => E y - gpsi1 w r (σ y))
      ((C x - w (σ x)) * σ' x) x := by
    intro x hx
    have h2 : HasDerivAt (fun y => gpsi1 w r (σ y)) (w (σ x) * σ' x) x :=
      (hasDerivAt_gpsi1 hw (hσmem x hx) hr).comp x (hσ x hx)
    exact ((hE x hx).sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn (fun y => E y - gpsi1 w r (σ y)) (Icc 0 r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 r) ?_ ?_ ?_
    · intro x hx
      exact ((hEderiv x hx).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hEderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Icc 0 r := ⟨hx.1.le, hx.2.le⟩
      rw [(hEderiv x hx').deriv]
      exact mul_nonneg (by linarith [hC x hx']) (hσ' x hx')
  have hEle : ∀ x ∈ Icc 0 r, E x - gpsi1 w r (σ x) ≤ 0 := by
    intro x hx
    have := hmono hx ⟨hr0, le_rfl⟩ hx.2
    simpa [hσr, hEr] using this
  -- hence `V - Ψ_w ∘ σ` is nonincreasing and vanishes at `r`
  have hDderiv : ∀ x ∈ Icc 0 r, HasDerivAt (fun y => V y - gpsi w r (σ y))
      ((E x - gpsi1 w r (σ x)) * σ' x) x := by
    intro x hx
    have h2 : HasDerivAt (fun y => gpsi w r (σ y)) (gpsi1 w r (σ x) * σ' x) x :=
      (hasDerivAt_gpsi hw (hσmem x hx) hr).comp x (hσ x hx)
    exact ((hV x hx).sub h2).congr_deriv (by ring)
  have hanti : AntitoneOn (fun y => V y - gpsi w r (σ y)) (Icc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r) ?_ ?_ ?_
    · intro x hx
      exact ((hDderiv x hx).continuousAt).continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      exact ((hDderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt).differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' : x ∈ Icc 0 r := ⟨hx.1.le, hx.2.le⟩
      rw [(hDderiv x hx').deriv]
      exact mul_nonpos_iff.mpr (Or.inr ⟨hEle x hx', hσ' x hx'⟩)
  intro a ha
  have := hanti ha ⟨hr0, le_rfl⟩ ha.2
  simp only [hσr, hVr, gpsi_self] at this
  linarith

end

end UpperTailPhaseBoundaries.Stars
