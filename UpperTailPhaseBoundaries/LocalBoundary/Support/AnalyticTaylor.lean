import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Constructions

/-!
# A real-analytic implicit function theorem and a second-order Taylor bound

* `analytic_implicit` / `analytic_implicit_scalar` — the real-analytic implicit function theorem,
  copied from the companion formalization `UpperTailRegularBipodality/LZBoundary/AnalyticIFT.lean`
  (namespace renamed);
* `AnalyticAt.taylor_bound` — a function analytic at `x₀` with derivative `c` there satisfies
  `|f(x) - f(x₀) - c(x - x₀)| ≤ C (x - x₀)²` near `x₀`.
-/

open Filter Topology

namespace UpperTailPhaseBoundaries

/-- **Real-analytic implicit function theorem.**

Given `F : E → P → E` jointly analytic at `(z₀, p₀)`, a base solution `F z₀ p₀ = 0`, and an
invertible partial `z`-derivative `L` (a continuous linear equiv with
`HasStrictFDerivAt (fun z => F z p₀) L z₀`), there is an analytic map `z : P → E` through
`z₀` solving `F (z p) p = 0` near `p₀`. -/
theorem analytic_implicit {E P : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {F : E → P → E} {z₀ : E} {p₀ : P}
    (hF : AnalyticAt ℝ (fun w : E × P => F w.1 w.2) (z₀, p₀))
    (hF0 : F z₀ p₀ = 0)
    (L : E ≃L[ℝ] E)
    (hL : HasStrictFDerivAt (fun z : E => F z p₀) (L : E →L[ℝ] E) z₀) :
    ∃ z : P → E,
      z p₀ = z₀ ∧
      (∀ᶠ p in 𝓝 p₀, F (z p) p = 0) ∧
      AnalyticAt ℝ z p₀ := by
  classical
  set Φ : E × P → E × P := fun w => (F w.1 w.2, w.2) with hΦdef
  set Fjoint : E × P → E := fun w => F w.1 w.2 with hFjdef
  set G : (E × P) →L[ℝ] E := fderiv ℝ Fjoint (z₀, p₀) with hGdef
  have hGstrict : HasStrictFDerivAt Fjoint G (z₀, p₀) := hF.hasStrictFDerivAt
  set inlCLM : E →L[ℝ] (E × P) :=
    (ContinuousLinearMap.id ℝ E).prod (0 : E →L[ℝ] P) with hinldef
  have hincl : HasStrictFDerivAt (fun z : E => (z, p₀)) inlCLM z₀ :=
    (hasStrictFDerivAt_id z₀).prodMk (hasStrictFDerivAt_const p₀ z₀)
  have hrestr : HasStrictFDerivAt (fun z : E => F z p₀) (G.comp inlCLM) z₀ := by
    have := hGstrict.comp z₀ hincl
    simpa [hFjdef] using this
  have hGL : G.comp inlCLM = (L : E →L[ℝ] E) :=
    hrestr.hasFDerivAt.unique hL.hasFDerivAt
  set inrCLM : P →L[ℝ] (E × P) :=
    (0 : P →L[ℝ] E).prod (ContinuousLinearMap.id ℝ P) with hinrdef
  set B : P →L[ℝ] E := G.comp inrCLM with hBdef
  have hGdecomp : ∀ w : E × P, G w = L w.1 + B w.2 := by
    intro w
    have hsplit : w = inlCLM w.1 + inrCLM w.2 := by
      simp [hinldef, hinrdef]
    calc
      G w = G (inlCLM w.1 + inrCLM w.2) := by rw [← hsplit]
      _ = G (inlCLM w.1) + G (inrCLM w.2) := by rw [map_add]
      _ = (G.comp inlCLM) w.1 + (G.comp inrCLM) w.2 := by
            simp [ContinuousLinearMap.comp_apply]
      _ = L w.1 + B w.2 := by simp only [hGL, hBdef, ContinuousLinearEquiv.coe_coe]
  set DΦ : ((E × P)) →L[ℝ] (E × P) :=
    G.prod (ContinuousLinearMap.snd ℝ E P) with hDΦdef
  have hΦstrict : HasStrictFDerivAt Φ DΦ (z₀, p₀) := by
    have h2 : HasStrictFDerivAt (fun w : E × P => w.2)
        (ContinuousLinearMap.snd ℝ E P) (z₀, p₀) := hasStrictFDerivAt_snd
    have := hGstrict.prodMk h2
    simpa [hΦdef, hFjdef, hDΦdef] using this
  set Ψ : (E × P) →L[ℝ] (E × P) :=
    ((L.symm : E →L[ℝ] E).comp
        ((ContinuousLinearMap.fst ℝ E P)
          - B.comp (ContinuousLinearMap.snd ℝ E P))).prod
      (ContinuousLinearMap.snd ℝ E P) with hΨdef
  have hΨapply : ∀ w : E × P, Ψ w = (L.symm (w.1 - B w.2), w.2) := by
    intro w
    simp [hΨdef, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply]
  have hDΦapply : ∀ w : E × P, DΦ w = (G w, w.2) := by
    intro w
    simp [hDΦdef, ContinuousLinearMap.prod_apply]
  have hleft : Function.LeftInverse Ψ DΦ := by
    intro w
    rw [hDΦapply w, hΨapply]
    simp only
    have : G w - B w.2 = L w.1 := by rw [hGdecomp w]; abel
    rw [this]
    simp
  have hright : Function.RightInverse Ψ DΦ := by
    intro w
    rw [hΨapply w, hDΦapply]
    simp only
    have hG' : G (L.symm (w.1 - B w.2), w.2) = w.1 := by
      rw [hGdecomp]
      simp
    rw [hG']
  set DΦcle : (E × P) ≃L[ℝ] (E × P) :=
    ContinuousLinearEquiv.equivOfInverse DΦ Ψ hleft hright with hDΦcledef
  have hcle_coe : (DΦcle : (E × P) →L[ℝ] (E × P)) = DΦ := rfl
  have hΦstrict' : HasStrictFDerivAt Φ (DΦcle : (E × P) →L[ℝ] (E × P)) (z₀, p₀) := by
    rw [hcle_coe]; exact hΦstrict
  set R : OpenPartialHomeomorph (E × P) (E × P) :=
    hΦstrict'.toOpenPartialHomeomorph Φ with hRdef
  have hRcoe : (R : (E × P) → (E × P)) = Φ := rfl
  have hsrc : (z₀, p₀) ∈ R.source := hΦstrict'.mem_toOpenPartialHomeomorph_source
  have hΦ0 : Φ (z₀, p₀) = (0, p₀) := by simp [hΦdef, hF0]
  have hΦanalytic : AnalyticAt ℝ Φ (z₀, p₀) := by
    have hsnd : AnalyticAt ℝ (fun w : E × P => w.2) (z₀, p₀) := analyticAt_snd
    have := hF.prod hsnd
    simpa [hΦdef, hFjdef] using this
  have hfderivΦ : fderiv ℝ Φ (z₀, p₀) = (DΦcle : (E × P) →L[ℝ] (E × P)) :=
    hΦstrict'.hasFDerivAt.fderiv
  have hsymm_analytic : AnalyticAt ℝ R.symm (R (z₀, p₀)) := by
    apply R.analyticAt_symm' hsrc
    · rw [hRcoe]; exact hΦanalytic
    · rw [hRcoe]; exact hfderivΦ
  rw [hRcoe, hΦ0] at hsymm_analytic
  refine ⟨fun p => (R.symm ((0 : E), p)).1, ?_, ?_, ?_⟩
  · have hinv : R.symm (Φ (z₀, p₀)) = (z₀, p₀) := by
      rw [← hRcoe]; exact R.left_inv hsrc
    rw [hΦ0] at hinv
    show (R.symm ((0 : E), p₀)).1 = z₀
    rw [hinv]
  · have hev : ∀ᶠ y in 𝓝 (R (z₀, p₀)), R (R.symm y) = y :=
      R.eventually_right_inverse' hsrc
    rw [hRcoe, hΦ0] at hev
    have hcont : ContinuousAt (fun p : P => ((0 : E), p)) p₀ := by fun_prop
    have hpull : ∀ᶠ p in 𝓝 p₀, Φ (R.symm ((0 : E), p)) = ((0 : E), p) := by
      have := hcont.eventually hev
      simpa using this
    filter_upwards [hpull] with p hp
    have hp1 : (Φ (R.symm ((0 : E), p))).1 = (0 : E) := by rw [hp]
    have hp2 : (R.symm ((0 : E), p)).2 = p := by
      have := congrArg Prod.snd hp
      simpa [hΦdef] using this
    have : F (R.symm ((0 : E), p)).1 (R.symm ((0 : E), p)).2 = (0 : E) := by
      have := hp1
      simpa [hΦdef] using this
    rw [hp2] at this
    exact this
  · have hmap : AnalyticAt ℝ (fun p : P => ((0 : E), p)) p₀ := by
      apply AnalyticAt.prod
      · exact analyticAt_const
      · exact analyticAt_id
    have hcomp : AnalyticAt ℝ (fun p : P => R.symm ((0 : E), p)) p₀ :=
      hsymm_analytic.comp hmap
    exact analyticAt_fst.comp hcomp

/-- Multiplication by a nonzero scalar, as a continuous linear automorphism of `ℝ`. -/
noncomputable def mulCLE {c : ℝ} (hc : c ≠ 0) : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.equivOfInverse
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c)
    (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c⁻¹)
    (fun x => by simp [ContinuousLinearMap.smulRight_apply, mul_assoc,
      mul_inv_cancel₀ hc])
    (fun x => by simp [ContinuousLinearMap.smulRight_apply, mul_assoc,
      inv_mul_cancel₀ hc])

/-- `mulCLE` is multiplication by `c`. -/
@[simp] theorem mulCLE_coe {c : ℝ} (hc : c ≠ 0) :
    (mulCLE hc : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c := rfl

/-- **Real-analytic implicit function theorem, one scalar equation and one scalar unknown.** -/
theorem analytic_implicit_scalar {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {F : ℝ → P → ℝ} {z₀ c : ℝ} {p₀ : P}
    (hF : AnalyticAt ℝ (fun w : ℝ × P => F w.1 w.2) (z₀, p₀))
    (hF0 : F z₀ p₀ = 0)
    (hc : c ≠ 0)
    (hL : HasStrictDerivAt (fun z : ℝ => F z p₀) c z₀) :
    ∃ z : P → ℝ, z p₀ = z₀ ∧ (∀ᶠ p in 𝓝 p₀, F (z p) p = 0) ∧ AnalyticAt ℝ z p₀ := by
  refine analytic_implicit hF hF0 (mulCLE hc) ?_
  rw [mulCLE_coe hc]
  exact hL.hasStrictFDerivAt

/-- **Chain rule along the curve `t ↦ (t, s t)`.**  If `F` is differentiable at `(x, y)` with
partial derivatives `A` (in the first variable) and `B` (in the second), and `s` has derivative
`S` at `x` with `s x = y`, then `t ↦ F (t, s t)` has derivative `A + B S` at `x`. -/
theorem hasDerivAt_comp_curve {F : ℝ × ℝ → ℝ} {x y S A B : ℝ}
    (hF : DifferentiableAt ℝ F (x, y))
    (h1 : HasDerivAt (fun t : ℝ => F (t, y)) A x)
    (h2 : HasDerivAt (fun z : ℝ => F (x, z)) B y)
    {s : ℝ → ℝ} (hs : HasDerivAt s S x) (hsy : s x = y) :
    HasDerivAt (fun t : ℝ => F (t, s t)) (A + B * S) x := by
  have hL : HasFDerivAt F (fderiv ℝ F (x, y)) (x, y) := hF.hasFDerivAt
  have hA : A = fderiv ℝ F (x, y) (1, 0) := by
    have hg : HasDerivAt (fun t : ℝ => (t, y)) ((1 : ℝ), (0:ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact h1.unique (hL.comp_hasDerivAt x hg)
  have hB : B = fderiv ℝ F (x, y) (0, 1) := by
    have hg : HasDerivAt (fun z : ℝ => (x, z)) ((0:ℝ), (1:ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact h2.unique (hL.comp_hasDerivAt y hg)
  have hL2 : HasFDerivAt F (fderiv ℝ F (x, y)) (x, s x) := by rw [hsy]; exact hL
  have hg : HasDerivAt (fun t : ℝ => (t, s t)) ((1:ℝ), S) x := (hasDerivAt_id x).prodMk hs
  have hcomp : HasDerivAt (fun t : ℝ => F (t, s t)) (fderiv ℝ F (x, y) ((1:ℝ), S)) x :=
    hL2.comp_hasDerivAt x hg
  have hlin : fderiv ℝ F (x, y) ((1:ℝ), S) = A + B * S := by
    have hsplit : ((1:ℝ), S) = ((1:ℝ), (0:ℝ)) + S • ((0:ℝ), (1:ℝ)) := by
      simp
    rw [hsplit, map_add, map_smul, ← hA, ← hB, smul_eq_mul, mul_comm]
  rwa [hlin] at hcomp

/-- **Second-order Taylor bound for an analytic function.**  If `f` is analytic at `x₀` with
`f'(x₀) = c`, then `|f(x) - f(x₀) - c(x - x₀)| ≤ C(x-x₀)²` for `x` near `x₀`. -/
theorem AnalyticAt.taylor_bound {f : ℝ → ℝ} {x₀ c : ℝ} (hf : AnalyticAt ℝ f x₀)
    (hd : HasDerivAt f c x₀) :
    ∃ C : ℝ, ∀ᶠ x in 𝓝 x₀, |f x - f x₀ - c * (x - x₀)| ≤ C * (x - x₀) ^ 2 := by
  obtain ⟨p, hp⟩ := hf
  have hcoef1 : ∀ y : ℝ, p 1 (fun _ => y) = c * y := by
    intro y
    have h1 : HasFDerivAt f (continuousMultilinearCurryFin1 ℝ ℝ ℝ (p 1)) x₀ := hp.hasFDerivAt
    have h2 : (continuousMultilinearCurryFin1 ℝ ℝ ℝ (p 1)) = (ContinuousLinearMap.smulRight
        (1 : ℝ →L[ℝ] ℝ) c) := h1.unique hd
    have := congrArg (fun L : ℝ →L[ℝ] ℝ => L y) h2
    simpa [continuousMultilinearCurryFin1_apply, mul_comm] using this
  have hpart : ∀ y : ℝ, p.partialSum 2 y = f x₀ + c * y := by
    intro y
    rw [FormalMultilinearSeries.partialSum]
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [hp.coeff_zero, hcoef1]
  have hO := hp.isBigO_sub_partialSum_pow 2
  rw [Asymptotics.isBigO_iff] at hO
  obtain ⟨C, hC⟩ := hO
  refine ⟨C, ?_⟩
  have hmem : ∀ᶠ y in 𝓝 (0:ℝ), ‖f (x₀ + y) - p.partialSum 2 y‖ ≤ C * ‖‖y‖ ^ 2‖ := hC
  have hshift : Tendsto (fun x : ℝ => x - x₀) (𝓝 x₀) (𝓝 0) := by
    simpa using (Filter.tendsto_id (x := 𝓝 x₀)).sub_const x₀
  filter_upwards [hshift.eventually hmem] with x hx
  have hxx : x₀ + (x - x₀) = x := by ring
  rw [hxx, hpart] at hx
  have h1 : ‖f x - (f x₀ + c * (x - x₀))‖ = |f x - f x₀ - c * (x - x₀)| := by
    rw [Real.norm_eq_abs]; ring_nf
  have h2 : C * ‖‖x - x₀‖ ^ 2‖ = C * (x - x₀) ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq_abs]
  rw [h1, h2] at hx
  exact hx

end UpperTailPhaseBoundaries
