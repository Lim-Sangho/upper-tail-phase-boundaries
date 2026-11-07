import UpperTailPhaseBoundaries.Families.Support.Marginal

/-!
# Conditioning on a set of coordinates

The proofs of `thm:identification` and `thm:edge-joining` condition on the variables of a set `S`
of vertices and integrate the rooted densities `ρ_{B,S}` over them.  This file provides the
measure-theoretic half of that step.

* `Families.identifySplice S x z` — the point of `[0,1]^V` whose `S`-coordinates come from `x` and
  whose other coordinates come from `z`;
* `Families.identifySplice_measurePreserving` — splicing pushes `π ⊗ π` forward to `π`;
* `Families.identifyIntegral_rootedDensity` — **conditioning**: for a weight `g` that depends only
  on the coordinates in `S`, `∫ g(x) ρ_{B,S}(x) dx = ∫ g(u) ∏_{e ∈ E(B)} U(u_a,u_b) du`.  With
  `g = 1` and `B = H` this says `t(H,U) = ∫ ρ_{H,S}`;
* `Families.identifyIntegral_prod_coords` — `∫ ∏_{s ∈ S} f(x_s) dx = (∫ f)^{|S|}`.
-/

namespace UpperTailPhaseBoundaries

namespace Families

open MeasureTheory Real

section Splice

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The point of `[0,1]^V` whose coordinates in `S` are those of `x` and whose remaining
coordinates are those of `z`. -/
def identifySplice (S : Finset V) (x z : V → ℝ) : V → ℝ := fun v => if v ∈ S then x v else z v

omit [Fintype V] in
theorem identifySplice_of_mem (S : Finset V) (x z : V → ℝ) {v : V} (hv : v ∈ S) :
    identifySplice S x z v = x v := if_pos hv

/-- **Splicing is measure preserving**: taking the `S`-coordinates from one independent copy and
the remaining coordinates from another reproduces `π`. -/
theorem identifySplice_measurePreserving (S : Finset V) :
    MeasurePreserving (fun q : (V → ℝ) × (V → ℝ) => identifySplice S q.1 q.2)
      ((Measure.pi fun _ : V => unitμ).prod (Measure.pi fun _ : V => unitμ))
      (Measure.pi fun _ : V => unitμ) := by
  classical
  have hEmp := measurePreserving_piEquivPiSubtypeProd (fun _ : V => unitμ) (fun v => v ∈ S)
  set E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : V => ℝ) (fun v => v ∈ S) with hE
  have h1 := (measurePreserving_fst).comp hEmp
  have h2 := (measurePreserving_snd).comp hEmp
  have h3 := (MeasurePreserving.symm E hEmp).comp (h1.prod h2)
  have heq : (fun q : (V → ℝ) × (V → ℝ) => identifySplice S q.1 q.2)
      = ⇑E.symm ∘ Prod.map (Prod.fst ∘ E) (Prod.snd ∘ E) := by
    funext q
    funext v
    simp only [hE, Function.comp_apply, MeasurableEquiv.piEquivPiSubtypeProd,
      MeasurableEquiv.coe_mk, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_symm_mk,
      MeasurableEquiv.symm_mk, Equiv.coe_fn_mk, identifySplice]
    by_cases hv : v ∈ S <;> simp [hv]
  rw [heq]
  exact h3

variable (U : Kernel) (B : SimpleGraph V) [DecidableRel B.Adj]

omit [DecidableEq V] in
/-- The full edge product of `B`, as a function on `[0,1]^V`. -/
theorem identifyMeasurable_edgeProd :
    Measurable fun u : V → ℝ => ∏ e ∈ B.edgeFinset, edgeVal U.toFun U.symm' u e := by
  refine Finset.measurable_prod _ ?_
  rintro e -
  induction e using Sym2.ind with
  | _ a b =>
    show Measurable fun u : V → ℝ => U.toFun (u a) (u b)
    have hab : Measurable fun u : V → ℝ => (u a, u b) :=
      (measurable_pi_apply a).prodMk (measurable_pi_apply b)
    exact U.meas'.comp hab

omit [DecidableEq V] in
theorem identifyAbs_edgeProd {C : ℝ} (hC : ∀ x y, |U.toFun x y| ≤ C)
    (u : V → ℝ) : |∏ e ∈ B.edgeFinset, edgeVal U.toFun U.symm' u e| ≤ C ^ B.edgeFinset.card := by
  rw [Finset.abs_prod]
  calc ∏ e ∈ B.edgeFinset, |edgeVal U.toFun U.symm' u e|
      ≤ ∏ _e ∈ B.edgeFinset, C := by
        refine Finset.prod_le_prod (fun e _ => abs_nonneg _) fun e _ => ?_
        induction e using Sym2.ind with
        | _ a b => exact hC _ _
    _ = C ^ B.edgeFinset.card := by rw [Finset.prod_const]

/-- **Conditioning on the coordinates in `S`.**  If the weight `g` depends only on the
coordinates in `S`, then `∫ g(x) ρ_{B,S}(x) dx = ∫ g(u) ∏_{ab ∈ E(B)} U(u_a,u_b) du`.  With
`g = 1` this is `t(B,U) = ∫ ρ_{B,S}`. -/
theorem identifyIntegral_rootedDensity (S : Finset V) {g : (V → ℝ) → ℝ} (hgm : Measurable g)
    {Dg : ℝ} (hgb : ∀ u, |g u| ≤ Dg)
    (hgS : ∀ u u' : V → ℝ, (∀ v ∈ S, u v = u' v) → g u = g u') :
    ∫ x : V → ℝ, g x * rootedDensity U B S x ∂(Measure.pi fun _ : V => unitμ)
      = ∫ u : V → ℝ, g u * ∏ e ∈ B.edgeFinset, edgeVal U.toFun U.symm' u e
          ∂(Measure.pi fun _ : V => unitμ) := by
  classical
  obtain ⟨C, hC0, hCb⟩ := kernel_exists_bound U
  set G : (V → ℝ) → ℝ := fun u => ∏ e ∈ B.edgeFinset, edgeVal U.toFun U.symm' u e with hG
  have hGm : Measurable G := identifyMeasurable_edgeProd U B
  have hGb : ∀ u, |G u| ≤ C ^ B.edgeFinset.card := identifyAbs_edgeProd U B hCb
  have hΦ := identifySplice_measurePreserving (V := V) S
  have hΦm : Measurable (fun q : (V → ℝ) × (V → ℝ) => identifySplice S q.1 q.2) := hΦ.measurable
  -- the integrand on the product space
  have hint : Integrable
      (fun q : (V → ℝ) × (V → ℝ) => g (identifySplice S q.1 q.2) * G (identifySplice S q.1 q.2))
      ((Measure.pi fun _ : V => unitμ).prod (Measure.pi fun _ : V => unitμ)) := by
    refine integrable_of_abs_le ((hgm.comp hΦm).mul (hGm.comp hΦm))
      (Dg * C ^ B.edgeFinset.card) fun q => ?_
    rw [abs_mul]
    exact mul_le_mul (hgb _) (hGb _) (abs_nonneg _)
      (le_trans (abs_nonneg _) (hgb (identifySplice S q.1 q.2)))
  -- the pushforward identity
  have step1 : ∫ u, g u * G u ∂(Measure.pi fun _ : V => unitμ)
      = ∫ q : (V → ℝ) × (V → ℝ), g (identifySplice S q.1 q.2) * G (identifySplice S q.1 q.2)
          ∂((Measure.pi fun _ : V => unitμ).prod (Measure.pi fun _ : V => unitμ)) := by
    conv_lhs => rw [← hΦ.map_eq]
    exact integral_map hΦm.aemeasurable (hgm.mul hGm).aestronglyMeasurable
  -- Fubini
  have step2 : ∫ q : (V → ℝ) × (V → ℝ),
      g (identifySplice S q.1 q.2) * G (identifySplice S q.1 q.2) ∂((Measure.pi fun _ : V => unitμ).prod (Measure.pi fun _ : V => unitμ))
      = ∫ x, ∫ z, g (identifySplice S x z) * G (identifySplice S x z) ∂(Measure.pi fun _ : V => unitμ) ∂(Measure.pi fun _ : V => unitμ) :=
    integral_prod _ hint
  -- the inner integral is `g x * ρ_{B,S}(x)`
  have step3 : ∀ x : V → ℝ,
      ∫ z, g (identifySplice S x z) * G (identifySplice S x z) ∂(Measure.pi fun _ : V => unitμ)
        = g x * rootedDensity U B S x := by
    intro x
    have hgx : ∀ z : V → ℝ, g (identifySplice S x z) = g x := fun z =>
      hgS _ _ fun v hv => identifySplice_of_mem S x z hv
    calc ∫ z, g (identifySplice S x z) * G (identifySplice S x z) ∂(Measure.pi fun _ : V => unitμ)
        = ∫ z, g x * G (identifySplice S x z) ∂(Measure.pi fun _ : V => unitμ) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          show g (identifySplice S x z) * G (identifySplice S x z)
            = g x * G (identifySplice S x z)
          rw [hgx z]
      _ = g x * ∫ z, G (identifySplice S x z) ∂(Measure.pi fun _ : V => unitμ) := integral_const_mul _ _
      _ = g x * rootedDensity U B S x := rfl
  rw [step1, step2]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => (step3 x).symm)

/-- `∫ ∏_{s ∈ S} f(x_s) dx = (∫ f)^{|S|}`: the coordinates are independent. -/
theorem identifyIntegral_prod_coords (S : Finset V) (f : ℝ → ℝ) :
    ∫ x : V → ℝ, ∏ s ∈ S, f (x s) ∂(Measure.pi fun _ : V => unitμ)
      = (∫ y, f y ∂unitμ) ^ S.card := by
  classical
  have hrw : ∀ x : V → ℝ, ∏ s ∈ S, f (x s) = ∏ v : V, (if v ∈ S then f (x v) else 1) := by
    intro x
    rw [← Finset.prod_filter]
    congr 1
    ext v
    simp
  calc ∫ x : V → ℝ, ∏ s ∈ S, f (x s) ∂(Measure.pi fun _ : V => unitμ)
      = ∫ x : V → ℝ, ∏ v : V, (fun v => fun y : ℝ => if v ∈ S then f y else 1) v (x v)
          ∂(Measure.pi fun _ : V => unitμ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        exact hrw x
    _ = ∏ v : V, ∫ y, (if v ∈ S then f y else 1) ∂unitμ :=
        integral_fintype_prod_eq_prod (fun v => fun y : ℝ => if v ∈ S then f y else 1)
    _ = ∏ v : V, (if v ∈ S then ∫ y, f y ∂unitμ else 1) := by
        refine Finset.prod_congr rfl fun v _ => ?_
        by_cases hv : v ∈ S <;> simp [hv]
    _ = (∫ y, f y ∂unitμ) ^ S.card := by
        rw [← Finset.prod_filter]
        rw [show (Finset.univ.filter fun v : V => v ∈ S) = S by ext v; simp]
        rw [Finset.prod_const]

omit [DecidableEq V] in
/-- The products of degree moments that occur in `sec:families` are integrable. -/
theorem identifyIntegrable_prod_degreeMoment (hU : ∀ x y, 0 ≤ U.toFun x y) {r q : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) (S : Finset V) :
    Integrable (fun x : V → ℝ => ∏ s ∈ S, U.degreeMoment r (x s) ^ q)
      (Measure.pi fun _ : V => unitμ) := by
  obtain ⟨C, hC0, hCa⟩ := kernel_exists_bound U
  have hC : ∀ x y, U.toFun x y ≤ C := fun x y => (le_abs_self _).trans (hCa x y)
  have hm : Measurable fun x : V → ℝ => ∏ s ∈ S, U.degreeMoment r (x s) ^ q := by
    refine Finset.measurable_prod _ fun s _ => ?_
    exact ((kernel_measurable_degreeMoment U r).comp (measurable_pi_apply s)).pow_const q
  refine integrable_of_abs_le hm (((C ^ r) ^ q) ^ S.card) fun x => ?_
  have hnn : ∀ s : V, 0 ≤ U.degreeMoment r (x s) ^ q :=
    fun s => Real.rpow_nonneg (kernel_degreeMoment_nonneg U hU r (x s)) q
  rw [abs_of_nonneg (Finset.prod_nonneg fun s _ => hnn s)]
  calc ∏ s ∈ S, U.degreeMoment r (x s) ^ q
      ≤ ∏ _s ∈ S, (C ^ r) ^ q := by
        refine Finset.prod_le_prod (fun s _ => hnn s) fun s _ => ?_
        exact Real.rpow_le_rpow (kernel_degreeMoment_nonneg U hU r (x s))
          (kernel_degreeMoment_le U hU hC hr (x s)) hq
    _ = ((C ^ r) ^ q) ^ S.card := Finset.prod_const _

end Splice

end Families

end UpperTailPhaseBoundaries
