import UpperTailPhaseBoundaries.Paths.Support.PathGraph

/-!
# The homomorphism density of a path as an iterated kernel integral (`sec:paths`)

`t(P_{L+1}, U) = ∫ U(x_0,x_1) ⋯ U(x_{L-1},x_L)`, the `L`-fold iterated kernel applied to the
constant function `1`.  This file also records `t(P_3,W) = ∫ d_W²` and the bound
`t(P_{L+1},W) ≤ r^{L-1} e(W)` for `W ≤ r` almost everywhere.
-/

namespace UpperTailPhaseBoundaries.Paths

open UpperTailPhaseBoundaries MeasureTheory

/-- **`t(P_{L+1}, U)` as an iterated kernel integral**, for a kernel. -/
theorem kernel_tDensity_pathGraph (U : Kernel) (L : ℕ)
    [DecidableRel (SimpleGraph.pathGraph (L + 1)).Adj] :
    U.tDensity (SimpleGraph.pathGraph (L + 1))
      = ∫ x : Fin (L + 1) → ℝ, ∏ i : Fin L, U.toFun (x i.castSucc) (x i.succ)
        ∂(Measure.pi fun _ => unitμ) := by
  unfold Kernel.tDensity
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show (∏ e ∈ (SimpleGraph.pathGraph (L + 1)).edgeFinset, edgeVal U.toFun U.symm' x e)
      = ∏ i : Fin L, U.toFun (x i.castSucc) (x i.succ)
  rw [edgeFinset_pathGraph L,
    Finset.prod_image (fun i _ j _ h => consecutivePair_injective L h)]
  rfl

/-- **`t(P_{L+1}, W)` as an iterated kernel integral**, for a graphon. -/
theorem tDensity_pathGraph (W : Graphon) (L : ℕ)
    [DecidableRel (SimpleGraph.pathGraph (L + 1)).Adj] :
    W.tDensity (SimpleGraph.pathGraph (L + 1))
      = ∫ x : Fin (L + 1) → ℝ, ∏ i : Fin L, W.toFun (x i.castSucc) (x i.succ)
        ∂(Measure.pi fun _ => unitμ) := by
  rw [← Kernel.tDensity_ofGraphon W]
  exact kernel_tDensity_pathGraph (Kernel.ofGraphon W) L

/-- The two-coordinate integral over `Measure.pi` is the integral over `gμ`. -/
theorem integral_pair_pi (U : Kernel) :
    ∫ x : Fin 2 → ℝ, U.toFun (x 0) (x 1) ∂(Measure.pi fun _ => unitμ)
      = ∫ z, U.toFun z.1 z.2 ∂gμ :=
  integral_pi_pair (V := Fin 2) (a := 0) (b := 1) (by decide)
    (g := fun z : ℝ × ℝ => U.toFun z.1 z.2) U.meas'

/-- **`t(P_3, W) = ∫ d_W²`**: the density of the two-edge path is the second moment of the
degree function. -/
theorem tDensity_pathGraph_three (W : Graphon)
    [DecidableRel (SimpleGraph.pathGraph 3).Adj] :
    W.tDensity (SimpleGraph.pathGraph 3) = ∫ x, W.degree x ^ 2 ∂unitμ := by
  -- Step 1: write `t(P_3,W)` as an integral over `Fin 3 → ℝ`.
  have h1 : W.tDensity (SimpleGraph.pathGraph 3)
      = ∫ x : Fin 3 → ℝ, W.toFun (x 0) (x 1) * W.toFun (x 1) (x 2)
        ∂(Measure.pi fun _ => unitμ) := by
    have key : W.tDensity (SimpleGraph.pathGraph 3)
        = ∫ x : Fin 3 → ℝ, ∏ i : Fin 2, W.toFun (x i.castSucc) (x i.succ)
          ∂(Measure.pi fun _ => unitμ) := tDensity_pathGraph W 2
    refine key.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => ?_))
    show (∏ i : Fin 2, W.toFun (x i.castSucc) (x i.succ))
        = W.toFun (x 0) (x 1) * W.toFun (x 1) (x 2)
    rw [Fin.prod_univ_two]
    rfl
  -- Step 2: split off the middle coordinate.
  set g : ℝ × (Fin 2 → ℝ) → ℝ := fun p => W.toFun (p.2 0) p.1 * W.toFun p.1 (p.2 1) with hgdef
  have hgmeas : Measurable g := by
    refine Measurable.mul ?_ ?_
    · exact W.meas'.comp (by fun_prop : Measurable fun p : ℝ × (Fin 2 → ℝ) => (p.2 0, p.1))
    · exact W.meas'.comp (by fun_prop : Measurable fun p : ℝ × (Fin 2 → ℝ) => (p.1, p.2 1))
  have hmp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1)
      (Measure.pi fun _ : Fin 3 => unitμ) (unitμ.prod (Measure.pi fun _ : Fin 2 => unitμ)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin 3 => unitμ) 1
  have h2 : ∫ x : Fin 3 → ℝ, W.toFun (x 0) (x 1) * W.toFun (x 1) (x 2)
      ∂(Measure.pi fun _ => unitμ)
      = ∫ p, g p ∂(unitμ.prod (Measure.pi fun _ : Fin 2 => unitμ)) := by
    rw [← hmp.integral_comp' g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show W.toFun (x 0) (x 1) * W.toFun (x 1) (x 2)
        = g (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 1 x)
    rfl
  -- Step 3: Fubini, then the two remaining coordinates give `d_W(y)²`.
  have hint : Integrable g (unitμ.prod (Measure.pi fun _ : Fin 2 => unitμ)) :=
    integrable_of_abs_le hgmeas 1 fun p => by
      rw [abs_of_nonneg (mul_nonneg (W.nonneg' _ _) (W.nonneg' _ _))]
      exact mul_le_one₀ (W.le_one' _ _) (W.nonneg' _ _) (W.le_one' _ _)
  have h3 : ∫ p, g p ∂(unitμ.prod (Measure.pi fun _ : Fin 2 => unitμ))
      = ∫ y, W.degree y ^ 2 ∂unitμ := by
    rw [integral_prod g hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show (∫ z : Fin 2 → ℝ, g (y, z) ∂(Measure.pi fun _ : Fin 2 => unitμ)) = W.degree y ^ 2
    have hinner : ∫ z : Fin 2 → ℝ, g (y, z) ∂(Measure.pi fun _ : Fin 2 => unitμ)
        = ∫ w, W.toFun w.1 y * W.toFun y w.2 ∂gμ :=
      integral_pi_pair (V := Fin 2) (a := 0) (b := 1) (by decide)
        (g := fun w : ℝ × ℝ => W.toFun w.1 y * W.toFun y w.2)
        ((W.meas'.comp (by fun_prop : Measurable fun w : ℝ × ℝ => (w.1, y))).mul
          (W.meas'.comp (by fun_prop : Measurable fun w : ℝ × ℝ => (y, w.2))))
    rw [hinner, gμ, integral_prod_mul (μ := unitμ) (ν := unitμ)
      (fun a => W.toFun a y) (fun b => W.toFun y b)]
    have hsymm : ∫ a, W.toFun a y ∂unitμ = W.degree y := by
      rw [Graphon.degree]
      exact integral_congr_ae (Filter.Eventually.of_forall fun a => W.symm' a y)
    rw [hsymm]
    show W.degree y * W.degree y = W.degree y ^ 2
    exact (pow_two _).symm
  exact h1.trans (h2.trans h3)

/-- Each edge factor of the path is at most `r`, almost everywhere. -/
theorem ae_edge_le {W : Graphon} {r : ℝ} {L : ℕ} (h : ∀ᵐ z ∂gμ, W.toFun z.1 z.2 ≤ r) :
    ∀ᵐ x ∂(Measure.pi fun _ : Fin (L + 1) => unitμ),
      ∀ i : Fin L, W.toFun (x i.castSucc) (x i.succ) ≤ r := by
  refine ae_all_iff.2 fun i => ?_
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  exact (measurePreserving_pair (V := Fin (L + 1)) hne).quasiMeasurePreserving.ae h

/-- If `W ≤ r` almost everywhere then `t(P_{L+1},W) ≤ r^{L-1} e(W)`. -/
theorem tDensity_pathGraph_le_of_le (W : Graphon) {r : ℝ} (hr0 : 0 ≤ r) {L : ℕ} (hL : 1 ≤ L)
    [DecidableRel (SimpleGraph.pathGraph (L + 1)).Adj]
    (h : ∀ᵐ z ∂gμ, W.toFun z.1 z.2 ≤ r) :
    W.tDensity (SimpleGraph.pathGraph (L + 1)) ≤ r ^ (L - 1) * W.edgeDensity := by
  obtain ⟨M, rfl⟩ : ∃ M, L = M + 1 := ⟨L - 1, by omega⟩
  rw [tDensity_pathGraph W (M + 1), Nat.add_sub_cancel]
  -- the integrand is bounded a.e. by `r^M * W(x_0,x_1)`
  have hbound : ∀ᵐ x ∂(Measure.pi fun _ : Fin (M + 2) => unitμ),
      (∏ i : Fin (M + 1), W.toFun (x i.castSucc) (x i.succ))
        ≤ r ^ M * W.toFun (x 0) (x 1) := by
    filter_upwards [ae_edge_le (W := W) (r := r) (L := M + 1) h] with x hx
    rw [Fin.prod_univ_succ]
    have hfirst : W.toFun (x (0 : Fin (M + 1)).castSucc) (x (0 : Fin (M + 1)).succ)
        = W.toFun (x 0) (x 1) := by
      rw [Fin.castSucc_zero, Fin.succ_zero_eq_one]
    have htail : (∏ i : Fin M, W.toFun (x i.succ.castSucc) (x i.succ.succ)) ≤ r ^ M := by
      calc (∏ i : Fin M, W.toFun (x i.succ.castSucc) (x i.succ.succ))
          ≤ ∏ _i : Fin M, r :=
            Finset.prod_le_prod (fun i _ => W.nonneg' _ _) (fun i _ => hx i.succ)
        _ = r ^ M := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hfirst, mul_comm (r ^ M)]
    exact mul_le_mul_of_nonneg_left htail (W.nonneg' _ _)
  -- both sides are integrable
  have hmeasprod : Measurable fun x : Fin (M + 2) → ℝ =>
      ∏ i : Fin (M + 1), W.toFun (x i.castSucc) (x i.succ) :=
    Finset.measurable_prod _ fun i _ =>
      W.meas'.comp (by fun_prop : Measurable fun x : Fin (M + 2) → ℝ => (x i.castSucc, x i.succ))
  have hmeasedge : Measurable fun x : Fin (M + 2) → ℝ => W.toFun (x 0) (x 1) :=
    W.meas'.comp (by fun_prop : Measurable fun x : Fin (M + 2) → ℝ => (x 0, x 1))
  have hintL : Integrable (fun x : Fin (M + 2) → ℝ =>
      ∏ i : Fin (M + 1), W.toFun (x i.castSucc) (x i.succ))
      (Measure.pi fun _ : Fin (M + 2) => unitμ) :=
    integrable_of_abs_le hmeasprod 1 fun x => by
      rw [abs_of_nonneg (Finset.prod_nonneg fun i _ => W.nonneg' _ _)]
      exact Finset.prod_le_one (fun i _ => W.nonneg' _ _) fun i _ => W.le_one' _ _
  have hintR : Integrable (fun x : Fin (M + 2) → ℝ => r ^ M * W.toFun (x 0) (x 1))
      (Measure.pi fun _ : Fin (M + 2) => unitμ) :=
    integrable_of_abs_le (hmeasedge.const_mul _) (r ^ M) fun x => by
      rw [abs_of_nonneg (mul_nonneg (pow_nonneg hr0 M) (W.nonneg' _ _))]
      exact mul_le_of_le_one_right (pow_nonneg hr0 M) (W.le_one' _ _)
  -- integrate the bound
  calc ∫ x : Fin (M + 2) → ℝ, ∏ i : Fin (M + 1), W.toFun (x i.castSucc) (x i.succ)
        ∂(Measure.pi fun _ => unitμ)
      ≤ ∫ x : Fin (M + 2) → ℝ, r ^ M * W.toFun (x 0) (x 1) ∂(Measure.pi fun _ => unitμ) :=
        integral_mono_ae hintL hintR hbound
    _ = r ^ M * ∫ x : Fin (M + 2) → ℝ, W.toFun (x 0) (x 1) ∂(Measure.pi fun _ => unitμ) :=
        integral_const_mul _ _
    _ = r ^ M * W.edgeDensity := by
        have hne : (0 : Fin (M + 2)) ≠ (1 : Fin (M + 2)) := by simp
        rw [integral_pi_pair (V := Fin (M + 2)) (a := 0) (b := 1) hne
          (g := fun z : ℝ × ℝ => W.toFun z.1 z.2) W.meas']
        rfl

end UpperTailPhaseBoundaries.Paths
