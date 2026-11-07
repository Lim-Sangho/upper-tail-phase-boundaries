import UpperTailPhaseBoundaries.Preliminaries.Kernel

/-!
# Finner's inequality and the maximum-degree moment bound

* `finner` — the generalized Hölder inequality of Finner, `lem:finner`, **taken as an axiom**
  for products of copies of `([0,1], unitμ)`.  It is stated here, rather than in
  `Preliminaries/AnalyticInequalities.lean`, because its consequence
  `kernel_tDensity_le_moment_maxDegree` is already needed in
  `Preliminaries/PhaseBoundary.lean` (for `lem:kappa-positive`), which that file imports.
* `kernel_tDensity_le_moment_maxDegree` — `eq:finner-regular-bound`,
  `t(H,U) ≤ M_{Δ(H)}(U)^{m/Δ(H)}`.
* `moment_maxDegree_ge` — the consequence `M_Δ(W) ≥ r^Δ` for feasible graphons.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory Real

/-- **Finner's generalized Hölder inequality, `lem:finner`**, for finitely many copies of
`([0,1], unitμ)` indexed by `I`.  Each `f α ≥ 0` is bounded, measurable, and depends only on the
coordinates in `S α`; the exponents satisfy `p α ≥ 1` and `∑_{α : i ∈ S α} 1/p α ≤ 1` for every
coordinate `i`.  Then `∫ ∏_α f_α ≤ ∏_α ‖f_α‖_{p_α}`.  Taken as an axiom (Finner 1992). -/
axiom finner {I : Type*} [Fintype I] [DecidableEq I] {A : Type*} [Fintype A] (S : A → Finset I)
    (f : A → (I → ℝ) → ℝ) (p : A → ℝ) (hp : ∀ α, 1 ≤ p α)
    (hmeas : ∀ α, Measurable (f α)) (hnonneg : ∀ α x, 0 ≤ f α x)
    (hbdd : ∀ α, ∃ C, ∀ x, f α x ≤ C)
    (hdep : ∀ α x y, (∀ i ∈ S α, x i = y i) → f α x = f α y)
    (hcover : ∀ i, ∑ α ∈ Finset.univ.filter (fun α => i ∈ S α), 1 / p α ≤ 1) :
    ∫ x, ∏ α, f α x ∂(Measure.pi fun _ : I => unitμ)
      ≤ ∏ α, (∫ x, f α x ^ p α ∂(Measure.pi fun _ : I => unitμ)) ^ (1 / p α)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A kernel moment is nonnegative when the kernel is. -/
theorem Kernel.moment_nonneg (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (q : ℝ) :
    0 ≤ U.moment q :=
  integral_nonneg fun z => Real.rpow_nonneg (hU z.1 z.2) q

/-- The integral over `Measure.pi` of a function of the two endpoints of an edge is an
integral over `gμ`. -/
theorem integral_pi_pair {a b : V} (hab : a ≠ b) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    ∫ x : V → ℝ, g (x a, x b) ∂(Measure.pi fun _ => unitμ) = ∫ z, g z ∂gμ := by
  have hmp := measurePreserving_pair (V := V) hab
  rw [gμ, ← hmp.map_eq, integral_map (by fun_prop) hg.aestronglyMeasurable]

/-- **`eq:finner-regular-bound`.**  For a nonnegative kernel `U`,
`t(H,U) ≤ M_{Δ(H)}(U)^{m/Δ(H)}`: Finner's inequality with exponent `Δ(H)` on every edge
factor, since every vertex lies in at most `Δ(H)` edges. -/
theorem kernel_tDensity_le_moment_maxDegree (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : 1 ≤ H.maxDegree) (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) :
    U.tDensity H ≤ U.moment H.maxDegree ^ ((H.edgeFinset.card : ℝ) / H.maxDegree) := by
  classical
  set Δ := H.maxDegree with hΔdef
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hΔpos : (0 : ℝ) < Δ := by linarith
  let A := {e // e ∈ H.edgeFinset}
  let S : A → Finset V := fun α => Finset.univ.filter fun v => v ∈ (α : Sym2 V)
  let f : A → (V → ℝ) → ℝ := fun α x => edgeVal U.toFun U.symm' x α
  have hmeas : ∀ α, Measurable (f α) := by
    rintro ⟨e, -⟩
    induction e using Sym2.ind with
    | _ a b =>
      show Measurable fun x : V → ℝ => U.toFun (x a) (x b)
      exact U.meas'.comp (by fun_prop : Measurable fun x : V → ℝ => (x a, x b))
  have hnonneg : ∀ α x, 0 ≤ f α x := by
    rintro ⟨e, -⟩ x
    induction e using Sym2.ind with
    | _ a b => exact hU (x a) (x b)
  have hbdd : ∀ α, ∃ C, ∀ x, f α x ≤ C := by
    obtain ⟨C, hC⟩ := U.bdd'
    rintro ⟨e, -⟩
    refine ⟨C, fun x => ?_⟩
    induction e using Sym2.ind with
    | _ a b => exact (le_abs_self _).trans (hC (x a) (x b))
  have hdep : ∀ α x y, (∀ i ∈ S α, x i = y i) → f α x = f α y := by
    rintro ⟨e, -⟩ x y
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      show U.toFun (x a) (x b) = U.toFun (y a) (y b)
      rw [h a (by simp [S]), h b (by simp [S])]
  have hcover : ∀ i, ∑ α ∈ Finset.univ.filter (fun α => i ∈ S α), 1 / (Δ : ℝ) ≤ 1 := by
    intro i
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun α : A => i ∈ S α)).card ≤ Δ := by
      calc (Finset.univ.filter (fun α : A => i ∈ S α)).card
          ≤ (H.edgeFinset.filter fun e => i ∈ e).card := by
            refine Finset.card_le_card_of_injOn (fun α => α.val) ?_ ?_
            · intro α hα
              simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hα ⊢
              exact ⟨α.2, hα⟩
            · intro α _ β _ h
              exact Subtype.ext h
        _ = H.degree i := by
            rw [← H.incidenceFinset_eq_filter i, SimpleGraph.card_incidenceFinset_eq_degree]
        _ ≤ Δ := H.degree_le_maxDegree i
    have hcardR : ((Finset.univ.filter (fun α : A => i ∈ S α)).card : ℝ) ≤ Δ := by
      exact_mod_cast hcard
    calc ((Finset.univ.filter (fun α : A => i ∈ S α)).card : ℝ) * (1 / Δ)
        ≤ Δ * (1 / Δ) := by gcongr
      _ = 1 := by field_simp
  have hF := finner S f (fun _ => (Δ : ℝ)) (fun _ => hΔR) hmeas hnonneg hbdd hdep hcover
  -- the left side is `t(H,U)`
  have hL : ∫ x, ∏ α, f α x ∂(Measure.pi fun _ : V => unitμ) = U.tDensity H := by
    unfold Kernel.tDensity
    congr 1
    funext x
    exact Finset.prod_coe_sort H.edgeFinset fun e => edgeVal U.toFun U.symm' x e
  -- each factor on the right is `M_Δ(U)^{1/Δ}`
  have hR : ∀ α : A, (∫ x, f α x ^ (Δ : ℝ) ∂(Measure.pi fun _ : V => unitμ)) = U.moment Δ := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact he.ne
      show ∫ x : V → ℝ, U.toFun (x a) (x b) ^ (Δ : ℝ) ∂(Measure.pi fun _ => unitμ) = _
      exact integral_pi_pair (g := fun z => U.toFun z.1 z.2 ^ (Δ : ℝ)) hab
        (U.meas'.pow_const _)
  simp only [hR, Finset.prod_const, Finset.card_univ] at hF
  rw [hL] at hF
  refine hF.trans (le_of_eq ?_)
  have hA : Fintype.card A = H.edgeFinset.card := Fintype.card_coe _
  rw [hA, ← Real.rpow_natCast, ← Real.rpow_mul (U.moment_nonneg hU _)]
  congr 1
  ring

/-- **Feasible graphons have large `Δ`-th moment**: if `t(H,W) ≥ r^m` with `r ≥ 0`, then
`M_{Δ(H)}(W) ≥ r^{Δ(H)}`. -/
theorem moment_maxDegree_ge (H : SimpleGraph V) [DecidableRel H.Adj]
    (hm : 1 ≤ H.edgeFinset.card) (hΔ : 1 ≤ H.maxDegree) (W : Graphon) {r : ℝ} (hr0 : 0 ≤ r)
    (hfeas : r ^ H.edgeFinset.card ≤ W.tDensity H) :
    r ^ H.maxDegree ≤ (Kernel.ofGraphon W).moment H.maxDegree := by
  set m := H.edgeFinset.card
  set Δ := H.maxDegree
  set M := (Kernel.ofGraphon W).moment Δ
  have hM0 : 0 ≤ M := Kernel.moment_nonneg _ W.nonneg' _
  have hΔR : (0 : ℝ) < Δ := by exact_mod_cast hΔ
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : W.tDensity H ≤ M ^ ((m : ℝ) / Δ) :=
    kernel_tDensity_le_moment_maxDegree H hΔ (Kernel.ofGraphon W) W.nonneg'
  have h1 : r ^ (m : ℝ) ≤ M ^ ((m : ℝ) / Δ) := by
    rw [Real.rpow_natCast]; exact hfeas.trans h2
  have hraise := Real.rpow_le_rpow (Real.rpow_nonneg hr0 _) h1
    (by positivity : (0 : ℝ) ≤ (Δ : ℝ) / m)
  rw [← Real.rpow_mul hr0, ← Real.rpow_mul hM0,
    show (m : ℝ) * ((Δ : ℝ) / m) = Δ by field_simp,
    show (m : ℝ) / Δ * ((Δ : ℝ) / m) = 1 by field_simp, Real.rpow_one, Real.rpow_natCast] at hraise
  exact hraise

end UpperTailPhaseBoundaries
