import UpperTailPhaseBoundaries.Families.Support.Marginal

/-!
# The two applications of Finner's inequality behind `thm:joins`

Let `H = G₁ + G₂` be the join of a `ρ₁`-regular graph `G₁` on `n₁` vertices and a `ρ₂`-regular
graph `G₂` on `n₂` vertices, and put `λ₁ = ρ₁ + n₂`, `λ₂ = n₁ + ρ₂`.  The join itself is
`UpperTailPhaseBoundaries.graphJoin`, defined in `UpperTailPhaseBoundaries/Families/Main.lean`; to keep this
file independent of that one, the results below are stated for an arbitrary graph `J` on
`V₁ ⊕ V₂` whose adjacency is that of a join, exactly as `degree_inl_of_joinAdj` in
`Families/Support/Degrees.lean`.

* `edgeFinset_join`, `prod_edgeVal_join` — the edge set of `H` is the disjoint union of
  the edges of `G₁`, the edges of `G₂` and the `n₁n₂` cross pairs, so the integrand of `t(H,U)`
  factors accordingly;
* `tDensity_join_eq` — the Fubini split of `t(H,U)` over `V₁ ⊕ V₂`;
* `join_finner_inner` — `lem:finner` over the `V₁`-variables, all exponents equal to `λ₁`:
  `∫ ≤ M_{λ₁}(U)^{n₁ρ₁/(2λ₁)} ∏_a d_{U,λ₁}(x_a)^{n₁/λ₁}`;
* `join_finner_outer` — `lem:finner` over the `V₂`-variables, exponent `λ₂` on the `G₂`-edges and
  `λ₂/n₁` on each factor `d_{U,λ₁}(x_a)^{n₁/λ₁}`.
-/

namespace UpperTailPhaseBoundaries.Families

open MeasureTheory Real

section EdgeSplit

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
  (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]

/-- **The edge set of a join.**  `E(G₁+G₂)` is the union of the edges of `G₁`, the edges of `G₂`
and the `n₁n₂` cross pairs. -/
theorem edgeFinset_join (J : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel J.Adj]
    (hll : ∀ a a', J.Adj (Sum.inl a) (Sum.inl a') ↔ G₁.Adj a a')
    (hrr : ∀ b b', J.Adj (Sum.inr b) (Sum.inr b') ↔ G₂.Adj b b')
    (hlr : ∀ a b, J.Adj (Sum.inl a) (Sum.inr b)) :
    J.edgeFinset
      = (G₁.edgeFinset.image (Sym2.map Sum.inl)) ∪ (G₂.edgeFinset.image (Sym2.map Sum.inr))
        ∪ (Finset.univ.image (fun p : V₁ × V₂ => s(Sum.inl p.1, Sum.inr p.2))) := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_union, Finset.mem_image, SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeSet, Finset.mem_univ, true_and]
    constructor
    · intro h
      match u, v, h with
      | Sum.inl b, Sum.inl b', h =>
        exact Or.inl (Or.inl ⟨s(b, b'), (hll b b').mp h, rfl⟩)
      | Sum.inl b, Sum.inr a, _ => exact Or.inr ⟨(b, a), rfl⟩
      | Sum.inr a, Sum.inl b, _ => exact Or.inr ⟨(b, a), Sym2.eq_swap⟩
      | Sum.inr a, Sum.inr a', h =>
        exact Or.inl (Or.inr ⟨s(a, a'), (hrr a a').mp h, rfl⟩)
    · rintro ((⟨f, hf, hfe⟩ | ⟨f, hf, hfe⟩) | ⟨p, hp⟩)
      · induction f using Sym2.ind with
        | _ c c' =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hfe
          rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hll _ _).mpr hf
          · exact (hll _ _).mpr hf.symm
      · induction f using Sym2.ind with
        | _ c c' =>
          simp only [Sym2.map_mk, Sym2.eq_iff] at hfe
          rcases hfe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hrr _ _).mpr hf
          · exact (hrr _ _).mpr hf.symm
      · simp only [Sym2.eq_iff] at hp
        rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hlr _ _
        · exact (hlr _ _).symm

/-- The left edges and the right edges of a join are distinct. -/
theorem disjoint_image_inl_inr :
    Disjoint (G₁.edgeFinset.image (Sym2.map Sum.inl))
      (G₂.edgeFinset.image (Sym2.map Sum.inr)) := by
  classical
  rw [Finset.disjoint_left]
  rintro e he he'
  simp only [Finset.mem_image] at he he'
  obtain ⟨f, -, rfl⟩ := he
  obtain ⟨g, -, hg⟩ := he'
  induction f using Sym2.ind with
  | _ c c' =>
    induction g using Sym2.ind with
    | _ d d' =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hg
      rcases hg with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by simp)

/-- The cross pairs of a join are neither left nor right edges. -/
theorem disjoint_image_cross :
    Disjoint ((G₁.edgeFinset.image (Sym2.map Sum.inl)) ∪ (G₂.edgeFinset.image (Sym2.map Sum.inr)))
      (Finset.univ.image (fun p : V₁ × V₂ => s(Sum.inl p.1, Sum.inr p.2))) := by
  classical
  rw [Finset.disjoint_right]
  rintro e he he'
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
  obtain ⟨p, rfl⟩ := he
  simp only [Finset.mem_union, Finset.mem_image] at he'
  rcases he' with ⟨f, -, hf⟩ | ⟨f, -, hf⟩
  · induction f using Sym2.ind with
    | _ c c' =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hf
      rcases hf with ⟨-, h⟩ | ⟨h, -⟩ <;> exact absurd h (by simp)
  · induction f using Sym2.ind with
    | _ c c' =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at hf
      rcases hf with ⟨h, -⟩ | ⟨-, h⟩ <;> exact absurd h (by simp)

/-- **The integrand of `t(G₁+G₂,U)` factors** into the `G₁`-part, the `G₂`-part and the
`n₁n₂` cross factors. -/
theorem prod_edgeVal_join (J : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel J.Adj]
    (hll : ∀ a a', J.Adj (Sum.inl a) (Sum.inl a') ↔ G₁.Adj a a')
    (hrr : ∀ b b', J.Adj (Sum.inr b) (Sum.inr b') ↔ G₂.Adj b b')
    (hlr : ∀ a b, J.Adj (Sum.inl a) (Sum.inr b)) (U : Kernel) (w : V₁ ⊕ V₂ → ℝ) :
    ∏ e ∈ J.edgeFinset, edgeVal U.toFun U.symm' w e
      = (∏ e ∈ G₁.edgeFinset, edgeVal U.toFun U.symm' (fun b => w (Sum.inl b)) e)
        * (∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' (fun a => w (Sum.inr a)) e)
        * ∏ b : V₁, ∏ a : V₂, U.toFun (w (Sum.inl b)) (w (Sum.inr a)) := by
  classical
  rw [edgeFinset_join G₁ G₂ J hll hrr hlr, Finset.prod_union (disjoint_image_cross G₁ G₂),
    Finset.prod_union (disjoint_image_inl_inr G₁ G₂)]
  congr 1
  · congr 1
    · refine (Finset.prod_image ?_).trans (Finset.prod_congr rfl fun f _ => ?_)
      · intro f _ g _ h
        exact Sym2.map.injective Sum.inl_injective h
      · induction f using Sym2.ind with
        | _ c c' => rfl
    · refine (Finset.prod_image ?_).trans (Finset.prod_congr rfl fun f _ => ?_)
      · intro f _ g _ h
        exact Sym2.map.injective Sum.inr_injective h
      · induction f using Sym2.ind with
        | _ c c' => rfl
  · rw [Finset.prod_image, ← Finset.prod_product']
    · rfl
    · rintro ⟨b, a⟩ - ⟨b', a'⟩ - h
      simp only [Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
      · simp only [Sum.inl.injEq] at h1
        simp only [Sum.inr.injEq] at h2
        simp [h1, h2]
      · exact absurd h1 (by simp)

/-- The integrand of `t(G₁+G₂,U)` as a function of the `V₁`-variables `z` and the
`V₂`-variables `x` separately. -/
noncomputable def joinIntegrand (U : Kernel) (z : V₁ → ℝ) (x : V₂ → ℝ) : ℝ :=
  (∏ e ∈ G₁.edgeFinset, edgeVal U.toFun U.symm' z e)
    * (∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' x e)
    * ∏ b : V₁, ∏ a : V₂, U.toFun (z b) (x a)

omit [DecidableEq V₁] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] in
/-- An edge factor is measurable in the vertex assignment. -/
theorem measurable_edgeVal_kernel {V : Type*} (U : Kernel) (e : Sym2 V) :
    Measurable fun w : V → ℝ => edgeVal U.toFun U.symm' w e := by
  induction e using Sym2.ind with
  | _ a b =>
    show Measurable fun w : V → ℝ => U.toFun (w a) (w b)
    exact U.meas'.comp (by fun_prop : Measurable fun w : V → ℝ => (w a, w b))

omit [DecidableEq V₁] [DecidableEq V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj] in
/-- A product of edge factors of a kernel bounded by `C` is bounded by `C ^ |T|`. -/
theorem abs_prod_edgeVal_le {V : Type*} (U : Kernel) {C : ℝ} (hC : ∀ x y, |U.toFun x y| ≤ C)
    (T : Finset (Sym2 V)) (w : V → ℝ) :
    |∏ e ∈ T, edgeVal U.toFun U.symm' w e| ≤ C ^ T.card := by
  rw [Finset.abs_prod]
  calc ∏ e ∈ T, |edgeVal U.toFun U.symm' w e|
      ≤ ∏ _e ∈ T, C := by
        refine Finset.prod_le_prod (fun e _ => abs_nonneg _) (fun e _ => ?_)
        induction e using Sym2.ind with
        | _ a b => exact hC _ _
    _ = C ^ T.card := by rw [Finset.prod_const]

/-- **The Fubini split of `t(G₁+G₂,U)` over `V₁ ⊕ V₂`.** -/
theorem tDensity_join_eq (J : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel J.Adj]
    (hll : ∀ a a', J.Adj (Sum.inl a) (Sum.inl a') ↔ G₁.Adj a a')
    (hrr : ∀ b b', J.Adj (Sum.inr b) (Sum.inr b') ↔ G₂.Adj b b')
    (hlr : ∀ a b, J.Adj (Sum.inl a) (Sum.inr b)) (U : Kernel) :
    U.tDensity J
      = ∫ x : V₂ → ℝ, ∫ z : V₁ → ℝ, joinIntegrand G₁ G₂ U z x
          ∂(Measure.pi fun _ : V₁ => unitμ) ∂(Measure.pi fun _ : V₂ => unitμ) := by
  classical
  obtain ⟨C, hC⟩ := U.bdd'
  have hmp := measurePreserving_sumPiEquivProdPi (fun _ : V₁ ⊕ V₂ => unitμ)
  have hemb := (MeasurableEquiv.sumPiEquivProdPi (fun _ : V₁ ⊕ V₂ => ℝ)).measurableEmbedding
  -- the integrand of `t(H,U)` is the composition of `joinIntegrand` with the splitting map
  have hcomp : ∀ w : V₁ ⊕ V₂ → ℝ,
      (∏ e ∈ J.edgeFinset, edgeVal U.toFun U.symm' w e)
        = joinIntegrand G₁ G₂ U (fun b => w (Sum.inl b)) (fun a => w (Sum.inr a)) :=
    prod_edgeVal_join G₁ G₂ J hll hrr hlr U
  -- the integrand is bounded and measurable, hence integrable
  have hFint : Integrable
      (fun w : V₁ ⊕ V₂ → ℝ => ∏ e ∈ J.edgeFinset, edgeVal U.toFun U.symm' w e)
      (Measure.pi fun _ : V₁ ⊕ V₂ => unitμ) :=
    integrable_of_abs_le
      (Finset.measurable_prod _ fun e _ => measurable_edgeVal_kernel U e) _
      (abs_prod_edgeVal_le U hC _)
  have hint : Integrable (fun p : (V₁ → ℝ) × (V₂ → ℝ) => joinIntegrand G₁ G₂ U p.1 p.2)
      ((Measure.pi fun _ : V₁ => unitμ).prod (Measure.pi fun _ : V₂ => unitμ)) := by
    rw [← hmp.integrable_comp_emb hemb]
    exact hFint.congr (Filter.Eventually.of_forall fun w => hcomp w)
  calc U.tDensity J
      = ∫ w : V₁ ⊕ V₂ → ℝ,
          joinIntegrand G₁ G₂ U (fun b => w (Sum.inl b)) (fun a => w (Sum.inr a))
          ∂(Measure.pi fun _ : V₁ ⊕ V₂ => unitμ) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => hcomp w)
    _ = ∫ p : (V₁ → ℝ) × (V₂ → ℝ), joinIntegrand G₁ G₂ U p.1 p.2
          ∂((Measure.pi fun _ : V₁ => unitμ).prod (Measure.pi fun _ : V₂ => unitμ)) :=
        hmp.integral_comp hemb (fun p : (V₁ → ℝ) × (V₂ → ℝ) => joinIntegrand G₁ G₂ U p.1 p.2)
    _ = ∫ x : V₂ → ℝ, ∫ z : V₁ → ℝ, joinIntegrand G₁ G₂ U z x
          ∂(Measure.pi fun _ : V₁ => unitμ) ∂(Measure.pi fun _ : V₂ => unitμ) :=
        integral_prod_symm _ hint

/-! ### The first application of `lem:finner`, over the `V₁`-variables -/

omit [DecidableEq V₂] in
/-- **`lem:finner` over the `V₁`-variables, all exponents equal to `λ₁ = ρ₁ + n₂`.**
Each vertex of `G₁` lies in `ρ₁` edges of `G₁` and in `n₂` edges to `G₂`, so the exponents
`λ₁` cover every `V₁`-coordinate exactly. -/
theorem join_finner_inner (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {ρ₁ d : ℕ}
    (h₁ : ∀ v, G₁.degree v = ρ₁) (hd : d = ρ₁ + Fintype.card V₂) (hd1 : 1 ≤ d) (x : V₂ → ℝ) :
    ∫ z : V₁ → ℝ, (∏ e ∈ G₁.edgeFinset, edgeVal U.toFun U.symm' z e)
          * ∏ b : V₁, ∏ a : V₂, U.toFun (z b) (x a) ∂(Measure.pi fun _ : V₁ => unitμ)
      ≤ U.moment d ^ ((G₁.edgeFinset.card : ℝ) / (d : ℝ))
        * ∏ a : V₂, U.degreeMoment d (x a) ^ ((Fintype.card V₁ : ℝ) / (d : ℝ)) := by
  classical
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd1
  have hdpos : (0 : ℝ) < (d : ℝ) := by linarith
  obtain ⟨C, hCbdd⟩ := U.bdd'
  -- the data for Finner's inequality
  let A := {e // e ∈ G₁.edgeFinset} ⊕ (V₁ × V₂)
  let S : A → Finset V₁ := fun α =>
    Sum.elim (fun e : {e // e ∈ G₁.edgeFinset} => Finset.univ.filter fun v => v ∈ (e : Sym2 V₁))
      (fun p : V₁ × V₂ => ({p.1} : Finset V₁)) α
  let f : A → (V₁ → ℝ) → ℝ := fun α z =>
    Sum.elim (fun e : {e // e ∈ G₁.edgeFinset} => edgeVal U.toFun U.symm' z (e : Sym2 V₁))
      (fun p : V₁ × V₂ => U.toFun (z p.1) (x p.2)) α
  have hmeas : ∀ α, Measurable (f α) := by
    rintro (⟨e, -⟩ | ⟨b, a⟩)
    · exact measurable_edgeVal_kernel U e
    · exact U.meas'.comp (by fun_prop : Measurable fun z : V₁ → ℝ => (z b, x a))
  have hnonneg : ∀ α z, 0 ≤ f α z := by
    rintro (⟨e, -⟩ | ⟨b, a⟩) z
    · induction e using Sym2.ind with
      | _ u v => exact hU _ _
    · exact hU _ _
  have hbdd : ∀ α, ∃ D, ∀ z, f α z ≤ D := by
    rintro (⟨e, -⟩ | ⟨b, a⟩)
    · refine ⟨C, fun z => ?_⟩
      induction e using Sym2.ind with
      | _ u v => exact (le_abs_self _).trans (hCbdd _ _)
    · exact ⟨C, fun _ => (le_abs_self _).trans (hCbdd _ _)⟩
  have hdep : ∀ α z z', (∀ i ∈ S α, z i = z' i) → f α z = f α z' := by
    rintro (⟨e, -⟩ | ⟨b, a⟩) z z'
    · induction e using Sym2.ind with
      | _ u v =>
        intro h
        show U.toFun (z u) (z v) = U.toFun (z' u) (z' v)
        rw [h u (by simp [S]), h v (by simp [S])]
    · intro h
      show U.toFun (z b) (x a) = U.toFun (z' b) (x a)
      rw [h b (by simp [S])]
  have hcover : ∀ i : V₁, ∑ α ∈ Finset.univ.filter (fun α : A => i ∈ S α), 1 / (d : ℝ) ≤ 1 := by
    intro i
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [S, Sum.elim_inl, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    have e1 : (∑ e : {e // e ∈ G₁.edgeFinset}, if i ∈ (e : Sym2 V₁) then 1 / (d : ℝ) else 0)
        = (ρ₁ : ℝ) * (1 / (d : ℝ)) := by
      rw [Finset.sum_coe_sort G₁.edgeFinset (fun e => if i ∈ e then 1 / (d : ℝ) else 0),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← G₁.incidenceFinset_eq_filter i, SimpleGraph.card_incidenceFinset_eq_degree, h₁]
    have e2 : (∑ p : V₁ × V₂, if i = p.1 then 1 / (d : ℝ) else 0)
        = (Fintype.card V₂ : ℝ) * (1 / (d : ℝ)) := by
      rw [Fintype.sum_prod_type]
      simp [Finset.sum_const, mul_comm]
    rw [e1, e2, hd]
    push_cast
    field_simp
    exact div_self_le_one _
  have hF := finner S f (fun _ => (d : ℝ)) (fun _ => hdR) hmeas hnonneg hbdd hdep hcover
  -- the left-hand side of Finner's inequality is the integral we started with
  have hL : ∀ z : V₁ → ℝ, ∏ α, f α z
      = (∏ e ∈ G₁.edgeFinset, edgeVal U.toFun U.symm' z e)
        * ∏ b : V₁, ∏ a : V₂, U.toFun (z b) (x a) := by
    intro z
    rw [Fintype.prod_sum_type]
    congr 1
    · exact Finset.prod_coe_sort G₁.edgeFinset fun e => edgeVal U.toFun U.symm' z e
    · rw [Fintype.prod_prod_type]
      rfl
  rw [integral_congr_ae (Filter.Eventually.of_forall hL)] at hF
  refine hF.trans (le_of_eq ?_)
  -- evaluate the right-hand side of Finner's inequality
  have hMnn : 0 ≤ U.moment (d : ℝ) := U.moment_nonneg hU _
  have hDnn : ∀ v : ℝ, 0 ≤ U.degreeMoment (d : ℝ) v := fun v =>
    kernel_degreeMoment_nonneg U hU _ v
  have hleft : ∀ e : {e // e ∈ G₁.edgeFinset},
      (∫ z : V₁ → ℝ, f (Sum.inl e) z ^ (d : ℝ) ∂(Measure.pi fun _ : V₁ => unitμ))
        ^ (1 / (d : ℝ)) = U.moment (d : ℝ) ^ (1 / (d : ℝ)) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact he.ne
      congr 1
      show (∫ z : V₁ → ℝ, U.toFun (z u) (z v) ^ (d : ℝ) ∂(Measure.pi fun _ => unitμ)) = _
      exact integral_pi_pair (g := fun p : ℝ × ℝ => U.toFun p.1 p.2 ^ (d : ℝ)) huv
        (U.meas'.pow_const _)
  have hright : ∀ p : V₁ × V₂,
      (∫ z : V₁ → ℝ, f (Sum.inr p) z ^ (d : ℝ) ∂(Measure.pi fun _ : V₁ => unitμ))
        ^ (1 / (d : ℝ)) = U.degreeMoment (d : ℝ) (x p.2) ^ (1 / (d : ℝ)) := by
    rintro ⟨b, a⟩
    congr 1
    show (∫ z : V₁ → ℝ, U.toFun (z b) (x a) ^ (d : ℝ) ∂(Measure.pi fun _ => unitμ)) = _
    rw [integral_pi_eval_coord (b := b) (g := fun y : ℝ => U.toFun y (x a) ^ (d : ℝ))
      ((U.meas'.comp measurable_prodMk_right).pow_const _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show U.toFun y (x a) ^ (d : ℝ) = U.toFun (x a) y ^ (d : ℝ)
    rw [U.symm']
  rw [Fintype.prod_sum_type]
  congr 1
  · rw [Finset.prod_congr rfl fun e (_ : e ∈ (Finset.univ : Finset {e // e ∈ G₁.edgeFinset})) =>
      hleft e, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ← Real.rpow_natCast (U.moment (d : ℝ) ^ (1 / (d : ℝ))) G₁.edgeFinset.card,
      ← Real.rpow_mul hMnn]
    congr 1
    field_simp
  · rw [Finset.prod_congr rfl fun p (_ : p ∈ (Finset.univ : Finset (V₁ × V₂))) => hright p,
      Fintype.prod_prod_type, Finset.prod_comm]
    refine Finset.prod_congr rfl fun a _ => ?_
    show ∏ _b : V₁, U.degreeMoment (d : ℝ) (x a) ^ (1 / (d : ℝ))
        = U.degreeMoment (d : ℝ) (x a) ^ ((Fintype.card V₁ : ℝ) / (d : ℝ))
    rw [Finset.prod_const, Finset.card_univ,
      ← Real.rpow_natCast (U.degreeMoment (d : ℝ) (x a) ^ (1 / (d : ℝ))) (Fintype.card V₁),
      ← Real.rpow_mul (hDnn (x a))]
    congr 1
    field_simp

/-! ### The second application of `lem:finner`, over the `V₂`-variables -/

omit [DecidableEq V₁] in
/-- **`lem:finner` over the `V₂`-variables**, with exponent `λ₂ = n₁ + ρ₂` on the `G₂`-edges
and `λ₂/n₁` on each factor `d_{U,λ₁}(x_a)^{n₁/λ₁}`.  Each vertex of `G₂` lies in `ρ₂` edges of
`G₂` and in one such factor, and `ρ₂/λ₂ + n₁/λ₂ = 1`. -/
theorem join_finner_outer (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {ρ₂ d₁ d₂ : ℕ}
    (h₂ : ∀ v, G₂.degree v = ρ₂) (hd₁ : 1 ≤ d₁) (hd₂ : d₂ = Fintype.card V₁ + ρ₂)
    (hn₁ : 1 ≤ Fintype.card V₁) :
    ∫ x : V₂ → ℝ, (∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' x e)
          * ∏ a : V₂, U.degreeMoment d₁ (x a) ^ ((Fintype.card V₁ : ℝ) / (d₁ : ℝ))
          ∂(Measure.pi fun _ : V₂ => unitμ)
      ≤ U.moment d₂ ^ ((G₂.edgeFinset.card : ℝ) / (d₂ : ℝ))
        * (∫ y, U.degreeMoment d₁ y ^ ((d₂ : ℝ) / (d₁ : ℝ)) ∂unitμ)
            ^ ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) / (d₂ : ℝ)) := by
  classical
  have hn₁R : (1 : ℝ) ≤ (Fintype.card V₁ : ℝ) := by exact_mod_cast hn₁
  have hn₁pos : (0 : ℝ) < (Fintype.card V₁ : ℝ) := by linarith
  have hd₂1 : 1 ≤ d₂ := by omega
  have hd₂R : (1 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂1
  have hd₂pos : (0 : ℝ) < (d₂ : ℝ) := by linarith
  have hd₁R : (1 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
  have hd₁pos : (0 : ℝ) < (d₁ : ℝ) := by linarith
  have hDnn : ∀ v : ℝ, 0 ≤ U.degreeMoment (d₁ : ℝ) v := fun v =>
    kernel_degreeMoment_nonneg U hU _ v
  obtain ⟨C, hC0, hCbdd⟩ := kernel_exists_bound U
  have hCle : ∀ u v, U.toFun u v ≤ C := fun u v => (le_abs_self _).trans (hCbdd u v)
  -- the data for Finner's inequality
  let A := {e // e ∈ G₂.edgeFinset} ⊕ V₂
  let S : A → Finset V₂ := fun α =>
    Sum.elim (fun e : {e // e ∈ G₂.edgeFinset} => Finset.univ.filter fun v => v ∈ (e : Sym2 V₂))
      (fun a : V₂ => ({a} : Finset V₂)) α
  let f : A → (V₂ → ℝ) → ℝ := fun α x =>
    Sum.elim (fun e : {e // e ∈ G₂.edgeFinset} => edgeVal U.toFun U.symm' x (e : Sym2 V₂))
      (fun a : V₂ => U.degreeMoment (d₁ : ℝ) (x a) ^ ((Fintype.card V₁ : ℝ) / (d₁ : ℝ))) α
  let p : A → ℝ := fun α =>
    Sum.elim (fun _ : {e // e ∈ G₂.edgeFinset} => (d₂ : ℝ))
      (fun _ : V₂ => (d₂ : ℝ) / (Fintype.card V₁ : ℝ)) α
  have hp : ∀ α, 1 ≤ p α := by
    rintro (⟨e, -⟩ | a)
    · exact hd₂R
    · show (1 : ℝ) ≤ (d₂ : ℝ) / (Fintype.card V₁ : ℝ)
      rw [le_div_iff₀ hn₁pos, one_mul, hd₂]
      push_cast
      linarith [show (0:ℝ) ≤ (ρ₂ : ℝ) from Nat.cast_nonneg ρ₂]
  have hmeas : ∀ α, Measurable (f α) := by
    rintro (⟨e, -⟩ | a)
    · exact measurable_edgeVal_kernel U e
    · exact ((kernel_measurable_degreeMoment U _).comp (measurable_pi_apply a)).pow_const _
  have hnonneg : ∀ α x, 0 ≤ f α x := by
    rintro (⟨e, -⟩ | a) x
    · induction e using Sym2.ind with
      | _ u v => exact hU _ _
    · exact Real.rpow_nonneg (hDnn _) _
  have hbdd : ∀ α, ∃ D, ∀ x, f α x ≤ D := by
    rintro (⟨e, -⟩ | a)
    · refine ⟨C, fun x => ?_⟩
      induction e using Sym2.ind with
      | _ u v => exact hCle _ _
    · refine ⟨(C ^ (d₁ : ℝ)) ^ ((Fintype.card V₁ : ℝ) / (d₁ : ℝ)), fun x => ?_⟩
      exact Real.rpow_le_rpow (hDnn _)
        (kernel_degreeMoment_le U hU hCle (by linarith) _) (by positivity)
  have hdep : ∀ α x x', (∀ i ∈ S α, x i = x' i) → f α x = f α x' := by
    rintro (⟨e, -⟩ | a) x x'
    · induction e using Sym2.ind with
      | _ u v =>
        intro h
        show U.toFun (x u) (x v) = U.toFun (x' u) (x' v)
        rw [h u (by simp [S]), h v (by simp [S])]
    · intro h
      show U.degreeMoment (d₁ : ℝ) (x a) ^ _ = U.degreeMoment (d₁ : ℝ) (x' a) ^ _
      rw [h a (by simp [S])]
  have hcover : ∀ i : V₂, ∑ α ∈ Finset.univ.filter (fun α : A => i ∈ S α), 1 / p α ≤ 1 := by
    intro i
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    simp only [S, p, Sum.elim_inl, Sum.elim_inr, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    have e1 : (∑ e : {e // e ∈ G₂.edgeFinset}, if i ∈ (e : Sym2 V₂) then 1 / (d₂ : ℝ) else 0)
        = (ρ₂ : ℝ) * (1 / (d₂ : ℝ)) := by
      rw [Finset.sum_coe_sort G₂.edgeFinset (fun e => if i ∈ e then 1 / (d₂ : ℝ) else 0),
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
        ← G₂.incidenceFinset_eq_filter i, SimpleGraph.card_incidenceFinset_eq_degree, h₂]
    have e2 : (∑ a : V₂, if i = a then 1 / ((d₂ : ℝ) / (Fintype.card V₁ : ℝ)) else 0)
        = (Fintype.card V₁ : ℝ) / (d₂ : ℝ) := by
      rw [Finset.sum_ite_eq Finset.univ i (fun _ => 1 / ((d₂ : ℝ) / (Fintype.card V₁ : ℝ))),
        if_pos (Finset.mem_univ i), one_div_div]
    rw [e1, e2, hd₂]
    push_cast
    field_simp
    linarith
  have hF := finner S f p hp hmeas hnonneg hbdd hdep hcover
  -- the left-hand side of Finner's inequality is the integral we started with
  have hL : ∀ x : V₂ → ℝ, ∏ α, f α x
      = (∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' x e)
        * ∏ a : V₂, U.degreeMoment (d₁ : ℝ) (x a) ^ ((Fintype.card V₁ : ℝ) / (d₁ : ℝ)) := by
    intro x
    rw [Fintype.prod_sum_type]
    congr 1
    exact Finset.prod_coe_sort G₂.edgeFinset fun e => edgeVal U.toFun U.symm' x e
  rw [integral_congr_ae (Filter.Eventually.of_forall hL)] at hF
  refine hF.trans (le_of_eq ?_)
  -- evaluate the right-hand side of Finner's inequality
  have hMnn : 0 ≤ U.moment (d₂ : ℝ) := U.moment_nonneg hU _
  have hIntnn : 0 ≤ ∫ y, U.degreeMoment (d₁ : ℝ) y ^ ((d₂ : ℝ) / (d₁ : ℝ)) ∂unitμ :=
    integral_nonneg fun y => Real.rpow_nonneg (hDnn y) _
  have hleft : ∀ e : {e // e ∈ G₂.edgeFinset},
      (∫ x : V₂ → ℝ, f (Sum.inl e) x ^ p (Sum.inl e) ∂(Measure.pi fun _ : V₂ => unitμ))
        ^ (1 / p (Sum.inl e)) = U.moment (d₂ : ℝ) ^ (1 / (d₂ : ℝ)) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : u ≠ v := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact he.ne
      show (∫ x : V₂ → ℝ, U.toFun (x u) (x v) ^ (d₂ : ℝ) ∂(Measure.pi fun _ => unitμ))
          ^ (1 / (d₂ : ℝ)) = _
      rw [integral_pi_pair (g := fun q : ℝ × ℝ => U.toFun q.1 q.2 ^ (d₂ : ℝ)) huv
        (U.meas'.pow_const _)]
      rfl
  have hright : ∀ a : V₂,
      (∫ x : V₂ → ℝ, f (Sum.inr a) x ^ p (Sum.inr a) ∂(Measure.pi fun _ : V₂ => unitμ))
        ^ (1 / p (Sum.inr a))
      = (∫ y, U.degreeMoment (d₁ : ℝ) y ^ ((d₂ : ℝ) / (d₁ : ℝ)) ∂unitμ)
          ^ ((Fintype.card V₁ : ℝ) / (d₂ : ℝ)) := by
    intro a
    have hpow : ∀ y : ℝ,
        (U.degreeMoment (d₁ : ℝ) y ^ ((Fintype.card V₁ : ℝ) / (d₁ : ℝ)))
            ^ ((d₂ : ℝ) / (Fintype.card V₁ : ℝ))
          = U.degreeMoment (d₁ : ℝ) y ^ ((d₂ : ℝ) / (d₁ : ℝ)) := by
      intro y
      rw [← Real.rpow_mul (hDnn y)]
      congr 1
      field_simp
    have hint : (∫ x : V₂ → ℝ, f (Sum.inr a) x ^ p (Sum.inr a)
          ∂(Measure.pi fun _ : V₂ => unitμ))
        = ∫ y, U.degreeMoment (d₁ : ℝ) y ^ ((d₂ : ℝ) / (d₁ : ℝ)) ∂unitμ := by
      show (∫ x : V₂ → ℝ, (U.degreeMoment (d₁ : ℝ) (x a) ^ ((Fintype.card V₁ : ℝ) / (d₁ : ℝ)))
          ^ ((d₂ : ℝ) / (Fintype.card V₁ : ℝ)) ∂(Measure.pi fun _ => unitμ)) = _
      rw [integral_pi_eval_coord (b := a)
        (g := fun y : ℝ => (U.degreeMoment (d₁ : ℝ) y ^ ((Fintype.card V₁ : ℝ) / (d₁ : ℝ)))
          ^ ((d₂ : ℝ) / (Fintype.card V₁ : ℝ)))
        (((kernel_measurable_degreeMoment U _).pow_const _).pow_const _)]
      exact integral_congr_ae (Filter.Eventually.of_forall hpow)
    rw [hint]
    show _ ^ (1 / ((d₂ : ℝ) / (Fintype.card V₁ : ℝ))) = _
    rw [one_div_div]
  rw [Fintype.prod_sum_type]
  congr 1
  · rw [Finset.prod_congr rfl fun e (_ : e ∈ (Finset.univ : Finset {e // e ∈ G₂.edgeFinset})) =>
      hleft e, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ← Real.rpow_natCast (U.moment (d₂ : ℝ) ^ (1 / (d₂ : ℝ))) G₂.edgeFinset.card,
      ← Real.rpow_mul hMnn]
    congr 1
    field_simp
  · rw [Finset.prod_congr rfl fun a (_ : a ∈ (Finset.univ : Finset V₂)) => hright a,
      Finset.prod_const, Finset.card_univ,
      ← Real.rpow_natCast ((∫ y, U.degreeMoment (d₁ : ℝ) y ^ ((d₂ : ℝ) / (d₁ : ℝ)) ∂unitμ)
        ^ ((Fintype.card V₁ : ℝ) / (d₂ : ℝ))) (Fintype.card V₂),
      ← Real.rpow_mul hIntnn]
    congr 1
    field_simp

/-! ### The two applications combined -/

omit [DecidableEq V₂] in
/-- The integrand of the outer integral is bounded and measurable, hence integrable. -/
theorem integrable_outer_integrand (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {r t : ℝ}
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    Integrable (fun x : V₂ → ℝ => (∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' x e)
        * ∏ a : V₂, U.degreeMoment r (x a) ^ t) (Measure.pi fun _ : V₂ => unitμ) := by
  classical
  obtain ⟨C, hC0, hCbdd⟩ := kernel_exists_bound U
  have hCle : ∀ u v, U.toFun u v ≤ C := fun u v => (le_abs_self _).trans (hCbdd u v)
  have hDnn : ∀ v : ℝ, 0 ≤ U.degreeMoment r v := fun v => kernel_degreeMoment_nonneg U hU r v
  refine integrable_of_abs_le
    ((Finset.measurable_prod _ fun e _ => measurable_edgeVal_kernel U e).mul
      (Finset.measurable_prod _ fun a _ =>
        ((kernel_measurable_degreeMoment U r).comp (measurable_pi_apply a)).pow_const t))
    (C ^ G₂.edgeFinset.card * ((C ^ r) ^ t) ^ Fintype.card V₂) fun x => ?_
  rw [abs_mul]
  refine mul_le_mul (abs_prod_edgeVal_le U hCbdd _ x) ?_ (abs_nonneg _) (by positivity)
  rw [Finset.abs_prod]
  calc ∏ a : V₂, |U.degreeMoment r (x a) ^ t|
      ≤ ∏ _a : V₂, (C ^ r) ^ t := by
        refine Finset.prod_le_prod (fun a _ => abs_nonneg _) (fun a _ => ?_)
        rw [abs_of_nonneg (Real.rpow_nonneg (hDnn _) t)]
        exact Real.rpow_le_rpow (hDnn _) (kernel_degreeMoment_le U hU hCle hr _) ht
    _ = ((C ^ r) ^ t) ^ Fintype.card V₂ := by rw [Finset.prod_const, Finset.card_univ]

/-- **The analytic bound of `thm:joins`.**  Combining the two applications of `lem:finner`,
`t(G₁+G₂,U) ≤ M_{λ₁}(U)^{m₁/λ₁} M_{λ₂}(U)^{m₂/λ₂} (∫ d_{U,λ₁}^{λ₂/λ₁})^{n₁n₂/λ₂}`. -/
theorem tDensity_join_le (J : SimpleGraph (V₁ ⊕ V₂)) [DecidableRel J.Adj]
    (hll : ∀ a a', J.Adj (Sum.inl a) (Sum.inl a') ↔ G₁.Adj a a')
    (hrr : ∀ b b', J.Adj (Sum.inr b) (Sum.inr b') ↔ G₂.Adj b b')
    (hlr : ∀ a b, J.Adj (Sum.inl a) (Sum.inr b))
    (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {ρ₁ ρ₂ d₁ d₂ : ℕ}
    (h₁ : ∀ v, G₁.degree v = ρ₁) (h₂ : ∀ v, G₂.degree v = ρ₂)
    (hd₁ : d₁ = ρ₁ + Fintype.card V₂) (hd₂ : d₂ = Fintype.card V₁ + ρ₂) (hd₁1 : 1 ≤ d₁)
    (hn₁ : 1 ≤ Fintype.card V₁) :
    U.tDensity J
      ≤ U.moment d₁ ^ ((G₁.edgeFinset.card : ℝ) / (d₁ : ℝ))
        * (U.moment d₂ ^ ((G₂.edgeFinset.card : ℝ) / (d₂ : ℝ))
          * (∫ y, U.degreeMoment d₁ y ^ ((d₂ : ℝ) / (d₁ : ℝ)) ∂unitμ)
              ^ ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) / (d₂ : ℝ))) := by
  classical
  have hd₁R : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast hd₁1
  have hMnn : 0 ≤ U.moment (d₁ : ℝ) := U.moment_nonneg hU _
  have hprodnn : ∀ x : V₂ → ℝ, 0 ≤ ∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' x e := by
    intro x
    refine Finset.prod_nonneg fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v => exact hU _ _
  rw [tDensity_join_eq G₁ G₂ J hll hrr hlr U]
  -- the inner integral, by the first application of `lem:finner`
  have hinner : ∀ x : V₂ → ℝ,
      (∫ z : V₁ → ℝ, joinIntegrand G₁ G₂ U z x ∂(Measure.pi fun _ : V₁ => unitμ))
        ≤ U.moment (d₁ : ℝ) ^ ((G₁.edgeFinset.card : ℝ) / (d₁ : ℝ))
          * ((∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' x e)
            * ∏ a : V₂, U.degreeMoment (d₁ : ℝ) (x a)
                ^ ((Fintype.card V₁ : ℝ) / (d₁ : ℝ))) := by
    intro x
    have hrw : ∀ z : V₁ → ℝ, joinIntegrand G₁ G₂ U z x
        = (∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' x e)
          * ((∏ e ∈ G₁.edgeFinset, edgeVal U.toFun U.symm' z e)
            * ∏ b : V₁, ∏ a : V₂, U.toFun (z b) (x a)) := by
      intro z; simp only [joinIntegrand]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hrw), integral_const_mul]
    calc (∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' x e)
          * ∫ z : V₁ → ℝ, (∏ e ∈ G₁.edgeFinset, edgeVal U.toFun U.symm' z e)
              * ∏ b : V₁, ∏ a : V₂, U.toFun (z b) (x a) ∂(Measure.pi fun _ : V₁ => unitμ)
        ≤ (∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' x e)
          * (U.moment (d₁ : ℝ) ^ ((G₁.edgeFinset.card : ℝ) / (d₁ : ℝ))
            * ∏ a : V₂, U.degreeMoment (d₁ : ℝ) (x a)
                ^ ((Fintype.card V₁ : ℝ) / (d₁ : ℝ))) :=
          mul_le_mul_of_nonneg_left (join_finner_inner G₁ U hU h₁ hd₁ hd₁1 x) (hprodnn x)
      _ = _ := by ring
  have hnn : ∀ x : V₂ → ℝ,
      0 ≤ ∫ z : V₁ → ℝ, joinIntegrand G₁ G₂ U z x ∂(Measure.pi fun _ : V₁ => unitμ) := by
    intro x
    refine integral_nonneg fun z => ?_
    refine mul_nonneg (mul_nonneg ?_ (hprodnn x)) (Finset.prod_nonneg fun b _ =>
      Finset.prod_nonneg fun a _ => hU _ _)
    refine Finset.prod_nonneg fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v => exact hU _ _
  calc ∫ x : V₂ → ℝ, (∫ z : V₁ → ℝ, joinIntegrand G₁ G₂ U z x
          ∂(Measure.pi fun _ : V₁ => unitμ)) ∂(Measure.pi fun _ : V₂ => unitμ)
      ≤ ∫ x : V₂ → ℝ, U.moment (d₁ : ℝ) ^ ((G₁.edgeFinset.card : ℝ) / (d₁ : ℝ))
          * ((∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' x e)
            * ∏ a : V₂, U.degreeMoment (d₁ : ℝ) (x a) ^ ((Fintype.card V₁ : ℝ) / (d₁ : ℝ)))
          ∂(Measure.pi fun _ : V₂ => unitμ) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall hnn)
          ((integrable_outer_integrand G₂ U hU hd₁R.le (by positivity)).const_mul _)
          (Filter.Eventually.of_forall hinner)
    _ = U.moment (d₁ : ℝ) ^ ((G₁.edgeFinset.card : ℝ) / (d₁ : ℝ))
          * ∫ x : V₂ → ℝ, (∏ e ∈ G₂.edgeFinset, edgeVal U.toFun U.symm' x e)
            * ∏ a : V₂, U.degreeMoment (d₁ : ℝ) (x a) ^ ((Fintype.card V₁ : ℝ) / (d₁ : ℝ))
            ∂(Measure.pi fun _ : V₂ => unitμ) := integral_const_mul _ _
    _ ≤ U.moment (d₁ : ℝ) ^ ((G₁.edgeFinset.card : ℝ) / (d₁ : ℝ))
          * (U.moment (d₂ : ℝ) ^ ((G₂.edgeFinset.card : ℝ) / (d₂ : ℝ))
            * (∫ y, U.degreeMoment (d₁ : ℝ) y ^ ((d₂ : ℝ) / (d₁ : ℝ)) ∂unitμ)
                ^ ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ) / (d₂ : ℝ))) :=
        mul_le_mul_of_nonneg_left (join_finner_outer G₂ U hU h₂ hd₁1 hd₂ hn₁)
          (Real.rpow_nonneg hMnn _)

end EdgeSplit

end UpperTailPhaseBoundaries.Families
