import UpperTailPhaseBoundaries.Families.Support.IdentifyFubini
import UpperTailPhaseBoundaries.Families.Support.IdentifyPower

/-!
# The analytic step of `thm:edge-joining`

The graph of `def:edge-joining` is a `d`-regular graph `G` (the disjoint union of the blocks)
together with `b` added edges `a(e,0) a(e,1)` between `2b` distinct vertices `a(e,k)` that are
pairwise non-adjacent in `G`.  This file bounds its homomorphism density, in a form that does not
refer to the blocks.

* `Families.edgeJoinWeight U a x = ∏_e U(x_{a(e,0)}, x_{a(e,1)})` — the product of the factors
  of the added edges;
* `Families.edgeJoinIntegral_holder_le` — **Hölder's step**:
  `∫ ∏_e U(x_{a(e,0)}, x_{a(e,1)}) ∏_{e,k} d_{U,d}(x_{a(e,k)}) dx ≤ Q^b` with
  `Q = M_{d+1}(U)^{1/(d+1)} (∫ d_{U,d}^{(d+1)/d})^{2d/(d+1)}`, by Finner's inequality with
  exponent `d+1` on every added-edge factor and `(d+1)/d` on every degree factor;
* `Families.edgeJoinIntegral_weight_le` — **conditioning on the attachment variables**:
  `∫ ∏_e U(x_{a(e,0)}, x_{a(e,1)}) ∏_{ab ∈ E(G)} U(x_a,x_b) dx ≤ M_d(U)^{|V|/2 - 2b} Q^b`,
  by `lem:rooted-regular` (`Families.rootedDensity_le`) for `G` and `S = {a(e,k)}`.
-/

namespace UpperTailPhaseBoundaries

namespace Families

open MeasureTheory Real

section EdgeJoinFinner

variable {V : Type*} [Fintype V] [DecidableEq V] {b : ℕ}

/-- The product `∏_e U(x_{a(e,0)}, x_{a(e,1)})` of the factors of the `b` added edges of
`def:edge-joining`. -/
noncomputable def edgeJoinWeight (U : Kernel) (a : Fin b × Fin 2 → V) (x : V → ℝ) : ℝ :=
  ∏ e : Fin b, U.toFun (x (a (e, 0))) (x (a (e, 1)))

omit [Fintype V] [DecidableEq V] in
theorem edgeJoinWeight_measurable (U : Kernel) (a : Fin b × Fin 2 → V) :
    Measurable (edgeJoinWeight U a) := by
  unfold edgeJoinWeight
  refine Finset.measurable_prod _ fun e _ => ?_
  have hpair : Measurable fun x : V → ℝ => (x (a (e, 0)), x (a (e, 1))) := by fun_prop
  exact U.meas'.comp hpair

omit [Fintype V] [DecidableEq V] in
theorem edgeJoinWeight_nonneg (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (a : Fin b × Fin 2 → V) (x : V → ℝ) : 0 ≤ edgeJoinWeight U a x :=
  Finset.prod_nonneg fun _ _ => hU _ _

omit [Fintype V] [DecidableEq V] in
theorem edgeJoinWeight_abs_le (U : Kernel) {C : ℝ} (hC : ∀ x y, |U.toFun x y| ≤ C)
    (a : Fin b × Fin 2 → V) (x : V → ℝ) : |edgeJoinWeight U a x| ≤ C ^ b := by
  unfold edgeJoinWeight
  rw [Finset.abs_prod]
  calc ∏ e : Fin b, |U.toFun (x (a (e, 0))) (x (a (e, 1)))|
      ≤ ∏ _e : Fin b, C :=
        Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun _ _ => hC _ _
    _ = C ^ b := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Hölder's step in the proof of `thm:edge-joining`.**  If the `2b` vertices `a(e,k)` are
distinct, then for a nonnegative kernel `U`
`∫ ∏_e U(x_{a(e,0)}, x_{a(e,1)}) ∏_{e,k} d_{U,d}(x_{a(e,k)}) dx
  ≤ (M_{d+1}(U)^{1/(d+1)} (∫ d_{U,d}^{(d+1)/d})^{2d/(d+1)})^b`.
This is Finner's inequality (`lem:finner`) with exponent `d+1` on every edge factor and `(d+1)/d`
on every degree factor: each coordinate `x_{a(e,k)}` occurs in one factor of each kind, and
`1/(d+1) + d/(d+1) = 1`. -/
theorem edgeJoinIntegral_holder_le (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {d : ℕ}
    (hd : 1 ≤ d) {a : Fin b × Fin 2 → V} (ha : Function.Injective a) :
    ∫ x : V → ℝ, edgeJoinWeight U a x * ∏ q : Fin b × Fin 2, U.degreeMoment (d : ℝ) (x (a q))
        ∂(Measure.pi fun _ : V => unitμ)
      ≤ (U.moment ((d : ℝ) + 1) ^ (1 / ((d : ℝ) + 1)) *
          (∫ y, U.degreeMoment (d : ℝ) y ^ (((d : ℝ) + 1) / (d : ℝ)) ∂unitμ) ^
            (2 * (d : ℝ) / ((d : ℝ) + 1))) ^ (b : ℝ) := by
  have hdR : (1:ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0:ℝ) < (d : ℝ) := by linarith
  obtain ⟨C, -, hCa⟩ := kernel_exists_bound U
  have hC : ∀ x y, U.toFun x y ≤ C := fun x y => (le_abs_self _).trans (hCa x y)
  have hne : ∀ e : Fin b, a (e, 0) ≠ a (e, 1) := by
    intro e h
    have h' := ha h
    simp only [Prod.mk.injEq, true_and] at h'
    exact absurd h' (by decide)
  -- the data for Finner's inequality
  let supp : Fin b ⊕ (Fin b × Fin 2) → Finset V :=
    Sum.elim (fun e => {a (e, 0), a (e, 1)}) (fun q => {a q})
  let f : Fin b ⊕ (Fin b × Fin 2) → (V → ℝ) → ℝ :=
    Sum.elim (fun e x => U.toFun (x (a (e, 0))) (x (a (e, 1))))
      (fun q x => U.degreeMoment (d : ℝ) (x (a q)))
  let p : Fin b ⊕ (Fin b × Fin 2) → ℝ :=
    Sum.elim (fun _ => (d : ℝ) + 1) (fun _ => ((d : ℝ) + 1) / (d : ℝ))
  have hp : ∀ α, 1 ≤ p α := by
    rintro (e | q)
    · show (1:ℝ) ≤ (d : ℝ) + 1
      linarith
    · show (1:ℝ) ≤ ((d : ℝ) + 1) / (d : ℝ)
      rw [le_div_iff₀ hdpos]
      linarith
  have hmeas : ∀ α, Measurable (f α) := by
    rintro (e | q)
    · have hpair : Measurable fun x : V → ℝ => (x (a (e, 0)), x (a (e, 1))) := by fun_prop
      exact U.meas'.comp hpair
    · exact (kernel_measurable_degreeMoment U (d : ℝ)).comp (measurable_pi_apply (a q))
  have hnonneg : ∀ α x, 0 ≤ f α x := by
    rintro (e | q) x
    · exact hU _ _
    · exact kernel_degreeMoment_nonneg U hU _ _
  have hbdd : ∀ α, ∃ D, ∀ x, f α x ≤ D := by
    rintro (e | q)
    · exact ⟨C, fun x => hC _ _⟩
    · exact ⟨C ^ (d : ℝ), fun x => kernel_degreeMoment_le U hU hC hdpos.le _⟩
  have hdep : ∀ α x y, (∀ i ∈ supp α, x i = y i) → f α x = f α y := by
    rintro (e | q) x y h
    · show U.toFun (x (a (e, 0))) (x (a (e, 1))) = U.toFun (y (a (e, 0))) (y (a (e, 1)))
      rw [h (a (e, 0)) (by simp [supp]), h (a (e, 1)) (by simp [supp])]
    · show U.degreeMoment (d : ℝ) (x (a q)) = U.degreeMoment (d : ℝ) (y (a q))
      rw [h (a q) (by simp [supp])]
  have hcover : ∀ i, ∑ α ∈ Finset.univ.filter (fun α => i ∈ supp α), 1 / p α ≤ 1 := by
    intro i
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    by_cases hi : ∃ q, a q = i
    · obtain ⟨q₀, rfl⟩ := hi
      have h1 : ∀ e : Fin b, a q₀ ∈ supp (Sum.inl e) ↔ q₀.1 = e := by
        intro e
        show a q₀ ∈ ({a (e, 0), a (e, 1)} : Finset V) ↔ q₀.1 = e
        rw [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · exact congrArg Prod.fst (ha h)
          · exact congrArg Prod.fst (ha h)
        · rintro rfl
          obtain ⟨e, k⟩ := q₀
          fin_cases k
          · exact Or.inl rfl
          · exact Or.inr rfl
      have h2 : ∀ q, a q₀ ∈ supp (Sum.inr q) ↔ q₀ = q := by
        intro q
        show a q₀ ∈ ({a q} : Finset V) ↔ q₀ = q
        rw [Finset.mem_singleton]
        exact ⟨fun h => ha h, fun h => h ▸ rfl⟩
      simp only [h1, h2, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      show 1 / ((d : ℝ) + 1) + 1 / (((d : ℝ) + 1) / (d : ℝ)) ≤ 1
      rw [one_div_div, ← add_div, add_comm]
      exact le_of_eq (div_self (by linarith))
    · have h1 : ∀ e : Fin b, i ∉ supp (Sum.inl e) := by
        intro e hmem
        have hmem' : i ∈ ({a (e, 0), a (e, 1)} : Finset V) := hmem
        rw [Finset.mem_insert, Finset.mem_singleton] at hmem'
        rcases hmem' with h | h
        · exact hi ⟨(e, 0), h.symm⟩
        · exact hi ⟨(e, 1), h.symm⟩
      have h2 : ∀ q, i ∉ supp (Sum.inr q) := by
        intro q hmem
        have hmem' : i ∈ ({a q} : Finset V) := hmem
        exact hi ⟨q, (Finset.mem_singleton.mp hmem').symm⟩
      simp only [h1, h2, if_false, Finset.sum_const_zero, add_zero]
      norm_num
  have hF := finner supp f p hp hmeas hnonneg hbdd hdep hcover
  -- the left side
  have hL : ∀ x : V → ℝ, ∏ α, f α x
      = edgeJoinWeight U a x * ∏ q : Fin b × Fin 2, U.degreeMoment (d : ℝ) (x (a q)) := by
    intro x
    rw [Fintype.prod_sum_type]
    rfl
  simp only [hL] at hF
  refine hF.trans (le_of_eq ?_)
  -- the right side
  set M := U.moment ((d : ℝ) + 1) with hMdef
  set I := ∫ y, U.degreeMoment (d : ℝ) y ^ (((d : ℝ) + 1) / (d : ℝ)) ∂unitμ with hIdef
  have hMnn : 0 ≤ M := U.moment_nonneg hU _
  have hInn : 0 ≤ I := integral_degreeMoment_rpow_nonneg U hU _ _
  have e1 : ∀ e : Fin b,
      (∫ x, f (Sum.inl e) x ^ p (Sum.inl e) ∂(Measure.pi fun _ : V => unitμ)) ^
        (1 / p (Sum.inl e)) = M ^ (1 / ((d : ℝ) + 1)) := by
    intro e
    show (∫ x : V → ℝ, U.toFun (x (a (e, 0))) (x (a (e, 1))) ^ ((d : ℝ) + 1)
      ∂(Measure.pi fun _ : V => unitμ)) ^ (1 / ((d : ℝ) + 1)) = _
    rw [integral_pi_pair (g := fun z : ℝ × ℝ => U.toFun z.1 z.2 ^ ((d : ℝ) + 1)) (hne e)
      (U.meas'.pow_const _)]
    rfl
  have e2 : ∀ q : Fin b × Fin 2,
      (∫ x, f (Sum.inr q) x ^ p (Sum.inr q) ∂(Measure.pi fun _ : V => unitμ)) ^
        (1 / p (Sum.inr q)) = I ^ (2 * (d : ℝ) / ((d : ℝ) + 1) / 2) := by
    intro q
    show (∫ x : V → ℝ, U.degreeMoment (d : ℝ) (x (a q)) ^ (((d : ℝ) + 1) / (d : ℝ))
      ∂(Measure.pi fun _ : V => unitμ)) ^ (1 / (((d : ℝ) + 1) / (d : ℝ))) = _
    rw [integral_pi_eval_coord
      (g := fun y : ℝ => U.degreeMoment (d : ℝ) y ^ (((d : ℝ) + 1) / (d : ℝ)))
      ((kernel_measurable_degreeMoment U (d : ℝ)).pow_const _)]
    congr 1
    field_simp
  rw [Fintype.prod_sum_type, Finset.prod_congr rfl (fun e _ => e1 e),
    Finset.prod_congr rfl (fun q _ => e2 q), Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Real.mul_rpow (Real.rpow_nonneg hMnn _) (Real.rpow_nonneg hInn _),
    ← Real.rpow_natCast (M ^ (1 / ((d : ℝ) + 1))) b,
    ← Real.rpow_natCast (I ^ (2 * (d : ℝ) / ((d : ℝ) + 1) / 2)) (b * 2),
    ← Real.rpow_mul hInn, ← Real.rpow_mul hInn]
  congr 2
  push_cast
  ring

/-- **Conditioning on the attachment variables in the proof of `thm:edge-joining`.**  Let `G` be
a `d`-regular graph and let the `2b` vertices `a(e,k)` be distinct and pairwise non-adjacent in
`G`.  Then, for a nonnegative kernel `U`,
`∫ ∏_e U(x_{a(e,0)}, x_{a(e,1)}) ∏_{uv ∈ E(G)} U(x_u, x_v) dx ≤ M_d(U)^{|V|/2 - 2b} Q^b`
with `Q = M_{d+1}(U)^{1/(d+1)} (∫ d_{U,d}^{(d+1)/d})^{2d/(d+1)}`.  The weight depends only on
the attachment variables, so the integral is `∫ ∏_e U(…) ρ_{G,S}`; `lem:rooted-regular`
(`Families.rootedDensity_le`) bounds `ρ_{G,S}` and `edgeJoinIntegral_holder_le` finishes. -/
theorem edgeJoinIntegral_weight_le (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : ∀ v, G.degree v = d)
    {a : Fin b × Fin 2 → V} (ha : Function.Injective a) (hind : ∀ p q, ¬ G.Adj (a p) (a q)) :
    ∫ u : V → ℝ, edgeJoinWeight U a u * ∏ e ∈ G.edgeFinset, edgeVal U.toFun U.symm' u e
        ∂(Measure.pi fun _ : V => unitμ)
      ≤ U.moment (d : ℝ) ^ ((Fintype.card V : ℝ) / 2 - 2 * (b : ℝ)) *
        (U.moment ((d : ℝ) + 1) ^ (1 / ((d : ℝ) + 1)) *
          (∫ y, U.degreeMoment (d : ℝ) y ^ (((d : ℝ) + 1) / (d : ℝ)) ∂unitμ) ^
            (2 * (d : ℝ) / ((d : ℝ) + 1))) ^ (b : ℝ) := by
  obtain ⟨C, hC0, hCa⟩ := kernel_exists_bound U
  have hC : ∀ x y, U.toFun x y ≤ C := fun x y => (le_abs_self _).trans (hCa x y)
  have hdpos : (0:ℝ) < (d : ℝ) := by exact_mod_cast hd
  -- `S`: the attachment vertices
  set S : Finset V := Finset.univ.image a with hSdef
  have hScard : S.card = 2 * b := by
    rw [hSdef, Finset.card_image_of_injective _ ha, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin, mul_comm]
  have hmemS : ∀ q, a q ∈ S := fun q => Finset.mem_image_of_mem a (Finset.mem_univ q)
  have hSind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
    intro x hx y hy
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hy
    exact hind p q
  -- the weight depends only on the coordinates in `S`
  have hgS : ∀ u u' : V → ℝ, (∀ v ∈ S, u v = u' v) →
      edgeJoinWeight U a u = edgeJoinWeight U a u' := by
    intro u u' h
    unfold edgeJoinWeight
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [h _ (hmemS (e, 0)), h _ (hmemS (e, 1))]
  have hcond := identifyIntegral_rootedDensity U G S (edgeJoinWeight_measurable U a)
    (edgeJoinWeight_abs_le U hCa a) hgS
  rw [← hcond]
  -- `lem:rooted-regular` at every point
  set P : (V → ℝ) → ℝ := fun x => ∏ q : Fin b × Fin 2, U.degreeMoment (d : ℝ) (x (a q))
    with hPdef
  have hprodS : ∀ x : V → ℝ, ∏ s ∈ S, U.degreeMoment (d : ℝ) (x s) = P x := fun x =>
    Finset.prod_image fun p _ q _ h => ha h
  have hbound : ∀ x : V → ℝ, edgeJoinWeight U a x * rootedDensity U G S x
      ≤ U.moment (d : ℝ) ^ ((Fintype.card V : ℝ) / 2 - 2 * (b : ℝ)) *
        (edgeJoinWeight U a x * P x) := by
    intro x
    have h := rootedDensity_le U hU G hd hreg S hSind x
    rw [hScard, hprodS x] at h
    push_cast at h
    calc edgeJoinWeight U a x * rootedDensity U G S x
        ≤ edgeJoinWeight U a x *
          (U.moment (d : ℝ) ^ ((Fintype.card V : ℝ) / 2 - 2 * (b : ℝ)) * P x) :=
          mul_le_mul_of_nonneg_left h (edgeJoinWeight_nonneg U hU a x)
      _ = _ := by ring
  -- integrability of the bound
  have hPm : Measurable P := Finset.measurable_prod _ fun q _ =>
    (kernel_measurable_degreeMoment U (d : ℝ)).comp (measurable_pi_apply (a q))
  have hPnn : ∀ x, 0 ≤ P x := fun x =>
    Finset.prod_nonneg fun q _ => kernel_degreeMoment_nonneg U hU _ _
  have hPle : ∀ x, P x ≤ (C ^ (d : ℝ)) ^ (b * 2) := by
    intro x
    calc P x ≤ ∏ _q : Fin b × Fin 2, C ^ (d : ℝ) :=
          Finset.prod_le_prod (fun q _ => kernel_degreeMoment_nonneg U hU _ _)
            fun q _ => kernel_degreeMoment_le U hU hC hdpos.le _
      _ = (C ^ (d : ℝ)) ^ (b * 2) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            Fintype.card_fin]
  have hint : Integrable (fun x => edgeJoinWeight U a x * P x)
      (Measure.pi fun _ : V => unitμ) := by
    refine integrable_of_abs_le ((edgeJoinWeight_measurable U a).mul hPm)
      (C ^ b * (C ^ (d : ℝ)) ^ (b * 2)) fun x => ?_
    rw [abs_mul, abs_of_nonneg (hPnn x)]
    exact mul_le_mul (edgeJoinWeight_abs_le U hCa a x) (hPle x) (hPnn x) (by positivity)
  refine le_trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x =>
      mul_nonneg (edgeJoinWeight_nonneg U hU a x) (rootedDensity_nonneg U hU G S x))
    (hint.const_mul _) (Filter.Eventually.of_forall hbound)) ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (edgeJoinIntegral_holder_le U hU hd ha)
    (Real.rpow_nonneg (U.moment_nonneg hU _) _)

end EdgeJoinFinner

end Families

end UpperTailPhaseBoundaries
