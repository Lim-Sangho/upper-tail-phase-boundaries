import UpperTailPhaseBoundaries.Families.Support.Marginal

/-!
# `lem:rooted-regular` for a graph that is regular only off `S`

`Families.rootedDensity_le` assumes that `B` is `d`-regular.  In `thm:identification` the graph
`H` has degree `d` at the `L` vertices that are not identified and degree `2d` at the `b`
identified ones, so Finner's inequality has to be applied in the following slightly more general
form: only the vertices outside the independent set `S` need to have degree `d`, and the vertices
of `S` contribute `d_{U,d}(x_s)` raised to the power `deg(s)/d`.

* `Families.identifyRootedDensity_le` — for `S` independent and `B` `d`-regular off `S`,
  `ρ_{B,S}(x_S) ≤ M_d(U)^{(m - ∑_{s ∈ S} deg s)/d} ∏_{s ∈ S} d_{U,d}(x_s)^{deg(s)/d}`.

The proof is the one of `Families.rootedDensity_le`; the only changes are in the bookkeeping of the
exponents, and in the verification of Finner's covering condition at a vertex of `S` (where the
condition is vacuous, since no edge factor depends on a frozen coordinate).
-/

namespace UpperTailPhaseBoundaries

namespace Families

open MeasureTheory Real

section IdentifyFinner

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`lem:rooted-regular` for a graph that is `d`-regular off the independent set `S`.**
For a nonnegative kernel `U`,
`ρ_{B,S}(x_S) ≤ M_d(U)^{(m - ∑_{s ∈ S} deg s)/d} ∏_{s ∈ S} d_{U,d}(x_s)^{deg(s)/d}`. -/
theorem identifyRootedDensity_le (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (B : SimpleGraph V)
    [DecidableRel B.Adj] {d : ℕ} (hd : 1 ≤ d) (S : Finset V)
    (hreg : ∀ v, v ∉ S → B.degree v = d) (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ B.Adj a b) (x : V → ℝ) :
    rootedDensity U B S x
      ≤ U.moment d ^ (((B.edgeFinset.card : ℝ) - ∑ s ∈ S, (B.degree s : ℝ)) / (d : ℝ))
        * ∏ s ∈ S, U.degreeMoment d (x s) ^ ((B.degree s : ℝ) / (d : ℝ)) := by
  classical
  have hdR : (1:ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0:ℝ) < (d : ℝ) := by linarith
  obtain ⟨C, hCbdd⟩ := U.bdd'
  -- the data for Finner's inequality
  let A := {e // e ∈ B.edgeFinset}
  let w : (V → ℝ) → V → ℝ := fun z v => if v ∈ S then x v else z v
  let supp : A → Finset V := fun α => Finset.univ.filter fun v => v ∈ (α : Sym2 V) ∧ v ∉ S
  let f : A → (V → ℝ) → ℝ := fun α z => edgeVal U.toFun U.symm' (w z) α
  have hwmeas : ∀ v : V, Measurable fun z : V → ℝ => w z v := by
    intro v
    by_cases hv : v ∈ S
    · simp only [w, if_pos hv]; exact measurable_const
    · simp only [w, if_neg hv]; exact measurable_pi_apply v
  have hmeas : ∀ α, Measurable (f α) := by
    rintro ⟨e, -⟩
    induction e using Sym2.ind with
    | _ a b =>
      show Measurable fun z : V → ℝ => U.toFun (w z a) (w z b)
      exact U.meas'.comp ((hwmeas a).prodMk (hwmeas b))
  have hnonneg : ∀ α z, 0 ≤ f α z := by
    rintro ⟨e, -⟩ z
    induction e using Sym2.ind with
    | _ a b => exact hU _ _
  have hbdd : ∀ α, ∃ D, ∀ z, f α z ≤ D := by
    rintro ⟨e, -⟩
    refine ⟨C, fun z => ?_⟩
    induction e using Sym2.ind with
    | _ a b => exact (le_abs_self _).trans (hCbdd _ _)
  have hdep : ∀ α z z', (∀ i ∈ supp α, z i = z' i) → f α z = f α z' := by
    rintro ⟨e, -⟩ z z'
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      show U.toFun (w z a) (w z b) = U.toFun (w z' a) (w z' b)
      have key : ∀ v : V, v ∈ (s(a, b) : Sym2 V) → w z v = w z' v := by
        intro v hv
        by_cases hvS : v ∈ S
        · simp only [w, if_pos hvS]
        · simp only [w, if_neg hvS]
          refine h v ?_
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hv, hvS⟩
      rw [key a (by simp), key b (by simp)]
  -- Finner's covering condition: at a frozen coordinate no factor depends on it
  have hcover : ∀ i : V, ∑ α ∈ Finset.univ.filter (fun α : A => i ∈ supp α), 1 / (d:ℝ) ≤ 1 := by
    intro i
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun α : A => i ∈ supp α)).card ≤ d := by
      by_cases hi : i ∈ S
      · have hempty : Finset.univ.filter (fun α : A => i ∈ supp α) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun α hα => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, supp] at hα
          exact hα.2 hi
        rw [hempty, Finset.card_empty]
        omega
      · calc (Finset.univ.filter (fun α : A => i ∈ supp α)).card
            ≤ (B.edgeFinset.filter fun e => i ∈ e).card := by
              refine Finset.card_le_card_of_injOn (fun α => α.val) ?_ ?_
              · intro α hα
                simp only [supp, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
                  true_and] at hα ⊢
                exact ⟨α.2, hα.1⟩
              · intro α _ β _ h
                exact Subtype.ext h
          _ = B.degree i := by
              rw [← B.incidenceFinset_eq_filter i, SimpleGraph.card_incidenceFinset_eq_degree]
          _ = d := hreg i hi
    have hcardR : ((Finset.univ.filter (fun α : A => i ∈ supp α)).card : ℝ) ≤ (d:ℝ) := by
      exact_mod_cast hcard
    calc ((Finset.univ.filter (fun α : A => i ∈ supp α)).card : ℝ) * (1 / (d:ℝ))
        ≤ (d:ℝ) * (1 / (d:ℝ)) := by gcongr
      _ = 1 := by field_simp
  have hF := finner supp f (fun _ => (d:ℝ)) (fun _ => hdR) hmeas hnonneg hbdd hdep hcover
  have hL : ∫ z, ∏ α, f α z ∂(Measure.pi fun _ : V => unitμ) = rootedDensity U B S x := by
    unfold rootedDensity
    congr 1
    funext z
    exact Finset.prod_coe_sort B.edgeFinset fun e => edgeVal U.toFun U.symm' (w z) e
  rw [hL] at hF
  let F : Sym2 V → ℝ := fun e =>
    (∫ z : V → ℝ, edgeVal U.toFun U.symm' (w z) e ^ (d:ℝ)
      ∂(Measure.pi fun _ : V => unitμ)) ^ (1 / (d:ℝ))
  have hF2 : rootedDensity U B S x ≤ ∏ e ∈ B.edgeFinset, F e :=
    hF.trans (le_of_eq (Finset.prod_coe_sort B.edgeFinset F))
  refine hF2.trans (le_of_eq ?_)
  have hMnn : 0 ≤ U.moment d := U.moment_nonneg hU d
  have hDnn : ∀ v : ℝ, 0 ≤ U.degreeMoment d v := fun v => kernel_degreeMoment_nonneg U hU d v
  -- an edge with no endpoint in `S` contributes `M_d(U)^{1/d}`
  have hFnot : ∀ e ∈ B.edgeFinset, (¬ ∃ s ∈ S, s ∈ e) → F e = U.moment d ^ (1 / (d:ℝ)) := by
    intro e he hne
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact he.ne
      have haS : a ∉ S := fun h => hne ⟨a, h, by simp⟩
      have hbS : b ∉ S := fun h => hne ⟨b, h, by simp⟩
      have heq : (fun z : V → ℝ => edgeVal U.toFun U.symm' (w z) s(a, b) ^ (d:ℝ))
          = fun z : V → ℝ => (fun p : ℝ × ℝ => U.toFun p.1 p.2 ^ (d:ℝ)) (z a, z b) := by
        funext z
        show U.toFun (w z a) (w z b) ^ (d:ℝ) = _
        simp only [w, if_neg haS, if_neg hbS]
      show (∫ z, edgeVal U.toFun U.symm' (w z) s(a, b) ^ (d:ℝ)
        ∂(Measure.pi fun _ : V => unitμ)) ^ (1 / (d:ℝ)) = _
      rw [heq, integral_pi_pair (g := fun p : ℝ × ℝ => U.toFun p.1 p.2 ^ (d:ℝ)) hab
        (U.meas'.pow_const _)]
      rfl
  -- an edge at `s ∈ S` contributes `d_{U,d}(x_s)^{1/d}`
  have hFinc : ∀ s ∈ S, ∀ e ∈ B.incidenceFinset s,
      F e = U.degreeMoment d (x s) ^ (1 / (d:ℝ)) := by
    intro s hs e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    obtain ⟨hee, hse⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : B.Adj a b := hee
      rcases Sym2.mem_iff.mp hse with rfl | rfl
      · have hbS : b ∉ S := fun hb => hS s hs b hb hadj
        have heq : (fun z : V → ℝ => edgeVal U.toFun U.symm' (w z) s(s, b) ^ (d:ℝ))
            = fun z : V → ℝ => (fun y : ℝ => U.toFun (x s) y ^ (d:ℝ)) (z b) := by
          funext z
          show U.toFun (w z s) (w z b) ^ (d:ℝ) = _
          simp only [w, if_pos hs, if_neg hbS]
        show (∫ z, edgeVal U.toFun U.symm' (w z) s(s, b) ^ (d:ℝ)
          ∂(Measure.pi fun _ : V => unitμ)) ^ (1 / (d:ℝ)) = _
        rw [heq, integral_pi_eval_coord (g := fun y : ℝ => U.toFun (x s) y ^ (d:ℝ))
          ((U.meas'.comp measurable_prodMk_left).pow_const _)]
        rfl
      · have haS : a ∉ S := fun ha => hS a ha s hs hadj
        have heq : (fun z : V → ℝ => edgeVal U.toFun U.symm' (w z) s(a, s) ^ (d:ℝ))
            = fun z : V → ℝ => (fun y : ℝ => U.toFun (x s) y ^ (d:ℝ)) (z a) := by
          funext z
          show U.toFun (w z a) (w z s) ^ (d:ℝ) = _
          simp only [w, if_pos hs, if_neg haS]
          rw [U.symm']
        show (∫ z, edgeVal U.toFun U.symm' (w z) s(a, s) ^ (d:ℝ)
          ∂(Measure.pi fun _ : V => unitμ)) ^ (1 / (d:ℝ)) = _
        rw [heq, integral_pi_eval_coord (g := fun y : ℝ => U.toFun (x s) y ^ (d:ℝ))
          ((U.meas'.comp measurable_prodMk_left).pow_const _)]
        rfl
  -- the edges meeting `S` are the disjoint union of the incidence sets of the `s ∈ S`
  have hPeq : B.edgeFinset.filter (fun e => ∃ s ∈ S, s ∈ e)
      = S.biUnion fun s => B.incidenceFinset s := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, SimpleGraph.mem_incidenceFinset,
      SimpleGraph.incidenceSet, Set.mem_sep_iff, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨he, s, hs, hse⟩
      exact ⟨s, hs, he, hse⟩
    · rintro ⟨s, hs, he, hse⟩
      exact ⟨he, s, hs, hse⟩
  have hdisj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      Disjoint (B.incidenceFinset s) (B.incidenceFinset t) := by
    intro s hs t ht hst
    rw [Finset.disjoint_left]
    intro e hes het
    rw [SimpleGraph.mem_incidenceFinset] at hes het
    have hE : e = s(s, t) := (Sym2.mem_and_mem_iff hst).mp ⟨hes.2, het.2⟩
    rw [hE] at hes
    exact hS s hs t ht hes.1
  have hprodP : ∏ e ∈ B.edgeFinset.filter (fun e => ∃ s ∈ S, s ∈ e), F e
      = ∏ s ∈ S, U.degreeMoment d (x s) ^ ((B.degree s : ℝ) / (d:ℝ)) := by
    rw [hPeq, Finset.prod_biUnion (fun s hs t ht hst => hdisj s hs t ht hst)]
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [Finset.prod_congr rfl (fun e he => hFinc s hs e he), Finset.prod_const,
      SimpleGraph.card_incidenceFinset_eq_degree,
      ← Real.rpow_natCast (U.degreeMoment d (x s) ^ (1 / (d:ℝ))) (B.degree s),
      ← Real.rpow_mul (hDnn (x s))]
    congr 1
    field_simp
  have hprodNP : ∏ e ∈ B.edgeFinset.filter (fun e => ¬ ∃ s ∈ S, s ∈ e), F e
      = U.moment d ^ (((B.edgeFinset.filter (fun e => ¬ ∃ s ∈ S, s ∈ e)).card : ℝ) / (d:ℝ)) := by
    rw [Finset.prod_congr rfl (fun e he => hFnot e (Finset.mem_filter.mp he).1
      (Finset.mem_filter.mp he).2), Finset.prod_const,
      ← Real.rpow_natCast (U.moment d ^ (1 / (d:ℝ))) _, ← Real.rpow_mul hMnn]
    congr 1
    field_simp
  -- the exponent
  have hcardP : (B.edgeFinset.filter (fun e => ∃ s ∈ S, s ∈ e)).card = ∑ s ∈ S, B.degree s := by
    rw [hPeq, Finset.card_biUnion (fun s hs t ht hst => hdisj s hs t ht hst)]
    exact Finset.sum_congr rfl fun s _ => SimpleGraph.card_incidenceFinset_eq_degree B s
  have hsplitcard : (B.edgeFinset.filter (fun e => ∃ s ∈ S, s ∈ e)).card
      + (B.edgeFinset.filter (fun e => ¬ ∃ s ∈ S, s ∈ e)).card = B.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hcard : (((B.edgeFinset.filter (fun e => ¬ ∃ s ∈ S, s ∈ e)).card : ℝ)) / (d:ℝ)
      = ((B.edgeFinset.card : ℝ) - ∑ s ∈ S, (B.degree s : ℝ)) / (d:ℝ) := by
    congr 1
    have e1 := hsplitcard
    rw [hcardP] at e1
    have e2 : ((∑ s ∈ S, B.degree s : ℕ) : ℝ)
        + (((B.edgeFinset.filter (fun e => ¬ ∃ s ∈ S, s ∈ e)).card : ℕ) : ℝ)
        = ((B.edgeFinset.card : ℕ) : ℝ) := by exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) e1
    push_cast at e2
    linarith
  rw [← Finset.prod_filter_mul_prod_filter_not B.edgeFinset (fun e => ∃ s ∈ S, s ∈ e) F,
    hprodP, hprodNP, hcard]
  ring

end IdentifyFinner

end Families

end UpperTailPhaseBoundaries
