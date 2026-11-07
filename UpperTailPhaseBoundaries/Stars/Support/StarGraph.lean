import UpperTailPhaseBoundaries.Paths.Main

/-!
# The star `K_{1,k}` as a graph (`sec:stars`)

Combinatorial facts about `K_{1,k} = completeBipartiteGraph (Fin 1) (Fin k)` and the two
analytic consequences used in `sec:stars`:

* `Stars.tDensity_star` — `t(K_{1,k},W) = ∫ d_W^k`;
* `Stars.DHr_star` — `eq:star-DH`, `D_{K_{1,k},r}(u) = C_k(u,r)/(k r^{k-1})`.
-/

namespace UpperTailPhaseBoundaries.Stars

open UpperTailPhaseBoundaries MeasureTheory

variable {k : ℕ}

/-- The neighbours of the centre of `K_{1,k}` are the `k` leaves. -/
theorem neighborFinset_inl [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj]
    (a : Fin 1) :
    (completeBipartiteGraph (Fin 1) (Fin k)).neighborFinset (Sum.inl a)
      = Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
  ext v
  cases v <;> simp [SimpleGraph.mem_neighborFinset]

/-- The centre of `K_{1,k}` has degree `k`. -/
theorem degree_inl [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj] (a : Fin 1) :
    (completeBipartiteGraph (Fin 1) (Fin k)).degree (Sum.inl a) = k := by
  rw [SimpleGraph.degree, neighborFinset_inl, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- Every leaf of `K_{1,k}` has degree `1`. -/
theorem degree_inr [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj] (b : Fin k) :
    (completeBipartiteGraph (Fin 1) (Fin k)).degree (Sum.inr b) = 1 := by
  have h : (completeBipartiteGraph (Fin 1) (Fin k)).neighborFinset (Sum.inr b)
      = Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext v
    cases v <;> simp [SimpleGraph.mem_neighborFinset]
    exact Subsingleton.elim _ _
  rw [SimpleGraph.degree, h, Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- `K_{1,k}` has `k` edges. -/
theorem card_edgeFinset_star [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin k)).edgeFinset.card = k := by
  have h := (completeBipartiteGraph (Fin 1) (Fin k)).sum_degrees_eq_twice_card_edges
  rw [Fintype.sum_sum_type] at h
  simp only [degree_inl, degree_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at h
  omega

/-- For `k ≥ 2`, the maximum degree of `K_{1,k}` is at least `2`. -/
theorem two_le_maxDegree (hk : 2 ≤ k)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj] :
    2 ≤ (completeBipartiteGraph (Fin 1) (Fin k)).maxDegree := by
  have h := (completeBipartiteGraph (Fin 1) (Fin k)).degree_le_maxDegree (Sum.inl 0)
  rw [degree_inl] at h
  omega

/-- The edges of `K_{1,k}` join the centre to each leaf. -/
theorem edgeFinset_star [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj] :
    (completeBipartiteGraph (Fin 1) (Fin k)).edgeFinset
      = Finset.univ.image (fun b : Fin k => s(Sum.inl 0, Sum.inr b)) := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    cases u <;> cases v <;> simp [SimpleGraph.mem_edgeFinset] <;>
      try exact Subsingleton.elim _ _

/-- **`t(K_{1,k}, W) = ∫ d_W^k`**: the star density is the `k`-th moment of the degree
function. -/
theorem tDensity_star (W : Graphon) [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj] :
    W.tDensity (completeBipartiteGraph (Fin 1) (Fin k)) = ∫ x, W.degree x ^ k ∂unitμ := by
  classical
  -- Step 1: the product over the edges
  have h1 : W.tDensity (completeBipartiteGraph (Fin 1) (Fin k))
      = ∫ x : (Fin 1 ⊕ Fin k) → ℝ, ∏ b : Fin k, W.toFun (x (Sum.inl 0)) (x (Sum.inr b))
        ∂(Measure.pi fun _ => unitμ) := by
    unfold Graphon.tDensity
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    beta_reduce
    rw [edgeFinset_star, Finset.prod_image (fun i _ j _ h => by simpa using h)]
    rfl
  rw [h1]
  -- Step 2: split the centre coordinate from the leaf coordinates
  obtain ⟨g, hgdef⟩ : ∃ g : ((Fin 1 → ℝ) × (Fin k → ℝ)) → ℝ,
      g = fun p => ∏ b : Fin k, W.toFun (p.1 0) (p.2 b) := ⟨_, rfl⟩
  have hmp := measurePreserving_sumPiEquivProdPi (X := fun _ : Fin 1 ⊕ Fin k => ℝ)
    (fun _ => unitμ)
  have h2 : ∫ x : (Fin 1 ⊕ Fin k) → ℝ, ∏ b : Fin k, W.toFun (x (Sum.inl 0)) (x (Sum.inr b))
      ∂(Measure.pi fun _ => unitμ)
      = ∫ p, g p
        ∂((Measure.pi fun _ : Fin 1 => unitμ).prod (Measure.pi fun _ : Fin k => unitμ)) := by
    rw [← hmp.integral_comp' g]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [hgdef]
    rfl
  rw [h2]
  -- Step 3: Fubini
  have hgmeas : Measurable g := by
    rw [hgdef]
    refine Finset.measurable_prod _ fun b _ => ?_
    exact W.meas'.comp (by fun_prop :
      Measurable fun p : (Fin 1 → ℝ) × (Fin k → ℝ) => (p.1 0, p.2 b))
  have hgint : Integrable g
      ((Measure.pi fun _ : Fin 1 => unitμ).prod (Measure.pi fun _ : Fin k => unitμ)) :=
    integrable_of_abs_le hgmeas 1 fun p => by
      rw [hgdef]
      rw [abs_of_nonneg (Finset.prod_nonneg fun b _ => W.nonneg' _ _)]
      exact Finset.prod_le_one (fun b _ => W.nonneg' _ _) (fun b _ => W.le_one' _ _)
  rw [integral_prod g hgint]
  have hinner : ∀ u : Fin 1 → ℝ,
      (∫ y : Fin k → ℝ, g (u, y) ∂(Measure.pi fun _ : Fin k => unitμ)) = W.degree (u 0) ^ k := by
    intro u
    rw [hgdef]
    rw [show (∫ y : Fin k → ℝ, (fun p : (Fin 1 → ℝ) × (Fin k → ℝ) =>
        ∏ b : Fin k, W.toFun (p.1 0) (p.2 b)) (u, y) ∂(Measure.pi fun _ : Fin k => unitμ))
      = ∫ y : Fin k → ℝ, ∏ b : Fin k, (fun t => W.toFun (u 0) t) (y b)
        ∂(Measure.pi fun _ : Fin k => unitμ) from rfl]
    rw [integral_fintype_prod_eq_pow (fun t => W.toFun (u 0) t)]
    simp [Graphon.degree]
  rw [integral_congr_ae (Filter.Eventually.of_forall hinner)]
  rw [show (∫ u : Fin 1 → ℝ, W.degree (u 0) ^ k ∂(Measure.pi fun _ : Fin 1 => unitμ))
      = ∫ u : Fin 1 → ℝ, ∏ _i : Fin 1, (fun t => W.degree t ^ k) (u 0)
        ∂(Measure.pi fun _ : Fin 1 => unitμ) by simp]
  rw [show (fun u : Fin 1 → ℝ => ∏ _i : Fin 1, (fun t => W.degree t ^ k) (u 0))
      = fun u : Fin 1 → ℝ => ∏ i : Fin 1, (fun t => W.degree t ^ k) (u i) from rfl]
  rw [integral_fintype_prod_eq_pow (fun t => W.degree t ^ k)]
  simp

/-- `C_1(u,r) = 0`. -/
theorem tangentRemainder_one (u r : ℝ) : tangentRemainder 1 u r = 0 := by
  unfold tangentRemainder
  norm_num

/-- **`eq:star-DH`.**  `D_{K_{1,k},r}(u) = C_k(u,r)/(k r^{k-1})`. -/
theorem DHr_star (hk : 1 ≤ k) [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj]
    {r : ℝ} (hr0 : 0 < r) (u : ℝ) :
    DHr (completeBipartiteGraph (Fin 1) (Fin k)) r u
      = tangentRemainder k u r / (k * r ^ (k - 1)) := by
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold DHr
  rw [card_edgeFinset_star, Fintype.sum_sum_type]
  simp only [degree_inl, degree_inr, tangentRemainder_one, mul_zero, Finset.sum_const_zero,
    add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
  -- `r ^ (1 - k : ℤ) = 1 / r ^ (k - 1)`
  have hz : (r : ℝ) ^ (1 - (k : ℤ)) = 1 / r ^ (k - 1) := by
    rw [← zpow_natCast r (k - 1), Nat.cast_sub hk, Nat.cast_one, one_div, ← zpow_neg, neg_sub]
  rw [hz]
  field_simp

end UpperTailPhaseBoundaries.Stars
