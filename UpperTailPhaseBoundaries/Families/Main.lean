import UpperTailPhaseBoundaries.DegreeMoment.Main
import UpperTailPhaseBoundaries.Families.Support.Degrees
import UpperTailPhaseBoundaries.Families.Support.Grids
import UpperTailPhaseBoundaries.Families.Support.Ladders
import UpperTailPhaseBoundaries.Families.Support.JoinFinner
import UpperTailPhaseBoundaries.Families.Support.JoinScalar

/-!
# Families satisfying the degree-moment inequality (`sec:families`)

* Cartesian products with a path, `P_n □ F` (`thm:ladders`);
* grid graphs `P_n □ P_k` (`thm:grids`);
* joins `G₁ + G₂` of regular graphs (`thm:joins`);
* `thm:families`, parts (a), (b) and (e).

Parts (c) and (d) of `thm:families` (identifying vertices, `def:identification`, and joining by
edges, `def:edge-joining`, along a multigraph) are stated in separate files.

## Structure of the proofs

Each of the three theorems splits into two halves.

* The combinatorial half is `eq:degree-condition` together with the degree sequence of the
  graph.  It is proved here in full: `Families.degreeCondition_ladder`,
  `Families.degreeCondition_grid` and `Families.degreeCondition_join`, on top of the degree
  bookkeeping of `UpperTailPhaseBoundaries/Families/Support/Degrees.lean`.
* The analytic half is the hypothesis of `lem:scaling`: a nonnegative kernel whose averaged
  degree moment `(1/N) ∑_v M_{d_v}(U)` is at most one has `t(H,U) ≤ 1`.  Expressed in the
  moments that occur, this is exactly `eq:ladder-degree-moment`, `eq:grid-degree-moment` and
  `eq:join-degree-moment`, and it is isolated in `Families.ladder_tDensity_le_one`,
  `Families.grid_tDensity_le_one` and `Families.join_tDensity_le_one`.  The reduction of
  `thm:ladders`, `thm:grids` and `thm:joins` to those three statements is carried out below;
  the statements themselves are still open, see their docstrings.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory

-- Use the canonical `SimpleGraph.neighborSetFintype` instance for the neighbour sets of a box
-- product, so that its degrees are literally the ones read by `DegreeCondition`,
-- `DegreeMomentInequality` and `SimpleGraph.maxDegree`.
attribute [-instance] SimpleGraph.boxProdFintypeNeighborSet

/-- **The join `G₁ + G₂`**: the disjoint union with all edges between the two vertex sets. -/
def graphJoin {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ ⊕ V₂) :=
  (G₁ ⊕g G₂) ⊔ completeBipartiteGraph V₁ V₂

namespace Families

/-! ### Degrees and `eq:degree-condition` for `P_n □ F` -/

section Ladder

variable {n a : ℕ} {W : Type*} [Fintype W] (F : SimpleGraph W)
  [DecidableRel F.Adj] [DecidableRel (SimpleGraph.pathGraph n □ F).Adj]

/-- **The degree sequence of a ladder.**  For `n ≥ 2` and an `(a-1)`-regular `F`, every vertex
of `P_n □ F` has degree `a` (in the two end columns) or `a + 1` (in the interior columns). -/
theorem ladder_degree_bounds (hn : 2 ≤ n) (ha : 1 ≤ a) (hF : ∀ v, F.degree v = a - 1)
    (v : Fin n × W) :
    a ≤ (SimpleGraph.pathGraph n □ F).degree v ∧
      (SimpleGraph.pathGraph n □ F).degree v ≤ a + 1 := by
  classical
  have hdeg : (SimpleGraph.pathGraph n □ F).degree v
      = (SimpleGraph.pathGraph n).degree v.1 + (a - 1) := by
    rw [degree_boxProd, hF]
  have h1 := one_le_degree_pathGraph hn v.1
  have h2 := degree_pathGraph_le_two hn v.1
  rw [hdeg]
  omega

/-- **`P_2 □ F` is `a`-regular** when `F` is `(a-1)`-regular. -/
theorem ladder_regular (hn : n = 2) (ha : 1 ≤ a) (hF : ∀ v, F.degree v = a - 1)
    (v : Fin n × W) : (SimpleGraph.pathGraph n □ F).degree v = a := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hv := v.1.isLt
  have hdeg : (SimpleGraph.pathGraph n □ F).degree v
      = (SimpleGraph.pathGraph n).degree v.1 + (a - 1) := by
    rw [degree_boxProd, hF]
  rw [hdeg, degree_pathGraph hn2 v.1, if_pos (by omega)]
  omega

/-- **`eq:degree-condition` for `P_n □ F`**: every degree is `a` or `a + 1` with `a ≥ 2`, so
`d_♯ = a` and `Δ ≤ a + 1 ≤ 2a`. -/
theorem degreeCondition_ladder [Nonempty W] (hn : 2 ≤ n) (ha : 2 ≤ a)
    (hF : ∀ v, F.degree v = a - 1) : DegreeCondition (SimpleGraph.pathGraph n □ F) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact degreeCondition_of_bounds _ ha (by omega)
    (fun v => (ladder_degree_bounds F hn (by omega) hF v).1)
    (fun v => (ladder_degree_bounds F hn (by omega) hF v).2)

end Ladder

/-! ### Degrees and `eq:degree-condition` for `P_n □ P_k` -/

section Grid

variable {n k : ℕ} [DecidableRel (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).Adj]

/-- **The degree sequence of a grid.**  For `n, k ≥ 2` every vertex of `P_n □ P_k` has degree
between two and four. -/
theorem grid_degree_bounds (hn : 2 ≤ n) (hk : 2 ≤ k) (v : Fin n × Fin k) :
    2 ≤ (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).degree v ∧
      (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).degree v ≤ 4 := by
  classical
  have hdeg : (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).degree v
      = (SimpleGraph.pathGraph n).degree v.1 + (SimpleGraph.pathGraph k).degree v.2 :=
    degree_boxProd _ _ v
  have h1 := one_le_degree_pathGraph hn v.1
  have h2 := one_le_degree_pathGraph hk v.2
  have h3 := degree_pathGraph_le_two hn v.1
  have h4 := degree_pathGraph_le_two hk v.2
  rw [hdeg]
  omega

/-- **`eq:degree-condition` for `P_n □ P_k`**: every degree lies between `2` and `4`, so
`Δ ≤ 4 = 2 d_♯`. -/
theorem degreeCondition_grid (hn : 2 ≤ n) (hk : 2 ≤ k) :
    DegreeCondition (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  exact degreeCondition_of_bounds _ le_rfl (by omega)
    (fun v => (grid_degree_bounds hn hk v).1) (fun v => (grid_degree_bounds hn hk v).2)

end Grid

/-! ### Adjacency, degrees and `eq:degree-condition` for a join -/

section Join

variable {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)

/-- Two left vertices are adjacent in `G₁ + G₂` exactly when they are adjacent in `G₁`. -/
theorem graphJoin_adj_inl_inl (a a' : V₁) :
    (graphJoin G₁ G₂).Adj (Sum.inl a) (Sum.inl a') ↔ G₁.Adj a a' := by
  simp [graphJoin]

/-- Two right vertices are adjacent in `G₁ + G₂` exactly when they are adjacent in `G₂`. -/
theorem graphJoin_adj_inr_inr (b b' : V₂) :
    (graphJoin G₁ G₂).Adj (Sum.inr b) (Sum.inr b') ↔ G₂.Adj b b' := by
  simp [graphJoin]

/-- Every left vertex is adjacent to every right vertex in `G₁ + G₂`. -/
theorem graphJoin_adj_inl_inr (a : V₁) (b : V₂) :
    (graphJoin G₁ G₂).Adj (Sum.inl a) (Sum.inr b) := by
  simp [graphJoin]

/-- Every right vertex is adjacent to every left vertex in `G₁ + G₂`. -/
theorem graphJoin_adj_inr_inl (b : V₂) (a : V₁) :
    (graphJoin G₁ G₂).Adj (Sum.inr b) (Sum.inl a) := by
  simp [graphJoin]

variable [Fintype V₁] [Fintype V₂] [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
  [DecidableRel (graphJoin G₁ G₂).Adj]

omit [DecidableRel G₂.Adj] in
/-- **The degree of a `G₁`-vertex in `G₁ + G₂` is `λ₁ = ρ₁ + n₂`.** -/
theorem degree_graphJoin_inl {ρ₁ : ℕ} (h₁ : ∀ v, G₁.degree v = ρ₁) (a : V₁) :
    (graphJoin G₁ G₂).degree (Sum.inl a) = ρ₁ + Fintype.card V₂ := by
  rw [degree_inl_of_joinAdj (G₁ := G₁) (graphJoin_adj_inl_inl G₁ G₂)
    (graphJoin_adj_inl_inr G₁ G₂) a, h₁]

omit [DecidableRel G₁.Adj] in
/-- **The degree of a `G₂`-vertex in `G₁ + G₂` is `λ₂ = n₁ + ρ₂`.** -/
theorem degree_graphJoin_inr {ρ₂ : ℕ} (h₂ : ∀ v, G₂.degree v = ρ₂) (b : V₂) :
    (graphJoin G₁ G₂).degree (Sum.inr b) = Fintype.card V₁ + ρ₂ := by
  rw [degree_inr_of_joinAdj (G₂ := G₂) (graphJoin_adj_inr_inr G₁ G₂)
    (graphJoin_adj_inr_inl G₁ G₂) b, h₂]

/-- **`eq:degree-condition` for a join** under `eq:join-balance`: `d_♯ = λ₁ ≥ 2` and
`Δ = λ₂ ≤ 2λ₁`. -/
theorem degreeCondition_join {ρ₁ ρ₂ : ℕ} (h₁ : ∀ v, G₁.degree v = ρ₁) (h₂ : ∀ v, G₂.degree v = ρ₂)
    (hn₂ : 1 ≤ Fintype.card V₂) (hn₂ρ : Fintype.card V₂ ≤ ρ₁)
    (hlam₁ : ρ₁ + Fintype.card V₂ ≤ Fintype.card V₁ + ρ₂)
    (hlam₂ : Fintype.card V₁ + ρ₂ ≤ 2 * (ρ₁ + Fintype.card V₂)) :
    DegreeCondition (graphJoin G₁ G₂) := by
  have hV₂ : Nonempty V₂ := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inr (Classical.arbitrary V₂)⟩
  refine degreeCondition_of_bounds _ (d := ρ₁ + Fintype.card V₂) (by omega) hlam₂ ?_ ?_
  · rintro (a | b)
    · rw [degree_graphJoin_inl G₁ G₂ h₁ a]
    · rw [degree_graphJoin_inr G₁ G₂ h₂ b]; exact hlam₁
  · rintro (a | b)
    · rw [degree_graphJoin_inl G₁ G₂ h₁ a]; exact hlam₁
    · rw [degree_graphJoin_inr G₁ G₂ h₂ b]

end Join

/-! ### The analytic core of `sec:families`

Each of the three statements below is the hypothesis that `lem:scaling` converts into the
degree-moment inequality of `def:degree-moment`: a nonnegative kernel whose averaged degree
moment is at most one has `t(H,U) ≤ 1`.  **They are not proved here.**  The proofs in the paper
combine, in this order:

* Finner's generalized Hölder inequality `lem:finner` (available as the axiom
  `UpperTailPhaseBoundaries.finner`), applied once to the fibres of the graph over a distinguished set
  of vertices and once to the resulting integral;
* the convexity inequality `lem:marginal`, `∫ d_{U,1}^q ≤ (M_q(U) + M_1(U)^q)/2` for `1 < q ≤ 2`;
* for `P_n □ F` and `P_n □ P_k`, the transfer-operator bounds `eq:ladder-transfer` and
  `lem:grid-transfer`, i.e. `⟨φ, T^{n-1} φ⟩ ≤ ‖T‖_op^{n-3} ‖Tφ‖²` together with
  `‖T‖_op ≤ ‖T‖_HS`;
* the scalar inequalities `lem:ladder-base-scalar`, `lem:ladder-transfer-scalar`,
  `lem:grid-scalar` and `lem:join-scalar` of `app:families`. -/

/-- **`eq:ladder-degree-moment`** for `n ≥ 3` (the case `n = 2` is `prop:regular-degree-moment`):
a nonnegative kernel with `2 M_a(U) + (n-2) M_{a+1}(U) ≤ n` satisfies `t(P_n □ F, U) ≤ 1`.

This is `thm:ladders`; it remains open in this formalization, see the section comment above. -/
theorem ladder_tDensity_le_one {n a : ℕ} (hn : 3 ≤ n) (ha : 2 ≤ a) {W : Type*} [Fintype W]
    [DecidableEq W] [Nonempty W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hF : ∀ v, F.degree v = a - 1) [DecidableRel (SimpleGraph.pathGraph n □ F).Adj]
    (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (hmom : 2 * U.moment a + ((n : ℝ) - 2) * U.moment ((a : ℝ) + 1) ≤ n) :
    U.tDensity (SimpleGraph.pathGraph n □ F) ≤ 1 :=
  Families.ladder_tDensity_le_one_aux hn ha F hF U hU hmom

/-- **`eq:grid-degree-moment`**: a nonnegative kernel with
`4 M_2(U) + 2(n+k-4) M_3(U) + (n-2)(k-2) M_4(U) ≤ nk` satisfies `t(P_n □ P_k, U) ≤ 1`.

This is `thm:grids`; it remains open in this formalization, see the section comment above. -/
theorem grid_tDensity_le_one {n k : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k)
    [DecidableRel (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).Adj]
    (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (hmom : 4 * U.moment 2 + 2 * ((n : ℝ) + (k : ℝ) - 4) * U.moment 3
      + ((n : ℝ) - 2) * ((k : ℝ) - 2) * U.moment 4 ≤ (n : ℝ) * (k : ℝ)) :
    U.tDensity (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k) ≤ 1 :=
  Families.grid_tDensity_le_one_aux hn hk U hU hmom

/-- **`eq:join-degree-moment`** for `λ₁ < λ₂` (the case `λ₁ = λ₂` is
`prop:regular-degree-moment`): a nonnegative kernel with
`n₁ M_{λ₁}(U) + n₂ M_{λ₂}(U) ≤ n₁ + n₂` satisfies `t(G₁ + G₂, U) ≤ 1`.

This is `thm:joins`.  The proof is the one of the paper: `Families.tDensity_join_le` (the two
applications of `lem:finner` of `Families/Support/JoinFinner.lean`) bounds `t(G₁+G₂,U)` by
`A^{n₁ρ₁/(2λ₁)} C^{n₂ρ₂/(2λ₂)} (∫ d_{U,λ₁}^q)^{n₁n₂/λ₂}` with `A = M_{λ₁}(U)`, `C = M_{λ₂}(U)`
and `q = λ₂/λ₁`; `lem:marginal` replaces the last integral by `(C + A^q)/2`, and
`Families.join_scalar_le_one` (`lem:join-scalar`) shows that the result is at most one. -/
theorem join_tDensity_le_one {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁]
    [DecidableEq V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj]
    [DecidableRel G₂.Adj] [DecidableRel (graphJoin G₁ G₂).Adj] {ρ₁ ρ₂ : ℕ}
    (h₁ : ∀ v, G₁.degree v = ρ₁) (h₂ : ∀ v, G₂.degree v = ρ₂) (hn₂ : 1 ≤ Fintype.card V₂)
    (hn₂ρ : Fintype.card V₂ ≤ ρ₁)
    (hlam₁ : ρ₁ + Fintype.card V₂ < Fintype.card V₁ + ρ₂)
    (hlam₂ : Fintype.card V₁ + ρ₂ ≤ 2 * (ρ₁ + Fintype.card V₂))
    (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (hmom : (Fintype.card V₁ : ℝ) * U.moment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)
        + (Fintype.card V₂ : ℝ) * U.moment ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ)
      ≤ (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ)) :
    U.tDensity (graphJoin G₁ G₂) ≤ 1 := by
  classical
  -- combinatorial bookkeeping
  have hV₂ : Nonempty V₂ := Fintype.card_pos_iff.mp (by omega)
  have hρ₂lt : ρ₂ < Fintype.card V₂ := by
    have h := G₂.degree_lt_card_verts (Classical.arbitrary V₂)
    rwa [h₂] at h
  have hn₁ : 1 ≤ Fintype.card V₁ := by omega
  have hd₁1 : 1 ≤ ρ₁ + Fintype.card V₂ := by omega
  have hm₁ : Fintype.card V₁ * ρ₁ = 2 * G₁.edgeFinset.card := by
    have h := SimpleGraph.sum_degrees_eq_twice_card_edges G₁
    rw [Finset.sum_congr rfl fun v _ => h₁ v, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at h
    exact h
  have hm₂ : Fintype.card V₂ * ρ₂ = 2 * G₂.edgeFinset.card := by
    have h := SimpleGraph.sum_degrees_eq_twice_card_edges G₂
    rw [Finset.sum_congr rfl fun v _ => h₂ v, Finset.sum_const, Finset.card_univ,
      smul_eq_mul] at h
    exact h
  -- real-valued shorthands
  have hd₁pos : (0 : ℝ) < ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one hd₁1
  have hd₂pos : (0 : ℝ) < ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) := by
    have : 0 < Fintype.card V₁ + ρ₂ := by omega
    exact_mod_cast this
  have hd₁d₂ : ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) < ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) := by
    exact_mod_cast hlam₁
  have hA0 : 0 ≤ U.moment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) := U.moment_nonneg hU _
  have hC0 : 0 ≤ U.moment ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) := U.moment_nonneg hU _
  -- `q = λ₂/λ₁ ∈ (1,2]`
  have hq1 : (1 : ℝ) < ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) :=
    (one_lt_div hd₁pos).2 hd₁d₂
  have hq2 : ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) ≤ 2 := by
    rw [div_le_iff₀ hd₁pos]
    have : ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) ≤ ((2 * (ρ₁ + Fintype.card V₂) : ℕ) : ℝ) := by
      exact_mod_cast hlam₂
    push_cast at this ⊢
    linarith
  -- `lem:moment-log-convexity` gives `C ≥ A^q`
  have hCA : U.moment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)
        ^ (((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ))
      ≤ U.moment ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) := by
    have h := moment_rpow_mono U hU hd₁pos hd₁d₂
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) h hd₂pos.le
    rw [← Real.rpow_mul hA0, ← Real.rpow_mul hC0,
      show (1 / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)) * ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ)
        = ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) by
        rw [one_div, inv_mul_eq_div],
      show (1 / ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ)) * ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) = 1 by
        field_simp,
      Real.rpow_one] at h2
    exact h2
  -- `lem:marginal` applied to `U^{λ₁}`
  have hmarg : (∫ y, U.degreeMoment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) y
        ^ (((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)) ∂unitμ)
      ≤ (U.moment ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ)
          + U.moment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)
            ^ (((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ))) / 2 := by
    have h := integral_degreeMoment_rpow_le U hU (r := ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ))
      (q := ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ))
      hd₁pos.le hq1 hq2
    rwa [show ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)
        * (((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ))
        = ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) by field_simp] at h
  have hintnn : 0 ≤ ∫ y, U.degreeMoment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) y
      ^ (((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)) ∂unitμ :=
    integral_nonneg fun y => Real.rpow_nonneg (kernel_degreeMoment_nonneg U hU _ y) _
  -- the two applications of `lem:finner`
  have hbound := tDensity_join_le G₁ G₂ (graphJoin G₁ G₂) (graphJoin_adj_inl_inl G₁ G₂)
    (graphJoin_adj_inr_inr G₁ G₂) (graphJoin_adj_inl_inr G₁ G₂) U hU h₁ h₂ rfl rfl hd₁1 hn₁
  refine hbound.trans ?_
  -- replace `∫ d_{U,λ₁}^q` by `(C + A^q)/2`
  have hstep : U.moment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)
        ^ ((G₁.edgeFinset.card : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ))
      * (U.moment ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ)
          ^ ((G₂.edgeFinset.card : ℝ) / ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ))
        * (∫ y, U.degreeMoment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) y
            ^ (((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)) ∂unitμ)
            ^ ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)
              / ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ)))
      ≤ U.moment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)
          ^ ((Fintype.card V₁ : ℝ) * (ρ₁ : ℝ) / (2 * (((ρ₁ : ℝ) + (Fintype.card V₂ : ℝ)))))
        * U.moment ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ)
          ^ ((Fintype.card V₂ : ℝ) * (ρ₂ : ℝ) / (2 * ((Fintype.card V₁ : ℝ) + (ρ₂ : ℝ))))
        * ((U.moment ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ)
            + U.moment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)
              ^ (((Fintype.card V₁ : ℝ) + (ρ₂ : ℝ))
                / ((ρ₁ : ℝ) + (Fintype.card V₂ : ℝ)))) / 2)
          ^ ((Fintype.card V₁ : ℝ) * (Fintype.card V₂ : ℝ)
            / ((Fintype.card V₁ : ℝ) + (ρ₂ : ℝ))) := by
    have he₁ : (G₁.edgeFinset.card : ℝ) / ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)
        = (Fintype.card V₁ : ℝ) * (ρ₁ : ℝ) / (2 * ((ρ₁ : ℝ) + (Fintype.card V₂ : ℝ))) := by
      have hcast : (Fintype.card V₁ : ℝ) * (ρ₁ : ℝ) = 2 * (G₁.edgeFinset.card : ℝ) := by
        exact_mod_cast hm₁
      have hden : ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) = (ρ₁ : ℝ) + (Fintype.card V₂ : ℝ) := by
        push_cast; ring
      rw [hden, hcast, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    have he₂ : (G₂.edgeFinset.card : ℝ) / ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ)
        = (Fintype.card V₂ : ℝ) * (ρ₂ : ℝ) / (2 * ((Fintype.card V₁ : ℝ) + (ρ₂ : ℝ))) := by
      have hcast : (Fintype.card V₂ : ℝ) * (ρ₂ : ℝ) = 2 * (G₂.edgeFinset.card : ℝ) := by
        exact_mod_cast hm₂
      have hden : ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) = (Fintype.card V₁ : ℝ) + (ρ₂ : ℝ) := by
        push_cast; ring
      rw [hden, hcast, mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
    rw [he₁, he₂, mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hC0 _))
      (Real.rpow_nonneg hA0 _)
    have hcast : ((Fintype.card V₁ : ℝ) + (ρ₂ : ℝ)) = ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) := by
      push_cast; ring
    have hcast2 : ((ρ₁ : ℝ) + (Fintype.card V₂ : ℝ)) = ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) := by
      push_cast; ring
    rw [hcast, hcast2]
    exact Real.rpow_le_rpow hintnn hmarg (by positivity)
  refine hstep.trans ?_
  -- the scalar inequality `lem:join-scalar`
  have hlin : (Fintype.card V₁ : ℝ) * U.moment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)
      + (Fintype.card V₂ : ℝ) * U.moment ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ)
      ≤ (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) := hmom
  have hCA' : U.moment ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ)
        ^ (((Fintype.card V₁ : ℝ) + (ρ₂ : ℝ)) / ((ρ₁ : ℝ) + (Fintype.card V₂ : ℝ)))
      ≤ U.moment ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) := by
    have h1 : ((Fintype.card V₁ : ℝ) + (ρ₂ : ℝ)) = ((Fintype.card V₁ + ρ₂ : ℕ) : ℝ) := by
      push_cast; ring
    have h2 : ((ρ₁ : ℝ) + (Fintype.card V₂ : ℝ)) = ((ρ₁ + Fintype.card V₂ : ℕ) : ℝ) := by
      push_cast; ring
    rw [h1, h2]; exact hCA
  exact join_scalar_le_one (n₁ := (Fintype.card V₁ : ℝ)) (n₂ := (Fintype.card V₂ : ℝ))
    (ρ₁ := (ρ₁ : ℝ)) (ρ₂ := (ρ₂ : ℝ))
    (by exact_mod_cast hn₂) (by exact_mod_cast hn₂ρ) (by positivity)
    (by exact_mod_cast hρ₂lt.le)
    (by exact_mod_cast hlam₁.le) (by exact_mod_cast hlam₂)
    hA0 hC0 hCA' hlin

end Families

/-- **`thm:ladders`**, `eq:ladder-degree-moment`.  For `n ≥ 2` and an `(a-1)`-regular graph `F`
with `a ≥ 2`, `P_n □ F` satisfies the degree-moment inequality and `eq:degree-condition`. -/
theorem ladders {n a : ℕ} (hn : 2 ≤ n) (ha : 2 ≤ a) {W : Type*} [Fintype W] [DecidableEq W]
    [Nonempty W] (F : SimpleGraph W) [DecidableRel F.Adj] (hF : ∀ v, F.degree v = a - 1)
    [DecidableRel (SimpleGraph.pathGraph n □ F).Adj] :
    DegreeMomentInequality (SimpleGraph.pathGraph n □ F) ∧
      DegreeCondition (SimpleGraph.pathGraph n □ F) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, Families.degreeCondition_ladder F hn ha hF⟩
  rcases eq_or_lt_of_le hn with hn2 | hn3
  · -- `P_2 □ F` is `a`-regular, so `prop:regular-degree-moment` applies
    exact regular_degreeMomentInequality _ ha (Families.ladder_regular F hn2.symm (by omega) hF)
      inferInstance
  · -- `n ≥ 3`: `lem:scaling` reduces the claim to `Families.ladder_tDensity_le_one`
    have hn3' : 3 ≤ n := hn3
    have hΔ : 1 ≤ (SimpleGraph.pathGraph n □ F).maxDegree := by
      obtain ⟨v⟩ : Nonempty (Fin n × W) := inferInstance
      have h1 := (Families.ladder_degree_bounds F hn (by omega) hF v).1
      have h2 := SimpleGraph.degree_le_maxDegree (SimpleGraph.pathGraph n □ F) v
      omega
    refine scaling _ (one_le_card_edges_of_maxDegree _ hΔ) ?_
    intro U hU hle
    refine Families.ladder_tDensity_le_one hn3' ha F hF U hU ?_
    rw [Families.sum_moment_ladder hn (by omega) F hF U] at hle
    have hcard : (Fintype.card (Fin n × W) : ℝ) = (n : ℝ) * (Fintype.card W : ℝ) := by
      rw [Fintype.card_prod, Fintype.card_fin]
      push_cast
      ring
    have hnW : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos (α := W)
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    rw [hcard, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)] at hle
    nlinarith [hle]

/-- **`thm:grids`**, `eq:grid-degree-moment`.  For `n, k ≥ 3`, the grid `P_n □ P_k` satisfies
the degree-moment inequality and `eq:degree-condition`. -/
theorem grids {n k : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k)
    [DecidableRel (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).Adj] :
    DegreeMomentInequality (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k) ∧
      DegreeCondition (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k) := by
  classical
  have hn2 : 2 ≤ n := by omega
  have hk2 : 2 ≤ k := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  refine ⟨?_, Families.degreeCondition_grid hn2 hk2⟩
  -- `lem:scaling` reduces the claim to `Families.grid_tDensity_le_one`
  have hΔ : 1 ≤ (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).maxDegree := by
    obtain ⟨v⟩ : Nonempty (Fin n × Fin k) := inferInstance
    have h1 := (Families.grid_degree_bounds hn2 hk2 v).1
    have h2 := SimpleGraph.degree_le_maxDegree
      (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k) v
    omega
  refine scaling _ (one_le_card_edges_of_maxDegree _ hΔ) ?_
  intro U hU hle
  refine Families.grid_tDensity_le_one hn hk U hU ?_
  rw [Families.sum_moment_grid hn2 hk2 U] at hle
  have hcard : (Fintype.card (Fin n × Fin k) : ℝ) = (n : ℝ) * (k : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast
    ring
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  rw [hcard, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)] at hle
  linarith

/-- **`thm:joins`**, `eq:join-degree-moment`.  Let `G₁` be `ρ₁`-regular on `n₁` vertices and
`G₂` be `ρ₂`-regular on `n₂` vertices, with `λ₁ = ρ₁ + n₂`, `λ₂ = n₁ + ρ₂` and
`eq:join-balance`: `1 ≤ n₂ ≤ ρ₁` and `λ₁ ≤ λ₂ ≤ 2λ₁`.  Then `G₁ + G₂` satisfies the
degree-moment inequality and `eq:degree-condition`. -/
theorem joins {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (graphJoin G₁ G₂).Adj] {ρ₁ ρ₂ : ℕ} (h₁ : ∀ v, G₁.degree v = ρ₁)
    (h₂ : ∀ v, G₂.degree v = ρ₂) (hn₂ : 1 ≤ Fintype.card V₂) (hn₂ρ : Fintype.card V₂ ≤ ρ₁)
    (hlam₁ : ρ₁ + Fintype.card V₂ ≤ Fintype.card V₁ + ρ₂)
    (hlam₂ : Fintype.card V₁ + ρ₂ ≤ 2 * (ρ₁ + Fintype.card V₂)) :
    DegreeMomentInequality (graphJoin G₁ G₂) ∧ DegreeCondition (graphJoin G₁ G₂) := by
  classical
  have hV₂ : Nonempty V₂ := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (V₁ ⊕ V₂) := ⟨Sum.inr (Classical.arbitrary V₂)⟩
  have hdl := Families.degree_graphJoin_inl G₁ G₂ h₁
  have hdr := Families.degree_graphJoin_inr G₁ G₂ h₂
  refine ⟨?_, Families.degreeCondition_join G₁ G₂ h₁ h₂ hn₂ hn₂ρ hlam₁ hlam₂⟩
  rcases eq_or_lt_of_le hlam₁ with heq | hlt
  · -- `λ₁ = λ₂`: the join is `λ₁`-regular, so `prop:regular-degree-moment` applies
    have hreg : ∀ v, (graphJoin G₁ G₂).degree v = ρ₁ + Fintype.card V₂ := by
      rintro (a | b)
      · rw [hdl a]
      · rw [hdr b, heq]
    exact regular_degreeMomentInequality _ (by omega) hreg inferInstance
  · -- `λ₁ < λ₂`: `lem:scaling` reduces the claim to `Families.join_tDensity_le_one`
    have hΔ : 1 ≤ (graphJoin G₁ G₂).maxDegree := by
      have hA := hdr (Classical.arbitrary V₂)
      have hB := SimpleGraph.degree_le_maxDegree (graphJoin G₁ G₂)
        (Sum.inr (Classical.arbitrary V₂))
      omega
    refine scaling _ (one_le_card_edges_of_maxDegree _ hΔ) ?_
    intro U hU hle
    refine Families.join_tDensity_le_one G₁ G₂ h₁ h₂ hn₂ hn₂ρ hlt hlam₂ U hU ?_
    rw [Families.sum_moment_join hdl hdr U] at hle
    have hcard : (Fintype.card (V₁ ⊕ V₂) : ℝ)
        = (Fintype.card V₁ : ℝ) + (Fintype.card V₂ : ℝ) := by
      rw [Fintype.card_sum]
      push_cast
      ring
    have h1pos : (0 : ℝ) ≤ Fintype.card V₁ := by positivity
    have h2pos : (0 : ℝ) < Fintype.card V₂ := by exact_mod_cast hn₂
    rw [hcard, div_mul_eq_mul_div, one_mul, div_le_one (by linarith)] at hle
    linarith

end UpperTailPhaseBoundaries
