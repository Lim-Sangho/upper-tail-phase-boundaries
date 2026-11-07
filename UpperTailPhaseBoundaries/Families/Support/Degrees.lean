import UpperTailPhaseBoundaries.DegreeMoment.Main

/-!
# Degree bookkeeping for the families of `sec:families`

This file collects the purely combinatorial input to `thm:ladders`, `thm:grids` and `thm:joins`:
the degree sequences of the path `P_k`, of a Cartesian product `G □ H`, and of a join, together
with the resulting sums `∑_v M_{d_v}(U)` that appear in `def:degree-moment`.

* `degreeCondition_of_bounds` — `eq:degree-condition` from two-sided degree bounds;
* `degree_pathGraph`, `sum_comp_degree_pathGraph` — the degree sequence of `P_k`;
* `degree_boxProd` — degrees in a Cartesian product add;
* `degree_inl_of_joinAdj`, `degree_inr_of_joinAdj` — degrees in a join;
* `sum_moment_ladder`, `sum_moment_grid`, `sum_moment_join` — the averaged moments of
  `eq:ladder-degree-moment`, `eq:grid-degree-moment` and `eq:join-degree-moment`.
-/

namespace UpperTailPhaseBoundaries.Families

open UpperTailPhaseBoundaries

-- Use the canonical `SimpleGraph.neighborSetFintype` instance everywhere, so that degrees of a
-- box product are literally the degrees used by `DegreeCondition` and `DegreeMomentInequality`.
attribute [-instance] SimpleGraph.boxProdFintypeNeighborSet

/-! ### Degree conditions from two-sided bounds -/

section DegreeCondition

variable {V : Type*} [Fintype V]

/-- **`eq:degree-condition`** holds as soon as every degree lies between `d` and `D` with
`2 ≤ d` and `D ≤ 2d`. -/
theorem degreeCondition_of_bounds (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty V]
    {d D : ℕ} (hd : 2 ≤ d) (hD : D ≤ 2 * d) (hlow : ∀ v, d ≤ H.degree v)
    (hhigh : ∀ v, H.degree v ≤ D) : DegreeCondition H := by
  have hmax : H.maxDegree ≤ D := SimpleGraph.maxDegree_le_of_forall_degree_le H D hhigh
  obtain ⟨v⟩ := ‹Nonempty V›
  have hv : d ≤ H.maxDegree := (hlow v).trans (H.degree_le_maxDegree v)
  have htwo : ∃ v, 2 ≤ H.degree v := ⟨v, hd.trans (hlow v)⟩
  have hsharp : d ≤ dSharp H := le_dSharp H htwo fun w _ => hlow w
  exact ⟨by omega, by omega⟩

end DegreeCondition

/-! ### The path `P_k` -/

section PathGraph

variable {k : ℕ}

/-- **The degree sequence of `P_k`**: the two endpoints have degree one, every other vertex
has degree two. -/
theorem degree_pathGraph (hk : 2 ≤ k) [DecidableRel (SimpleGraph.pathGraph k).Adj]
    (v : Fin k) :
    (SimpleGraph.pathGraph k).degree v = if v.val = 0 ∨ v.val = k - 1 then 1 else 2 := by
  classical
  have hv : v.val < k := v.isLt
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases h0 : v.val = 0
  · have hset : (SimpleGraph.pathGraph k).neighborFinset v = {(⟨1, by omega⟩ : Fin k)} := by
      ext w
      have hw : w.val < k := w.isLt
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    rw [hset, Finset.card_singleton, if_pos (Or.inl h0)]
  · by_cases h1 : v.val = k - 1
    · have hset : (SimpleGraph.pathGraph k).neighborFinset v = {(⟨k - 2, by omega⟩ : Fin k)} := by
        ext w
        have hw : w.val < k := w.isLt
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton, if_pos (Or.inr h1)]
    · have hset : (SimpleGraph.pathGraph k).neighborFinset v
          = {(⟨v.val - 1, by omega⟩ : Fin k), (⟨v.val + 1, by omega⟩ : Fin k)} := by
        ext w
        have hw : w.val < k := w.isLt
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      have hne : (⟨v.val - 1, by omega⟩ : Fin k) ≠ (⟨v.val + 1, by omega⟩ : Fin k) := by
        simp only [ne_eq, Fin.ext_iff]
        omega
      rw [hset, Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne),
        Finset.card_singleton, if_neg (by tauto)]

/-- Every vertex of `P_k` has degree one or two. -/
theorem one_le_degree_pathGraph (hk : 2 ≤ k) [DecidableRel (SimpleGraph.pathGraph k).Adj]
    (v : Fin k) : 1 ≤ (SimpleGraph.pathGraph k).degree v := by
  rw [degree_pathGraph hk]; split <;> omega

/-- Every vertex of `P_k` has degree at most two. -/
theorem degree_pathGraph_le_two (hk : 2 ≤ k) [DecidableRel (SimpleGraph.pathGraph k).Adj]
    (v : Fin k) : (SimpleGraph.pathGraph k).degree v ≤ 2 := by
  rw [degree_pathGraph hk]; split <;> omega

/-- Exactly the two endpoints of `P_k` satisfy the "degree one" condition. -/
theorem card_filter_endpoints (hk : 2 ≤ k) :
    ((Finset.univ : Finset (Fin k)).filter (fun v => v.val = 0 ∨ v.val = k - 1)).card = 2 := by
  classical
  have hset : ((Finset.univ : Finset (Fin k)).filter (fun v => v.val = 0 ∨ v.val = k - 1))
      = {(⟨0, by omega⟩ : Fin k), (⟨k - 1, by omega⟩ : Fin k)} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
  have hne : (⟨0, by omega⟩ : Fin k) ≠ (⟨k - 1, by omega⟩ : Fin k) := by
    simp only [ne_eq, Fin.ext_iff]
    omega
  rw [hset, Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne), Finset.card_singleton]

/-- Summing a function of the degree over the vertices of `P_k`. -/
theorem sum_comp_degree_pathGraph (hk : 2 ≤ k)
    [DecidableRel (SimpleGraph.pathGraph k).Adj] (f : ℕ → ℝ) :
    ∑ v : Fin k, f ((SimpleGraph.pathGraph k).degree v) = 2 * f 1 + ((k : ℝ) - 2) * f 2 := by
  classical
  have hstep : ∀ v : Fin k, f ((SimpleGraph.pathGraph k).degree v)
      = if v.val = 0 ∨ v.val = k - 1 then f 1 else f 2 := by
    intro v
    rw [degree_pathGraph hk v]
    exact apply_ite f _ 1 2
  have h2 := card_filter_endpoints hk
  have hrest : ((Finset.univ : Finset (Fin k)).filter
      (fun v => ¬ (v.val = 0 ∨ v.val = k - 1))).card = k - 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun v : Fin k => v.val = 0 ∨ v.val = k - 1)
    rw [h2, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [Finset.sum_congr rfl (fun v _ => hstep v), Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, h2, hrest, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.cast_sub hk, Nat.cast_ofNat]

end PathGraph

/-! ### Cartesian products -/

section BoxProd

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Degrees in a Cartesian product add.**  This is `SimpleGraph.degree_boxProd`, restated for
the instances used here. -/
theorem degree_boxProd (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel G.Adj]
    [DecidableRel H.Adj] [DecidableRel (G □ H).Adj] (x : α × β) :
    (G □ H).degree x = G.degree x.1 + H.degree x.2 :=
  SimpleGraph.degree_boxProd (G := G) (H := H) x

end BoxProd

/-! ### Joins -/

section Join

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- **The degree of a left vertex in a join.**  If `J` is a graph on `V₁ ⊕ V₂` that restricts to
`G₁` on the left part and contains every edge between the parts, then
`deg_J(inl a) = deg_{G₁}(a) + |V₂|`. -/
theorem degree_inl_of_joinAdj {J : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel J.Adj]
    {G₁ : SimpleGraph V₁} [DecidableRel G₁.Adj]
    (hll : ∀ a a', J.Adj (Sum.inl a) (Sum.inl a') ↔ G₁.Adj a a')
    (hlr : ∀ a b, J.Adj (Sum.inl a) (Sum.inr b)) (a : V₁) :
    J.degree (Sum.inl a) = G₁.degree a + Fintype.card V₂ := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  have hL : ∀ a' : V₁, (if J.Adj (Sum.inl a) (Sum.inl a') then 1 else 0)
      = (if G₁.Adj a a' then 1 else 0) := by
    intro a'; simp only [hll]
  have hR : ∀ b : V₂, (if J.Adj (Sum.inl a) (Sum.inr b) then 1 else 0) = 1 := by
    intro b; rw [if_pos (hlr a b)]
  simp only [hL, hR, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- **The degree of a right vertex in a join.** -/
theorem degree_inr_of_joinAdj {J : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel J.Adj]
    {G₂ : SimpleGraph V₂} [DecidableRel G₂.Adj]
    (hrr : ∀ b b', J.Adj (Sum.inr b) (Sum.inr b') ↔ G₂.Adj b b')
    (hrl : ∀ b a, J.Adj (Sum.inr b) (Sum.inl a)) (b : V₂) :
    J.degree (Sum.inr b) = Fintype.card V₁ + G₂.degree b := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter, Finset.card_filter, Fintype.sum_sum_type]
  have hL : ∀ a : V₁, (if J.Adj (Sum.inr b) (Sum.inl a) then 1 else 0) = 1 := by
    intro a; rw [if_pos (hrl b a)]
  have hR : ∀ b' : V₂, (if J.Adj (Sum.inr b) (Sum.inr b') then 1 else 0)
      = (if G₂.Adj b b' then 1 else 0) := by
    intro b'; simp only [hrr]
  simp only [hL, hR, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

end Join

/-! ### The averaged moments `(1/N) ∑_v M_{d_v}(U)` -/

section MomentSums

/-- **The degree side of `eq:ladder-degree-moment`.**  For `n ≥ 2` and an `(a-1)`-regular `F`
with `a ≥ 1`, the vertices of `P_n □ F` in the two end columns have degree `a`, and the `n - 2`
interior columns consist of vertices of degree `a + 1`. -/
theorem sum_moment_ladder {n a : ℕ} (hn : 2 ≤ n) (ha : 1 ≤ a) {W : Type*} [Fintype W]
    [DecidableEq W] (F : SimpleGraph W) [DecidableRel F.Adj] (hF : ∀ v, F.degree v = a - 1)
    [DecidableRel (SimpleGraph.pathGraph n).Adj]
    [DecidableRel (SimpleGraph.pathGraph n □ F).Adj] (U : Kernel) :
    ∑ v : Fin n × W, U.moment ((SimpleGraph.pathGraph n □ F).degree v)
      = (Fintype.card W : ℝ) * (2 * U.moment a + ((n : ℝ) - 2) * U.moment ((a : ℝ) + 1)) := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, f = fun d => U.moment ((d + (a - 1) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hstep : ∀ v : Fin n × W, U.moment ((SimpleGraph.pathGraph n □ F).degree v)
      = f ((SimpleGraph.pathGraph n).degree v.1) := by
    intro v
    rw [hf, degree_boxProd, hF]
  have e1 : f 1 = U.moment (a : ℝ) := by
    rw [hf]
    show U.moment (((1 + (a - 1) : ℕ)) : ℝ) = U.moment (a : ℝ)
    rw [show (1 + (a - 1) : ℕ) = a by omega]
  have e2 : f 2 = U.moment ((a : ℝ) + 1) := by
    rw [hf]
    show U.moment (((2 + (a - 1) : ℕ)) : ℝ) = U.moment ((a : ℝ) + 1)
    rw [show (2 + (a - 1) : ℕ) = a + 1 by omega]
    push_cast
    rfl
  calc ∑ v : Fin n × W, U.moment ((SimpleGraph.pathGraph n □ F).degree v)
      = ∑ i : Fin n, ∑ _w : W, f ((SimpleGraph.pathGraph n).degree i) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => hstep (i, w)
    _ = ∑ i : Fin n, (Fintype.card W : ℝ) * f ((SimpleGraph.pathGraph n).degree i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card W : ℝ) * ∑ i : Fin n, f ((SimpleGraph.pathGraph n).degree i) :=
        (Finset.mul_sum _ _ _).symm
    _ = (Fintype.card W : ℝ) * (2 * f 1 + ((n : ℝ) - 2) * f 2) := by
        rw [sum_comp_degree_pathGraph hn f]
    _ = (Fintype.card W : ℝ) * (2 * U.moment a + ((n : ℝ) - 2) * U.moment ((a : ℝ) + 1)) := by
        rw [e1, e2]

/-- **The degree side of `eq:grid-degree-moment`.**  The grid `P_n □ P_k` has four vertices of
degree two, `2(n+k-4)` vertices of degree three and `(n-2)(k-2)` vertices of degree four. -/
theorem sum_moment_grid {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k)
    [DecidableRel (SimpleGraph.pathGraph n).Adj] [DecidableRel (SimpleGraph.pathGraph k).Adj]
    [DecidableRel (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).Adj] (U : Kernel) :
    ∑ v : Fin n × Fin k, U.moment ((SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).degree v)
      = 4 * U.moment 2 + 2 * ((n : ℝ) + (k : ℝ) - 4) * U.moment 3
        + ((n : ℝ) - 2) * ((k : ℝ) - 2) * U.moment 4 := by
  obtain ⟨h, hh⟩ : ∃ h : ℕ → ℝ, h = fun d =>
      2 * U.moment ((d + 1 : ℕ) : ℝ) + ((k : ℝ) - 2) * U.moment ((d + 2 : ℕ) : ℝ) := ⟨_, rfl⟩
  have hinner : ∀ i : Fin n,
      ∑ j : Fin k, U.moment ((SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).degree (i, j))
        = h ((SimpleGraph.pathGraph n).degree i) := by
    intro i
    obtain ⟨g, hg⟩ : ∃ g : ℕ → ℝ, g = fun d =>
        U.moment ((((SimpleGraph.pathGraph n).degree i + d : ℕ)) : ℝ) := ⟨_, rfl⟩
    have hstep : ∀ j : Fin k,
        U.moment ((SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).degree (i, j))
          = g ((SimpleGraph.pathGraph k).degree j) := by
      intro j
      rw [hg, degree_boxProd]
    calc ∑ j : Fin k, U.moment ((SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).degree (i, j))
        = ∑ j : Fin k, g ((SimpleGraph.pathGraph k).degree j) :=
          Finset.sum_congr rfl fun j _ => hstep j
      _ = 2 * g 1 + ((k : ℝ) - 2) * g 2 := sum_comp_degree_pathGraph hk g
      _ = h ((SimpleGraph.pathGraph n).degree i) := by rw [hg, hh]
  have h1 : h 1 = 2 * U.moment 2 + ((k : ℝ) - 2) * U.moment 3 := by
    rw [hh]; norm_num
  have h2 : h 2 = 2 * U.moment 3 + ((k : ℝ) - 2) * U.moment 4 := by
    rw [hh]; norm_num
  calc ∑ v : Fin n × Fin k,
        U.moment ((SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).degree v)
      = ∑ i : Fin n, h ((SimpleGraph.pathGraph n).degree i) := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => hinner i
    _ = 2 * h 1 + ((n : ℝ) - 2) * h 2 := sum_comp_degree_pathGraph hn h
    _ = 4 * U.moment 2 + 2 * ((n : ℝ) + (k : ℝ) - 4) * U.moment 3
          + ((n : ℝ) - 2) * ((k : ℝ) - 2) * U.moment 4 := by
        rw [h1, h2]; ring

/-- **The degree side of `eq:join-degree-moment`.** -/
theorem sum_moment_join {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {J : SimpleGraph (V₁ ⊕ V₂)}
    [DecidableRel J.Adj] {l₁ l₂ : ℕ} (h₁ : ∀ a, J.degree (Sum.inl a) = l₁)
    (h₂ : ∀ b, J.degree (Sum.inr b) = l₂) (U : Kernel) :
    ∑ v : V₁ ⊕ V₂, U.moment (J.degree v)
      = (Fintype.card V₁ : ℝ) * U.moment l₁ + (Fintype.card V₂ : ℝ) * U.moment l₂ := by
  rw [Fintype.sum_sum_type]
  simp only [h₁, h₂, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end MomentSums

end UpperTailPhaseBoundaries.Families
