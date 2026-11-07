import UpperTailPhaseBoundaries.Families.Support.Degrees
import UpperTailPhaseBoundaries.Families.Support.IdentifyBlocks
import UpperTailPhaseBoundaries.Families.Support.IdentifyFinner
import UpperTailPhaseBoundaries.Families.Support.IdentifyFubini
import UpperTailPhaseBoundaries.Families.Support.IdentifyPower

/-!
# Identifying vertices of regular graphs (`def:identification`, `thm:identification`)

Part (c) of `thm:families`.  For the encoding of the data see
`UpperTailPhaseBoundaries/Families/Support/IdentifyBlocks.lean`.

The graph obtained from the disjoint union of the blocks by identifying `a_{i,e}` with `a_{j,e}`
for every edge `e = ij` of `Γ` is realized concretely, rather than as a quotient: since the `2b`
chosen vertices are pairwise distinct and `Γ` has no loops, the classes of the identification are
the `b` pairs `{a_{i,e}, a_{j,e}}` together with the singletons of the remaining `L` vertices.  So
the vertex set is `IdentVtx att`, one vertex per non-attachment vertex of a block plus one vertex
per edge of `Γ`, and `Families.cls` is the quotient map.

* `Families.IdentVtx`, `Families.cls` — the vertex set and the identification map;
* `Families.identGraph` — **`def:identification`**;
* `Families.identGraph_degree_inl` / `_inr` — `H` has `L = ∑_i n_i - 2b` vertices of degree `d`
  and `b` vertices of degree `2d`;
* `Families.identification_tDensity_le` — the bound of the proof of `thm:identification`.
  **This is the only step that is not proved here**; see its docstring;
* `Families.identification_tDensity_le_one` — `eq:identification-degree-moment` in the form
  required by `lem:scaling`, deduced from the previous bound and `lem:identification-scalar`;
* `UpperTailPhaseBoundaries.identification` — **`thm:identification`**.
-/

namespace UpperTailPhaseBoundaries

namespace Families

open MeasureTheory

section Identification

variable {s b d L : ℕ} {W : Fin s → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  {ep : Fin b → Fin 2 → Fin s}

/-- **The vertex set of `def:identification`**: the vertices of the blocks that are not attachment
vertices, together with one vertex for each edge of `Γ`. -/
abbrev IdentVtx (att : (e : Fin b) → (k : Fin 2) → W (ep e k)) : Type _ :=
  (Σ i : Fin s, {u : W i // ¬ IsAtt att (⟨i, u⟩ : Σ i, W i)}) ⊕ Fin b

/-- **The identification map.**  An attachment vertex is sent to the vertex of its edge, every
other vertex to itself. -/
noncomputable def cls (att : (e : Fin b) → (k : Fin 2) → W (ep e k)) (x : Σ i, W i) :
    IdentVtx att :=
  if h : IsAtt att x then (Sum.inr h.choose.1 : IdentVtx att)
  else (Sum.inl ⟨x.1, ⟨x.2, h⟩⟩ : IdentVtx att)

variable {att : (e : Fin b) → (k : Fin 2) → W (ep e k)}

omit [(i : Fin s) → Fintype (W i)] in
theorem cls_of_not_isAtt {x : Σ i, W i} (h : ¬ IsAtt att x) :
    cls att x = (Sum.inl ⟨x.1, ⟨x.2, h⟩⟩ : IdentVtx att) := by
  unfold cls
  split_ifs
  rfl

omit [(i : Fin s) → Fintype (W i)] in
theorem cls_of_isAtt {x : Σ i, W i} (h : IsAtt att x) :
    ∃ e, cls att x = (Sum.inr e : IdentVtx att) := by
  refine ⟨h.choose.1, ?_⟩
  unfold cls
  split_ifs
  rfl

omit [(i : Fin s) → Fintype (W i)] in
theorem cls_attVertex (hinj : Function.Injective (attVertex att)) (p : Fin b × Fin 2) :
    cls att (attVertex att p) = (Sum.inr p.1 : IdentVtx att) := by
  unfold cls
  split_ifs with hc
  · exact congrArg (fun q : Fin b × Fin 2 => (Sum.inr q.1 : IdentVtx att)) (hinj hc.choose_spec)
  · exact absurd (⟨p, rfl⟩ : IsAtt att (attVertex att p)) hc

omit [(i : Fin s) → Fintype (W i)] in
/-- The fibre of `cls` over `Sum.inr e` consists of the two attachment vertices of `e`. -/
theorem cls_eq_inr_iff (hinj : Function.Injective (attVertex att)) {x : Σ i, W i} {e : Fin b} :
    cls att x = (Sum.inr e : IdentVtx att) ↔ ∃ k, x = attVertex att (e, k) := by
  constructor
  · intro h
    by_cases hx : IsAtt att x
    · obtain ⟨p, rfl⟩ := hx
      rw [cls_attVertex hinj p] at h
      have hp : p.1 = e := by simpa using h
      exact ⟨p.2, by rw [← hp]⟩
    · rw [cls_of_not_isAtt hx] at h; exact absurd h (by simp)
  · rintro ⟨k, rfl⟩
    exact cls_attVertex hinj (e, k)

omit [(i : Fin s) → Fintype (W i)] in
/-- Two distinct vertices with the same image under `cls` are both attachment vertices. -/
theorem isAtt_of_cls_eq {x y : Σ i, W i} (h : cls att x = cls att y) (hne : x ≠ y) :
    IsAtt att x ∧ IsAtt att y := by
  by_cases hx : IsAtt att x <;> by_cases hy : IsAtt att y
  · exact ⟨hx, hy⟩
  · obtain ⟨e, he⟩ := cls_of_isAtt hx
    rw [he, cls_of_not_isAtt hy] at h
    exact absurd h (by simp)
  · obtain ⟨e, he⟩ := cls_of_isAtt hy
    rw [he, cls_of_not_isAtt hx] at h
    exact absurd h (by simp)
  · exfalso
    apply hne
    rw [cls_of_not_isAtt hx, cls_of_not_isAtt hy] at h
    obtain ⟨i, u⟩ := x
    obtain ⟨j, v⟩ := y
    simp only [Sum.inl.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simpa using h2

omit [(i : Fin s) → Fintype (W i)] in
/-- **`cls` is injective on every block**, because the two vertices identified along an edge lie
in different blocks. -/
theorem cls_block_injective (hinj : Function.Injective (attVertex att))
    (hloop : ∀ e, ep e 0 ≠ ep e 1) (i : Fin s) :
    Function.Injective (fun v : W i => cls att (⟨i, v⟩ : Σ i, W i)) := by
  have hcases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  intro v v' hv
  by_contra hne
  have h : cls att (⟨i, v⟩ : Σ i, W i) = cls att (⟨i, v'⟩ : Σ i, W i) := hv
  have hne' : (⟨i, v⟩ : Σ i, W i) ≠ ⟨i, v'⟩ := by
    intro hc
    exact hne (by simpa using hc)
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := isAtt_of_cls_eq h hne'
  rw [← hp, ← hq, cls_attVertex hinj, cls_attVertex hinj] at h
  have hpq : p.1 = q.1 := by simpa using h
  have hi1 : ep p.1 p.2 = i := congrArg Sigma.fst hp
  have hi2 : ep p.1 q.2 = i := by rw [hpq]; exact congrArg Sigma.fst hq
  have hk : p.2 ≠ q.2 := by
    intro hc
    refine hne' ?_
    rw [← hp, ← hq]
    refine congrArg (attVertex att) ?_
    obtain ⟨p1, p2⟩ := p
    obtain ⟨q1, q2⟩ := q
    simp_all
  rcases hcases p.2 with hp2 | hp2 <;> rcases hcases q.2 with hq2 | hq2
  · exact hk (hp2.trans hq2.symm)
  · exact hloop p.1 (by rw [← hp2, ← hq2, hi1, hi2])
  · exact hloop p.1 (by rw [← hq2, ← hp2, hi1, hi2])
  · exact hk (hp2.trans hq2.symm)

/-! ### The graph of `def:identification` and its degrees -/

variable {B : ∀ i, SimpleGraph (W i)}

/-- **`def:identification`.**  The graph obtained from the disjoint union of the blocks by
identifying `a_{i,e}` with `a_{j,e}` for every edge `e = ij` of `Γ`.  Adjacency is defined
directly on the quotient set, so no well-definedness obligation arises. -/
def identGraph (B : ∀ i, SimpleGraph (W i)) (att : (e : Fin b) → (k : Fin 2) → W (ep e k)) :
    SimpleGraph (IdentVtx att) where
  Adj x y := x ≠ y ∧ ∃ z w : Σ i, W i, cls att z = x ∧ cls att w = y ∧ (blockUnion B).Adj z w
  symm := ⟨by
    rintro x y ⟨hne, z, w, hz, hw, hzw⟩
    exact ⟨hne.symm, w, z, hw, hz, hzw.symm⟩⟩
  loopless := ⟨by rintro x ⟨hne, -⟩; exact hne rfl⟩

noncomputable instance instDecidableRelIdentGraph (B : ∀ i, SimpleGraph (W i))
    (att : (e : Fin b) → (k : Fin 2) → W (ep e k)) : DecidableRel (identGraph B att).Adj :=
  fun _ _ => Classical.dec _

omit [(i : Fin s) → Fintype (W i)] [(i : Fin s) → DecidableEq (W i)] in
/-- A vertex adjacent (inside its block) to an attachment vertex is not itself an attachment
vertex, because the `S_i` are independent. -/
theorem not_isAtt_of_adj_att
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    (p : Fin b × Fin 2) {v : W (ep p.1 p.2)}
    (hv : (B (ep p.1 p.2)).Adj (att p.1 p.2) v) :
    ¬ IsAtt att (⟨ep p.1 p.2, v⟩ : Σ i, W i) := by
  rintro ⟨q, hq⟩
  refine hind p q ?_
  rw [hq]
  exact (blockUnion_adj_same B _ _ _).mpr hv

omit [(i : Fin s) → Fintype (W i)] in
/-- Two adjacent vertices of a block have distinct images under `cls`. -/
theorem cls_ne_of_blockAdj
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    {z w : Σ i, W i} (hzw : (blockUnion B).Adj z w) : cls att z ≠ cls att w := by
  intro h
  have hne : z ≠ w := fun hc => (blockUnion B).irrefl (hc ▸ hzw)
  obtain ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ := isAtt_of_cls_eq h hne
  rw [← hp, ← hq] at hzw
  exact hind p q hzw

omit [(i : Fin s) → Fintype (W i)] in
/-- Adjacent vertices of the blocks stay adjacent after the identification. -/
theorem identGraph_adj_of_blockAdj
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    {z w : Σ i, W i} (hzw : (blockUnion B).Adj z w) :
    (identGraph B att).Adj (cls att z) (cls att w) :=
  ⟨cls_ne_of_blockAdj hind hzw, z, w, rfl, rfl, hzw⟩

variable [∀ i, DecidableRel (B i).Adj]

/-- **The `L` non-attachment vertices keep their block neighbourhood.** -/
theorem identGraph_neighborFinset_inl
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    (i : Fin s) (u : W i) (hu : ¬ IsAtt att (⟨i, u⟩ : Σ i, W i)) :
    (identGraph B att).neighborFinset (Sum.inl ⟨i, ⟨u, hu⟩⟩)
      = ((B i).neighborFinset u).image (fun v => cls att (⟨i, v⟩ : Σ i, W i)) := by
  have hcls : cls att (⟨i, u⟩ : Σ i, W i) = (Sum.inl ⟨i, ⟨u, hu⟩⟩ : IdentVtx att) :=
    cls_of_not_isAtt hu
  ext y
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨-, z, w, hz, hw, hzw⟩
    have hzeq : z = (⟨i, u⟩ : Σ i, W i) := by
      by_cases hzatt : IsAtt att z
      · obtain ⟨e, he⟩ := cls_of_isAtt hzatt
        rw [he] at hz; exact absurd hz (by simp)
      · rw [cls_of_not_isAtt hzatt] at hz
        simp only [Sum.inl.injEq, Sigma.mk.injEq] at hz
        obtain ⟨h1, h2⟩ := hz
        obtain ⟨j, t⟩ := z
        subst h1
        simpa using h2
    subst hzeq
    obtain ⟨j, t, t', h1, h2, htt⟩ := hzw
    injection h1 with hj ht
    subst hj
    have ht' : u = t := eq_of_heq ht
    subst ht'
    exact ⟨t', by simpa using htt, by rw [← hw, h2]⟩
  · rintro ⟨v, hv, rfl⟩
    rw [← hcls]
    exact identGraph_adj_of_blockAdj hind ((blockUnion_adj_same B i u v).mpr hv)

/-- **The `L` non-attachment vertices have degree `d`.** -/
theorem identGraph_degree_inl (hreg : ∀ i u, (B i).degree u = d)
    (hinj : Function.Injective (attVertex att)) (hloop : ∀ e, ep e 0 ≠ ep e 1)
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    (i : Fin s) (u : W i) (hu : ¬ IsAtt att (⟨i, u⟩ : Σ i, W i)) :
    (identGraph B att).degree (Sum.inl ⟨i, ⟨u, hu⟩⟩) = d := by
  rw [SimpleGraph.degree, identGraph_neighborFinset_inl hind i u hu,
    Finset.card_image_of_injective _ (cls_block_injective hinj hloop i), ← SimpleGraph.degree,
    hreg]

/-- **The `b` identified vertices see the neighbourhoods of both attachment vertices.** -/
theorem identGraph_neighborFinset_inr (hinj : Function.Injective (attVertex att))
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    (e : Fin b) :
    (identGraph B att).neighborFinset (Sum.inr e)
      = ((B (ep e 0)).neighborFinset (att e 0)).image
          (fun v => cls att (⟨ep e 0, v⟩ : Σ i, W i))
        ∪ ((B (ep e 1)).neighborFinset (att e 1)).image
          (fun v => cls att (⟨ep e 1, v⟩ : Σ i, W i)) := by
  have hcases : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  ext y
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
    SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨-, z, w, hz, hw, hzw⟩
    obtain ⟨k, rfl⟩ := (cls_eq_inr_iff hinj).mp hz
    obtain ⟨j, t, t', h1, h2, htt⟩ := hzw
    injection h1 with hj ht
    subst hj
    have ht' : att e k = t := eq_of_heq ht
    rcases hcases k with rfl | rfl
    · exact Or.inl ⟨t', by rw [ht']; simpa using htt, by rw [← hw, h2]⟩
    · exact Or.inr ⟨t', by rw [ht']; simpa using htt, by rw [← hw, h2]⟩
  · have key : ∀ k : Fin 2, ∀ v : W (ep e k), (B (ep e k)).Adj (att e k) v →
        (identGraph B att).Adj (Sum.inr e) (cls att (⟨ep e k, v⟩ : Σ i, W i)) := by
      intro k v hv
      have h1 : (blockUnion B).Adj (attVertex att (e, k)) (⟨ep e k, v⟩ : Σ i, W i) :=
        (blockUnion_adj_same B _ _ _).mpr hv
      have h2 := identGraph_adj_of_blockAdj hind h1
      rwa [cls_attVertex hinj (e, k)] at h2
    rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact key 0 v hv
    · exact key 1 v hv

/-- **The `b` identified vertices have degree `2d`.** -/
theorem identGraph_degree_inr (hreg : ∀ i u, (B i).degree u = d)
    (hinj : Function.Injective (attVertex att)) (hloop : ∀ e, ep e 0 ≠ ep e 1)
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    (e : Fin b) : (identGraph B att).degree (Sum.inr e) = 2 * d := by
  classical
  have hdisj : Disjoint
      (((B (ep e 0)).neighborFinset (att e 0)).image
        (fun v => cls att (⟨ep e 0, v⟩ : Σ i, W i)))
      (((B (ep e 1)).neighborFinset (att e 1)).image
        (fun v => cls att (⟨ep e 1, v⟩ : Σ i, W i))) := by
    rw [Finset.disjoint_left]
    intro y hy0 hy1
    rw [Finset.mem_image] at hy0 hy1
    obtain ⟨v₀, hv₀, rfl⟩ := hy0
    obtain ⟨v₁, hv₁, hy⟩ := hy1
    rw [SimpleGraph.mem_neighborFinset] at hv₀ hv₁
    have hne : (⟨ep e 0, v₀⟩ : Σ i, W i) ≠ ⟨ep e 1, v₁⟩ := by
      intro hc
      exact hloop e (congrArg Sigma.fst hc)
    obtain ⟨hatt0, -⟩ := isAtt_of_cls_eq hy.symm hne
    exact not_isAtt_of_adj_att hind (e, 0) hv₀ hatt0
  rw [SimpleGraph.degree, identGraph_neighborFinset_inr hinj hind e,
    Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (cls_block_injective hinj hloop (ep e 0)),
    Finset.card_image_of_injective _ (cls_block_injective hinj hloop (ep e 1)),
    ← SimpleGraph.degree, ← SimpleGraph.degree, hreg, hreg]
  ring

/-! ### Counting and `eq:degree-condition` -/

/-- The graph of `def:identification` has `L = ∑_i n_i - 2b` non-attachment vertices. -/
theorem card_nonAtt (hinj : Function.Injective (attVertex att))
    (hcard : ∑ i, Fintype.card (W i) = L + 2 * b) :
    Fintype.card (Σ i : Fin s, {u : W i // ¬ IsAtt att (⟨i, u⟩ : Σ i, W i)}) = L := by
  classical
  have e : (Σ i : Fin s, {u : W i // ¬ IsAtt att (⟨i, u⟩ : Σ i, W i)})
      ≃ {x : Σ i, W i // ¬ IsAtt att x} :=
    { toFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      invFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h1 : Fintype.card (Σ i, W i) = L + 2 * b := by rw [Fintype.card_sigma]; exact hcard
  have h2 : Fintype.card {x : Σ i, W i // IsAtt att x} = 2 * b := by
    rw [Fintype.card_subtype]; exact card_isAtt hinj
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, h1, h2]
  omega

/-- **The vertex set of `def:identification` has `L + b` elements.** -/
theorem card_identVtx (hinj : Function.Injective (attVertex att))
    (hcard : ∑ i, Fintype.card (W i) = L + 2 * b) :
    Fintype.card (IdentVtx att) = L + b := by
  rw [Fintype.card_sum, Fintype.card_fin, card_nonAtt hinj hcard]

/-- **The degree side of `eq:identification-degree-moment`.**  The graph of
`def:identification` has `L` vertices of degree `d` and `b` vertices of degree `2d`. -/
theorem sum_moment_ident (hreg : ∀ i u, (B i).degree u = d)
    (hinj : Function.Injective (attVertex att)) (hloop : ∀ e, ep e 0 ≠ ep e 1)
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    (hcard : ∑ i, Fintype.card (W i) = L + 2 * b) (U : Kernel) :
    ∑ v : IdentVtx att, U.moment ((identGraph B att).degree v)
      = (L : ℝ) * U.moment (d : ℝ) + (b : ℝ) * U.moment (2 * (d : ℝ)) := by
  classical
  have hinl : ∀ a : Σ i : Fin s, {u : W i // ¬ IsAtt att (⟨i, u⟩ : Σ i, W i)},
      (identGraph B att).degree (Sum.inl a) = d := fun a =>
    identGraph_degree_inl hreg hinj hloop hind a.1 a.2.1 a.2.2
  have hinr : ∀ e : Fin b, (identGraph B att).degree (Sum.inr e) = 2 * d := fun e =>
    identGraph_degree_inr hreg hinj hloop hind e
  have hcast : ((2 * d : ℕ) : ℝ) = 2 * (d : ℝ) := by push_cast; ring
  have e1 : ∑ a : Σ i : Fin s, {u : W i // ¬ IsAtt att (⟨i, u⟩ : Σ i, W i)},
      U.moment ((identGraph B att).degree (Sum.inl a)) = (L : ℝ) * U.moment (d : ℝ) := by
    rw [Finset.sum_congr rfl fun a _ => by rw [hinl a], Finset.sum_const, Finset.card_univ,
      card_nonAtt hinj hcard, nsmul_eq_mul]
  have e2 : ∑ e : Fin b, U.moment ((identGraph B att).degree (Sum.inr e))
      = (b : ℝ) * U.moment (2 * (d : ℝ)) := by
    rw [Finset.sum_congr rfl fun e _ => by rw [hinr e, hcast], Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [Fintype.sum_sum_type, e1, e2]

/-- **`eq:degree-condition` for `def:identification`**: `d_♯ = d ≥ 2` and `Δ = 2d`. -/
theorem degreeCondition_ident [Nonempty (IdentVtx att)] (hd : 2 ≤ d)
    (hreg : ∀ i u, (B i).degree u = d) (hinj : Function.Injective (attVertex att))
    (hloop : ∀ e, ep e 0 ≠ ep e 1)
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q)) :
    DegreeCondition (identGraph B att) := by
  classical
  refine degreeCondition_of_bounds _ (d := d) (D := 2 * d) hd le_rfl ?_ ?_
  · rintro (a | e)
    · rw [identGraph_degree_inl hreg hinj hloop hind a.1 a.2.1 a.2.2]
    · rw [identGraph_degree_inr hreg hinj hloop hind e]; omega
  · rintro (a | e)
    · rw [identGraph_degree_inl hreg hinj hloop hind a.1 a.2.1 a.2.2]; omega
    · rw [identGraph_degree_inr hreg hinj hloop hind e]

/-! ### The analytic half of `thm:identification` -/

/-- **The bound of the proof of `thm:identification`.**  Conditioning on the `b` variables `x_e`
of the identified vertices and applying `lem:rooted-regular` (`Families.rootedDensity_le`) to every
block gives `t(H,U) ≤ M_d(U)^{L/2-b} (∫ d_{U,d}(x)² dx)^b`, because every `x_e` occurs in exactly
two factors and `∑_i (n_i/2 - |S_i|) = L/2 - b`; `lem:marginal`
(`Families.integral_degreeMoment_one_rpow_le`) applied to the kernel `U^d` with `q = 2` then bounds
`∫ d_{U,d}(x)² dx` by `(M_{2d}(U) + M_d(U)²)/2`; the latter half is
`Families.integral_degreeMoment_rpow_le` and is used in `identification_tDensity_le_one`.

**Only the displayed bound is left open here.**  What is missing is the measure-theoretic
identity expressing `t(H,U)` as an integral over `(x_e)_{e ∈ E(Γ)}` of
`∏_i ρ_{B_i,S_i}((x_e)_{e ∋ i})`, followed by `lem:rooted-regular`; everything that follows from
it is proved (see `identification_tDensity_le_one`). -/
theorem identification_tDensity_le (hd : 2 ≤ d)
    (hreg : ∀ i u, (B i).degree u = d) (hinj : Function.Injective (attVertex att))
    (hloop : ∀ e, ep e 0 ≠ ep e 1)
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    (hcard : ∑ i, Fintype.card (W i) = L + 2 * b)
    (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) :
    U.tDensity (identGraph B att)
      ≤ U.moment (d : ℝ) ^ ((L : ℝ) / 2 - (b : ℝ)) *
        (∫ x, U.degreeMoment (d : ℝ) x ^ (2 : ℝ) ∂unitμ) ^ (b : ℝ) := by
  classical
  have hd1 : 1 ≤ d := by omega
  have hdR : (0:ℝ) < (d : ℝ) := by
    have : (2:ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  -- `S`: the `b` identified vertices
  set S : Finset (IdentVtx att) := Finset.univ.image Sum.inr with hSdef
  have hScard : S.card = b := by
    rw [hSdef, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      Fintype.card_fin]
  have hmemS : ∀ e : Fin b, (Sum.inr e : IdentVtx att) ∈ S := fun e =>
    Finset.mem_image.mpr ⟨e, Finset.mem_univ e, rfl⟩
  -- `S` is independent, because the `S_i` are
  have hSindep : ∀ a ∈ S, ∀ c ∈ S, ¬ (identGraph B att).Adj a c := by
    intro a ha c hc hadj
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨e', -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨-, z, y, hz, hy, hzy⟩ := hadj
    obtain ⟨k, rfl⟩ := (cls_eq_inr_iff hinj).mp hz
    obtain ⟨k', rfl⟩ := (cls_eq_inr_iff hinj).mp hy
    exact hind (e, k) (e', k') hzy
  -- the degrees
  have hdegS : ∀ v ∈ S, (identGraph B att).degree v = 2 * d := by
    intro v hv
    obtain ⟨e, -, rfl⟩ := Finset.mem_image.mp hv
    exact identGraph_degree_inr hreg hinj hloop hind e
  have hregoff : ∀ v : IdentVtx att, v ∉ S → (identGraph B att).degree v = d := by
    rintro (a | e) hv
    · exact identGraph_degree_inl hreg hinj hloop hind a.1 a.2.1 a.2.2
    · exact absurd (hmemS e) hv
  -- the exponent of `M_d(U)`
  have hsumS : ∑ s ∈ S, ((identGraph B att).degree s : ℝ) = (b : ℝ) * (2 * (d : ℝ)) := by
    have hpt : ∀ s ∈ S, ((identGraph B att).degree s : ℝ) = 2 * (d : ℝ) := by
      intro s hs; rw [hdegS s hs]; push_cast; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, hScard, nsmul_eq_mul]
  have hsumall : (∑ v : IdentVtx att, (identGraph B att).degree v) = L * d + b * (2 * d) := by
    have e1 : ∑ a : Σ i : Fin s, {u : W i // ¬ IsAtt att (⟨i, u⟩ : Σ i, W i)},
        (identGraph B att).degree (Sum.inl a) = L * d := by
      rw [Finset.sum_congr rfl fun a _ =>
        identGraph_degree_inl hreg hinj hloop hind a.1 a.2.1 a.2.2, Finset.sum_const,
        Finset.card_univ, card_nonAtt hinj hcard, smul_eq_mul]
    have e2 : ∑ e : Fin b, (identGraph B att).degree (Sum.inr e) = b * (2 * d) := by
      rw [Finset.sum_congr rfl fun e _ => identGraph_degree_inr hreg hinj hloop hind e,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [Fintype.sum_sum_type, e1, e2]
  have h2m : (2:ℝ) * ((identGraph B att).edgeFinset.card : ℝ)
      = (L : ℝ) * (d : ℝ) + (b : ℝ) * (2 * (d : ℝ)) := by
    have hhand := SimpleGraph.sum_degrees_eq_twice_card_edges (identGraph B att)
    rw [hsumall] at hhand
    have := congrArg (Nat.cast : ℕ → ℝ) hhand
    push_cast at this
    linarith
  have hexp : (((identGraph B att).edgeFinset.card : ℝ)
        - ∑ s ∈ S, ((identGraph B att).degree s : ℝ)) / (d : ℝ) = (L : ℝ) / 2 - (b : ℝ) := by
    rw [hsumS]
    rw [div_eq_iff (ne_of_gt hdR)]
    nlinarith [h2m]
  -- conditioning on the identified variables
  have hcond : U.tDensity (identGraph B att)
      = ∫ x : IdentVtx att → ℝ, rootedDensity U (identGraph B att) S x
          ∂(Measure.pi fun _ : IdentVtx att => unitμ) := by
    have h := identifyIntegral_rootedDensity U (identGraph B att) S
      (g := fun _ : IdentVtx att → ℝ => (1:ℝ)) measurable_const (Dg := 1)
      (fun _ => by norm_num) (fun _ _ _ => rfl)
    simp only [one_mul] at h
    exact h.symm
  -- the Finner bound at each point
  have hbound : ∀ x : IdentVtx att → ℝ,
      rootedDensity U (identGraph B att) S x
        ≤ U.moment (d : ℝ) ^ ((L : ℝ) / 2 - (b : ℝ))
          * ∏ s ∈ S, U.degreeMoment (d : ℝ) (x s) ^ (2 : ℝ) := by
    intro x
    refine (identifyRootedDensity_le U hU (identGraph B att) hd1 S hregoff hSindep x).trans
      (le_of_eq ?_)
    rw [hexp]
    congr 1
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [hdegS t ht]
    congr 1
    push_cast
    field_simp
  -- integrate
  have hintg : Integrable
      (fun x : IdentVtx att → ℝ => U.moment (d : ℝ) ^ ((L : ℝ) / 2 - (b : ℝ))
        * ∏ s ∈ S, U.degreeMoment (d : ℝ) (x s) ^ (2 : ℝ))
      (Measure.pi fun _ : IdentVtx att => unitμ) :=
    (identifyIntegrable_prod_degreeMoment U hU hdR.le (by norm_num) S).const_mul _
  rw [hcond]
  refine le_trans (integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun x => rootedDensity_nonneg U hU _ S x) hintg
    (Filter.Eventually.of_forall hbound)) ?_
  rw [integral_const_mul,
    identifyIntegral_prod_coords S (fun y => U.degreeMoment (d : ℝ) y ^ (2 : ℝ)), hScard,
    ← Real.rpow_natCast (∫ y, U.degreeMoment (d : ℝ) y ^ (2 : ℝ) ∂unitμ) b]

/-- **`eq:identification-degree-moment`** in the form required by `lem:scaling`: a nonnegative
kernel with `L M_d(U) + b M_{2d}(U) ≤ L + b` satisfies `t(H,U) ≤ 1`. -/
theorem identification_tDensity_le_one (hd : 2 ≤ d) (hb : 1 ≤ b)
    (hL : (1 + Real.sqrt 5) * (b : ℝ) ≤ (L : ℝ))
    (hreg : ∀ i u, (B i).degree u = d) (hinj : Function.Injective (attVertex att))
    (hloop : ∀ e, ep e 0 ≠ ep e 1)
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    (hcard : ∑ i, Fintype.card (W i) = L + 2 * b)
    (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (hmom : (L : ℝ) * U.moment (d : ℝ) + (b : ℝ) * U.moment (2 * (d : ℝ))
      ≤ (L : ℝ) + (b : ℝ)) :
    U.tDensity (identGraph B att) ≤ 1 := by
  have hdR : (2:ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0:ℝ) < (d : ℝ) := by linarith
  have hAnn : 0 ≤ U.moment (d : ℝ) := U.moment_nonneg hU _
  have hCnn : 0 ≤ U.moment (2 * (d : ℝ)) := U.moment_nonneg hU _
  -- `M_d(U)² ≤ M_{2d}(U)` by `lem:moment-log-convexity`
  have hCA : U.moment (d : ℝ) ^ 2 ≤ U.moment (2 * (d : ℝ)) := by
    have hmono := moment_rpow_mono U hU (b := (d : ℝ)) (c := 2 * (d : ℝ)) hdpos (by linarith)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hAnn _) hmono
      (by linarith : (0:ℝ) ≤ 2 * (d : ℝ))
    rw [← Real.rpow_mul hAnn, ← Real.rpow_mul hCnn,
      show (1 / (d : ℝ)) * (2 * (d : ℝ)) = 2 by field_simp,
      show (1 / (2 * (d : ℝ))) * (2 * (d : ℝ)) = 1 by field_simp, Real.rpow_one] at h2
    rwa [show ((2:ℝ)) = ((2:ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h2
  -- `lem:marginal` with `q = 2` for the kernel `U^d`
  have hsq : U.moment (d : ℝ) ^ (2 : ℝ) = U.moment (d : ℝ) ^ (2 : ℕ) := by
    rw [show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hI : ∫ x, U.degreeMoment (d : ℝ) x ^ (2 : ℝ) ∂unitμ
      ≤ (U.moment (2 * (d : ℝ)) + U.moment (d : ℝ) ^ 2) / 2 := by
    have h := integral_degreeMoment_rpow_le U hU (r := (d : ℝ)) (q := 2) hdpos.le
      (by norm_num) le_rfl
    rwa [mul_comm (d : ℝ) 2, hsq] at h
  have hmono : (∫ x, U.degreeMoment (d : ℝ) x ^ (2 : ℝ) ∂unitμ) ^ (b : ℝ)
      ≤ ((U.moment (2 * (d : ℝ)) + U.moment (d : ℝ) ^ 2) / 2) ^ (b : ℝ) :=
    Real.rpow_le_rpow (integral_degreeMoment_rpow_nonneg U hU _ _) hI (by positivity)
  refine le_trans
    (identification_tDensity_le hd hreg hinj hloop hind hcard U hU) ?_
  refine le_trans (mul_le_mul_of_nonneg_left hmono (Real.rpow_nonneg hAnn _)) ?_
  exact identification_scalar (by exact_mod_cast hb) hL hAnn hCnn hCA hmom

end Identification

end Families

/-- **`thm:identification`**, `eq:identification-degree-moment`.  Let `H` be obtained by
identifying vertices of the `d`-regular blocks `B i` along `Γ` (`def:identification`), with
`d ≥ 2`, `b ≥ 1` edges of `Γ` and `L = ∑_i n_i - 2b` vertices that are not identified.  If
`L ≥ (1+√5)b` then `H` satisfies the degree-moment inequality and `eq:degree-condition`. -/
theorem identification {s b d L : ℕ} {W : Fin s → Type*} [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] {B : ∀ i, SimpleGraph (W i)} [∀ i, DecidableRel (B i).Adj]
    {ep : Fin b → Fin 2 → Fin s} {att : (e : Fin b) → (k : Fin 2) → W (ep e k)}
    (hd : 2 ≤ d) (hb : 1 ≤ b) (hL : (1 + Real.sqrt 5) * (b : ℝ) ≤ (L : ℝ))
    (hreg : ∀ i u, (B i).degree u = d) (hloop : ∀ e, ep e 0 ≠ ep e 1)
    (hinj : Function.Injective (Families.attVertex att))
    (hind : ∀ p q : Fin b × Fin 2,
      ¬ (Families.blockUnion B).Adj (Families.attVertex att p) (Families.attVertex att q))
    (hcard : ∑ i, Fintype.card (W i) = L + 2 * b) :
    DegreeMomentInequality (Families.identGraph B att) ∧
      DegreeCondition (Families.identGraph B att) := by
  classical
  have hcardV : Fintype.card (Families.IdentVtx att) = L + b := Families.card_identVtx hinj hcard
  have hne : Nonempty (Families.IdentVtx att) := Fintype.card_pos_iff.mp (by omega)
  have hdeg_ge : ∀ v : Families.IdentVtx att, d ≤ (Families.identGraph B att).degree v := by
    rintro (a | e)
    · rw [Families.identGraph_degree_inl hreg hinj hloop hind a.1 a.2.1 a.2.2]
    · rw [Families.identGraph_degree_inr hreg hinj hloop hind e]; omega
  refine ⟨?_, Families.degreeCondition_ident hd hreg hinj hloop hind⟩
  have hΔ : 1 ≤ (Families.identGraph B att).maxDegree := by
    obtain ⟨v⟩ := hne
    have h1 := hdeg_ge v
    have h2 := SimpleGraph.degree_le_maxDegree (Families.identGraph B att) v
    omega
  refine scaling _ (one_le_card_edges_of_maxDegree _ hΔ) ?_
  intro U hU hle
  refine Families.identification_tDensity_le_one hd hb hL hreg hinj hloop hind hcard U hU ?_
  rw [Families.sum_moment_ident hreg hinj hloop hind hcard U, hcardV] at hle
  have hbR : (1:ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hLR : (0:ℝ) ≤ (L : ℝ) := by positivity
  push_cast at hle
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)] at hle
  linarith

end UpperTailPhaseBoundaries
