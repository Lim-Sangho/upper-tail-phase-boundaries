import UpperTailPhaseBoundaries.DegreeMoment.Main
import UpperTailPhaseBoundaries.Families.Support.IdentifyScalar

/-!
# The blocks of `def:identification` and `def:edge-joining`

The data of Definitions 6.9 and 6.11 is encoded as follows.  The multigraph `Γ` has vertex set
`Fin s` and edge set `Fin b`; the edge `e` has the two endpoints `ep e 0` and `ep e 1`, which are
distinct (`Γ` has no loops).  The block at the vertex `i` is a graph `B i` on `W i`, and the
attachment vertex `a_{i,e}` of the endpoint `k` of the edge `e` is `att e k : W (ep e k)`.

* `blockUnion B` — the disjoint union of the blocks, a graph on `Σ i, W i`;
* `attVertex ep att p` — the attachment vertex of the endpoint `p = (e,k)`, as an element of
  `Σ i, W i`; the hypothesis `Function.Injective (attVertex ep att)` says that the `2b` chosen
  vertices are pairwise distinct, i.e. that each `S_i` has exactly one vertex per incident edge;
* `IsAtt ep att x` — `x` is one of these `2b` vertices;
* `degree_sup` — degrees add over a disjoint union of edge sets.
-/

namespace UpperTailPhaseBoundaries

namespace Families

open MeasureTheory

/-! ### Degrees of a union of two graphs -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Degrees add over `G₁ ⊔ G₂` when the two edge sets are disjoint.** -/
theorem degree_sup {G₁ G₂ : SimpleGraph V} [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    [DecidableRel (G₁ ⊔ G₂).Adj] (hdisj : ∀ x y, G₁.Adj x y → ¬ G₂.Adj x y) (v : V) :
    (G₁ ⊔ G₂).degree v = G₁.degree v + G₂.degree v := by
  classical
  have hset : (G₁ ⊔ G₂).neighborFinset v = G₁.neighborFinset v ∪ G₂.neighborFinset v := by
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have hdis : Disjoint (G₁.neighborFinset v) (G₂.neighborFinset v) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    rw [SimpleGraph.mem_neighborFinset] at hw1 hw2
    exact hdisj v w hw1 hw2
  rw [SimpleGraph.degree, SimpleGraph.degree, SimpleGraph.degree, hset,
    Finset.card_union_of_disjoint hdis]

/-! ### The blocks and the attachment vertices -/

section Blocks

variable {s b : ℕ} {W : Fin s → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]

/-- **The disjoint union of the blocks `B i`**, as a graph on `Σ i, W i`. -/
def blockUnion (B : ∀ i, SimpleGraph (W i)) : SimpleGraph (Σ i, W i) where
  Adj x y := ∃ i u v, x = ⟨i, u⟩ ∧ y = ⟨i, v⟩ ∧ (B i).Adj u v
  symm := ⟨by
    rintro x y ⟨i, u, v, rfl, rfl, huv⟩
    exact ⟨i, v, u, rfl, rfl, huv.symm⟩⟩
  loopless := ⟨by
    rintro x ⟨i, u, v, rfl, h, huv⟩
    injection h with _ hu
    have hu' : u = v := hu
    subst hu'
    exact (B i).irrefl huv⟩

instance instDecidableRelBlockUnion (B : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (B i).Adj] :
    DecidableRel (blockUnion B).Adj := fun x y =>
  decidable_of_iff (∃ i u v, x = ⟨i, u⟩ ∧ y = ⟨i, v⟩ ∧ (B i).Adj u v) Iff.rfl

omit [(i : Fin s) → Fintype (W i)] [(i : Fin s) → DecidableEq (W i)] in
@[simp] theorem blockUnion_adj_same (B : ∀ i, SimpleGraph (W i)) (i : Fin s) (u v : W i) :
    (blockUnion B).Adj ⟨i, u⟩ ⟨i, v⟩ ↔ (B i).Adj u v := by
  constructor
  · rintro ⟨j, u', v', h1, h2, huv⟩
    injection h1 with hj hu
    subst hj
    injection h2 with _ hv
    have hu' : u = u' := eq_of_heq hu
    have hv' : v = v' := hv
    subst hu'; subst hv'
    exact huv
  · intro h; exact ⟨i, u, v, rfl, rfl, h⟩

omit [(i : Fin s) → Fintype (W i)] [(i : Fin s) → DecidableEq (W i)] in
/-- Adjacent vertices of `blockUnion B` lie in the same block. -/
theorem blockUnion_fst_eq {B : ∀ i, SimpleGraph (W i)} {x y : Σ i, W i}
    (h : (blockUnion B).Adj x y) : x.1 = y.1 := by
  obtain ⟨i, u, v, rfl, rfl, -⟩ := h
  rfl

/-- The neighbours of `⟨i,u⟩` in `blockUnion B` are the neighbours of `u` in `B i`. -/
theorem blockUnion_neighborFinset (B : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (B i).Adj]
    (i : Fin s) (u : W i) :
    (blockUnion B).neighborFinset ⟨i, u⟩ = ((B i).neighborFinset u).image (Sigma.mk i) := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_image]
  constructor
  · rintro ⟨j, u', v', h1, h2, huv⟩
    injection h1 with hj hu
    subst hj
    have hu' : u = u' := eq_of_heq hu
    subst hu'
    exact ⟨v', by simpa using huv, h2.symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨i, u, w, rfl, rfl, by simpa using hw⟩

/-- **`blockUnion B` has the degrees of the blocks.** -/
theorem blockUnion_degree (B : ∀ i, SimpleGraph (W i)) [∀ i, DecidableRel (B i).Adj]
    (i : Fin s) (u : W i) :
    (blockUnion B).degree ⟨i, u⟩ = (B i).degree u := by
  rw [SimpleGraph.degree, blockUnion_neighborFinset B i u,
    Finset.card_image_of_injective _ sigma_mk_injective, SimpleGraph.degree]

/-- **The attachment vertex** `a_{i,e}` of the endpoint `k` of the edge `e`. -/
def attVertex {ep : Fin b → Fin 2 → Fin s} (att : (e : Fin b) → (k : Fin 2) → W (ep e k))
    (p : Fin b × Fin 2) : Σ i, W i := ⟨ep p.1 p.2, att p.1 p.2⟩

/-- `x` is one of the `2b` attachment vertices. -/
def IsAtt {ep : Fin b → Fin 2 → Fin s} (att : (e : Fin b) → (k : Fin 2) → W (ep e k))
    (x : Σ i, W i) : Prop := ∃ p : Fin b × Fin 2, attVertex att p = x

instance {ep : Fin b → Fin 2 → Fin s} (att : (e : Fin b) → (k : Fin 2) → W (ep e k))
    (x : Σ i, W i) : Decidable (IsAtt att x) := by
  unfold IsAtt; infer_instance

/-- The `2b` attachment vertices form a set of cardinality `2b`. -/
theorem card_isAtt {ep : Fin b → Fin 2 → Fin s} {att : (e : Fin b) → (k : Fin 2) → W (ep e k)}
    (hinj : Function.Injective (attVertex att)) :
    (Finset.univ.filter fun x : Σ i, W i => IsAtt att x).card = 2 * b := by
  classical
  have himg : (Finset.univ.filter fun x : Σ i, W i => IsAtt att x)
      = Finset.univ.image (attVertex att) := by
    ext x
    simp [IsAtt, eq_comm]
  rw [himg, Finset.card_image_of_injective _ hinj]
  simp [Fintype.card_prod, mul_comm]

end Blocks

end Families

end UpperTailPhaseBoundaries
