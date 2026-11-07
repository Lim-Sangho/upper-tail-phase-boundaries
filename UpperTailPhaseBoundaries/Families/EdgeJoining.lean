import UpperTailPhaseBoundaries.Families.Support.Degrees
import UpperTailPhaseBoundaries.Families.Support.EdgeJoinFinner
import UpperTailPhaseBoundaries.Families.Support.IdentifyBlocks
import UpperTailPhaseBoundaries.Families.Support.IdentifyPower

/-!
# Joining regular graphs by edges (`def:edge-joining`, `thm:edge-joining`)

Part (d) of `thm:families`.  For the encoding of the data see
`UpperTailPhaseBoundaries/Families/Support/IdentifyBlocks.lean`.

* `Families.attEdgeGraph` — the `b` edges `a_{i,e}a_{j,e}` added to the disjoint union;
* `Families.edgeJoinGraph` — **`def:edge-joining`**, the graph `H` obtained by joining the blocks
  along `Γ` by edges;
* `Families.edgeJoinGraph_degree_att` / `_notAtt` — `H` has `2b` vertices of degree `d+1` and
  `L = ∑_i n_i - 2b` vertices of degree `d`;
* `Families.edgeJoining_tDensity_le` — the bound of the proof of `thm:edge-joining`, obtained
  from `lem:rooted-regular` after conditioning on the attachment variables, and Hölder's
  inequality (`UpperTailPhaseBoundaries/Families/Support/EdgeJoinFinner.lean`);
* `Families.edgeJoining_tDensity_le_one` — `eq:edge-joining-degree-moment` in the form required by
  `lem:scaling`, deduced from the previous bound and `lem:edge-joining-scalar`;
* `UpperTailPhaseBoundaries.edgeJoining` — **`thm:edge-joining`**.
-/

namespace UpperTailPhaseBoundaries

namespace Families

open MeasureTheory

section EdgeJoining

variable {s b d L : ℕ} {W : Fin s → Type*} [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  {ep : Fin b → Fin 2 → Fin s}

/-- The other endpoint of an edge of `Γ`. -/
def other (k : Fin 2) : Fin 2 := 1 - k

theorem other_other (k : Fin 2) : other (other k) = k := by fin_cases k <;> rfl

theorem other_ne (k : Fin 2) : other k ≠ k := by fin_cases k <;> decide

theorem ep_other_ne (hloop : ∀ e, ep e 0 ≠ ep e 1) (e : Fin b) (k : Fin 2) :
    ep e k ≠ ep e (other k) := by
  fin_cases k
  · simpa [other] using hloop e
  · simpa [other] using (hloop e).symm

/-- **The `b` edges added in `def:edge-joining`.** -/
def attEdgeGraph (att : (e : Fin b) → (k : Fin 2) → W (ep e k)) : SimpleGraph (Σ i, W i) where
  Adj x y := x ≠ y ∧ ∃ p : Fin b × Fin 2,
    x = attVertex att p ∧ y = attVertex att (p.1, other p.2)
  symm := ⟨by
    rintro x y ⟨hne, p, rfl, rfl⟩
    exact ⟨hne.symm, (p.1, other p.2), rfl, by rw [other_other]⟩⟩
  loopless := ⟨by rintro x ⟨hne, -⟩; exact hne rfl⟩

/-- **`def:edge-joining`.**  The graph obtained from the disjoint union of the blocks by adding
the edge `a_{i,e}a_{j,e}` for every edge `e = ij` of `Γ`. -/
def edgeJoinGraph (B : ∀ i, SimpleGraph (W i))
    (att : (e : Fin b) → (k : Fin 2) → W (ep e k)) : SimpleGraph (Σ i, W i) :=
  blockUnion B ⊔ attEdgeGraph att

instance instDecidableRelAttEdgeGraph (att : (e : Fin b) → (k : Fin 2) → W (ep e k)) :
    DecidableRel (attEdgeGraph att).Adj := fun x y =>
  decidable_of_iff (x ≠ y ∧ ∃ p : Fin b × Fin 2,
    x = attVertex att p ∧ y = attVertex att (p.1, other p.2)) Iff.rfl

instance instDecidableRelEdgeJoinGraph (B : ∀ i, SimpleGraph (W i))
    [∀ i, DecidableRel (B i).Adj] (att : (e : Fin b) → (k : Fin 2) → W (ep e k)) :
    DecidableRel (edgeJoinGraph B att).Adj :=
  inferInstanceAs (DecidableRel (blockUnion B ⊔ attEdgeGraph att).Adj)

variable {B : ∀ i, SimpleGraph (W i)} {att : (e : Fin b) → (k : Fin 2) → W (ep e k)}

/-- The neighbour of an attachment vertex among the added edges is the other endpoint. -/
theorem attEdgeGraph_neighborFinset_att
    (hinj : Function.Injective (attVertex att)) (p : Fin b × Fin 2) :
    (attEdgeGraph att).neighborFinset (attVertex att p)
      = {attVertex att (p.1, other p.2)} := by
  have hne : attVertex att p ≠ attVertex att (p.1, other p.2) := by
    intro h
    have := hinj h
    exact other_ne p.2 (congrArg Prod.snd this).symm
  ext y
  simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
  constructor
  · rintro ⟨-, q, hq, rfl⟩
    rw [hinj hq]
  · rintro rfl
    exact ⟨hne, p, rfl, rfl⟩

/-- **Each attachment vertex is incident to exactly one added edge.** -/
theorem attEdgeGraph_degree_att (hinj : Function.Injective (attVertex att))
    (p : Fin b × Fin 2) : (attEdgeGraph att).degree (attVertex att p) = 1 := by
  rw [SimpleGraph.degree, attEdgeGraph_neighborFinset_att hinj p, Finset.card_singleton]

/-- A vertex that is not an attachment vertex is incident to none of the added edges. -/
theorem attEdgeGraph_neighborFinset_notAtt {x : Σ i, W i} (hx : ¬ IsAtt att x) :
    (attEdgeGraph att).neighborFinset x = ∅ := by
  ext y
  simp only [SimpleGraph.mem_neighborFinset, Finset.notMem_empty, iff_false]
  rintro ⟨-, p, rfl, -⟩
  exact hx ⟨p, rfl⟩

/-- **A vertex that is not an attachment vertex is incident to no added edge.** -/
theorem attEdgeGraph_degree_notAtt {x : Σ i, W i} (hx : ¬ IsAtt att x) :
    (attEdgeGraph att).degree x = 0 := by
  rw [SimpleGraph.degree, attEdgeGraph_neighborFinset_notAtt hx, Finset.card_empty]

omit [(i : Fin s) → Fintype (W i)] [(i : Fin s) → DecidableEq (W i)] in
/-- The block edges and the added edges are disjoint. -/
theorem blockUnion_attEdgeGraph_disjoint (hloop : ∀ e, ep e 0 ≠ ep e 1) (x y : Σ i, W i)
    (h1 : (blockUnion B).Adj x y) : ¬ (attEdgeGraph att).Adj x y := by
  rintro ⟨-, p, rfl, rfl⟩
  exact ep_other_ne hloop p.1 p.2 (blockUnion_fst_eq h1)

variable [∀ i, DecidableRel (B i).Adj]

/-- The degree of a vertex of `H` splits into its block degree and the number of incident
added edges. -/
theorem edgeJoinGraph_degree_eq (hloop : ∀ e, ep e 0 ≠ ep e 1) (x : Σ i, W i) :
    (edgeJoinGraph B att).degree x
      = (B x.1).degree x.2 + (attEdgeGraph att).degree x := by
  have hdeg : (edgeJoinGraph B att).degree x
      = (blockUnion B).degree x + (attEdgeGraph att).degree x :=
    degree_sup (blockUnion_attEdgeGraph_disjoint hloop) x
  have hblock : (blockUnion B).degree x = (B x.1).degree x.2 := blockUnion_degree B x.1 x.2
  rw [hdeg, hblock]

/-- **The `2b` attachment vertices of `def:edge-joining` have degree `d+1`.** -/
theorem edgeJoinGraph_degree_att (hreg : ∀ i u, (B i).degree u = d)
    (hloop : ∀ e, ep e 0 ≠ ep e 1) (hinj : Function.Injective (attVertex att))
    (p : Fin b × Fin 2) :
    (edgeJoinGraph B att).degree (attVertex att p) = d + 1 := by
  rw [edgeJoinGraph_degree_eq hloop, attEdgeGraph_degree_att hinj, hreg]

/-- **The other `L` vertices of `def:edge-joining` have degree `d`.** -/
theorem edgeJoinGraph_degree_notAtt (hreg : ∀ i u, (B i).degree u = d)
    (hloop : ∀ e, ep e 0 ≠ ep e 1) {x : Σ i, W i} (hx : ¬ IsAtt att x) :
    (edgeJoinGraph B att).degree x = d := by
  rw [edgeJoinGraph_degree_eq hloop, attEdgeGraph_degree_notAtt hx, hreg, Nat.add_zero]


/-! ### The degree sequence and `eq:degree-condition` -/

/-- **The degree side of `eq:edge-joining-degree-moment`.**  The graph of `def:edge-joining` has
`2b` vertices of degree `d+1` and `L = ∑_i n_i - 2b` vertices of degree `d`. -/
theorem sum_moment_edgeJoin (hreg : ∀ i u, (B i).degree u = d)
    (hloop : ∀ e, ep e 0 ≠ ep e 1) (hinj : Function.Injective (attVertex att))
    (hcard : ∑ i, Fintype.card (W i) = L + 2 * b) (U : Kernel) :
    ∑ v : Σ i, W i, U.moment ((edgeJoinGraph B att).degree v)
      = (L : ℝ) * U.moment (d : ℝ) + 2 * (b : ℝ) * U.moment ((d : ℝ) + 1) := by
  classical
  have hcardV : Fintype.card (Σ i, W i) = L + 2 * b := by
    rw [Fintype.card_sigma]; exact hcard
  have hcardAtt : (Finset.univ.filter fun x : Σ i, W i => IsAtt att x).card = 2 * b :=
    card_isAtt hinj
  have hcardNot : (Finset.univ.filter fun x : Σ i, W i => ¬ IsAtt att x).card = L := by
    have h := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Σ i, W i))) (p := fun x => IsAtt att x)
    rw [hcardAtt, Finset.card_univ, hcardV] at h
    omega
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun v : Σ i, W i => IsAtt att v)]
  have hatt : ∀ v ∈ Finset.univ.filter fun x : Σ i, W i => IsAtt att x,
      U.moment ((edgeJoinGraph B att).degree v) = U.moment ((d : ℝ) + 1) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨p, rfl⟩ := hv.2
    rw [edgeJoinGraph_degree_att hreg hloop hinj]
    norm_cast
  have hnot : ∀ v ∈ Finset.univ.filter fun x : Σ i, W i => ¬ IsAtt att x,
      U.moment ((edgeJoinGraph B att).degree v) = U.moment (d : ℝ) := by
    intro v hv
    rw [Finset.mem_filter] at hv
    rw [edgeJoinGraph_degree_notAtt hreg hloop hv.2]
  rw [Finset.sum_congr rfl hatt, Finset.sum_congr rfl hnot, Finset.sum_const, Finset.sum_const,
    hcardAtt, hcardNot, nsmul_eq_mul, nsmul_eq_mul]
  push_cast
  ring

/-- **`eq:degree-condition` for `def:edge-joining`**: `d_♯ = d ≥ 2` and `Δ = d + 1 ≤ 2d`. -/
theorem degreeCondition_edgeJoin [Nonempty (Σ i, W i)] (hd : 2 ≤ d)
    (hreg : ∀ i u, (B i).degree u = d) (hloop : ∀ e, ep e 0 ≠ ep e 1)
    (hinj : Function.Injective (attVertex att)) :
    DegreeCondition (edgeJoinGraph B att) := by
  classical
  refine degreeCondition_of_bounds _ (d := d) (D := d + 1) hd (by omega) ?_ ?_
  · intro v
    by_cases hv : IsAtt att v
    · obtain ⟨p, rfl⟩ := hv
      rw [edgeJoinGraph_degree_att hreg hloop hinj]; omega
    · rw [edgeJoinGraph_degree_notAtt hreg hloop hv]
  · intro v
    by_cases hv : IsAtt att v
    · obtain ⟨p, rfl⟩ := hv
      rw [edgeJoinGraph_degree_att hreg hloop hinj]
    · rw [edgeJoinGraph_degree_notAtt hreg hloop hv]; omega

/-! ### The analytic half of `thm:edge-joining` -/

/-- **The bound of the proof of `thm:edge-joining`.**  Conditioning on the variables of the `2b`
attachment vertices and applying `lem:rooted-regular` (`Families.rootedDensity_le`) to every block
gives `t(H,U) ≤ M_d(U)^{L/2-b} Q^b` with
`Q = ∫∫ d_{U,d}(x) U(x,y) d_{U,d}(y)`; Hölder with exponents `d+1` for `U` and `(d+1)/d` for each
`d_{U,d}` bounds `Q` by `M_{d+1}(U)^{1/(d+1)} (∫ d_{U,d}^{(d+1)/d})^{2d/(d+1)}`; the last
integral is bounded by `(M_{d+1}(U) + M_d(U)^{(d+1)/d})/2` in
`Families.integral_degreeMoment_rpow_le` (`lem:marginal` for the kernel `U^d` with
`q = (d+1)/d`), which is used in `edgeJoining_tDensity_le_one`.

In Lean the conditioning is done for the disjoint union of the blocks at once: it is `d`-regular
with the independent set `S` of the `2b` attachment vertices, so `lem:rooted-regular` applies to
it directly (`Families.edgeJoinIntegral_weight_le`), and `Q^b` arises from Finner's inequality
with exponent `d+1` on each added edge and `(d+1)/d` on each factor `d_{U,d}(x_{a})`
(`Families.edgeJoinIntegral_holder_le`). -/
theorem edgeJoining_tDensity_le (hd : 2 ≤ d) (hb : 1 ≤ b)
    (hreg : ∀ i u, (B i).degree u = d) (hloop : ∀ e, ep e 0 ≠ ep e 1)
    (hinj : Function.Injective (attVertex att))
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    (hcard : ∑ i, Fintype.card (W i) = L + 2 * b)
    (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) :
    U.tDensity (edgeJoinGraph B att)
      ≤ U.moment (d : ℝ) ^ ((L : ℝ) / 2 - (b : ℝ)) *
        (U.moment ((d : ℝ) + 1) ^ (1 / ((d : ℝ) + 1)) *
          (∫ x, U.degreeMoment (d : ℝ) x ^ (((d : ℝ) + 1) / (d : ℝ)) ∂unitμ) ^
            (2 * (d : ℝ) / ((d : ℝ) + 1))) ^ (b : ℝ) := by
  -- `b ≥ 1` is not needed for the bound itself
  have _ : 1 ≤ b := hb
  have hd1 : 1 ≤ d := by omega
  -- the disjoint union of the blocks is `d`-regular
  have hregU : ∀ v, (blockUnion B).degree v = d := by
    rintro ⟨i, u⟩
    rw [blockUnion_degree, hreg]
  have hcardV : (Fintype.card (Σ i, W i) : ℝ) = (L : ℝ) + 2 * (b : ℝ) := by
    rw [Fintype.card_sigma, hcard]
    push_cast
    ring
  -- the edges of `H` are the block edges and the `b` added edges
  have hE : (edgeJoinGraph B att).edgeFinset
      = (blockUnion B).edgeFinset ∪ (attEdgeGraph att).edgeFinset := by
    ext z
    simp only [Finset.mem_union, SimpleGraph.mem_edgeFinset]
    rw [edgeJoinGraph, SimpleGraph.edgeSet_sup, Set.mem_union]
  have hD : Disjoint (blockUnion B).edgeFinset (attEdgeGraph att).edgeFinset := by
    rw [Finset.disjoint_left]
    intro z h1 h2
    induction z using Sym2.ind with
    | _ x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h1 h2
      exact blockUnion_attEdgeGraph_disjoint hloop x y h1 h2
  have hAE : (attEdgeGraph att).edgeFinset
      = Finset.univ.image (fun e : Fin b => s(attVertex att (e, 0), attVertex att (e, 1))) := by
    ext z
    induction z using Sym2.ind with
    | _ x y =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_image,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, ⟨e, k⟩, rfl, rfl⟩
        refine ⟨e, ?_⟩
        fin_cases k
        · rfl
        · exact Sym2.eq_swap
      · rintro ⟨e, he⟩
        have hne : attVertex att (e, 0) ≠ attVertex att (e, 1) := by
          intro h
          have h' := hinj h
          simp only [Prod.mk.injEq, true_and] at h'
          exact absurd h' (by decide)
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hne, (e, 0), rfl, rfl⟩
        · exact ⟨hne.symm, (e, 1), rfl, rfl⟩
  have hAEinj : Set.InjOn (fun e : Fin b => s(attVertex att (e, 0), attVertex att (e, 1)))
      (Finset.univ : Finset (Fin b)) := by
    intro e _ e' _ h
    rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact congrArg Prod.fst (hinj h1)
    · have h' := hinj h1
      simp only [Prod.mk.injEq] at h'
      exact absurd h'.2 (by decide)
  have hsplit : ∀ u : (Σ i, W i) → ℝ,
      ∏ e ∈ (edgeJoinGraph B att).edgeFinset, edgeVal U.toFun U.symm' u e
        = edgeJoinWeight U (attVertex att) u *
          ∏ e ∈ (blockUnion B).edgeFinset, edgeVal U.toFun U.symm' u e := by
    intro u
    rw [hE, Finset.prod_union hD, mul_comm, hAE, Finset.prod_image hAEinj]
    rfl
  have ht : U.tDensity (edgeJoinGraph B att)
      = ∫ u : (Σ i, W i) → ℝ, edgeJoinWeight U (attVertex att) u *
          ∏ e ∈ (blockUnion B).edgeFinset, edgeVal U.toFun U.symm' u e
          ∂(Measure.pi fun _ => unitμ) :=
    integral_congr_ae (Filter.Eventually.of_forall hsplit)
  -- condition on the attachment variables, then `lem:rooted-regular` and Hölder
  have h := edgeJoinIntegral_weight_le U hU (blockUnion B) hd1 hregU hinj hind
  rw [hcardV] at h
  rw [ht]
  refine h.trans (le_of_eq ?_)
  congr 2
  ring

/-- **`eq:edge-joining-degree-moment`** in the form required by `lem:scaling`: a nonnegative
kernel with `L M_d(U) + 2b M_{d+1}(U) ≤ L + 2b` satisfies `t(H,U) ≤ 1`. -/
theorem edgeJoining_tDensity_le_one (hd : 2 ≤ d) (hb : 1 ≤ b) (hL : 3 * b ≤ L)
    (hreg : ∀ i u, (B i).degree u = d) (hloop : ∀ e, ep e 0 ≠ ep e 1)
    (hinj : Function.Injective (attVertex att))
    (hind : ∀ p q : Fin b × Fin 2, ¬ (blockUnion B).Adj (attVertex att p) (attVertex att q))
    (hcard : ∑ i, Fintype.card (W i) = L + 2 * b)
    (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (hmom : (L : ℝ) * U.moment (d : ℝ) + 2 * (b : ℝ) * U.moment ((d : ℝ) + 1)
      ≤ (L : ℝ) + 2 * (b : ℝ)) :
    U.tDensity (edgeJoinGraph B att) ≤ 1 := by
  have hdR : (2:ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0:ℝ) < (d : ℝ) := by linarith
  have hAnn : 0 ≤ U.moment (d : ℝ) := U.moment_nonneg hU _
  have hCnn : 0 ≤ U.moment ((d : ℝ) + 1) := U.moment_nonneg hU _
  -- `M_d(U)^{(d+1)/d} ≤ M_{d+1}(U)` by `lem:moment-log-convexity`
  have hCA : U.moment (d : ℝ) ^ (((d : ℝ) + 1) / (d : ℝ)) ≤ U.moment ((d : ℝ) + 1) := by
    have hmono := moment_rpow_mono U hU (b := (d : ℝ)) (c := (d : ℝ) + 1) hdpos (by linarith)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hAnn _) hmono
      (by linarith : (0:ℝ) ≤ (d : ℝ) + 1)
    rw [← Real.rpow_mul hAnn, ← Real.rpow_mul hCnn,
      show (1 / (d : ℝ)) * ((d : ℝ) + 1) = ((d : ℝ) + 1) / (d : ℝ) by field_simp,
      show (1 / ((d : ℝ) + 1)) * ((d : ℝ) + 1) = 1 by field_simp, Real.rpow_one] at h2
    exact h2
  -- `lem:marginal` with `q = (d+1)/d` for the kernel `U^d`
  have hq1 : 1 < ((d : ℝ) + 1) / (d : ℝ) := by rw [lt_div_iff₀ hdpos]; linarith
  have hq2 : ((d : ℝ) + 1) / (d : ℝ) ≤ 2 := by rw [div_le_iff₀ hdpos]; linarith
  have hI : ∫ x, U.degreeMoment (d : ℝ) x ^ (((d : ℝ) + 1) / (d : ℝ)) ∂unitμ
      ≤ (U.moment ((d : ℝ) + 1) + U.moment (d : ℝ) ^ (((d : ℝ) + 1) / (d : ℝ))) / 2 := by
    have h := integral_degreeMoment_rpow_le U hU (r := (d : ℝ))
      (q := ((d : ℝ) + 1) / (d : ℝ)) hdpos.le hq1 hq2
    rwa [show (d : ℝ) * (((d : ℝ) + 1) / (d : ℝ)) = (d : ℝ) + 1 by field_simp] at h
  have h1 : (∫ x, U.degreeMoment (d : ℝ) x ^ (((d : ℝ) + 1) / (d : ℝ)) ∂unitμ) ^
        (2 * (d : ℝ) / ((d : ℝ) + 1))
      ≤ ((U.moment ((d : ℝ) + 1) + U.moment (d : ℝ) ^ (((d : ℝ) + 1) / (d : ℝ))) / 2) ^
        (2 * (d : ℝ) / ((d : ℝ) + 1)) :=
    Real.rpow_le_rpow (integral_degreeMoment_rpow_nonneg U hU _ _) hI (by positivity)
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hCnn (1 / ((d : ℝ) + 1)))
  have h3 := Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg hCnn _)
      (Real.rpow_nonneg (integral_degreeMoment_rpow_nonneg U hU _ _) _)) h2
    (by positivity : (0:ℝ) ≤ (b : ℝ))
  refine le_trans (edgeJoining_tDensity_le hd hb hreg hloop hinj hind hcard U hU) ?_
  refine le_trans (mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg hAnn _)) ?_
  refine edgeJoining_scalar hd (b := (b : ℝ)) (L := (L : ℝ)) (by exact_mod_cast hb)
    (by exact_mod_cast hL) hAnn hCnn hCA hmom

end EdgeJoining

end Families

/-- **`thm:edge-joining`**, `eq:edge-joining-degree-moment`.  Let `H` be obtained by joining the
`d`-regular blocks `B i` along `Γ` by edges (`def:edge-joining`), with `d ≥ 2`, `b ≥ 1` edges of
`Γ` and `L = ∑_i n_i - 2b` unattached vertices.  If `L ≥ 3b` then `H` satisfies the degree-moment
inequality and `eq:degree-condition`. -/
theorem edgeJoining {s b d L : ℕ} {W : Fin s → Type*} [∀ i, Fintype (W i)]
    [∀ i, DecidableEq (W i)] {B : ∀ i, SimpleGraph (W i)} [∀ i, DecidableRel (B i).Adj]
    {ep : Fin b → Fin 2 → Fin s} {att : (e : Fin b) → (k : Fin 2) → W (ep e k)}
    (hd : 2 ≤ d) (hb : 1 ≤ b) (hL : 3 * b ≤ L) (hreg : ∀ i u, (B i).degree u = d)
    (hloop : ∀ e, ep e 0 ≠ ep e 1) (hinj : Function.Injective (Families.attVertex att))
    (hind : ∀ p q : Fin b × Fin 2,
      ¬ (Families.blockUnion B).Adj (Families.attVertex att p) (Families.attVertex att q))
    (hcard : ∑ i, Fintype.card (W i) = L + 2 * b) :
    DegreeMomentInequality (Families.edgeJoinGraph B att) ∧
      DegreeCondition (Families.edgeJoinGraph B att) := by
  classical
  have hcardV : Fintype.card (Σ i, W i) = L + 2 * b := by rw [Fintype.card_sigma]; exact hcard
  have hne : Nonempty (Σ i, W i) := Fintype.card_pos_iff.mp (by omega)
  have hdeg_ge : ∀ v : Σ i, W i, d ≤ (Families.edgeJoinGraph B att).degree v := by
    intro v
    by_cases hv : Families.IsAtt att v
    · obtain ⟨p, rfl⟩ := hv
      rw [Families.edgeJoinGraph_degree_att hreg hloop hinj]; omega
    · rw [Families.edgeJoinGraph_degree_notAtt hreg hloop hv]
  refine ⟨?_, Families.degreeCondition_edgeJoin hd hreg hloop hinj⟩
  have hΔ : 1 ≤ (Families.edgeJoinGraph B att).maxDegree := by
    obtain ⟨v⟩ := hne
    have h1 := hdeg_ge v
    have h2 := SimpleGraph.degree_le_maxDegree (Families.edgeJoinGraph B att) v
    omega
  refine scaling _ (one_le_card_edges_of_maxDegree _ hΔ) ?_
  intro U hU hle
  refine Families.edgeJoining_tDensity_le_one hd hb hL hreg hloop hinj hind hcard U hU ?_
  rw [Families.sum_moment_edgeJoin hreg hloop hinj hcard U, hcardV] at hle
  have hpos : (0:ℝ) < (L : ℝ) + 2 * (b : ℝ) := by
    have : (1:ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    have : (0:ℝ) ≤ (L : ℝ) := by positivity
    linarith
  push_cast at hle
  rw [div_mul_eq_mul_div, one_mul, div_le_one (by linarith)] at hle
  linarith

end UpperTailPhaseBoundaries
