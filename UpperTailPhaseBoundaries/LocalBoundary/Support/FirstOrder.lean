import UpperTailPhaseBoundaries.LocalBoundary.Support.EdgeSubsets
import UpperTailPhaseBoundaries.LocalBoundary.Support.Degree

/-!
# The star terms of the edge-subset expansion

The edge sets `F` contributing the main term of `lem:first-order-expansion` are the *stars*: the
sets of at least two edges through a common vertex.  This file collects

* `incF`, `incF_eq_image` — the edges at a vertex, as the image of the neighbourhood;
* `sum_powerset_incF` — sums over subsets of `incF v` are sums over subsets of `N_H(v)`;
* `sum_powerset_two_le` — the binomial identity
  `∑_{|T| ≥ 2} r^{n-|T|} f^{|T|} = r^{n} C_n(r+f, r) / r^{n}` in the form needed below;
* `centerCount`, `centerCount_le_one`, `sum_centerCount` — the double counting that turns the
  sum over vertices of star sums into a sum over edge sets.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### The edges at a vertex -/

/-- The edges of `H` containing `v`. -/
noncomputable def incF (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) : Finset (Sym2 V) :=
  H.edgeFinset.filter fun e => v ∈ e

/-- The edges at `v` are edges of `H`. -/
theorem incF_subset (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    incF H v ⊆ H.edgeFinset := Finset.filter_subset _ _

/-- The number of edges at `v` is the degree of `v`. -/
theorem card_incF (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    (incF H v).card = H.degree v := (degree_eq_card_filter H v).symm

/-- The edges of `H` at `v` are the pairs `s(v,w)` with `w` a neighbour of `v`. -/
theorem incF_eq_image (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    incF H v = (H.neighborFinset v).image fun w => s(v, w) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [incF, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
      Sym2.mem_iff, Finset.mem_image, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨hab, rfl | rfl⟩
      · exact ⟨b, hab, rfl⟩
      · exact ⟨a, hab.symm, Sym2.eq_swap⟩
    · rintro ⟨w, hw, he⟩
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hw, Or.inl rfl⟩
      · exact ⟨hw.symm, Or.inr rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- `w ↦ s(v,w)` is injective. -/
theorem sym2_mk_injOn (v : V) (T : Finset V) : Set.InjOn (fun w => s(v, w)) T :=
  fun _ _ _ _ h => Sym2.congr_right.mp h

/-- Sums over subsets of `incF H v` with a prescribed size are sums over subsets of the
neighbourhood of `v`. -/
theorem sum_powerset_incF (H : SimpleGraph V) [DecidableRel H.Adj] (v : V)
    (p : ℕ → Prop) [DecidablePred p] (g : Finset (Sym2 V) → ℝ) :
    ∑ L ∈ (incF H v).powerset.filter (fun L => p L.card), g L
      = ∑ T ∈ (H.neighborFinset v).powerset.filter (fun T => p T.card),
          g (T.image fun w => s(v, w)) := by
  classical
  have hcard : ∀ T : Finset V, (T.image fun w => s(v, w)).card = T.card :=
    fun T => Finset.card_image_of_injOn (sym2_mk_injOn v T)
  have himg : ∀ L ∈ (incF H v).powerset,
      ((H.neighborFinset v).filter fun w => s(v, w) ∈ L).image (fun w => s(v, w)) = L := by
    intro L hL
    rw [Finset.mem_powerset] at hL
    ext e
    simp only [Finset.mem_image, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
    constructor
    · rintro ⟨w, ⟨-, hw⟩, rfl⟩
      exact hw
    · intro he
      have heinc := hL he
      rw [incF_eq_image, Finset.mem_image] at heinc
      obtain ⟨w, hw, rfl⟩ := heinc
      rw [SimpleGraph.mem_neighborFinset] at hw
      exact ⟨w, ⟨hw, he⟩, rfl⟩
  refine (Finset.sum_nbij' (i := fun L => (H.neighborFinset v).filter fun w => s(v, w) ∈ L)
    (j := fun T => T.image fun w => s(v, w)) ?_ ?_ ?_ ?_ ?_).symm.symm
  · -- the map lands in the right set
    intro L hL
    rw [Finset.mem_filter] at hL ⊢
    refine ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have := himg L hL.1
    rw [← this, hcard] at hL
    exact hL.2
  · intro T hT
    rw [Finset.mem_filter] at hT ⊢
    refine ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro e he
      rw [Finset.mem_image] at he
      obtain ⟨w, hw, rfl⟩ := he
      rw [incF_eq_image]
      exact Finset.mem_image.mpr ⟨w, Finset.mem_powerset.mp hT.1 hw, rfl⟩
    · rw [hcard]; exact hT.2
  · intro L hL
    exact himg L (Finset.mem_filter.mp hL).1
  · intro T hT
    ext w
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · rintro ⟨-, w', hw', hww'⟩
      rwa [← Sym2.congr_right.mp hww']
    · intro hw
      have hwn : w ∈ H.neighborFinset v :=
        Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1 hw
      exact ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp hwn, ⟨w, hw, rfl⟩⟩
  · intro L hL
    rw [himg L (Finset.mem_filter.mp hL).1]

/-! ### The binomial identity -/

omit [Fintype V] in
/-- `∑_{T ⊆ A} r^{n-|T|} f^{|T|} = (r+f)^n` for `|A| = n`. -/
theorem sum_powerset_pow (A : Finset V) (r f : ℝ) :
    ∑ T ∈ A.powerset, r ^ (A.card - T.card) * f ^ T.card = (r + f) ^ A.card := by
  have h := Finset.prod_add (fun _ : V => f) (fun _ : V => r) A
  rw [Finset.prod_const] at h
  rw [show f + r = r + f by ring] at h
  rw [h]
  refine Finset.sum_congr rfl fun T hT => ?_
  rw [Finset.prod_const, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hT)]
  ring

/-- Splitting the powerset by the size of the subset. -/
theorem sum_powerset_split {α : Type*} (A : Finset α) (F : Finset α → ℝ) :
    ∑ T ∈ A.powerset, F T
      = ∑ T ∈ A.powerset.filter (fun T => T.card = 0), F T
        + ∑ T ∈ A.powerset.filter (fun T => T.card = 1), F T
        + ∑ T ∈ A.powerset.filter (fun T => 2 ≤ T.card), F T := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not A.powerset (fun T => T.card ≤ 1)]
  congr 1
  · rw [← Finset.sum_filter_add_sum_filter_not (A.powerset.filter fun T => T.card ≤ 1)
      (fun T => T.card = 0)]
    congr 1
    · congr 1
      rw [Finset.filter_filter]
      congr 1
      ext T
      simp only [and_iff_right_iff_imp]
      omega
    · congr 1
      rw [Finset.filter_filter]
      congr 1
      ext T
      constructor
      · rintro ⟨h1, h2⟩; omega
      · intro h; omega
  · congr 1
    ext T
    simp only [Finset.mem_filter, not_le]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by omega⟩

omit [Fintype V] in
/-- The `|T| ≤ 1` part of the binomial expansion. -/
theorem sum_powerset_two_le (A : Finset V) (r f : ℝ) :
    ∑ T ∈ A.powerset.filter (fun T => 2 ≤ T.card), r ^ (A.card - T.card) * f ^ T.card
      = tangentRemainder A.card (r + f) r := by
  classical
  have h0 : ∑ T ∈ A.powerset.filter (fun T => T.card = 0), r ^ (A.card - T.card) * f ^ T.card
      = r ^ A.card := by
    have : A.powerset.filter (fun T => T.card = 0) = {∅} := by
      ext T
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
        Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact Finset.empty_subset _, h⟩⟩
    rw [this, Finset.sum_singleton]
    simp
  have h1 : ∑ T ∈ A.powerset.filter (fun T => T.card = 1), r ^ (A.card - T.card) * f ^ T.card
      = A.card * (r ^ (A.card - 1) * f) := by
    have hcard : (A.powerset.filter (fun T => T.card = 1)).card = A.card := by
      rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
      simp
    rw [Finset.sum_congr rfl (fun T hT => ?_), Finset.sum_const, hcard, nsmul_eq_mul]
    rw [(Finset.mem_filter.mp hT).2, pow_one]
  have hsplit := sum_powerset_split A (fun T => r ^ (A.card - T.card) * f ^ T.card)
  rw [h0, h1, sum_powerset_pow A r f] at hsplit
  unfold tangentRemainder
  linarith [hsplit]

/-! ### Double counting the stars -/

omit [Fintype V] [DecidableEq V] in
/-- Two distinct vertices lying on an edge determine it. -/
theorem sym2_eq_of_mem_mem {v w : V} (hvw : v ≠ w) {e : Sym2 V} (hv : v ∈ e) (hw : w ∈ e) :
    e = s(v, w) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.mem_iff] at hv hw
    rcases hv with rfl | rfl
    · rcases hw with rfl | rfl
      · exact absurd rfl hvw
      · rfl
    · rcases hw with rfl | rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hvw

/-- The number of vertices lying on every edge of `F`. -/
noncomputable def centerCount (H : SimpleGraph V) [DecidableRel H.Adj] (F : Finset (Sym2 V)) : ℕ :=
  (Finset.univ.filter fun v => F ⊆ incF H v).card

/-- An edge set with at least two edges has at most one common vertex. -/
theorem centerCount_le_one (H : SimpleGraph V) [DecidableRel H.Adj] {F : Finset (Sym2 V)}
    (h2 : 2 ≤ F.card) : centerCount H F ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun v hv w hw => ?_
  by_contra hvw
  rw [Finset.mem_filter] at hv hw
  have hsub : F ⊆ {s(v, w)} := by
    intro e he
    have hev : v ∈ e := (Finset.mem_filter.mp (hv.2 he)).2
    have hew : w ∈ e := (Finset.mem_filter.mp (hw.2 he)).2
    rw [Finset.mem_singleton]
    exact sym2_eq_of_mem_mem hvw hev hew
  have := Finset.card_le_card hsub
  rw [Finset.card_singleton] at this
  omega

/-- **Double counting**: summing the star sums over the vertices counts each edge set with the
number of its common vertices. -/
theorem sum_centerCount (H : SimpleGraph V) [DecidableRel H.Adj] (g : Finset (Sym2 V) → ℝ) :
    ∑ v : V, ∑ L ∈ (incF H v).powerset.filter (fun L => 2 ≤ L.card), g L
      = ∑ F ∈ H.edgeFinset.powerset.filter (fun F => 2 ≤ F.card),
          (centerCount H F : ℝ) * g F := by
  classical
  have hinner : ∀ v : V, ∑ L ∈ (incF H v).powerset.filter (fun L => 2 ≤ L.card), g L
      = ∑ F ∈ H.edgeFinset.powerset.filter (fun F => 2 ≤ F.card),
          (if F ⊆ incF H v then g F else 0) := by
    intro v
    rw [← Finset.sum_filter]
    congr 1
    ext L
    simp only [Finset.mem_filter, Finset.mem_powerset]
    constructor
    · rintro ⟨hL, hcard⟩
      exact ⟨⟨hL.trans (incF_subset H v), hcard⟩, hL⟩
    · rintro ⟨⟨-, hcard⟩, hL⟩
      exact ⟨hL, hcard⟩
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
  rfl

/-! ### The star term -/

/-- The contribution of the stars at `v` to the edge-subset expansion. -/
theorem sum_star_term (H : SimpleGraph V) [DecidableRel H.Adj] (W : Graphon) (r : ℝ) (v : V) :
    ∑ L ∈ (incF H v).powerset.filter (fun L => 2 ≤ L.card),
        r ^ (H.edgeFinset.card - L.card) * subT W r L
      = r ^ (H.edgeFinset.card - H.degree v)
        * ∫ x, tangentRemainder (H.degree v) (W.degree x) r ∂unitμ := by
  classical
  have hvN : v ∉ H.neighborFinset v := by
    simp [SimpleGraph.mem_neighborFinset]
  have hdeg : (H.neighborFinset v).card = H.degree v :=
    SimpleGraph.card_neighborFinset_eq_degree H v
  have hdm : H.degree v ≤ H.edgeFinset.card := by
    rw [degree_eq_card_filter]
    exact Finset.card_filter_le _ _
  have hint : ∀ (k : ℕ) (c : ℝ),
      Integrable (fun x => c * (W.degree x - r) ^ k) unitμ := by
    intro k c
    refine W.integrable_comp_degree_of_continuousOn (g := fun t => c * (t - r) ^ k) (by fun_prop) (by fun_prop)
  rw [sum_powerset_incF H v (fun k => 2 ≤ k)
    (fun L => r ^ (H.edgeFinset.card - L.card) * subT W r L)]
  have hterm : ∀ T ∈ (H.neighborFinset v).powerset.filter (fun T => 2 ≤ T.card),
      r ^ (H.edgeFinset.card - (T.image fun w => s(v, w)).card)
          * subT W r (T.image fun w => s(v, w))
        = ∫ x, r ^ (H.edgeFinset.card - T.card) * (W.degree x - r) ^ T.card ∂unitμ := by
    intro T hT
    have hTsub : T ⊆ H.neighborFinset v := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    rw [Finset.card_image_of_injOn (sym2_mk_injOn v T),
      subT_star W r v T (fun h => hvN (hTsub h)), integral_const_mul]
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum _ (fun T _ => hint T.card _),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only
  have hexp : ∀ T ∈ (H.neighborFinset v).powerset.filter (fun T => 2 ≤ T.card),
      r ^ (H.edgeFinset.card - T.card) * (W.degree x - r) ^ T.card
        = r ^ (H.edgeFinset.card - H.degree v)
          * (r ^ ((H.neighborFinset v).card - T.card) * (W.degree x - r) ^ T.card) := by
    intro T hT
    have hTsub : T ⊆ H.neighborFinset v := Finset.mem_powerset.mp (Finset.mem_filter.mp hT).1
    have hTcard : T.card ≤ H.degree v := by
      rw [← hdeg]; exact Finset.card_le_card hTsub
    rw [hdeg, ← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [Finset.sum_congr rfl hexp, ← Finset.mul_sum,
    sum_powerset_two_le (H.neighborFinset v) r (W.degree x - r), hdeg]
  congr 2
  ring

/-! ### The error bound -/

/-- `r^{m-1} r^{1-d} = r^{m-d}` for `d ≤ m`, `1 ≤ m`. -/
theorem pow_mul_zpow_eq (r : ℝ) (hr : r ≠ 0) {d m : ℕ} (hdm : d ≤ m) (hm : 1 ≤ m) :
    r ^ (m - 1 : ℕ) * r ^ (1 - (d : ℤ)) = r ^ (m - d : ℕ) := by
  rw [← zpow_natCast r (m - 1), ← zpow_add₀ hr, ← zpow_natCast r (m - d)]
  congr 1
  rw [Nat.cast_sub hdm, Nat.cast_sub hm]
  ring

/-- The `m r^{m-1} ∫ D_{H,r}(d_W)` term as a sum over the vertices. -/
theorem mul_integral_DHr (H : SimpleGraph V) [DecidableRel H.Adj] (W : Graphon) {r : ℝ}
    (hr0 : 0 < r) (hm : 1 ≤ H.edgeFinset.card) :
    (H.edgeFinset.card : ℝ) * r ^ (H.edgeFinset.card - 1)
        * (∫ x, DHr H r (W.degree x) ∂unitμ)
      = ∑ v : V, r ^ (H.edgeFinset.card - H.degree v)
          * ∫ x, tangentRemainder (H.degree v) (W.degree x) r ∂unitμ := by
  have hmR : (0:ℝ) < H.edgeFinset.card := by exact_mod_cast hm
  have hintv : ∀ v : V, Integrable
      (fun x => r ^ (1 - (H.degree v : ℤ)) * tangentRemainder (H.degree v) (W.degree x) r) unitμ :=
    fun v => W.integrable_comp_degree_of_continuousOn
      (g := fun t => r ^ (1 - (H.degree v : ℤ)) * tangentRemainder (H.degree v) t r)
      (by unfold tangentRemainder; fun_prop) (by unfold tangentRemainder; fun_prop)
  have hint : ∫ x, DHr H r (W.degree x) ∂unitμ
      = (1 / (H.edgeFinset.card : ℝ)) * ∑ v : V, r ^ (1 - (H.degree v : ℤ)) *
          ∫ x, tangentRemainder (H.degree v) (W.degree x) r ∂unitμ := by
    unfold DHr
    rw [integral_const_mul, integral_finsetSum _ (fun v _ => hintv v)]
    congr 1
    exact Finset.sum_congr rfl fun v _ => integral_const_mul _ _
  have hfac : (H.edgeFinset.card : ℝ) * r ^ (H.edgeFinset.card - 1)
      * (1 / (H.edgeFinset.card : ℝ)) = r ^ (H.edgeFinset.card - 1) := by
    field_simp
  rw [hint, ← mul_assoc, hfac, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  have hdm : H.degree v ≤ H.edgeFinset.card := by
    rw [degree_eq_card_filter]
    exact Finset.card_filter_le _ _
  rw [← mul_assoc, pow_mul_zpow_eq r hr0.ne' hdm hm]

/-- **The first-order expansion with an explicit error bound.**  The difference between
`t(H,W) - r^m` and the main term of `lem:first-order-expansion` is at most
`2^m ((r - e(W))² + M₂^{1+1/m})`. -/
theorem first_order_error_bound (H : SimpleGraph V) [DecidableRel H.Adj] (W : Graphon) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hm : 1 ≤ H.edgeFinset.card) (hm2 : mTwo W r ≤ 1) :
    |W.tDensity H - r ^ H.edgeFinset.card
        - H.edgeFinset.card * r ^ (H.edgeFinset.card - 1) *
          ((∫ x, DHr H r (W.degree x) ∂unitμ) - (r - W.edgeDensity))|
      ≤ (2 ^ H.edgeFinset.card : ℝ) *
        ((r - W.edgeDensity) ^ 2 + mTwo W r ^ ((1:ℝ) + 1 / (H.edgeFinset.card : ℝ))) := by
  classical
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = H.edgeFinset.card := ⟨_, rfl⟩
  -- the three parts of the expansion
  have hsplit := sum_powerset_split H.edgeFinset
    (fun F => r ^ (H.edgeFinset.card - F.card) * subT W r F)
  have h0 : ∑ F ∈ H.edgeFinset.powerset.filter (fun F => F.card = 0),
      r ^ (H.edgeFinset.card - F.card) * subT W r F = r ^ H.edgeFinset.card := by
    have hset : H.edgeFinset.powerset.filter (fun F => F.card = 0) = {∅} := by
      ext F
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton,
        Finset.card_eq_zero]
      exact ⟨fun h => h.2, fun h => ⟨by rw [h]; exact Finset.empty_subset _, h⟩⟩
    rw [hset, Finset.sum_singleton]
    simp
  have h1 : ∑ F ∈ H.edgeFinset.powerset.filter (fun F => F.card = 1),
      r ^ (H.edgeFinset.card - F.card) * subT W r F
      = (H.edgeFinset.card : ℝ) * (r ^ (H.edgeFinset.card - 1) * (W.edgeDensity - r)) := by
    have hcard : (H.edgeFinset.powerset.filter (fun F => F.card = 1)).card
        = H.edgeFinset.card := by
      rw [← Finset.powersetCard_eq_filter, Finset.card_powersetCard]
      simp
    have hterm : ∀ F ∈ H.edgeFinset.powerset.filter (fun F => F.card = 1),
        r ^ (H.edgeFinset.card - F.card) * subT W r F
          = r ^ (H.edgeFinset.card - 1) * (W.edgeDensity - r) := by
      intro F hF
      rw [Finset.mem_filter, Finset.mem_powerset] at hF
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hF.2
      have heE : e ∈ H.edgeFinset := hF.1 (Finset.mem_singleton_self e)
      revert heE
      induction e using Sym2.ind with
      | _ a b =>
        intro heE
        have hadj : H.Adj a b := by
          rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at heE
        rw [Finset.card_singleton, subT_singleton W r hadj.ne]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
  -- the main term as a sum over the edge sets with at least two edges
  have hmain : (H.edgeFinset.card : ℝ) * r ^ (H.edgeFinset.card - 1) *
      ((∫ x, DHr H r (W.degree x) ∂unitμ) - (r - W.edgeDensity))
      = (∑ F ∈ H.edgeFinset.powerset.filter (fun F => 2 ≤ F.card),
          (centerCount H F : ℝ) * (r ^ (H.edgeFinset.card - F.card) * subT W r F))
        + (H.edgeFinset.card : ℝ) * (r ^ (H.edgeFinset.card - 1) * (W.edgeDensity - r)) := by
    rw [mul_sub, mul_integral_DHr H W hr0 hm,
      ← sum_centerCount H (fun L => r ^ (H.edgeFinset.card - L.card) * subT W r L)]
    rw [Finset.sum_congr rfl (fun v _ => sum_star_term H W r v)]
    ring
  -- the difference is the sum over the non-star edge sets
  have hdiff : W.tDensity H - r ^ H.edgeFinset.card
      - (H.edgeFinset.card : ℝ) * r ^ (H.edgeFinset.card - 1) *
        ((∫ x, DHr H r (W.degree x) ∂unitμ) - (r - W.edgeDensity))
      = ∑ F ∈ H.edgeFinset.powerset.filter (fun F => 2 ≤ F.card),
          (1 - (centerCount H F : ℝ)) * (r ^ (H.edgeFinset.card - F.card) * subT W r F) := by
    rw [subT_expansion W r H, hsplit, h0, h1, hmain]
    rw [Finset.sum_congr rfl (fun F _ => sub_mul 1 (centerCount H F : ℝ)
      (r ^ (H.edgeFinset.card - F.card) * subT W r F)), Finset.sum_sub_distrib]
    simp only [one_mul]
    ring
  rw [hdiff]
  -- bound each term
  have hnn : (0:ℝ) ≤ (r - W.edgeDensity) ^ 2 + mTwo W r ^ ((1:ℝ) + 1 / (H.edgeFinset.card : ℝ)) :=
    add_nonneg (sq_nonneg _) (Real.rpow_nonneg (mTwo_nonneg W r) _)
  have hterm : ∀ F ∈ H.edgeFinset.powerset.filter (fun F => 2 ≤ F.card),
      |(1 - (centerCount H F : ℝ)) * (r ^ (H.edgeFinset.card - F.card) * subT W r F)|
        ≤ (r - W.edgeDensity) ^ 2 + mTwo W r ^ ((1:ℝ) + 1 / (H.edgeFinset.card : ℝ)) := by
    intro F hF
    rw [Finset.mem_filter, Finset.mem_powerset] at hF
    obtain ⟨hFE, hFcard⟩ := hF
    have hcle := centerCount_le_one H hFcard
    rcases Nat.eq_zero_or_pos (centerCount H F) with hc0 | hc1
    · -- `F` is not a star
      have hnostar : ∀ v : V, ∃ e ∈ F, v ∉ e := by
        intro v
        have hnsub : ¬ (F ⊆ incF H v) := by
          intro hsub
          have hv : v ∈ Finset.univ.filter (fun v => F ⊆ incF H v) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact hsub
          have := Finset.card_pos.mpr ⟨v, hv⟩
          rw [← centerCount] at this
          omega
        obtain ⟨e, heF, hev⟩ := Finset.not_subset.mp hnsub
        refine ⟨e, heF, fun hve => hev ?_⟩
        exact Finset.mem_filter.mpr ⟨hFE heF, hve⟩
      have hpow : |r ^ (H.edgeFinset.card - F.card)| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        exact pow_le_one₀ hr0.le hr1.le
      have habs : |(1 - (centerCount H F : ℝ)) * (r ^ (H.edgeFinset.card - F.card) * subT W r F)|
          ≤ |subT W r F| := by
        rw [hc0]
        simp only [Nat.cast_zero, sub_zero, one_mul, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hpow
      refine le_trans habs ?_
      rcases eq_or_lt_of_le hFcard with h2 | h3
      · -- exactly two edges, necessarily disjoint
        obtain ⟨e₁, e₂, hne, hFeq⟩ := Finset.card_eq_two.mp h2.symm
        have he₁ : e₁ ∈ F := by rw [hFeq]; exact Finset.mem_insert_self _ _
        have he₂ : e₂ ∈ F := by rw [hFeq]; simp
        revert hne hFeq he₁ he₂
        induction e₁ using Sym2.ind with
        | _ a b =>
          induction e₂ using Sym2.ind with
          | _ c d =>
            intro hne hFeq he₁ he₂
            have hab : a ≠ b := by
              have := hFE he₁
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
              exact this.ne
            have hcd : c ≠ d := by
              have := hFE he₂
              rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
              exact this.ne
            -- the two edges are disjoint
            have hdisj : ∀ x : V, x ∈ s(a, b) → x ∉ s(c, d) := by
              intro x hx1
              obtain ⟨e, heF, hex⟩ := hnostar x
              rw [hFeq, Finset.mem_insert, Finset.mem_singleton] at heF
              rcases heF with rfl | rfl
              · exact absurd hx1 hex
              · exact hex
            have hac : a ≠ c := fun h => hdisj a (by simp) (by rw [h]; simp)
            have had : a ≠ d := fun h => hdisj a (by simp) (by rw [h]; simp)
            have hbc : b ≠ c := fun h => hdisj b (by simp) (by rw [h]; simp)
            have hbd : b ≠ d := fun h => hdisj b (by simp) (by rw [h]; simp)
            rw [hFeq, show ({s(a,b), s(c,d)} : Finset (Sym2 V)) = {s(a,b), s(c,d)} from rfl,
              subT_pair_disjoint W r hab hcd hac had hbc hbd]
            have : |(W.edgeDensity - r) ^ 2| = (r - W.edgeDensity) ^ 2 := by
              rw [abs_of_nonneg (sq_nonneg _)]
              ring
            rw [this]
            have := Real.rpow_nonneg (mTwo_nonneg W r) ((1:ℝ) + 1 / (H.edgeFinset.card : ℝ))
            linarith
      · -- at least three edges: the Finner bound
        have h3' : 3 ≤ F.card := h3
        have := abs_subT_le_rpow H W hr0.le hr1.le hFE h3' hnostar hm2
        have hsq : (0:ℝ) ≤ (r - W.edgeDensity) ^ 2 := sq_nonneg _
        linarith
    · -- `F` is a star: the coefficient vanishes
      have : centerCount H F = 1 := by omega
      rw [this]
      simp only [Nat.cast_one, sub_self, zero_mul, abs_zero]
      exact hnn
  calc |∑ F ∈ H.edgeFinset.powerset.filter (fun F => 2 ≤ F.card),
          (1 - (centerCount H F : ℝ)) * (r ^ (H.edgeFinset.card - F.card) * subT W r F)|
      ≤ ∑ F ∈ H.edgeFinset.powerset.filter (fun F => 2 ≤ F.card),
          |(1 - (centerCount H F : ℝ)) * (r ^ (H.edgeFinset.card - F.card) * subT W r F)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ F ∈ H.edgeFinset.powerset.filter (fun F => 2 ≤ F.card),
          ((r - W.edgeDensity) ^ 2 + mTwo W r ^ ((1:ℝ) + 1 / (H.edgeFinset.card : ℝ))) :=
        Finset.sum_le_sum hterm
    _ = ((H.edgeFinset.powerset.filter (fun F => 2 ≤ F.card)).card : ℝ) *
          ((r - W.edgeDensity) ^ 2 + mTwo W r ^ ((1:ℝ) + 1 / (H.edgeFinset.card : ℝ))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 ^ H.edgeFinset.card : ℝ) *
          ((r - W.edgeDensity) ^ 2 + mTwo W r ^ ((1:ℝ) + 1 / (H.edgeFinset.card : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        have hcard : (H.edgeFinset.powerset.filter (fun F => 2 ≤ F.card)).card
            ≤ 2 ^ H.edgeFinset.card := by
          calc (H.edgeFinset.powerset.filter (fun F => 2 ≤ F.card)).card
              ≤ H.edgeFinset.powerset.card := Finset.card_filter_le _ _
            _ = 2 ^ H.edgeFinset.card := Finset.card_powerset _
        exact_mod_cast hcard

end UpperTailPhaseBoundaries
