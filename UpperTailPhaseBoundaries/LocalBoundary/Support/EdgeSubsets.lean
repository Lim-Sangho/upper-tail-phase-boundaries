import UpperTailPhaseBoundaries.LocalBoundary.Support.Resampling

/-!
# The edge-subset expansion of `t(H,W)` around a constant graphon

With `U = W - r`, expanding each factor of `t(H,W) = ∫ ∏_{e ∈ E(H)} W(x_e)` gives

`t(H,W) = ∑_{F ⊆ E(H)} r^{m - |F|} t_F(U)`,  `t_F(U) = ∫ ∏_{e ∈ F} U(x_e)`,

which is `subT_expansion` below.  The individual terms are evaluated for the edge sets that
matter in `lem:first-order-expansion`:

* `subT_empty`, `subT_singleton` — `t_∅ = 1` and `t_{e}(U) = e(W) - r`;
* `subT_star` — a star with `k` edges at `v` gives `∫ (d_W - r)^k`;
* `subT_pair_disjoint` — two disjoint edges give `(e(W) - r)²`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- A graphon evaluated at two coordinates is bounded and measurable. -/
theorem isBddMeas_graphon_pair (W : Graphon) (a b : V) :
    IsBddMeas fun x : V → ℝ => W.toFun (x a) (x b) := by
  have hpair : Measurable fun x : V → ℝ => (x a, x b) := by fun_prop
  exact IsBddMeas.of_mem_Icc (W.measurable_uncurry.comp hpair) fun x => W.mem_Icc _ _

/-- A graphon with the first argument fixed is bounded and measurable. -/
theorem isBddMeas_graphon_right (W : Graphon) (t : ℝ) : IsBddMeas fun y : ℝ => W.toFun t y :=
  IsBddMeas.of_mem_Icc (W.measurable_uncurry.comp measurable_prodMk_left) fun _ => W.mem_Icc _ _

/-- `t_F(U) = ∫ ∏_{e ∈ F} (W(x_e) - r)`: the contribution of the edge set `F` to the expansion
of `t(H,W)` around the constant graphon `r`. -/
noncomputable def subT (W : Graphon) (r : ℝ) (F : Finset (Sym2 V)) : ℝ :=
  ∫ x : V → ℝ, ∏ e ∈ F, (edgeVal W.toFun W.symm' x e - r) ∂(Measure.pi fun _ : V => unitμ)

omit [Fintype V] [DecidableEq V] in
/-- The integrand of `subT` is bounded and measurable. -/
theorem isBddMeas_subT_integrand (W : Graphon) (r : ℝ) (F : Finset (Sym2 V)) :
    IsBddMeas fun x : V → ℝ => ∏ e ∈ F, (edgeVal W.toFun W.symm' x e - r) :=
  IsBddMeas.finset_prod F fun e _ => (isBddMeas_edgeVal (Kernel.ofGraphon W) e).sub
    (IsBddMeas.const r)

omit [DecidableEq V] in
/-- The empty edge set contributes `1`. -/
@[simp] theorem subT_empty (W : Graphon) (r : ℝ) : subT W r (∅ : Finset (Sym2 V)) = 1 := by
  unfold subT
  simp

/-- **The edge-subset expansion** `t(H,W) = ∑_{F ⊆ E(H)} r^{m-|F|} t_F(U)`. -/
theorem subT_expansion (W : Graphon) (r : ℝ) (H : SimpleGraph V) [DecidableRel H.Adj] :
    W.tDensity H
      = ∑ F ∈ H.edgeFinset.powerset, r ^ (H.edgeFinset.card - F.card) * subT W r F := by
  have hpt : ∀ x : V → ℝ, (∏ e ∈ H.edgeFinset, edgeVal W.toFun W.symm' x e)
      = ∑ F ∈ H.edgeFinset.powerset,
        (∏ e ∈ F, (edgeVal W.toFun W.symm' x e - r)) * r ^ (H.edgeFinset.card - F.card) := by
    intro x
    have h := Finset.prod_add (fun e => edgeVal W.toFun W.symm' x e - r) (fun _ => r)
      H.edgeFinset
    simp only [sub_add_cancel] at h
    rw [h]
    refine Finset.sum_congr rfl fun F hF => ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hF)]
  have hfun : (fun x : V → ℝ => ∏ e ∈ H.edgeFinset, edgeVal W.toFun W.symm' x e)
      = fun x : V → ℝ => ∑ F ∈ H.edgeFinset.powerset,
        (∏ e ∈ F, (edgeVal W.toFun W.symm' x e - r)) * r ^ (H.edgeFinset.card - F.card) :=
    funext hpt
  show ∫ x : V → ℝ, (∏ e ∈ H.edgeFinset, edgeVal W.toFun W.symm' x e)
      ∂(Measure.pi fun _ : V => unitμ) = _
  rw [hfun, integral_finsetSum _ (fun F _ =>
    ((isBddMeas_subT_integrand W r F).mul (IsBddMeas.const _)).integrable)]
  refine Finset.sum_congr rfl fun F _ => ?_
  rw [integral_mul_const]
  rw [subT]
  ring

/-- `t_{e}(U) = e(W) - r` for a single edge. -/
theorem subT_singleton (W : Graphon) (r : ℝ) {a b : V} (hab : a ≠ b) :
    subT W r ({s(a, b)} : Finset (Sym2 V)) = W.edgeDensity - r := by
  unfold subT
  simp only [Finset.prod_singleton]
  show ∫ x : V → ℝ, (W.toFun (x a) (x b) - r) ∂(Measure.pi fun _ : V => unitμ) = _
  have hmp := measurePreserving_pair (V := V) hab
  have hmeas : Measurable fun z : ℝ × ℝ => W.toFun z.1 z.2 - r :=
    W.measurable_uncurry.sub measurable_const
  have key : ∫ x : V → ℝ, (W.toFun (x a) (x b) - r) ∂(Measure.pi fun _ : V => unitμ)
      = ∫ z, (W.toFun z.1 z.2 - r) ∂(unitμ.prod unitμ) := by
    rw [← hmp.map_eq, integral_map (by fun_prop) hmeas.aestronglyMeasurable]
  rw [key]
  show (∫ z, (W.toFun z.1 z.2 - r) ∂gμ) = _
  rw [integral_sub W.integrable_self (integrable_const r), integral_const]
  simp
  rfl

/-- **A star with `k` edges at `v`**: `t_L(U) = ∫ (d_W - r)^k`. -/
theorem subT_star (W : Graphon) (r : ℝ) (v : V) (T : Finset V) (hv : v ∉ T) :
    subT W r (T.image fun w => s(v, w)) = ∫ x, (W.degree x - r) ^ T.card ∂unitμ := by
  have hinj : Set.InjOn (fun w => s(v, w)) T := fun a _ b _ h => Sym2.congr_right.mp h
  have hprod : ∀ x : V → ℝ,
      (∏ e ∈ T.image fun w => s(v, w), (edgeVal W.toFun W.symm' x e - r))
        = ∏ w ∈ T, (W.toFun (x v) (x w) - r) := by
    intro x
    rw [Finset.prod_image hinj]
    exact Finset.prod_congr rfl fun w _ => rfl
  unfold subT
  simp_rw [hprod]
  -- resample the coordinate `v`
  have hF : IsBddMeas fun x : V → ℝ => ∏ w ∈ T, (W.toFun (x v) (x w) - r) :=
    IsBddMeas.finset_prod T fun w _ => (isBddMeas_graphon_pair W v w).sub (IsBddMeas.const r)
  rw [← integral_integral_update_pi (ι := V) v hF]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hupd : ∀ ξ : V → ℝ, (∏ w ∈ T, (W.toFun (Function.update ξ v t v)
      (Function.update ξ v t w) - r)) = ∏ w ∈ T, (W.toFun t (ξ w) - r) := by
    intro ξ
    refine Finset.prod_congr rfl fun w hw => ?_
    rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hv hw)]
  simp_rw [hupd]
  rw [integral_prod_coords T (fun y => W.toFun t y - r)]
  congr 1
  rw [integral_sub (isBddMeas_graphon_right W t).integrable (integrable_const r), integral_const]
  simp [Graphon.degree]

/-- **Two disjoint edges**: `t_{e,e'}(U) = (e(W) - r)²`. -/
theorem subT_pair_disjoint (W : Graphon) (r : ℝ) {a b c d : V} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    subT W r ({s(a, b), s(c, d)} : Finset (Sym2 V)) = (W.edgeDensity - r) ^ 2 := by
  have hne : s(a, b) ≠ s(c, d) := by
    rw [Ne, Sym2.eq_iff]
    push Not
    exact ⟨fun h => absurd h hac, fun h => absurd h had⟩
  have hprod : ∀ x : V → ℝ,
      (∏ e ∈ ({s(a, b), s(c, d)} : Finset (Sym2 V)), (edgeVal W.toFun W.symm' x e - r))
        = (W.toFun (x a) (x b) - r) * (W.toFun (x c) (x d) - r) := by
    intro x
    rw [Finset.prod_pair hne]
    rfl
  have hF : IsBddMeas fun x : V → ℝ =>
      (W.toFun (x a) (x b) - r) * (W.toFun (x c) (x d) - r) :=
    ((isBddMeas_graphon_pair W a b).sub (IsBddMeas.const r)).mul
      ((isBddMeas_graphon_pair W c d).sub (IsBddMeas.const r))
  unfold subT
  simp_rw [hprod]
  rw [← integral_integral_update₂_pi (ι := V) c d hF]
  have hupd : ∀ z : ℝ × ℝ, ∀ ξ : V → ℝ,
      (W.toFun (Function.update (Function.update ξ c z.1) d z.2 a)
          (Function.update (Function.update ξ c z.1) d z.2 b) - r)
        * (W.toFun (Function.update (Function.update ξ c z.1) d z.2 c)
          (Function.update (Function.update ξ c z.1) d z.2 d) - r)
      = (W.toFun (ξ a) (ξ b) - r) * (W.toFun z.1 z.2 - r) := by
    intro z ξ
    simp [had, hac, hbd, hbc, hcd]
  simp_rw [hupd]
  have hinner : ∀ z : ℝ × ℝ,
      (∫ ξ : V → ℝ, (W.toFun (ξ a) (ξ b) - r) * (W.toFun z.1 z.2 - r)
        ∂(Measure.pi fun _ : V => unitμ))
        = (W.edgeDensity - r) * (W.toFun z.1 z.2 - r) := by
    intro z
    rw [integral_mul_const]
    congr 1
    have h := subT_singleton W r (V := V) hab
    unfold subT at h
    simp only [Finset.prod_singleton] at h
    exact h
  simp_rw [hinner]
  rw [integral_const_mul]
  have h2 : (∫ z, (W.toFun z.1 z.2 - r) ∂gμ) = W.edgeDensity - r := by
    rw [integral_sub W.integrable_self (integrable_const r), integral_const]
    simp
    rfl
  show (W.edgeDensity - r) * (∫ z, (W.toFun z.1 z.2 - r) ∂gμ) = _
  rw [h2]
  ring

/-! ### The Finner bound for non-star edge sets -/

/-- The kernel `|W - r|`. -/
noncomputable def absDev (W : Graphon) (r : ℝ) : Kernel where
  toFun x y := |W.toFun x y - r|
  symm' x y := by rw [W.symm']
  meas' := (W.meas'.sub measurable_const).abs
  bdd' := ⟨1 + |r|, fun x y => by
    rw [abs_abs]
    calc |W.toFun x y - r| ≤ |W.toFun x y| + |r| := abs_sub _ _
      _ ≤ 1 + |r| := by
          have := W.le_one' x y
          have := W.nonneg' x y
          rw [abs_of_nonneg ‹0 ≤ W.toFun x y›]
          linarith⟩

/-- The value of the kernel `|W - r|`. -/
@[simp] theorem absDev_apply (W : Graphon) (r x y : ℝ) :
    (absDev W r).toFun x y = |W.toFun x y - r| := rfl

/-- The kernel `|W - r|` is nonnegative. -/
theorem absDev_nonneg (W : Graphon) (r : ℝ) (x y : ℝ) : 0 ≤ (absDev W r).toFun x y :=
  abs_nonneg _

/-- `M₂(W,r) = ∫∫ (W - r)²`. -/
noncomputable def mTwo (W : Graphon) (r : ℝ) : ℝ := ∫ z, (W.toFun z.1 z.2 - r) ^ 2 ∂gμ

/-- `M₂(W,r) ≥ 0`. -/
theorem mTwo_nonneg (W : Graphon) (r : ℝ) : 0 ≤ mTwo W r :=
  integral_nonneg fun _ => sq_nonneg _

/-- The second moment of `|W - r|` is `M₂(W,r)`. -/
theorem moment_absDev_two (W : Graphon) (r : ℝ) : (absDev W r).moment 2 = mTwo W r := by
  unfold Kernel.moment mTwo
  refine integral_congr_ae (Filter.Eventually.of_forall fun _z => ?_)
  show |W.toFun _z.1 _z.2 - r| ^ (2:ℝ) = (W.toFun _z.1 _z.2 - r) ^ 2
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs]

/-- For `q ≥ 2` the `q`-th moment of `|W - r|` is at most `M₂(W,r)` (the kernel is `≤ 1`). -/
theorem moment_absDev_le (W : Graphon) {r q : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hq : 2 ≤ q) :
    (absDev W r).moment q ≤ mTwo W r := by
  have hle1 : ∀ z : ℝ × ℝ, |W.toFun z.1 z.2 - r| ≤ 1 := by
    intro z
    rw [abs_le]
    have h0 := W.nonneg' z.1 z.2
    have h1 := W.le_one' z.1 z.2
    constructor <;> linarith
  have hpt : ∀ z : ℝ × ℝ, |W.toFun z.1 z.2 - r| ^ q ≤ (W.toFun z.1 z.2 - r) ^ 2 := by
    intro z
    rcases eq_or_lt_of_le (abs_nonneg (W.toFun z.1 z.2 - r)) with h | h
    · rw [← h, Real.zero_rpow (by linarith)]
      exact sq_nonneg _
    · have := Real.rpow_le_rpow_of_exponent_ge h (hle1 z) hq
      rwa [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast, sq_abs] at this
  have hint1 : Integrable (fun z : ℝ × ℝ => |W.toFun z.1 z.2 - r| ^ q) gμ := by
    have hmeas : Measurable fun z : ℝ × ℝ => |W.toFun z.1 z.2 - r| ^ q :=
      (Real.continuous_rpow_const (by linarith : (0:ℝ) ≤ q)).measurable.comp
        ((W.meas'.sub measurable_const).abs)
    refine integrable_of_abs_le hmeas 1 fun z => ?_
    rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    calc |W.toFun z.1 z.2 - r| ^ q ≤ (W.toFun z.1 z.2 - r) ^ 2 := hpt z
      _ ≤ 1 := by nlinarith [hle1 z, abs_nonneg (W.toFun z.1 z.2 - r), sq_abs (W.toFun z.1 z.2 - r)]
  have hint2 : Integrable (fun z : ℝ × ℝ => (W.toFun z.1 z.2 - r) ^ 2) gμ := by
    refine integrable_of_abs_le ((W.meas'.sub measurable_const).pow_const 2) 1 fun z => ?_
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [hle1 z, abs_nonneg (W.toFun z.1 z.2 - r), sq_abs (W.toFun z.1 z.2 - r)]
  exact integral_mono hint1 hint2 hpt

/-- The moments of `|W - r|` are nonnegative. -/
theorem moment_absDev_nonneg (W : Graphon) (r q : ℝ) : 0 ≤ (absDev W r).moment q :=
  integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) q

/-- `x^{e₁} ≤ x^{e₂}` for `0 ≤ x ≤ 1` and `0 < e₂ ≤ e₁`. -/
theorem rpow_le_rpow_of_exponent_ge' {x e₁ e₂ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (he : 0 < e₂)
    (h : e₂ ≤ e₁) : x ^ e₁ ≤ x ^ e₂ := by
  rcases eq_or_lt_of_le hx0 with h0 | h0
  · rw [← h0, Real.zero_rpow (by linarith), Real.zero_rpow he.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge h0 hx1 h

/-- The degree of `v` counts the edges containing `v`. -/
theorem degree_eq_card_filter (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    G.degree v = (G.edgeFinset.filter fun e => v ∈ e).card := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter]

/-- `|t_F(U)|` is at most the homomorphism density of `|W - r|` into the graph with edge set
`F`. -/
theorem abs_subT_le_tDensity (W : Graphon) (r : ℝ) (G : SimpleGraph V) [DecidableRel G.Adj]
    {F : Finset (Sym2 V)} (hFG : G.edgeFinset = F) :
    |subT W r F| ≤ (absDev W r).tDensity G := by
  have hEq : ∀ x : V → ℝ, |∏ e ∈ F, (edgeVal W.toFun W.symm' x e - r)|
      = ∏ e ∈ G.edgeFinset, edgeVal (absDev W r).toFun (absDev W r).symm' x e := by
    intro x
    rw [hFG, Finset.abs_prod]
    refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b => rfl
  unfold subT Kernel.tDensity
  refine le_trans (abs_integral_le_integral_abs) (le_of_eq ?_)
  exact integral_congr_ae (Filter.Eventually.of_forall hEq)

/-- **The Finner bound for a non-star edge set.**  If `F ⊆ E(H)` has at least three edges and no
vertex of `H` lies in all of them, then `|t_F(U)| ≤ M₂^{1 + 1/m}`. -/
theorem abs_subT_le_rpow (H : SimpleGraph V) [DecidableRel H.Adj] (W : Graphon) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {F : Finset (Sym2 V)} (hF : F ⊆ H.edgeFinset)
    (h3 : 3 ≤ F.card) (hnostar : ∀ v : V, ∃ e ∈ F, v ∉ e) (hm2 : mTwo W r ≤ 1) :
    |subT W r F| ≤ mTwo W r ^ ((1:ℝ) + 1 / (H.edgeFinset.card : ℝ)) := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph V, G = SimpleGraph.fromEdgeSet (↑F : Set (Sym2 V)) :=
    ⟨_, rfl⟩
  have hFG : G.edgeFinset = F := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, hG, SimpleGraph.edgeSet_fromEdgeSet]
    simp only [Set.mem_sdiff, Finset.mem_coe]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      have he : e ∈ H.edgeFinset := hF h
      rw [SimpleGraph.mem_edgeFinset] at he
      exact H.not_isDiag_of_mem_edgeSet he
  -- basic facts about the degrees of `G`
  have hcardF : F.card ≤ H.edgeFinset.card := Finset.card_le_card hF
  have hΔ1 : 1 ≤ G.maxDegree := by
    obtain ⟨e, heF⟩ : F.Nonempty := Finset.card_pos.mp (by omega)
    revert heF
    induction e using Sym2.ind with
    | _ a b =>
      intro heF
      have hadj : G.Adj a b := by
        rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, hFG]
        exact heF
      have h1 : 1 ≤ G.degree a := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨b, by rwa [SimpleGraph.mem_neighborFinset]⟩
      exact le_trans h1 (G.degree_le_maxDegree a)
  have hΔlt : G.maxDegree < F.card := by
    have hle : ∀ v, G.degree v ≤ F.card - 1 := by
      intro v
      obtain ⟨e₀, he₀F, he₀v⟩ := hnostar v
      have hsub : (G.edgeFinset.filter fun e => v ∈ e) ⊆ F.erase e₀ := by
        intro e he
        rw [Finset.mem_filter, hFG] at he
        refine Finset.mem_erase.mpr ⟨fun h => he₀v ?_, he.1⟩
        rw [← h]; exact he.2
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem he₀F] at hcard
      rw [degree_eq_card_filter]
      exact hcard
    have hmax := SimpleGraph.maxDegree_le_of_forall_degree_le G (F.card - 1) hle
    omega
  have hfinner := finner_max_degree_bound G hΔ1 (absDev W r) (absDev_nonneg W r)
  rw [hFG] at hfinner
  have hbase := abs_subT_le_tDensity W r G hFG
  -- `M₂ ≥ 0`
  have hm2nn := mTwo_nonneg W r
  have hmR : (0:ℝ) < H.edgeFinset.card := by
    have : 0 < H.edgeFinset.card := by omega
    exact_mod_cast this
  rcases Nat.lt_or_ge G.maxDegree 2 with hΔ2 | hΔ2
  · -- `Δ = 1`: use the first moment and Cauchy–Schwarz
    have hΔeq : G.maxDegree = 1 := by omega
    rw [hΔeq] at hfinner
    have hmono := moment_rpow_mono (absDev W r) (absDev_nonneg W r) (b := 1) (c := 2)
      one_pos one_lt_two
    rw [div_one, Real.rpow_one, moment_absDev_two] at hmono
    have hm1nn := moment_absDev_nonneg W r 1
    have hstep1 : (absDev W r).moment 1 ^ ((F.card : ℝ) / (1:ℕ))
        ≤ (mTwo W r ^ ((1:ℝ)/2)) ^ ((F.card : ℝ)) := by
      rw [Nat.cast_one, div_one]
      exact Real.rpow_le_rpow hm1nn hmono (by positivity)
    have hstep2 : (mTwo W r ^ ((1:ℝ)/2)) ^ ((F.card : ℝ)) = mTwo W r ^ ((F.card : ℝ) / 2) := by
      rw [← Real.rpow_mul hm2nn]
      ring_nf
    have hexp : (1:ℝ) + 1 / (H.edgeFinset.card : ℝ) ≤ (F.card : ℝ) / 2 := by
      have h3R : (3:ℝ) ≤ (F.card : ℝ) := by exact_mod_cast h3
      have hmge : (3:ℝ) ≤ (H.edgeFinset.card : ℝ) := le_trans h3R (by exact_mod_cast hcardF)
      have h1 : 1 / (H.edgeFinset.card : ℝ) ≤ 1 / 3 := by
        apply one_div_le_one_div_of_le <;> linarith
      linarith
    have hstep3 : mTwo W r ^ ((F.card : ℝ) / 2)
        ≤ mTwo W r ^ ((1:ℝ) + 1 / (H.edgeFinset.card : ℝ)) :=
      rpow_le_rpow_of_exponent_ge' hm2nn hm2 (by positivity) hexp
    rw [hstep2] at hstep1
    linarith [hbase, hfinner, hstep1, hstep3]
  · -- `Δ ≥ 2`: use the `Δ`-th moment
    have hΔposR : (0:ℝ) < G.maxDegree := by exact_mod_cast hΔ1
    have hmom : (absDev W r).moment G.maxDegree ≤ mTwo W r :=
      moment_absDev_le W hr0 hr1 (by exact_mod_cast hΔ2)
    have hstep1 : (absDev W r).moment G.maxDegree ^ ((F.card : ℝ) / G.maxDegree)
        ≤ mTwo W r ^ ((F.card : ℝ) / G.maxDegree) :=
      Real.rpow_le_rpow (moment_absDev_nonneg W r _) hmom (by positivity)
    have hexp : (1:ℝ) + 1 / (H.edgeFinset.card : ℝ) ≤ (F.card : ℝ) / G.maxDegree := by
      have h1 : (G.maxDegree : ℝ) + 1 ≤ (F.card : ℝ) := by exact_mod_cast hΔlt
      have h2 : (G.maxDegree : ℝ) ≤ (H.edgeFinset.card : ℝ) := by
        have : G.maxDegree ≤ H.edgeFinset.card := by omega
        exact_mod_cast this
      calc (1:ℝ) + 1 / (H.edgeFinset.card : ℝ) ≤ 1 + 1 / (G.maxDegree : ℝ) := by
            gcongr
        _ = ((G.maxDegree : ℝ) + 1) / G.maxDegree := by field_simp
        _ ≤ (F.card : ℝ) / G.maxDegree := by gcongr
    have hstep2 : mTwo W r ^ ((F.card : ℝ) / G.maxDegree)
        ≤ mTwo W r ^ ((1:ℝ) + 1 / (H.edgeFinset.card : ℝ)) :=
      rpow_le_rpow_of_exponent_ge' hm2nn hm2 (by positivity) hexp
    linarith [hbase, hfinner, hstep1, hstep2]

/-- **Pinsker's inequality, integrated**: `2 M₂(W,r) ≤ I_r(W)`. -/
theorem two_mTwo_le_Ip (W : Graphon) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * mTwo W r ≤ W.Ip r := by
  have hle1 : ∀ z : ℝ × ℝ, |W.toFun z.1 z.2 - r| ≤ 1 := by
    intro z
    rw [abs_le]
    have h0 := W.nonneg' z.1 z.2
    have h1 := W.le_one' z.1 z.2
    constructor <;> linarith [hr0, hr1]
  have hint1 : Integrable (fun z : ℝ × ℝ => 2 * (W.toFun z.1 z.2 - r) ^ 2) gμ := by
    refine integrable_of_abs_le (((W.meas'.sub measurable_const).pow_const 2).const_mul 2) 2
      fun z => ?_
    rw [abs_of_nonneg (by positivity)]
    nlinarith [hle1 z, abs_nonneg (W.toFun z.1 z.2 - r), sq_abs (W.toFun z.1 z.2 - r)]
  have hint2 : Integrable (fun z : ℝ × ℝ => Jp r (W.toFun z.1 z.2)) gμ :=
    W.integrable_comp (measurable_Jp r) (continuousOn_Jp_Icc hr0 hr1)
  have h := integral_mono hint1 hint2
    (fun z => two_sq_le_Jp hr0 hr1 (W.nonneg' _ _) (W.le_one' _ _))
  rwa [integral_const_mul] at h

end UpperTailPhaseBoundaries
