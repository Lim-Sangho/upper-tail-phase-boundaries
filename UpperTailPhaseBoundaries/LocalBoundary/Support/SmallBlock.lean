import UpperTailPhaseBoundaries.LocalBoundary.Support.AnalyticTaylor
import UpperTailPhaseBoundaries.LocalBoundary.Support.Scalar

/-!
# The small-block graphon `W^{(u)}_{ε,s}` as a polynomial in `(ε,s)`

The homomorphism density of the two-block graphon of `eq:small-block-graphon` is a polynomial in
the block size `ε` and the within-block density `s`:

`sbPoly H u ε s = ∑_{τ : V(H) → Bool} (∏_{ab ∈ E(H)} B(τa,τb)) ∏_v (ε if τ v else 1-ε)`,

with `B(i,j) = u` if `i ≠ j` and `s` otherwise.  This file proves

* `tDensity_smallBlockGraphon`, `edgeDensity_smallBlockGraphon`, `Ip_smallBlockGraphon` — the
  values of `t(H,·)`, `e(·)` and `I_r(·)` on `W^{(u)}_{ε,s}`;
* `sbPoly_zero` — `F(0,s) = s^m`;
* `analyticAt_sbPoly` — `F` is (jointly) analytic;
* `hasDerivAt_sbPoly_fst` — `∂_ε F(0,r) = ∑_v u^{d_v} r^{m-d_v} - N r^m`;
* `DHr_eq_sbCoeff` — the identity `D_{H,r}(u) = (1/(mr^{m-1}))∑_v (u^{d_v}r^{m-d_v} - r^m)
  - 2(u-r)` of the proof of `lem:small-block-expansion`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge factor `∏_{ab ∈ E(H)} B(τa,τb)` of a block labelling `τ`, with within-block value
`s` and cross-block value `u`. -/
noncomputable def sbEdge (H : SimpleGraph V) [DecidableRel H.Adj] (s u : ℝ) (τ : V → Bool) : ℝ :=
  ∏ e ∈ H.edgeFinset, Sym2.lift ⟨fun a b => blockVal s u s (τ a) (τ b),
    fun a b => blockVal_symm s u s (τ a) (τ b)⟩ e

/-- The block-measure factor `∏_v (ε if τ v else 1-ε)` of a block labelling `τ`. -/
noncomputable def sbWeight (ε : ℝ) (τ : V → Bool) : ℝ := ∏ v, if τ v then ε else 1 - ε

/-- `t(H, W^{(u)}_{ε,s})` as a polynomial in `(ε,s)`. -/
noncomputable def sbPoly (H : SimpleGraph V) [DecidableRel H.Adj] (u ε s : ℝ) : ℝ :=
  ∑ τ : V → Bool, sbEdge H s u τ * sbWeight ε τ

/-- The labelling that marks exactly the vertex `v`. -/
def sbSingle (v : V) : V → Bool := fun w => decide (w = v)

/-- The number of vertices marked by `τ`. -/
def trueCard (τ : V → Bool) : ℕ := (Finset.univ.filter fun v => τ v = true).card

/-! ### The three functionals of the small-block graphon -/

/-- `t(H, W^{(u)}_{ε,s}) = F(ε,s)` for `ε, s, u ∈ [0,1]`. -/
theorem tDensity_smallBlockGraphon (H : SimpleGraph V) [DecidableRel H.Adj] {ε s u : ℝ}
    (hε : ε ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (smallBlockGraphon ε s u).tDensity H = sbPoly H u ε s := by
  rw [smallBlockGraphon, bipodalGraphon_tDensity_sum]
  refine Finset.sum_congr rfl fun τ _ => ?_
  congr 1
  · refine Finset.prod_congr rfl fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      show blockVal (clamp01 s) (clamp01 u) (clamp01 s) (τ a) (τ b)
        = blockVal s u s (τ a) (τ b)
      rw [clamp01_of_mem hs, clamp01_of_mem hu]
  · show (∏ v, blockMeasure (Set.Icc 0 ε) (τ v)) = sbWeight ε τ
    refine Finset.prod_congr rfl fun v _ => ?_
    cases hτ : τ v
    · show (unitμ (Set.Icc 0 ε)ᶜ).toReal = _
      rw [prob_compl_eq_one_sub measurableSet_Icc,
        ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one,
        show (unitμ (Set.Icc 0 ε)).toReal = ε from unitμ_Icc_toReal hε.1 hε.2]
      simp
    · show (unitμ (Set.Icc 0 ε)).toReal = _
      rw [unitμ_Icc_toReal hε.1 hε.2]
      simp

/-- `e(W^{(u)}_{ε,s}) = sε² + 2uε(1-ε) + s(1-ε)²`. -/
theorem edgeDensity_smallBlockGraphon {ε s u : ℝ} (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (smallBlockGraphon ε s u).edgeDensity
      = s * ε ^ 2 + u * (2 * ε * (1 - ε)) + s * (1 - ε) ^ 2 := by
  rw [smallBlockGraphon, bipodalGraphon_edgeDensity, unitμ_Icc_toReal hε.1 hε.2,
    clamp01_of_mem hs, clamp01_of_mem hu]

/-- `I_r(W^{(u)}_{ε,s}) = J_r(s)ε² + 2J_r(u)ε(1-ε) + J_r(s)(1-ε)²`. -/
theorem Ip_smallBlockGraphon {ε s u r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hε : ε ∈ Set.Icc (0:ℝ) 1) (hs : s ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (smallBlockGraphon ε s u).Ip r
      = Jp r s * ε ^ 2 + Jp r u * (2 * ε * (1 - ε)) + Jp r s * (1 - ε) ^ 2 := by
  have hJs : Jp r s = -shannonH s - s * Real.log r - (1 - s) * Real.log (1 - r) := by
    rw [Jp_eq_entIntegrand hr0 hr1 hs.1 hs.2, entIntegrand_eq_neg_shannonH]
  have hJu : Jp r u = -shannonH u - u * Real.log r - (1 - u) * Real.log (1 - r) := by
    rw [Jp_eq_entIntegrand hr0 hr1 hu.1 hu.2, entIntegrand_eq_neg_shannonH]
  rw [Graphon.Ip_eq_entropy _ hr0 hr1, edgeDensity_smallBlockGraphon hε hs hu, smallBlockGraphon,
    bipodalGraphon_entropy, unitμ_Icc_toReal hε.1 hε.2, clamp01_of_mem hs, clamp01_of_mem hu,
    Real.log_div (by linarith) (by linarith), hJs, hJu]
  ring

/-! ### The polynomial `F` -/

omit [DecidableEq V] in
/-- `∏_v (0 if τ v else 1) = 1` exactly for the all-`false` labelling. -/
theorem sbWeight_zero (τ : V → Bool) :
    sbWeight 0 τ = if τ = (fun _ => false) then 1 else 0 := by
  unfold sbWeight
  by_cases h : τ = fun _ => false
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨v, hv⟩ : ∃ v, τ v = true := by
      by_contra hcon
      push Not at hcon
      exact h (funext fun v => Bool.eq_false_iff.mpr (hcon v))
    exact Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])

omit [DecidableEq V] in
/-- For the all-`false` labelling every edge is within the block: the edge factor is `s^m`. -/
theorem sbEdge_const_false (H : SimpleGraph V) [DecidableRel H.Adj] (s u : ℝ) :
    sbEdge H s u (fun _ => false) = s ^ H.edgeFinset.card := by
  unfold sbEdge
  rw [← Finset.prod_const]
  refine Finset.prod_congr rfl fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b => rfl

/-- `F(0,s) = s^m`. -/
theorem sbPoly_zero (H : SimpleGraph V) [DecidableRel H.Adj] (u s : ℝ) :
    sbPoly H u 0 s = s ^ H.edgeFinset.card := by
  unfold sbPoly
  rw [Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)]
  · rw [sbWeight_zero, if_pos rfl, mul_one, sbEdge_const_false]
  · intro τ _ hτ
    rw [sbWeight_zero, if_neg hτ, mul_zero]

/-- `F` is jointly analytic in `(ε,s)`. -/
theorem analyticAt_sbPoly (H : SimpleGraph V) [DecidableRel H.Adj] (u : ℝ) (w₀ : ℝ × ℝ) :
    AnalyticAt ℝ (fun w : ℝ × ℝ => sbPoly H u w.1 w.2) w₀ := by
  unfold sbPoly sbEdge sbWeight
  refine Finset.analyticAt_fun_sum _ fun τ _ => ?_
  refine AnalyticAt.mul ?_ ?_
  · refine Finset.analyticAt_fun_prod _ fun e _ => ?_
    induction e using Sym2.ind with
    | _ a b =>
      show AnalyticAt ℝ (fun w : ℝ × ℝ => blockVal w.2 u w.2 (τ a) (τ b)) w₀
      cases τ a <;> cases τ b <;>
        simp only [blockVal, if_true, if_false, Bool.false_eq_true] <;>
        first
          | exact analyticAt_const
          | exact analyticAt_snd
  · refine Finset.analyticAt_fun_prod _ fun v _ => ?_
    cases hv : τ v
    · show AnalyticAt ℝ (fun w : ℝ × ℝ => 1 - w.1) w₀
      exact AnalyticAt.sub analyticAt_const analyticAt_fst
    · show AnalyticAt ℝ (fun w : ℝ × ℝ => w.1) w₀
      exact analyticAt_fst

/-! ### The derivative of `F` in `ε` at `(0,r)` -/

omit [DecidableEq V] in
/-- `∏_v (ε if τ v else 1-ε) = ε^k (1-ε)^{N-k}` with `k` the number of marked vertices. -/
theorem sbWeight_eq (ε : ℝ) (τ : V → Bool) :
    sbWeight ε τ = ε ^ trueCard τ * (1 - ε) ^ (Fintype.card V - trueCard τ) := by
  unfold sbWeight trueCard
  rw [show (fun v => if τ v then ε else 1 - ε) = fun v => if τ v = true then ε else 1 - ε from
      rfl]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := fun v => τ v = true)
  rw [Finset.card_univ] at h
  omega

omit [DecidableEq V] in
/-- The labellings with no marked vertex. -/
theorem trueCard_eq_zero_iff (τ : V → Bool) : trueCard τ = 0 ↔ τ = fun _ => false := by
  unfold trueCard
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    exact funext fun v => Bool.eq_false_iff.mpr (h (Finset.mem_univ v))
  · rintro rfl v -
    simp

/-- The labelling marking `v` marks exactly one vertex. -/
@[simp] theorem trueCard_sbSingle (v : V) : trueCard (sbSingle v) = 1 := by
  unfold trueCard sbSingle
  rw [show (Finset.univ.filter fun w => (decide (w = v)) = true) = {v} by
    ext w; simp]
  simp

omit [Fintype V] in
/-- Distinct vertices give distinct single-vertex labellings. -/
theorem sbSingle_injective : Function.Injective (sbSingle : V → V → Bool) := by
  intro v w h
  have hv : decide (v = v) = decide (v = w) := congrFun h v
  by_contra hne
  rw [decide_eq_false hne, decide_eq_true rfl] at hv
  exact Bool.noConfusion hv

/-- The labellings with exactly one marked vertex. -/
theorem trueCard_eq_one_iff (τ : V → Bool) : trueCard τ = 1 ↔ ∃ v, τ = sbSingle v := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h
    refine ⟨v, funext fun w => ?_⟩
    have hw : w ∈ (Finset.univ.filter fun v => τ v = true) ↔ w ∈ ({v} : Finset V) := by rw [hv]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hw
    unfold sbSingle
    rcases hb : τ w with _ | _
    · refine (decide_eq_false ?_).symm
      intro hwv
      have hwt : τ w = true := hw.mpr hwv
      rw [hb] at hwt
      exact Bool.noConfusion hwt
    · exact (decide_eq_true (hw.mp hb)).symm
  · rintro ⟨v, rfl⟩
    exact trueCard_sbSingle v

/-- The derivative of `ε ↦ ε^k (1-ε)^n` at `ε = 0`. -/
private theorem hasDerivAt_pow_mul_pow (k n : ℕ) :
    HasDerivAt (fun ε : ℝ => ε ^ k * (1 - ε) ^ n)
      ((k : ℝ) * (0:ℝ) ^ (k - 1) * (1 - 0) ^ n
        + (0:ℝ) ^ k * ((n:ℝ) * (1 - 0) ^ (n - 1) * (-1))) 0 := by
  have h1 : HasDerivAt (fun ε : ℝ => ε ^ k) ((k:ℝ) * (0:ℝ) ^ (k - 1)) 0 := by
    simpa using hasDerivAt_pow k (0:ℝ)
  have hsub : HasDerivAt (fun ε : ℝ => 1 - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_sub 1
  exact h1.mul (hsub.pow n)

/-- The derivative in `ε` at `ε = 0` of the block-measure factor of a labelling: `-N` for the
all-`false` labelling, `1` for a single marked vertex, and `0` otherwise. -/
noncomputable def sbWeightDeriv (τ : V → Bool) : ℝ :=
  if τ = (fun _ => false) then -(Fintype.card V : ℝ) else if ∃ v, τ = sbSingle v then 1 else 0

/-- The block-measure factor has derivative `sbWeightDeriv τ` at `ε = 0`. -/
theorem hasDerivAt_sbWeight (τ : V → Bool) :
    HasDerivAt (fun ε => sbWeight ε τ) (sbWeightDeriv τ) 0 := by
  have hfun : (fun ε => sbWeight ε τ)
      = fun ε : ℝ => ε ^ trueCard τ * (1 - ε) ^ (Fintype.card V - trueCard τ) :=
    funext fun ε => sbWeight_eq ε τ
  rw [hfun]
  have h := hasDerivAt_pow_mul_pow (trueCard τ) (Fintype.card V - trueCard τ)
  refine h.congr_deriv ?_
  rcases Nat.lt_or_ge (trueCard τ) 2 with hk | hk
  · interval_cases hkv : trueCard τ
    · have hτ : τ = fun _ => false := (trueCard_eq_zero_iff τ).mp hkv
      rw [sbWeightDeriv, if_pos hτ]
      simp
    · obtain ⟨v, hv⟩ := (trueCard_eq_one_iff τ).mp hkv
      have hnf : τ ≠ fun _ => false := by
        rw [hv]
        intro h
        have := congrFun h v
        simp [sbSingle] at this
      rw [sbWeightDeriv, if_neg hnf, if_pos ⟨v, hv⟩]
      simp
  · have hnf : τ ≠ fun _ => false := by
      intro h
      rw [(trueCard_eq_zero_iff τ).mpr h] at hk
      omega
    have hns : ¬ ∃ v, τ = sbSingle v := by
      rintro ⟨v, rfl⟩
      rw [trueCard_sbSingle] at hk
      omega
    rw [sbWeightDeriv, if_neg hnf, if_neg hns]
    have h1 : (0:ℝ) ^ (trueCard τ - 1) = 0 := zero_pow (by omega)
    have h2 : (0:ℝ) ^ trueCard τ = 0 := zero_pow (by omega)
    rw [h1, h2]
    ring

/-- For a single marked vertex `v`, the edges at `v` cross the blocks and all others do not. -/
theorem sbEdge_sbSingle (H : SimpleGraph V) [DecidableRel H.Adj] (s u : ℝ) (v : V) :
    sbEdge H s u (sbSingle v) = u ^ H.degree v * s ^ (H.edgeFinset.card - H.degree v) := by
  have hfac : ∀ e ∈ H.edgeFinset,
      Sym2.lift ⟨fun a b => blockVal s u s (sbSingle v a) (sbSingle v b),
        fun a b => blockVal_symm s u s (sbSingle v a) (sbSingle v b)⟩ e
        = if v ∈ e then u else s := by
    refine Sym2.ind (fun a b he => ?_)
    have hadj : H.Adj a b := by rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    have hab : a ≠ b := hadj.ne
    show blockVal s u s (sbSingle v a) (sbSingle v b) = _
    unfold sbSingle blockVal
    by_cases hav : a = v <;> by_cases hbv : b = v <;>
      simp_all [Sym2.mem_iff, eq_comm]
  have hdeg : (H.edgeFinset.filter fun e => v ∈ e).card = H.degree v := by
    rw [← SimpleGraph.card_incidenceFinset_eq_degree]
    congr 1
    ext e
    simp only [Finset.mem_filter, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
      SimpleGraph.mem_edgeFinset, Set.mem_ofPred_eq]
  unfold sbEdge
  rw [Finset.prod_congr rfl hfac, Finset.prod_ite, Finset.prod_const, Finset.prod_const, hdeg]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := H.edgeFinset) (p := fun e => v ∈ e)
  omega

/-- **`∂_ε F(0,r) = ∑_v u^{d_v} r^{m-d_v} - N r^m`.** -/
theorem hasDerivAt_sbPoly_fst (H : SimpleGraph V) [DecidableRel H.Adj] (u r : ℝ) :
    HasDerivAt (fun ε => sbPoly H u ε r)
      ((∑ v, u ^ H.degree v * r ^ (H.edgeFinset.card - H.degree v))
        - Fintype.card V * r ^ H.edgeFinset.card) 0 := by
  have hterm : ∀ τ ∈ (Finset.univ : Finset (V → Bool)),
      HasDerivAt (fun ε => sbEdge H r u τ * sbWeight ε τ)
        (sbEdge H r u τ * sbWeightDeriv τ) 0 :=
    fun τ _ => (hasDerivAt_sbWeight τ).const_mul _
  have hsum : HasDerivAt (fun ε => sbPoly H u ε r)
      (∑ τ : V → Bool, sbEdge H r u τ * sbWeightDeriv τ) 0 :=
    HasDerivAt.fun_sum hterm
  refine hsum.congr_deriv ?_
  -- only the all-`false` labelling and the single-vertex labellings contribute
  classical
  obtain ⟨S, hS⟩ : ∃ S : Finset (V → Bool),
      S = insert (fun _ => false) (Finset.image sbSingle Finset.univ) := ⟨_, rfl⟩
  have hzero : ∀ τ ∈ (Finset.univ : Finset (V → Bool)), τ ∉ S →
      sbEdge H r u τ * sbWeightDeriv τ = 0 := by
    intro τ _ hτ
    rw [hS, Finset.mem_insert] at hτ
    push Not at hτ
    obtain ⟨h1, h2⟩ := hτ
    rw [sbWeightDeriv, if_neg h1, if_neg ?_, mul_zero]
    rintro ⟨v, rfl⟩
    exact h2 (Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩)
  rw [← Finset.sum_subset (Finset.subset_univ S) hzero, hS]
  have hnotmem : (fun _ => false) ∉ Finset.image (sbSingle : V → V → Bool) Finset.univ := by
    rw [Finset.mem_image]
    rintro ⟨v, -, hv⟩
    have := congrFun hv v
    simp [sbSingle] at this
  rw [Finset.sum_insert hnotmem, Finset.sum_image (fun a _ b _ h => sbSingle_injective h)]
  have hfalse : sbEdge H r u (fun _ : V => false) * sbWeightDeriv (fun _ : V => false)
      = -(Fintype.card V * r ^ H.edgeFinset.card) := by
    rw [sbEdge_const_false, sbWeightDeriv, if_pos rfl]
    ring
  have hsingle : ∀ v : V, sbEdge H r u (sbSingle v) * sbWeightDeriv (sbSingle v)
      = u ^ H.degree v * r ^ (H.edgeFinset.card - H.degree v) := by
    intro v
    have hnf : sbSingle v ≠ fun _ => false := by
      intro h
      have := congrFun h v
      simp [sbSingle] at this
    rw [sbEdge_sbSingle, sbWeightDeriv, if_neg hnf, if_pos ⟨v, rfl⟩, mul_one]
  rw [hfalse, Finset.sum_congr rfl (fun v _ => hsingle v)]
  ring

/-! ### The coefficient identity for `D_{H,r}` -/

/-- The degree of a vertex is at most the number of edges. -/
theorem degree_le_card_edgeFinset (H : SimpleGraph V) [DecidableRel H.Adj] (v : V) :
    H.degree v ≤ H.edgeFinset.card := by
  rw [← SimpleGraph.card_incidenceFinset_eq_degree, H.incidenceFinset_eq_filter]
  exact Finset.card_filter_le _ _

/-- **`D_{H,r}(u) = (∑_v u^{d_v} r^{m-d_v} - N r^m)/(m r^{m-1}) - 2(u-r)`**, the identity
used in the proof of `lem:small-block-expansion`. -/
theorem DHr_eq_sbCoeff (H : SimpleGraph V) [DecidableRel H.Adj] (hm : 1 ≤ H.edgeFinset.card)
    {r : ℝ} (hr0 : 0 < r) (u : ℝ) :
    DHr H r u
      = ((∑ v, u ^ H.degree v * r ^ (H.edgeFinset.card - H.degree v))
          - Fintype.card V * r ^ H.edgeFinset.card)
          / ((H.edgeFinset.card : ℝ) * r ^ (H.edgeFinset.card - 1)) - 2 * (u - r) := by
  have hrne : r ≠ 0 := hr0.ne'
  have hmR : (0:ℝ) < H.edgeFinset.card := by exact_mod_cast hm
  have hpowpos : (0:ℝ) < r ^ (H.edgeFinset.card - 1) := by positivity
  -- each summand of the numerator
  have hnum : ∀ v : V, u ^ H.degree v * r ^ (H.edgeFinset.card - H.degree v)
      = r ^ (H.edgeFinset.card - 1) * (r ^ (1 - (H.degree v : ℤ)) * u ^ H.degree v) := by
    intro v
    have hd := degree_le_card_edgeFinset H v
    have key : r ^ (H.edgeFinset.card - 1 : ℕ) * r ^ (1 - (H.degree v : ℤ))
        = r ^ (H.edgeFinset.card - H.degree v : ℕ) := by
      rw [← zpow_natCast r (H.edgeFinset.card - 1), ← zpow_add₀ hrne,
        ← zpow_natCast r (H.edgeFinset.card - H.degree v)]
      congr 1
      rw [Nat.cast_sub hd, Nat.cast_sub hm]
      ring
    rw [← key]
    ring
  -- each summand of `D_{H,r}`
  have hterm : ∀ v : V, r ^ (1 - (H.degree v : ℤ)) * tangentRemainder (H.degree v) u r
      = r ^ (1 - (H.degree v : ℤ)) * u ^ H.degree v - r - (H.degree v : ℝ) * (u - r) := by
    intro v
    unfold tangentRemainder
    rcases Nat.eq_zero_or_pos (H.degree v) with h0 | h0
    · rw [h0]; simp
    · obtain ⟨k, hk⟩ : ∃ k, H.degree v = k + 1 := ⟨H.degree v - 1, by omega⟩
      have e1 : r ^ (1 - ((k + 1 : ℕ) : ℤ)) * r ^ (k + 1 : ℕ) = r := by
        rw [← zpow_natCast r (k + 1), ← zpow_add₀ hrne]
        push_cast
        rw [show (1 : ℤ) - ((k:ℤ) + 1) + ((k:ℤ) + 1) = 1 by ring, zpow_one]
      have e2 : r ^ (1 - ((k + 1 : ℕ) : ℤ)) * r ^ ((k + 1) - 1 : ℕ) = 1 := by
        simp only [Nat.add_sub_cancel]
        rw [← zpow_natCast r k, ← zpow_add₀ hrne]
        push_cast
        rw [show (1 : ℤ) - ((k:ℤ) + 1) + (k:ℤ) = 0 by ring, zpow_zero]
      rw [hk]
      have hexp : r ^ (1 - ((k + 1 : ℕ) : ℤ)) *
            (u ^ (k + 1) - r ^ (k + 1) - ((k + 1 : ℕ) : ℝ) * r ^ ((k + 1) - 1) * (u - r))
          = r ^ (1 - ((k + 1 : ℕ) : ℤ)) * u ^ (k + 1)
            - r ^ (1 - ((k + 1 : ℕ) : ℤ)) * r ^ (k + 1)
            - ((k + 1 : ℕ) : ℝ) * (r ^ (1 - ((k + 1 : ℕ) : ℤ)) * r ^ ((k + 1) - 1)) * (u - r) := by
        ring
      rw [hexp, e1, e2]
      ring
  -- the handshake identity
  have hhand : ∑ v, (H.degree v : ℝ) = 2 * H.edgeFinset.card := by
    have h := H.sum_degrees_eq_twice_card_edges
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) h
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ v, r ^ (1 - (H.degree v : ℤ)) * u ^ H.degree v := ⟨_, rfl⟩
  -- the left-hand side
  have hLHS : DHr H r u
      = (1 / (H.edgeFinset.card : ℝ))
        * (T - Fintype.card V * r - 2 * H.edgeFinset.card * (u - r)) := by
    unfold DHr
    rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, ← Finset.sum_mul, hhand, Finset.card_univ, ← hT]
    ring
  -- the right-hand side
  have hpow : r ^ H.edgeFinset.card = r ^ (H.edgeFinset.card - 1) * r := by
    rw [← pow_succ]
    congr 1
    omega
  have hRHS : (∑ v, u ^ H.degree v * r ^ (H.edgeFinset.card - H.degree v))
      - Fintype.card V * r ^ H.edgeFinset.card
      = r ^ (H.edgeFinset.card - 1) * (T - Fintype.card V * r) := by
    rw [Finset.sum_congr rfl (fun v _ => hnum v), ← Finset.mul_sum, ← hT, hpow]
    ring
  rw [hLHS, hRHS]
  field_simp

/-- The derivative at `ε = 0` of the edge density `ε ↦ e(W^{(u)}_{ε,s(ε)})`. -/
theorem hasDerivAt_edgeCurve {s : ℝ → ℝ} {S r u : ℝ} (hs : HasDerivAt s S 0) (hs0 : s 0 = r) :
    HasDerivAt (fun ε => s ε * ε ^ 2 + u * (2 * ε * (1 - ε)) + s ε * (1 - ε) ^ 2)
      (S + 2 * (u - r)) 0 := by
  have hsub : HasDerivAt (fun ε : ℝ => 1 - ε) (-1) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_sub 1
  have h1 : HasDerivAt (fun ε : ℝ => s ε * ε ^ 2) (S * 0 ^ 2 + s 0 * (2 * (0:ℝ) ^ 1)) 0 :=
    hs.mul (hasDerivAt_pow 2 0)
  have h2 : HasDerivAt (fun ε : ℝ => s ε * (1 - ε) ^ 2)
      (S * (1 - 0) ^ 2 + s 0 * (2 * (1 - (0:ℝ)) ^ 1 * (-1))) 0 := hs.mul (hsub.pow 2)
  have h3 : HasDerivAt (fun ε : ℝ => u * (2 * ε * (1 - ε)))
      (u * (2 * 1 * (1 - 0) + 2 * 0 * (-1))) 0 :=
    (((hasDerivAt_id (0:ℝ)).const_mul 2).mul hsub).const_mul u
  have h := (h1.add h3).add h2
  refine h.congr_deriv ?_
  rw [hs0]
  norm_num
  ring

end UpperTailPhaseBoundaries
