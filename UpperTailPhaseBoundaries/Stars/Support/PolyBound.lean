import UpperTailPhaseBoundaries.Stars.Support.Partner

/-!
# The polynomial lower bound (`lem:star-polynomial-bound`)

With `k = n + 2`, put `Z(x) = J_r(x) - λ C_k(x,r)`.  Its second derivative is

`Z''(x) = (1 - λ k(k-1) φ_n(x)) / (x(1-x))`,   `φ_n(x) = x^{k-1}(1-x)`,

so the sign pattern of `Z''` is governed by the unimodal function `φ_n`.  The two contact
points `r` and `q_{k,r}` are double zeros of `Z`; the analysis of this file shows that `Z > 0`
everywhere else on `[0,1]`.

* `Stars.poly_bound_partner` — the case `r ≠ r_k`;
* `Stars.poly_bound_rho` — the case `r = r_k`.
-/

namespace UpperTailPhaseBoundaries.Stars

open UpperTailPhaseBoundaries

/-- `Z(x) = J_r(x) - λ C_k(x,r)` with `k = n+2`. -/
noncomputable def Zfun (n : ℕ) (lam r x : ℝ) : ℝ := Jp r x - lam * tangentRemainder (n + 2) x r

/-- `Z'(x)`. -/
noncomputable def ZDeriv (n : ℕ) (lam r x : ℝ) : ℝ :=
  Jp' r x - lam * (((n : ℝ) + 2) * x ^ (n + 1) - ((n : ℝ) + 2) * r ^ (n + 1))

/-- `Z''(x)`. -/
noncomputable def ZDeriv2 (n : ℕ) (lam x : ℝ) : ℝ :=
  Jp'' x - lam * (((n : ℝ) + 2) * ((n : ℝ) + 1) * x ^ n)

theorem tangentRemainder_eq (n : ℕ) (x r : ℝ) :
    tangentRemainder (n + 2) x r
      = x ^ (n + 2) - r ^ (n + 2) - ((n : ℝ) + 2) * r ^ (n + 1) * (x - r) := by
  unfold tangentRemainder
  norm_num

theorem hasDerivAt_tangentRemainder (n : ℕ) (r x : ℝ) :
    HasDerivAt (fun y => tangentRemainder (n + 2) y r)
      (((n : ℝ) + 2) * x ^ (n + 1) - ((n : ℝ) + 2) * r ^ (n + 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ => y ^ (n + 2)) (((n : ℝ) + 2) * x ^ (n + 1)) x := by
    simpa using hasDerivAt_pow (n + 2) x
  have h2 : HasDerivAt (fun y : ℝ => ((n : ℝ) + 2) * r ^ (n + 1) * (y - r))
      (((n : ℝ) + 2) * r ^ (n + 1)) x := by
    simpa using ((hasDerivAt_id x).sub_const r).const_mul (((n : ℝ) + 2) * r ^ (n + 1))
  have h3 := (h1.sub_const (r ^ (n + 2))).sub h2
  have heq : (fun y : ℝ => y ^ (n + 2) - r ^ (n + 2) - ((n : ℝ) + 2) * r ^ (n + 1) * (y - r))
      = fun y => tangentRemainder (n + 2) y r := by
    funext y; rw [tangentRemainder_eq]
  rw [← heq]
  exact h3

theorem hasDerivAt_Zfun {n : ℕ} {lam r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx0 : 0 < x)
    (hx1 : x < 1) : HasDerivAt (Zfun n lam r) (ZDeriv n lam r x) x :=
  (hasDerivAt_Jp hr0 hr1 hx0 hx1).sub ((hasDerivAt_tangentRemainder n r x).const_mul lam)

theorem hasDerivAt_ZDeriv {n : ℕ} {lam r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx0 : 0 < x)
    (hx1 : x < 1) : HasDerivAt (ZDeriv n lam r) (ZDeriv2 n lam x) x := by
  have h1 := hasDerivAt_Jp' hr0 hr1 hx0 hx1
  have h2 : HasDerivAt (fun y : ℝ => ((n : ℝ) + 2) * y ^ (n + 1) - ((n : ℝ) + 2) * r ^ (n + 1))
      (((n : ℝ) + 2) * (((n : ℝ) + 1) * x ^ n)) x := by
    have h := (hasDerivAt_pow (n + 1) x).const_mul (((n : ℝ) + 2))
    simpa using h.sub_const (((n : ℝ) + 2) * r ^ (n + 1))
  have heq : ZDeriv2 n lam x = Jp'' x - lam * (((n : ℝ) + 2) * (((n : ℝ) + 1) * x ^ n)) := by
    unfold ZDeriv2; ring
  rw [heq]
  exact h1.sub (h2.const_mul lam)

theorem continuousOn_Zfun (n : ℕ) (lam : ℝ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (Zfun n lam r) (Set.Icc 0 1) := by
  unfold Zfun
  refine (continuousOn_Jp_Icc hr0 hr1).sub (ContinuousOn.const_smul ?_ lam)
  simp only [tangentRemainder_eq]
  fun_prop

theorem continuousOn_ZDeriv {n : ℕ} {lam r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {S : Set ℝ}
    (hS : S ⊆ Set.Ioo (0:ℝ) 1) : ContinuousOn (ZDeriv n lam r) S := fun _ hx =>
  ((hasDerivAt_ZDeriv hr0 hr1 (hS hx).1 (hS hx).2).continuousAt).continuousWithinAt

theorem ZDeriv2_eq {n : ℕ} {lam x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    ZDeriv2 n lam x
      = (1 - lam * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * phiFun n x) / (x * (1 - x)) := by
  unfold ZDeriv2 Jp'' phiFun
  have h1 : (0:ℝ) < 1 - x := by linarith
  field_simp
  ring

/-- `Z'' > 0` exactly where `c φ_n < 1`. -/
theorem ZDeriv2_pos {n : ℕ} {lam x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h : lam * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * phiFun n x < 1) : 0 < ZDeriv2 n lam x := by
  rw [ZDeriv2_eq hx0 hx1]
  have h1 : (0:ℝ) < 1 - x := by linarith
  positivity

theorem ZDeriv2_neg {n : ℕ} {lam x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (h : 1 < lam * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * phiFun n x) : ZDeriv2 n lam x < 0 := by
  rw [ZDeriv2_eq hx0 hx1]
  have h1 : (0:ℝ) < 1 - x := by linarith
  apply div_neg_of_neg_of_pos (by linarith) (by positivity)

/-- **Left branch.**  If `Z'' > 0` on `(0,a)`, `Z'(a) = 0` and `Z(a) = 0`, then `Z' < 0` on
`(0,a)` and `Z > 0` on `[0,a)`. -/
theorem left_branch {n : ℕ} {lam r a : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (ha0 : 0 < a) (ha1 : a < 1)
    (hZ2 : ∀ x ∈ Set.Ioo (0:ℝ) a, 0 < ZDeriv2 n lam x)
    (hZ'a : ZDeriv n lam r a = 0) (hZa : Zfun n lam r a = 0) :
    (∀ x ∈ Set.Ioo (0:ℝ) a, ZDeriv n lam r x < 0) ∧
      ∀ x ∈ Set.Ico (0:ℝ) a, 0 < Zfun n lam r x := by
  have hmono : StrictMonoOn (ZDeriv n lam r) (Set.Ioc 0 a) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (continuousOn_ZDeriv hr0 hr1 (fun y hy => ⟨hy.1, lt_of_le_of_lt hy.2 ha1⟩)) ?_
    intro x hx
    rw [interior_Ioc] at hx
    rw [(hasDerivAt_ZDeriv hr0 hr1 hx.1 (hx.2.trans ha1)).deriv]
    exact hZ2 x hx
  have hneg : ∀ x ∈ Set.Ioo (0:ℝ) a, ZDeriv n lam r x < 0 := by
    intro x hx
    have h := hmono ⟨hx.1, hx.2.le⟩ ⟨ha0, le_rfl⟩ hx.2
    rwa [hZ'a] at h
  refine ⟨hneg, ?_⟩
  have hanti : StrictAntiOn (Zfun n lam r) (Set.Icc 0 a) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuousOn_Zfun n lam hr0 hr1).mono (fun y hy => ⟨hy.1, hy.2.trans ha1.le⟩)) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_Zfun hr0 hr1 hx.1 (hx.2.trans ha1)).deriv]
    exact hneg x hx
  intro x hx
  have h := hanti ⟨hx.1, hx.2.le⟩ ⟨ha0.le, le_rfl⟩ hx.2
  rwa [hZa] at h

/-- **Right branch.** -/
theorem right_branch {n : ℕ} {lam r b : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hZ2 : ∀ x ∈ Set.Ioo b 1, 0 < ZDeriv2 n lam x)
    (hZ'b : ZDeriv n lam r b = 0) (hZb : Zfun n lam r b = 0) :
    (∀ x ∈ Set.Ioo b 1, 0 < ZDeriv n lam r x) ∧
      ∀ x ∈ Set.Ioc b 1, 0 < Zfun n lam r x := by
  have hmono : StrictMonoOn (ZDeriv n lam r) (Set.Ico b 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico _ _)
      (continuousOn_ZDeriv hr0 hr1 (fun y hy => ⟨lt_of_lt_of_le hb0 hy.1, hy.2⟩)) ?_
    intro x hx
    rw [interior_Ico] at hx
    rw [(hasDerivAt_ZDeriv hr0 hr1 (hb0.trans hx.1) hx.2).deriv]
    exact hZ2 x hx
  have hpos : ∀ x ∈ Set.Ioo b 1, 0 < ZDeriv n lam r x := by
    intro x hx
    have h := hmono ⟨le_rfl, hb1⟩ ⟨hx.1.le, hx.2⟩ hx.1
    rwa [hZ'b] at h
  refine ⟨hpos, ?_⟩
  have hmono2 : StrictMonoOn (Zfun n lam r) (Set.Icc b 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuousOn_Zfun n lam hr0 hr1).mono (fun y hy => ⟨hb0.le.trans hy.1, hy.2⟩)) ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hasDerivAt_Zfun hr0 hr1 (hb0.trans hx.1) hx.2).deriv]
    exact hpos x hx
  intro x hx
  have h := hmono2 ⟨le_rfl, hb1.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
  rwa [hZb] at h

/-- **Middle branch.**  `Z > 0` strictly between the two contact points. -/
theorem middle_branch {n : ℕ} {lam r a b α β : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ha0 : 0 < a) (hb1 : b < 1) (haα : a < α) (hαβ : α ≤ β) (hβb : β < b)
    (hZ2L : ∀ x ∈ Set.Ioo a α, 0 < ZDeriv2 n lam x)
    (hZ2M : ∀ x ∈ Set.Ioo α β, ZDeriv2 n lam x < 0)
    (hZ2R : ∀ x ∈ Set.Ioo β b, 0 < ZDeriv2 n lam x)
    (hZ'a : ZDeriv n lam r a = 0) (hZ'b : ZDeriv n lam r b = 0)
    (hZa : Zfun n lam r a = 0) (hZb : Zfun n lam r b = 0) :
    ∀ x ∈ Set.Ioo a b, 0 < Zfun n lam r x := by
  have hab : a < b := haα.trans (hαβ.trans_lt hβb)
  have hsub : Set.Icc a b ⊆ Set.Ioo (0:ℝ) 1 := fun y hy => ⟨ha0.trans_le hy.1, hy.2.trans_lt hb1⟩
  -- `Z'` is strictly increasing on `[a,α]`, hence positive on `(a,α]`
  have hmonoL : StrictMonoOn (ZDeriv n lam r) (Set.Icc a α) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_ZDeriv hr0 hr1 (fun y hy =>
        hsub ⟨hy.1, hy.2.trans (hαβ.trans hβb.le)⟩)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' := hsub ⟨hx.1.le, hx.2.le.trans (hαβ.trans hβb.le)⟩
    rw [(hasDerivAt_ZDeriv hr0 hr1 hx'.1 hx'.2).deriv]
    exact hZ2L x hx
  have hZ'α : 0 < ZDeriv n lam r α := by
    have h := hmonoL ⟨le_rfl, haα.le⟩ ⟨haα.le, le_rfl⟩ haα
    rwa [hZ'a] at h
  have hZ'posL : ∀ x ∈ Set.Ioc a α, 0 < ZDeriv n lam r x := by
    intro x hx
    have h := hmonoL ⟨le_rfl, haα.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
    rwa [hZ'a] at h
  -- `Z'` is strictly increasing on `[β,b]`, hence negative on `[β,b)`
  have hmonoR : StrictMonoOn (ZDeriv n lam r) (Set.Icc β b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (continuousOn_ZDeriv hr0 hr1 (fun y hy =>
        hsub ⟨(haα.le.trans hαβ).trans hy.1, hy.2⟩)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' := hsub ⟨((haα.le.trans hαβ)).trans hx.1.le, hx.2.le⟩
    rw [(hasDerivAt_ZDeriv hr0 hr1 hx'.1 hx'.2).deriv]
    exact hZ2R x hx
  have hZ'β : ZDeriv n lam r β < 0 := by
    have h := hmonoR ⟨le_rfl, hβb.le⟩ ⟨hβb.le, le_rfl⟩ hβb
    rwa [hZ'b] at h
  have hZ'negR : ∀ x ∈ Set.Ico β b, ZDeriv n lam r x < 0 := by
    intro x hx
    have h := hmonoR ⟨hx.1, hx.2.le⟩ ⟨hβb.le, le_rfl⟩ hx.2
    rwa [hZ'b] at h
  have hαβ' : α < β := lt_of_le_of_ne hαβ (fun h => by rw [h] at hZ'α; linarith)
  -- `Z'` is antitone on `[α,β]`; it vanishes at a unique interior point
  have hantiM : AntitoneOn (ZDeriv n lam r) (Set.Icc α β) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (continuousOn_ZDeriv hr0 hr1 (fun y hy =>
        hsub ⟨haα.le.trans hy.1, hy.2.trans hβb.le⟩)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := hsub ⟨haα.le.trans hx.1.le, hx.2.le.trans hβb.le⟩
      exact (hasDerivAt_ZDeriv hr0 hr1 hx'.1 hx'.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := hsub ⟨haα.le.trans hx.1.le, hx.2.le.trans hβb.le⟩
      rw [(hasDerivAt_ZDeriv hr0 hr1 hx'.1 hx'.2).deriv]
      exact (hZ2M x hx).le
  obtain ⟨c, hc, hcval⟩ : ∃ c ∈ Set.Icc α β, ZDeriv n lam r c = 0 := by
    have hmem : (0:ℝ) ∈ Set.Icc (ZDeriv n lam r β) (ZDeriv n lam r α) := ⟨hZ'β.le, hZ'α.le⟩
    obtain ⟨c, hc, hcval⟩ := intermediate_value_Icc' hαβ'.le
      (continuousOn_ZDeriv hr0 hr1 (fun y hy =>
        hsub ⟨haα.le.trans hy.1, hy.2.trans hβb.le⟩)) hmem
    exact ⟨c, hc, hcval⟩
  -- `Z` increases on `[a,c]` and decreases on `[c,b]`
  have hZmonoL : StrictMonoOn (Zfun n lam r) (Set.Icc a α) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      ((continuousOn_Zfun n lam hr0 hr1).mono (fun y hy =>
        ⟨ha0.le.trans hy.1, (hy.2.trans (hαβ.trans hβb.le)).trans hb1.le⟩)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' := hsub ⟨hx.1.le, hx.2.le.trans (hαβ.trans hβb.le)⟩
    rw [(hasDerivAt_Zfun hr0 hr1 hx'.1 hx'.2).deriv]
    exact hZ'posL x ⟨hx.1, hx.2.le⟩
  have hZα : 0 < Zfun n lam r α := by
    have h := hZmonoL ⟨le_rfl, haα.le⟩ ⟨haα.le, le_rfl⟩ haα
    rwa [hZa] at h
  have hZantiR : StrictAntiOn (Zfun n lam r) (Set.Icc β b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuousOn_Zfun n lam hr0 hr1).mono (fun y hy =>
        ⟨(ha0.le.trans (haα.le.trans hαβ)).trans hy.1, hy.2.trans hb1.le⟩)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' := hsub ⟨(haα.le.trans hαβ).trans hx.1.le, hx.2.le⟩
    rw [(hasDerivAt_Zfun hr0 hr1 hx'.1 hx'.2).deriv]
    exact hZ'negR x ⟨hx.1.le, hx.2⟩
  have hZβ : 0 < Zfun n lam r β := by
    have h := hZantiR ⟨le_rfl, hβb.le⟩ ⟨hβb.le, le_rfl⟩ hβb
    rwa [hZb] at h
  -- on `[α,c]`, `Z` is nondecreasing; on `[c,β]`, nonincreasing
  have hZmonoM : MonotoneOn (Zfun n lam r) (Set.Icc α c) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      ((continuousOn_Zfun n lam hr0 hr1).mono (fun y hy =>
        ⟨(ha0.le.trans haα.le).trans hy.1,
          (hy.2.trans (hc.2.trans hβb.le)).trans hb1.le⟩)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := hsub ⟨haα.le.trans hx.1.le, (hx.2.le.trans hc.2).trans hβb.le⟩
      exact (hasDerivAt_Zfun hr0 hr1 hx'.1 hx'.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := hsub ⟨haα.le.trans hx.1.le, (hx.2.le.trans hc.2).trans hβb.le⟩
      rw [(hasDerivAt_Zfun hr0 hr1 hx'.1 hx'.2).deriv]
      have := hantiM ⟨hx.1.le, (hx.2.le.trans hc.2)⟩ hc (hx.2.le)
      rw [hcval] at this
      exact this
  have hZantiM : AntitoneOn (Zfun n lam r) (Set.Icc c β) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      ((continuousOn_Zfun n lam hr0 hr1).mono (fun y hy =>
        ⟨(ha0.le.trans (haα.le.trans hc.1)).trans hy.1, (hy.2.trans hβb.le).trans hb1.le⟩)) ?_ ?_
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := hsub ⟨(haα.le.trans hc.1).trans hx.1.le, hx.2.le.trans hβb.le⟩
      exact (hasDerivAt_Zfun hr0 hr1 hx'.1 hx'.2).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hx' := hsub ⟨(haα.le.trans hc.1).trans hx.1.le, hx.2.le.trans hβb.le⟩
      rw [(hasDerivAt_Zfun hr0 hr1 hx'.1 hx'.2).deriv]
      have := hantiM hc ⟨hc.1.trans hx.1.le, hx.2.le⟩ hx.1.le
      rw [hcval] at this
      exact this
  -- conclusion
  intro x hx
  rcases le_total x c with hxc | hxc
  · rcases le_total x α with hxα | hxα
    · have h := hZmonoL ⟨le_rfl, haα.le⟩ ⟨hx.1.le, hxα⟩ hx.1
      rwa [hZa] at h
    · have h2 := hZmonoM (Set.mem_Icc.mpr ⟨le_rfl, hc.1⟩) (Set.mem_Icc.mpr ⟨hxα, hxc⟩) hxα
      linarith
  · rcases le_total β x with hβx | hβx
    · have h := hZantiR ⟨hβx, hx.2.le⟩ ⟨hβb.le, le_rfl⟩ hx.2
      rwa [hZb] at h
    · have h2 := hZantiM (Set.mem_Icc.mpr ⟨hxc, hβx⟩) (Set.mem_Icc.mpr ⟨hc.2, le_rfl⟩) hβx
      linarith

/-- **`lem:star-polynomial-bound`, generic case.**  Two distinct contact points. -/
theorem poly_bound_two {n : ℕ} {lam r a b : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (ha0 : 0 < a) (hab : a < b) (hb1 : b < 1) (haρ : a < rho n) (hρb : rho n < b)
    (hlev : phiFun n a = phiFun n b) (hlam : 0 < lam)
    (hca : lam * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * phiFun n a < 1)
    (hZ'a : ZDeriv n lam r a = 0) (hZ'b : ZDeriv n lam r b = 0)
    (hZa : Zfun n lam r a = 0) (hZb : Zfun n lam r b = 0) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ Zfun n lam r x ∧ (Zfun n lam r x = 0 ↔ x = a ∨ x = b) := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = lam * (((n : ℝ) + 2) * ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; positivity
  rw [← hcdef] at hca
  have hb0 : 0 < b := ha0.trans hab
  have ha1 : a < 1 := hab.trans hb1
  have hφa : phiFun n a < 1 / c := by rw [lt_div_iff₀ hc0]; linarith [hca]
  have hφb : phiFun n b < 1 / c := by rw [← hlev]; exact hφa
  -- outside `[a,b]` the second derivative is positive
  have houtL : ∀ x ∈ Set.Ioo (0:ℝ) a, 0 < ZDeriv2 n lam x := by
    intro x hx
    refine ZDeriv2_pos hx.1 (hx.2.trans ha1) ?_
    have : phiFun n x < phiFun n a :=
      strictMonoOn_phiFun n ⟨hx.1.le, (hx.2.trans haρ).le⟩ ⟨ha0.le, haρ.le⟩ hx.2
    rw [← hcdef]
    nlinarith [hc0]
  have houtR : ∀ x ∈ Set.Ioo b 1, 0 < ZDeriv2 n lam x := by
    intro x hx
    refine ZDeriv2_pos (hb0.trans hx.1) hx.2 ?_
    have : phiFun n x < phiFun n b :=
      strictAntiOn_phiFun n ⟨hρb.le, hb1.le⟩ ⟨(hρb.trans hx.1).le, hx.2.le⟩ hx.1
    rw [← hcdef]
    nlinarith [hc0, hlev]
  obtain ⟨-, hZposL⟩ := left_branch hr0 hr1 ha0 ha1 houtL hZ'a hZa
  obtain ⟨-, hZposR⟩ := right_branch hr0 hr1 hb0 hb1 houtR hZ'b hZb
  -- the peak of `φ_n` must be above the level `1/c`
  have hρlev : 1 / c ≤ phiFun n (rho n) := by
    by_contra hcon
    push Not at hcon
    have hall : ∀ x ∈ Set.Ioo (0:ℝ) 1, 0 < ZDeriv2 n lam x := by
      intro x hx
      refine ZDeriv2_pos hx.1 hx.2 ?_
      have h1 : phiFun n x ≤ phiFun n (rho n) := phiFun_le_rho hx.1.le hx.2.le
      have h2 : phiFun n x < 1 / c := lt_of_le_of_lt h1 hcon
      rw [← hcdef, ← lt_div_iff₀' hc0] at *
      linarith
    have hmono : StrictMonoOn (ZDeriv n lam r) (Set.Ioo (0:ℝ) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
        (continuousOn_ZDeriv hr0 hr1 (fun y hy => hy)) ?_
      intro x hx
      rw [isOpen_Ioo.interior_eq] at hx
      rw [(hasDerivAt_ZDeriv hr0 hr1 hx.1 hx.2).deriv]
      exact hall x hx
    have := hmono ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ hab
    rw [hZ'a, hZ'b] at this
    exact lt_irrefl 0 this
  -- the two points where `c φ_n = 1`
  obtain ⟨α, hα, hαval⟩ : ∃ α ∈ Set.Icc a (rho n), phiFun n α = 1 / c := by
    have hmem : (1:ℝ) / c ∈ Set.Icc (phiFun n a) (phiFun n (rho n)) := ⟨hφa.le, hρlev⟩
    exact intermediate_value_Icc haρ.le (continuous_phiFun n).continuousOn hmem
  obtain ⟨β, hβ, hβval⟩ : ∃ β ∈ Set.Icc (rho n) b, phiFun n β = 1 / c := by
    have hmem : (1:ℝ) / c ∈ Set.Icc (phiFun n b) (phiFun n (rho n)) := ⟨hφb.le, hρlev⟩
    exact intermediate_value_Icc' hρb.le (continuous_phiFun n).continuousOn hmem
  have haα : a < α := lt_of_le_of_ne hα.1 (fun h => by rw [← h] at hαval; exact hφa.ne hαval)
  have hβb : β < b := lt_of_le_of_ne hβ.2 (fun h => by rw [h] at hβval; exact hφb.ne hβval)
  have hαβ : α ≤ β := hα.2.trans hβ.1
  -- signs of `Z''` on the three middle intervals
  have hZ2L : ∀ x ∈ Set.Ioo a α, 0 < ZDeriv2 n lam x := by
    intro x hx
    refine ZDeriv2_pos (ha0.trans hx.1) ((hx.2.trans_le hα.2).trans (rho_lt_one n)) ?_
    have h1 : phiFun n x < phiFun n α :=
      strictMonoOn_phiFun n ⟨(ha0.trans hx.1).le, (hx.2.le.trans hα.2)⟩ ⟨ha0.le.trans hα.1, hα.2⟩ hx.2
    rw [hαval] at h1
    rw [← hcdef, ← lt_div_iff₀' hc0]
    exact h1
  have hZ2R : ∀ x ∈ Set.Ioo β b, 0 < ZDeriv2 n lam x := by
    intro x hx
    refine ZDeriv2_pos ((rho_pos n).trans_le (hβ.1.trans hx.1.le)) (hx.2.trans hb1) ?_
    have h1 : phiFun n x < phiFun n β :=
      strictAntiOn_phiFun n ⟨hβ.1, hβ.2.trans hb1.le⟩
        ⟨hβ.1.trans hx.1.le, hx.2.le.trans hb1.le⟩ hx.1
    rw [hβval] at h1
    rw [← hcdef, ← lt_div_iff₀' hc0]
    exact h1
  have hZ2M : ∀ x ∈ Set.Ioo α β, ZDeriv2 n lam x < 0 := by
    intro x hx
    have hx0 : 0 < x := (ha0.trans haα).trans hx.1
    have hx1 : x < 1 := (hx.2.trans_le hβ.2).trans hb1
    refine ZDeriv2_neg hx0 hx1 ?_
    have h1 : 1 / c < phiFun n x := by
      rcases le_total x (rho n) with hxρ | hxρ
      · have := strictMonoOn_phiFun n ⟨ha0.le.trans hα.1, hα.2⟩ ⟨hx0.le, hxρ⟩ hx.1
        rw [hαval] at this; exact this
      · have := strictAntiOn_phiFun n ⟨hxρ, hx1.le⟩ ⟨hβ.1, hβ.2.trans hb1.le⟩ hx.2
        rw [hβval] at this; exact this
    rw [← hcdef, ← div_lt_iff₀' hc0]
    exact h1
  have hZposM := middle_branch hr0 hr1 ha0 hb1 haα hαβ hβb hZ2L hZ2M hZ2R hZ'a hZ'b hZa hZb
  -- assemble
  intro x hx
  have hpos : x ≠ a → x ≠ b → 0 < Zfun n lam r x := by
    intro hxa hxb
    rcases lt_trichotomy x a with h | h | h
    · exact hZposL x ⟨hx.1, h⟩
    · exact absurd h hxa
    · rcases lt_trichotomy x b with h2 | h2 | h2
      · exact hZposM x ⟨h, h2⟩
      · exact absurd h2 hxb
      · exact hZposR x ⟨h2, hx.2⟩
  constructor
  · by_cases hxa : x = a
    · rw [hxa, hZa]
    · by_cases hxb : x = b
      · rw [hxb, hZb]
      · exact (hpos hxa hxb).le
  · constructor
    · intro hz
      by_contra hcon
      push Not at hcon
      exact absurd hz (hpos hcon.1 hcon.2).ne'
    · rintro (rfl | rfl)
      · exact hZa
      · exact hZb

/-- **`lem:star-polynomial-bound`, the degenerate case `r = r_k`.**  One double contact point. -/
theorem poly_bound_one {n : ℕ} {lam r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hrρ : r = rho n)
    (hlam : 0 < lam) (hc1 : lam * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * phiFun n r = 1)
    (hZ'r : ZDeriv n lam r r = 0) (hZr : Zfun n lam r r = 0) :
    ∀ x ∈ Set.Icc (0:ℝ) 1, 0 ≤ Zfun n lam r x ∧ (Zfun n lam r x = 0 ↔ x = r) := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = lam * (((n : ℝ) + 2) * ((n : ℝ) + 1)) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; positivity
  rw [← hcdef] at hc1
  have hstrict : ∀ x ∈ Set.Icc (0:ℝ) 1, x ≠ r → c * phiFun n x < 1 := by
    intro x hx hne
    have h1 : phiFun n x < phiFun n r := by
      rw [hrρ]; exact phiFun_lt_rho hx.1 hx.2 (hrρ ▸ hne)
    calc c * phiFun n x < c * phiFun n r := by exact mul_lt_mul_of_pos_left h1 hc0
      _ = 1 := hc1
  have hZ2L : ∀ x ∈ Set.Ioo (0:ℝ) r, 0 < ZDeriv2 n lam x := by
    intro x hx
    refine ZDeriv2_pos hx.1 (hx.2.trans hr1) ?_
    rw [← hcdef]
    exact hstrict x ⟨hx.1.le, (hx.2.trans hr1).le⟩ hx.2.ne
  have hZ2R : ∀ x ∈ Set.Ioo r 1, 0 < ZDeriv2 n lam x := by
    intro x hx
    refine ZDeriv2_pos (hr0.trans hx.1) hx.2 ?_
    rw [← hcdef]
    exact hstrict x ⟨(hr0.trans hx.1).le, hx.2.le⟩ hx.1.ne'
  obtain ⟨-, hZposL⟩ := left_branch hr0 hr1 hr0 hr1 hZ2L hZ'r hZr
  obtain ⟨-, hZposR⟩ := right_branch hr0 hr1 hr0 hr1 hZ2R hZ'r hZr
  intro x hx
  have hpos : x ≠ r → 0 < Zfun n lam r x := by
    intro hxr
    rcases lt_trichotomy x r with h | h | h
    · exact hZposL x ⟨hx.1, h⟩
    · exact absurd h hxr
    · exact hZposR x ⟨h, hx.2⟩
  refine ⟨?_, ?_, ?_⟩
  · by_cases hxr : x = r
    · rw [hxr, hZr]
    · exact (hpos hxr).le
  · intro hz
    by_contra hcon
    exact absurd hz (hpos hcon).ne'
  · rintro rfl
    exact hZr

/-! ### The contact conditions -/

theorem tangentRemainder_self (n : ℕ) (r : ℝ) : tangentRemainder (n + 2) r r = 0 := by
  rw [tangentRemainder_eq]; ring

theorem Jp'_self {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Jp' r r = 0 := by
  unfold Jp'
  have h1 : r * (1 - r) / ((1 - r) * r) = 1 := by
    have : (0:ℝ) < 1 - r := by linarith
    field_simp
  rw [h1, Real.log_one]

theorem Zfun_self {n : ℕ} {lam r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : Zfun n lam r r = 0 := by
  unfold Zfun
  rw [Jp_self hr0 hr1, tangentRemainder_self]
  ring

theorem ZDeriv_self {n : ℕ} {lam r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : ZDeriv n lam r r = 0 := by
  unfold ZDeriv
  rw [Jp'_self hr0 hr1]
  ring

/-- At a partner `q` of `r`, `log((1-q)/(1-r)) = -(n+1) log(q/r)`. -/
theorem log_one_sub_of_level {n : ℕ} {r q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q)
    (hlev : phiFun n q = phiFun n r) :
    Real.log ((1 - q) / (1 - r)) = -(((n : ℝ) + 1) * Real.log (q / r)) := by
  have hlev' : q ^ (n + 1) * (1 - q) = r ^ (n + 1) * (1 - r) := hlev
  have h1r : (0:ℝ) < 1 - r := by linarith
  have hqp : (0:ℝ) < q ^ (n + 1) := by positivity
  have h1 : (1 - q) / (1 - r) = (r / q) ^ (n + 1) := by
    rw [div_pow]
    field_simp
    linarith [hlev']
  rw [h1, Real.log_pow, Real.log_div hr0.ne' hq0.ne', Real.log_div hq0.ne' hr0.ne']
  push_cast
  ring

/-- The tangent remainder at a partner `q` factors. -/
theorem tangentRemainder_partner {n : ℕ} {r q : ℝ} (hlev : phiFun n q = phiFun n r) :
    tangentRemainder (n + 2) q r
      = (((n : ℝ) + 2) * q - ((n : ℝ) + 1)) * (q ^ (n + 1) - r ^ (n + 1)) := by
  have hlev' : q ^ (n + 1) * (1 - q) = r ^ (n + 1) * (1 - r) := hlev
  rw [tangentRemainder_eq]
  linear_combination (((n : ℝ) + 1)) * hlev'

theorem Jp_partner {n : ℕ} {r q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q)
    (hlev : phiFun n q = phiFun n r) :
    Jp r q = Real.log (q / r) * (((n : ℝ) + 2) * q - ((n : ℝ) + 1)) := by
  unfold Jp
  rw [log_one_sub_of_level hr0 hr1 hq0 hlev]
  ring

theorem Jp'_partner {n : ℕ} {r q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hlev : phiFun n q = phiFun n r) :
    Jp' r q = ((n : ℝ) + 2) * Real.log (q / r) := by
  rw [Jp'_eq_sub hr0 hr1 hq0 hq1, log_one_sub_of_level hr0 hr1 hq0 hlev]
  ring

theorem Zfun_partner {n : ℕ} {r q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q)
    (hqr : q ≠ r) (hlev : phiFun n q = phiFun n r) :
    Zfun n (Real.log (q / r) / (q ^ (n + 1) - r ^ (n + 1))) r q = 0 := by
  have hne : q ^ (n + 1) - r ^ (n + 1) ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    rcases lt_trichotomy q r with h | h | h
    · exact ne_of_lt (pow_lt_pow_left₀ h hq0.le (by omega))
    · exact absurd h hqr
    · exact ne_of_gt (pow_lt_pow_left₀ h hr0.le (by omega))
  unfold Zfun
  rw [Jp_partner hr0 hr1 hq0 hlev, tangentRemainder_partner hlev]
  field_simp
  ring

theorem ZDeriv_partner {n : ℕ} {r q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q) (hq1 : q < 1)
    (hqr : q ≠ r) (hlev : phiFun n q = phiFun n r) :
    ZDeriv n (Real.log (q / r) / (q ^ (n + 1) - r ^ (n + 1))) r q = 0 := by
  have hne : q ^ (n + 1) - r ^ (n + 1) ≠ 0 := by
    refine sub_ne_zero.mpr ?_
    rcases lt_trichotomy q r with h | h | h
    · exact ne_of_lt (pow_lt_pow_left₀ h hq0.le (by omega))
    · exact absurd h hqr
    · exact ne_of_gt (pow_lt_pow_left₀ h hr0.le (by omega))
  unfold ZDeriv
  rw [Jp'_partner hr0 hr1 hq0 hq1 hlev]
  field_simp
  ring

/-! ### The two forms of `lem:star-polynomial-bound` -/

/-- The partner of `r` lies on the other side of `ρ_n`. -/
theorem straddle {n : ℕ} {r q : ℝ} (hr0 : 0 < r) (hq1 : q < 1) (hrq : r < q)
    (hlev : phiFun n q = phiFun n r) : r < rho n ∧ rho n < q := by
  have hrρ : r < rho n := by
    by_contra hcon
    push Not at hcon
    have := strictAntiOn_phiFun n ⟨hcon, (hrq.trans hq1).le⟩ ⟨hcon.trans hrq.le, hq1.le⟩ hrq
    exact absurd hlev this.ne
  refine ⟨hrρ, ?_⟩
  by_contra hcon
  push Not at hcon
  have := strictMonoOn_phiFun n ⟨hr0.le, hrρ.le⟩ ⟨(hr0.trans hrq).le, hcon⟩ hrq
  exact absurd hlev this.ne'

/-- **`lem:star-polynomial-bound`** for `r ≠ r_k`, in terms of the partner `q`. -/
theorem poly_bound_partner {n : ℕ} {r q : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q)
    (hq1 : q < 1) (hqr : q ≠ r) (hlev : phiFun n q = phiFun n r) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      0 ≤ Zfun n (Real.log (q / r) / (q ^ (n + 1) - r ^ (n + 1))) r x ∧
      (Zfun n (Real.log (q / r) / (q ^ (n + 1) - r ^ (n + 1))) r x = 0 ↔ x = r ∨ x = q) := by
  obtain ⟨lam, hlamdef⟩ : ∃ lam : ℝ,
      lam = Real.log (q / r) / (q ^ (n + 1) - r ^ (n + 1)) := ⟨_, rfl⟩
  rw [← hlamdef]
  have hlev' : q ^ (n + 1) * (1 - q) = r ^ (n + 1) * (1 - r) := hlev
  have hZr := Zfun_self (n := n) (lam := lam) hr0 hr1
  have hZ'r := ZDeriv_self (n := n) (lam := lam) hr0 hr1
  have hZq : Zfun n lam r q = 0 := by rw [hlamdef]; exact Zfun_partner hr0 hr1 hq0 hqr hlev
  have hZ'q : ZDeriv n lam r q = 0 := by
    rw [hlamdef]; exact ZDeriv_partner hr0 hr1 hq0 hq1 hqr hlev
  rcases lt_or_gt_of_ne hqr with hqlt | hqgt
  · -- `q < r`: contact points `a = q`, `b = r`
    obtain ⟨hqρ, hρr⟩ := straddle hq0 hr1 hqlt hlev.symm
    have hpow : q ^ (n + 1) < r ^ (n + 1) := pow_lt_pow_left₀ hqlt hq0.le (by omega)
    have hlogneg : Real.log (q / r) < 0 := Real.log_neg (by positivity) ((div_lt_one hr0).mpr hqlt)
    have hlam : 0 < lam := by
      rw [hlamdef]
      exact div_pos_of_neg_of_neg hlogneg (by linarith)
    have hsym : lam = Real.log (r / q) / (r ^ (n + 1) - q ^ (n + 1)) := by
      rw [hlamdef, show r ^ (n + 1) - q ^ (n + 1) = -(q ^ (n + 1) - r ^ (n + 1)) by ring,
        show Real.log (r / q) = -Real.log (q / r) by rw [← Real.log_inv, inv_div],
        neg_div_neg_eq]
    have hbd := lambda_bound (n := n) hq0 hqlt hr1 hlev'
    have hca : lam * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * phiFun n q < 1 := by
      rw [hsym, phiFun]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one (by linarith)]
      nlinarith [hbd]
    have h := poly_bound_two hr0 hr1 hq0 hqlt hr1 hqρ hρr hlev hlam hca hZ'q hZ'r hZq hZr
    intro x hx
    obtain ⟨h1, h2⟩ := h x hx
    exact ⟨h1, by rw [h2]; exact or_comm⟩
  · -- `r < q`: contact points `a = r`, `b = q`
    obtain ⟨hrρ, hρq⟩ := straddle hr0 hq1 hqgt hlev
    have hpow : r ^ (n + 1) < q ^ (n + 1) := pow_lt_pow_left₀ hqgt hr0.le (by omega)
    have hlogpos : 0 < Real.log (q / r) := Real.log_pos ((one_lt_div hr0).mpr hqgt)
    have hlam : 0 < lam := by
      rw [hlamdef]; exact div_pos hlogpos (by linarith)
    have hbd := lambda_bound (n := n) hr0 hqgt hq1 hlev'.symm
    have hca : lam * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * phiFun n r < 1 := by
      rw [hlamdef, phiFun]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_one (by linarith)]
      nlinarith [hbd]
    exact poly_bound_two hr0 hr1 hr0 hqgt hq1 hrρ hρq hlev.symm hlam hca hZ'r hZ'q hZr hZq

/-- At `r = r_k`, the constant `λ_{k,r_k}` satisfies `λ k(k-1) φ_n(r) = 1`. -/
theorem lam_rho_mul {n : ℕ} {r : ℝ} (hrρ : r = rho n) :
    1 / (((n : ℝ) + 1) * r ^ (n + 1)) * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * phiFun n r = 1 := by
  have hr0 : 0 < r := hrρ ▸ rho_pos n
  have h1r : 1 - r = 1 / ((n : ℝ) + 2) := by
    rw [hrρ]; unfold rho; field_simp; ring
  unfold phiFun
  rw [h1r]
  have hp : (r : ℝ) ^ (n + 1) ≠ 0 := by positivity
  field_simp

/-- **`lem:star-polynomial-bound`** for `r = r_k`. -/
theorem poly_bound_rho {n : ℕ} {r : ℝ} (hrρ : r = rho n) :
    ∀ x ∈ Set.Icc (0:ℝ) 1,
      0 ≤ Zfun n (1 / (((n : ℝ) + 1) * r ^ (n + 1))) r x ∧
      (Zfun n (1 / (((n : ℝ) + 1) * r ^ (n + 1))) r x = 0 ↔ x = r) := by
  have hr0 : 0 < r := hrρ ▸ rho_pos n
  have hr1 : r < 1 := hrρ ▸ rho_lt_one n
  have hlam : (0:ℝ) < 1 / (((n : ℝ) + 1) * r ^ (n + 1)) := by positivity
  exact poly_bound_one hr0 hr1 hrρ hlam (lam_rho_mul hrρ) (ZDeriv_self hr0 hr1)
    (Zfun_self hr0 hr1)


/-! ### Reformulations -/

theorem Zfun_nonneg_iff (n : ℕ) (lam r x : ℝ) :
    0 ≤ Zfun n lam r x ↔ lam * tangentRemainder (n + 2) x r ≤ Jp r x := sub_nonneg

theorem Zfun_eq_zero_iff (n : ℕ) (lam r x : ℝ) :
    Zfun n lam r x = 0 ↔ Jp r x = lam * tangentRemainder (n + 2) x r := sub_eq_zero

theorem Zfun_neg_iff (n : ℕ) (lam r x : ℝ) :
    Zfun n lam r x < 0 ↔ Jp r x < lam * tangentRemainder (n + 2) x r := sub_neg

theorem continuousOn_ZDeriv2 (n : ℕ) (lam : ℝ) :
    ContinuousOn (ZDeriv2 n lam) (Set.Ioo (0:ℝ) 1) := by
  unfold ZDeriv2 Jp''
  refine ContinuousOn.sub (ContinuousOn.div continuousOn_const (by fun_prop) ?_) (by fun_prop)
  intro x hx
  have h1 : (0:ℝ) < 1 - x := by linarith [hx.2]
  exact ne_of_gt (mul_pos hx.1 h1)

/-- If `λ k(k-1) φ_n(r) > 1`, then `Z_λ < 0` somewhere in `(r,1)`: the bound of
`lem:star-polynomial-bound` fails for any larger constant. -/
theorem exists_Zfun_neg {n : ℕ} {lam r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (h : 1 < lam * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * phiFun n r) :
    ∃ u ∈ Set.Ioo r 1, Zfun n lam r u < 0 := by
  have hneg : ZDeriv2 n lam r < 0 := ZDeriv2_neg hr0 hr1 h
  have hcont : ContinuousAt (ZDeriv2 n lam) r :=
    (continuousOn_ZDeriv2 n lam).continuousAt (Ioo_mem_nhds hr0 hr1)
  have hev : ∀ᶠ x in nhds r, ZDeriv2 n lam x < 0 := hcont.eventually (eventually_lt_nhds hneg)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨d, hd0, hdε, hd1⟩ : ∃ d : ℝ, 0 < d ∧ d < ε ∧ d < 1 - r := by
    refine ⟨min ε (1 - r) / 2, by positivity, ?_, ?_⟩
    · have := min_le_left ε (1 - r); linarith
    · have := min_le_right ε (1 - r); linarith
  obtain ⟨b, hbdef⟩ : ∃ b, b = r + d := ⟨_, rfl⟩
  have hrb : r < b := by rw [hbdef]; linarith
  have hb1 : b < 1 := by rw [hbdef]; linarith
  have hsub : Set.Icc r b ⊆ Set.Ioo (0:ℝ) 1 := fun y hy => ⟨hr0.trans_le hy.1, hy.2.trans_lt hb1⟩
  have hZ2 : ∀ x ∈ Set.Ioo r b, ZDeriv2 n lam x < 0 := by
    intro x hx
    refine hball ?_
    rw [Real.dist_eq, abs_of_pos (by linarith [hx.1])]
    rw [hbdef] at hx
    linarith [hx.2]
  have hantiD : StrictAntiOn (ZDeriv n lam r) (Set.Icc r b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) (continuousOn_ZDeriv hr0 hr1 hsub) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' := hsub ⟨hx.1.le, hx.2.le⟩
    rw [(hasDerivAt_ZDeriv hr0 hr1 hx'.1 hx'.2).deriv]
    exact hZ2 x hx
  have hDneg : ∀ x ∈ Set.Ioc r b, ZDeriv n lam r x < 0 := by
    intro x hx
    have hlt := hantiD ⟨le_rfl, hrb.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
    rwa [ZDeriv_self hr0 hr1] at hlt
  have hantiZ : StrictAntiOn (Zfun n lam r) (Set.Icc r b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      ((continuousOn_Zfun n lam hr0 hr1).mono (fun y hy =>
        ⟨(hr0.le.trans hy.1), hy.2.trans hb1.le⟩)) ?_
    intro x hx
    rw [interior_Icc] at hx
    have hx' := hsub ⟨hx.1.le, hx.2.le⟩
    rw [(hasDerivAt_Zfun hr0 hr1 hx'.1 hx'.2).deriv]
    exact hDneg x ⟨hx.1, hx.2.le⟩
  refine ⟨b, ⟨hrb, hb1⟩, ?_⟩
  have hlt := hantiZ ⟨le_rfl, hrb.le⟩ ⟨hrb.le, le_rfl⟩ hrb
  rwa [Zfun_self hr0 hr1] at hlt

end UpperTailPhaseBoundaries.Stars
