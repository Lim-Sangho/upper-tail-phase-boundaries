import UpperTailPhaseBoundaries.Preliminaries.Support.Finner
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# The two lemmas at the start of `sec:families`

* `Families.integral_degreeMoment_one_rpow_le` — **`lem:marginal`**: for a nonnegative kernel `U`
  and `1 < q ≤ 2`,
  `∫ d_{U,1}(x)^q dx ≤ (M_q(U) + M_1(U)^q)/2`.
  As in the paper, the proof uses the tangent-line remainder
  `C_q(a,b) = a^q - b^q - q b^{q-1}(a-b) = a^q + (q-1) b^q - q a b^{q-1}` of `t ↦ t^q`
  (`Families.bregman q a b`, the Bregman divergence of `t ↦ t^q`), which is **jointly convex** on
  `[0,∞)²` for `1 ≤ q ≤ 2` (`Families.convexOn_bregman`).  The paper checks the Hessian; here
  convexity comes from the Taylor representation
  `C_q(a,b) = q(q-1) ∫₀¹ (1-s)(a-b)²((1-s)b+sa)^{q-2} ds` (`Families.bregman_eq_integral`)
  together with the elementary supremum representation `u²v^{-r} = sup_w (2uw - w² v^r)` of each
  integrand, which avoids second derivatives on the boundary of `[0,∞)²`.  Jensen's inequality
  (`ConvexOn.map_integral_le`) applied in `x` to the pair `x ↦ (U(x,y), d_{U,1}(x))`, integrated
  in `y` and collapsed by the symmetry of `U`, gives
  `M_q(U) - ∫ d_{U,1}^q ≥ ∫ d_{U,1}^q - M_1(U)^q`, which is the claim.

* `Families.integral_degreeMoment_rpow_le` — the form in which `lem:marginal` is used in
  `sec:families`, namely applied to a power `U^r` of the kernel:
  `∫ d_{U,r}(x)^q dx ≤ (M_{rq}(U) + M_r(U)^q)/2`.

* `Families.rootedDensity` and `Families.rootedDensity_le` — **`lem:rooted-regular`**: for a
  `d`-regular graph `B`, an independent set `S ⊆ V(B)` and a nonnegative kernel `U`,
  `ρ_{B,S}(x_S) ≤ M_d(U)^{|V(B)|/2 - |S|} ∏_{s ∈ S} d_{U,d}(x_s)`.
  This is Finner's inequality (the axiom `UpperTailPhaseBoundaries.finner`) with the exponent `d` on
  every edge factor, exactly as in the paper; the pattern is the one of
  `kernel_tDensity_le_moment_maxDegree`, with the factors at the vertices of `S` treated as
  parameters.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory Real Set

namespace Families

/-! ### The Bregman divergence of `t ↦ t^q` -/

/-- `R_q(a,b) = a^q + (q-1) b^q - q a b^{q-1}`. -/
noncomputable def bregman (q a b : ℝ) : ℝ := a ^ q + (q - 1) * b ^ q - q * a * b ^ (q - 1)

/-- The integrand in the Taylor representation of `bregman`. -/
noncomputable def bregmanIntegrand (q a b s : ℝ) : ℝ :=
  (1 - s) * (a - b) ^ 2 * (b + s * (a - b)) ^ (q - 2)

/-- A primitive of `bregmanIntegrand q a b`. -/
noncomputable def bregmanPrimitive (q a b s : ℝ) : ℝ :=
  a * (b + s * (a - b)) ^ (q - 1) / (q - 1) - (b + s * (a - b)) ^ q / q

/-- `bregmanPrimitive q a b` is a primitive of `bregmanIntegrand q a b` wherever the base
`(1-s)b + sa` is positive. -/
theorem hasDerivAt_bregmanPrimitive {q a b s : ℝ} (hq : 1 < q)
    (hv : 0 < b + s * (a - b)) :
    HasDerivAt (bregmanPrimitive q a b) (bregmanIntegrand q a b s) s := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  have hline : HasDerivAt (fun s : ℝ => b + s * (a - b)) (a - b) s := by
    simpa using ((hasDerivAt_id s).mul_const (a - b)).const_add b
  have h1 : HasDerivAt (fun s : ℝ => (b + s * (a - b)) ^ (q - 1))
      ((a - b) * (q - 1) * (b + s * (a - b)) ^ (q - 1 - 1)) s :=
    hline.rpow_const (Or.inl hv.ne')
  have h2 : HasDerivAt (fun s : ℝ => (b + s * (a - b)) ^ q)
      ((a - b) * q * (b + s * (a - b)) ^ (q - 1)) s :=
    hline.rpow_const (Or.inl hv.ne')
  have h : HasDerivAt (bregmanPrimitive q a b)
      (a * ((a - b) * (q - 1) * (b + s * (a - b)) ^ (q - 1 - 1)) / (q - 1) -
        (a - b) * q * (b + s * (a - b)) ^ (q - 1) / q) s :=
    ((h1.const_mul a).div_const (q - 1)).sub (h2.div_const q)
  refine h.congr_deriv ?_
  have hexp : q - 1 - 1 = q - 2 := by ring
  rw [hexp]
  have hv1 : (b + s * (a - b)) ^ (q - 1) = (b + s * (a - b)) * (b + s * (a - b)) ^ (q - 2) := by
    rw [show q - 1 = 1 + (q - 2) by ring, Real.rpow_add hv, Real.rpow_one]
  rw [bregmanIntegrand, hv1]
  field_simp
  ring
/-- `a · a^{q-1} = a^q` for `a ≥ 0` and `q > 1`. -/
theorem self_mul_rpow_sub_one {a q : ℝ} (ha : 0 ≤ a) (hq : 1 < q) : a * a ^ (q - 1) = a ^ q := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    ring
  · nth_rewrite 1 [← Real.rpow_one a]
    rw [← Real.rpow_add ha']
    congr 1
    ring

/-- `bregmanPrimitive q a b` is continuous on `[0,1]` (the exponents `q` and `q-1` are
positive). -/
theorem continuousOn_bregmanPrimitive {q a b : ℝ} (hq : 1 < q) :
    ContinuousOn (bregmanPrimitive q a b) (Icc 0 1) := by
  have hline : ContinuousOn (fun s : ℝ => b + s * (a - b)) (Icc 0 1) := by fun_prop
  have h1 : ContinuousOn (fun s : ℝ => (b + s * (a - b)) ^ (q - 1)) (Icc 0 1) :=
    hline.rpow_const fun x _ => Or.inr (by linarith)
  have h2 : ContinuousOn (fun s : ℝ => (b + s * (a - b)) ^ q) (Icc 0 1) :=
    hline.rpow_const fun x _ => Or.inr (by linarith)
  exact ((continuousOn_const.mul h1).div_const _).sub (h2.div_const _)

/-- The Taylor integrand is nonnegative on `[0,1]` for `a, b ≥ 0`. -/
theorem bregmanIntegrand_nonneg {q a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) : 0 ≤ bregmanIntegrand q a b s := by
  have hv : 0 ≤ b + s * (a - b) := by nlinarith
  have := Real.rpow_nonneg hv (q - 2)
  have : (0:ℝ) ≤ (1 - s) * (a - b) ^ 2 := by positivity
  unfold bregmanIntegrand
  positivity

/-- On `(0,1)` the base `b + s(a-b) = (1-s)b + sa` is positive unless `a = b = 0`. -/
theorem bregman_base_pos {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : ¬(a = 0 ∧ b = 0))
    (hs : s ∈ Ioo (0:ℝ) 1) : 0 < b + s * (a - b) := by
  obtain ⟨hs0, hs1⟩ := hs
  rcases eq_or_lt_of_le ha with ha' | ha'
  · have hb' : 0 < b := by
      rcases eq_or_lt_of_le hb with hb' | hb'
      · exact absurd ⟨ha'.symm, hb'.symm⟩ hab
      · exact hb'
    nlinarith
  · nlinarith

/-- The Taylor integrand is integrable on `[0,1]`; the singularity at an endpoint is integrable
because `q - 2 > -1`. -/
theorem intervalIntegrable_bregmanIntegrand {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (bregmanIntegrand q a b) volume 0 1 := by
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have h : bregmanIntegrand q 0 0 = fun _ => (0:ℝ) := by
      funext s; simp [bregmanIntegrand]
    rw [h]
    exact intervalIntegrable_const
  · refine intervalIntegral.intervalIntegrable_deriv_of_nonneg
      (g := bregmanPrimitive q a b) ?_ ?_ ?_
    · rw [Set.uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]
      exact continuousOn_bregmanPrimitive hq
    · intro s hs
      rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)] at hs
      exact hasDerivAt_bregmanPrimitive hq (bregman_base_pos ha hb hab hs)
    · intro s hs
      rw [min_eq_left (by norm_num : (0:ℝ) ≤ 1), max_eq_right (by norm_num : (0:ℝ) ≤ 1)] at hs
      exact bregmanIntegrand_nonneg ha hb hs.1.le hs.2.le

/-- **Taylor representation of the Bregman divergence**:
`R_q(a,b) = q(q-1) ∫₀¹ (1-s) (a-b)² ((1-s)b + sa)^{q-2} ds`. -/
theorem bregman_eq_integral {q a b : ℝ} (hq : 1 < q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    q * (q - 1) * ∫ s in (0:ℝ)..1, bregmanIntegrand q a b s = bregman q a b := by
  have hq0 : q ≠ 0 := by linarith
  have hq1 : q - 1 ≠ 0 := by linarith
  by_cases hab : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := hab
    have h : bregmanIntegrand q 0 0 = fun _ => (0:ℝ) := by
      funext s; simp [bregmanIntegrand]
    rw [h, bregman, Real.zero_rpow hq0, Real.zero_rpow hq1]
    simp
  · have hFTC : ∫ s in (0:ℝ)..1, bregmanIntegrand q a b s
        = bregmanPrimitive q a b 1 - bregmanPrimitive q a b 0 := by
      refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by norm_num) ?_ ?_ ?_
      · exact continuousOn_bregmanPrimitive hq
      · intro s hs
        exact (hasDerivAt_bregmanPrimitive hq (bregman_base_pos ha hb hab hs)).hasDerivWithinAt
      · exact intervalIntegrable_bregmanIntegrand hq ha hb
    rw [hFTC, bregmanPrimitive, bregmanPrimitive]
    rw [show b + (1:ℝ) * (a - b) = a by ring, show b + (0:ℝ) * (a - b) = b by ring]
    rw [bregman, ← self_mul_rpow_sub_one ha hq]
    field_simp
    ring

/-! ### Joint convexity of the Bregman divergence -/

/-- The elementary inequality behind the joint convexity of `(u,v) ↦ u²/v^r`:
it is a supremum of the jointly convex functions `(u,v) ↦ 2uw - w² v^r`. -/
theorem sq_mul_inv_le_of_convex_comb {u₁ W₁ u₂ W₂ u W lam mu : ℝ} (hW₁ : 0 ≤ W₁)
    (hW₂ : 0 ≤ W₂) (hW : 0 < W) (h₁ : W₁ = 0 → u₁ = 0) (h₂ : W₂ = 0 → u₂ = 0)
    (hu : u = lam * u₁ + mu * u₂) (hconc : lam * W₁ + mu * W₂ ≤ W) (hl : 0 ≤ lam)
    (hm : 0 ≤ mu) :
    u ^ 2 * W⁻¹ ≤ lam * (u₁ ^ 2 * W₁⁻¹) + mu * (u₂ ^ 2 * W₂⁻¹) := by
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = u / W := ⟨_, rfl⟩
  have key : ∀ x Y : ℝ, 0 ≤ Y → (Y = 0 → x = 0) → 2 * x * w - w ^ 2 * Y ≤ x ^ 2 * Y⁻¹ := by
    intro x Y hY hxY
    rcases eq_or_lt_of_le hY with hY0 | hY0
    · rw [← hY0, hxY hY0.symm]
      simp
    · have hexp : x ^ 2 * Y⁻¹ - (2 * x * w - w ^ 2 * Y) = (x - w * Y) ^ 2 * Y⁻¹ := by
        field_simp
        ring
      nlinarith [sq_nonneg (x - w * Y), inv_pos.mpr hY0, mul_nonneg (sq_nonneg (x - w * Y))
        (inv_pos.mpr hY0).le]
  have k1 := key u₁ W₁ hW₁ h₁
  have k2 := key u₂ W₂ hW₂ h₂
  have hlhs : u ^ 2 * W⁻¹ = 2 * u * w - w ^ 2 * W := by
    rw [hw]
    field_simp
    ring
  calc u ^ 2 * W⁻¹ = 2 * u * w - w ^ 2 * W := hlhs
    _ ≤ 2 * u * w - w ^ 2 * (lam * W₁ + mu * W₂) := by
        nlinarith [sq_nonneg w]
    _ = lam * (2 * u₁ * w - w ^ 2 * W₁) + mu * (2 * u₂ * w - w ^ 2 * W₂) := by
        rw [hu]; ring
    _ ≤ lam * (u₁ ^ 2 * W₁⁻¹) + mu * (u₂ ^ 2 * W₂⁻¹) := by
        have := mul_le_mul_of_nonneg_left k1 hl
        have := mul_le_mul_of_nonneg_left k2 hm
        linarith

/-- The integrand `(a,b) ↦ (1-s)(a-b)²((1-s)b+sa)^{q-2}` is jointly convex on the closed
quadrant for `1 < q ≤ 2` and `0 < s < 1`. -/
theorem convexOn_bregmanIntegrand {q s : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2)
    (hs : s ∈ Ioo (0:ℝ) 1) :
    ConvexOn ℝ (Ici (0:ℝ) ×ˢ Ici (0:ℝ)) fun p : ℝ × ℝ => bregmanIntegrand q p.1 p.2 s := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ lam mu hl hm hlm
  simp only [Set.mem_prod, Set.mem_Ici] at hp₁ hp₂
  obtain ⟨ha₁, hb₁⟩ := hp₁
  obtain ⟨ha₂, hb₂⟩ := hp₂
  obtain ⟨hs0, hs1⟩ := hs
  simp only [bregmanIntegrand, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  -- the three bases
  have hv₁ : (0:ℝ) ≤ b₁ + s * (a₁ - b₁) := by nlinarith
  have hv₂ : (0:ℝ) ≤ b₂ + s * (a₂ - b₂) := by nlinarith
  have hvmix : lam * b₁ + mu * b₂ + s * (lam * a₁ + mu * a₂ - (lam * b₁ + mu * b₂))
      = lam * (b₁ + s * (a₁ - b₁)) + mu * (b₂ + s * (a₂ - b₂)) := by ring
  have hs1' : (0:ℝ) < 1 - s := by linarith
  rw [hvmix]
  -- reduce to the convexity of `(u,v) ↦ u² v^{q-2}`
  have humix : lam * a₁ + mu * a₂ - (lam * b₁ + mu * b₂)
      = lam * (a₁ - b₁) + mu * (a₂ - b₂) := by ring
  rw [humix]
  have main : (lam * (a₁ - b₁) + mu * (a₂ - b₂)) ^ 2 *
        (lam * (b₁ + s * (a₁ - b₁)) + mu * (b₂ + s * (a₂ - b₂))) ^ (q - 2)
      ≤ lam * ((a₁ - b₁) ^ 2 * (b₁ + s * (a₁ - b₁)) ^ (q - 2))
        + mu * ((a₂ - b₂) ^ 2 * (b₂ + s * (a₂ - b₂)) ^ (q - 2)) := by
    rcases eq_or_lt_of_le hq2 with hq2' | hq2'
    · -- `q = 2`: the square function
      subst hq2'
      simp only [sub_self, Real.rpow_zero, mul_one]
      nlinarith [sq_nonneg (a₁ - b₁ - (a₂ - b₂)), mul_nonneg hl hm]
    · -- `q < 2`: write `v^{q-2} = (v^{2-q})⁻¹` and use `sq_mul_inv_le_of_convex_comb`
      have hr0 : (0:ℝ) < 2 - q := by linarith
      have hr1 : (2:ℝ) - q ≤ 1 := by linarith
      have hinv : ∀ v : ℝ, 0 ≤ v → v ^ (q - 2) = (v ^ (2 - q))⁻¹ := by
        intro v hv
        rw [show q - 2 = -(2 - q) by ring, Real.rpow_neg hv]
      have hvm : (0:ℝ) ≤ lam * (b₁ + s * (a₁ - b₁)) + mu * (b₂ + s * (a₂ - b₂)) := by positivity
      rw [hinv _ hvm, hinv _ hv₁, hinv _ hv₂]
      by_cases hz : lam * (b₁ + s * (a₁ - b₁)) + mu * (b₂ + s * (a₂ - b₂)) = 0
      · rw [hz, Real.zero_rpow (by linarith)]
        have h1 : (0:ℝ) ≤ lam * ((a₁ - b₁) ^ 2 * ((b₁ + s * (a₁ - b₁)) ^ (2 - q))⁻¹) := by
          have := Real.rpow_nonneg hv₁ (2 - q)
          positivity
        have h2 : (0:ℝ) ≤ mu * ((a₂ - b₂) ^ 2 * ((b₂ + s * (a₂ - b₂)) ^ (2 - q))⁻¹) := by
          have := Real.rpow_nonneg hv₂ (2 - q)
          positivity
        simp only [inv_zero, mul_zero]
        linarith
      · have hWpos : (0:ℝ) < (lam * (b₁ + s * (a₁ - b₁)) + mu * (b₂ + s * (a₂ - b₂))) ^ (2 - q) :=
          Real.rpow_pos_of_pos (lt_of_le_of_ne hvm (Ne.symm hz)) _
        have hconc := (Real.concaveOn_rpow hr0.le hr1).2 (Set.mem_Ici.2 hv₁) (Set.mem_Ici.2 hv₂)
          hl hm hlm
        simp only [smul_eq_mul] at hconc
        refine sq_mul_inv_le_of_convex_comb (Real.rpow_nonneg hv₁ _) (Real.rpow_nonneg hv₂ _) hWpos
          ?_ ?_ rfl hconc hl hm
        · intro hz₁
          have : b₁ + s * (a₁ - b₁) = 0 := by
            by_contra hne
            exact absurd hz₁ (ne_of_gt (Real.rpow_pos_of_pos
              (lt_of_le_of_ne hv₁ (Ne.symm hne)) _))
          have ha : a₁ = 0 ∧ b₁ = 0 := by constructor <;> nlinarith
          rw [ha.1, ha.2]; ring
        · intro hz₂
          have : b₂ + s * (a₂ - b₂) = 0 := by
            by_contra hne
            exact absurd hz₂ (ne_of_gt (Real.rpow_pos_of_pos
              (lt_of_le_of_ne hv₂ (Ne.symm hne)) _))
          have ha : a₂ = 0 ∧ b₂ = 0 := by constructor <;> nlinarith
          rw [ha.1, ha.2]; ring
  calc (1 - s) * (lam * (a₁ - b₁) + mu * (a₂ - b₂)) ^ 2 *
        (lam * (b₁ + s * (a₁ - b₁)) + mu * (b₂ + s * (a₂ - b₂))) ^ (q - 2)
      = (1 - s) * ((lam * (a₁ - b₁) + mu * (a₂ - b₂)) ^ 2 *
        (lam * (b₁ + s * (a₁ - b₁)) + mu * (b₂ + s * (a₂ - b₂))) ^ (q - 2)) := by ring
    _ ≤ (1 - s) * (lam * ((a₁ - b₁) ^ 2 * (b₁ + s * (a₁ - b₁)) ^ (q - 2))
        + mu * ((a₂ - b₂) ^ 2 * (b₂ + s * (a₂ - b₂)) ^ (q - 2))) :=
        mul_le_mul_of_nonneg_left main hs1'.le
    _ = lam • ((1 - s) * (a₁ - b₁) ^ 2 * (b₁ + s * (a₁ - b₁)) ^ (q - 2))
        + mu • ((1 - s) * (a₂ - b₂) ^ 2 * (b₂ + s * (a₂ - b₂)) ^ (q - 2)) := by
        simp only [smul_eq_mul]; ring

/-- **The Bregman divergence of `t ↦ t^q` is jointly convex on `[0,∞)²` for `1 < q ≤ 2`.**
This is the analytic heart of `lem:marginal`. -/
theorem convexOn_bregman {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    ConvexOn ℝ (Ici (0:ℝ) ×ˢ Ici (0:ℝ)) fun p : ℝ × ℝ => bregman q p.1 p.2 := by
  refine ⟨(convex_Ici 0).prod (convex_Ici 0), ?_⟩
  rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ lam mu hl hm hlm
  have hmem₁ : ((a₁, b₁) : ℝ × ℝ) ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ) := hp₁
  have hmem₂ : ((a₂, b₂) : ℝ × ℝ) ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ) := hp₂
  simp only [Set.mem_prod, Set.mem_Ici] at hp₁ hp₂
  obtain ⟨ha₁, hb₁⟩ := hp₁
  obtain ⟨ha₂, hb₂⟩ := hp₂
  have hamix : (0:ℝ) ≤ lam * a₁ + mu * a₂ := by positivity
  have hbmix : (0:ℝ) ≤ lam * b₁ + mu * b₂ := by positivity
  have hq0 : (0:ℝ) < q * (q - 1) := by nlinarith
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  rw [← bregman_eq_integral hq1 hamix hbmix, ← bregman_eq_integral hq1 ha₁ hb₁,
    ← bregman_eq_integral hq1 ha₂ hb₂]
  have hi₁ := intervalIntegrable_bregmanIntegrand hq1 ha₁ hb₁
  have hi₂ := intervalIntegrable_bregmanIntegrand hq1 ha₂ hb₂
  have hI : (∫ s in (0:ℝ)..1, bregmanIntegrand q (lam * a₁ + mu * a₂) (lam * b₁ + mu * b₂) s)
      ≤ lam * (∫ s in (0:ℝ)..1, bregmanIntegrand q a₁ b₁ s)
        + mu * (∫ s in (0:ℝ)..1, bregmanIntegrand q a₂ b₂ s) := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi₁.const_mul lam) (hi₂.const_mul mu)]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      (intervalIntegrable_bregmanIntegrand hq1 hamix hbmix)
      ((hi₁.const_mul lam).add (hi₂.const_mul mu)) ?_
    intro s hs
    have h := (convexOn_bregmanIntegrand hq1 hq2 hs).2 hmem₁ hmem₂ hl hm hlm
    simpa only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] using h
  have := mul_le_mul_of_nonneg_left hI hq0.le
  nlinarith [this]

/-- The Bregman divergence is continuous on `ℝ²` for `q > 1`. -/
theorem continuous_bregman {q : ℝ} (hq1 : 1 < q) :
    Continuous fun p : ℝ × ℝ => bregman q p.1 p.2 := by
  have hc : Continuous fun x : ℝ => x ^ q :=
    continuous_iff_continuousAt.2 fun x => Real.continuousAt_rpow_const x q (Or.inr (by linarith))
  have hc' : Continuous fun x : ℝ => x ^ (q - 1) :=
    continuous_iff_continuousAt.2 fun x =>
      Real.continuousAt_rpow_const x (q - 1) (Or.inr (by linarith))
  exact ((hc.comp continuous_fst).add (continuous_const.mul (hc.comp continuous_snd))).sub
    ((continuous_const.mul continuous_fst).mul (hc'.comp continuous_snd))

/-- A uniform bound for the Bregman divergence on `[0,C]²`. -/
theorem abs_bregman_le {q a b C : ℝ} (hq1 : 1 < q) (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (haC : a ≤ C) (hbC : b ≤ C) :
    |bregman q a b| ≤ C ^ q + (q - 1) * C ^ q + q * C * C ^ (q - 1) := by
  have h1 : a ^ q ≤ C ^ q := Real.rpow_le_rpow ha haC (by linarith)
  have h2 : b ^ q ≤ C ^ q := Real.rpow_le_rpow hb hbC (by linarith)
  have h3 : b ^ (q - 1) ≤ C ^ (q - 1) := Real.rpow_le_rpow hb hbC (by linarith)
  have h1' : (0:ℝ) ≤ a ^ q := Real.rpow_nonneg ha q
  have h2' : (0:ℝ) ≤ b ^ q := Real.rpow_nonneg hb q
  have h3' : (0:ℝ) ≤ b ^ (q - 1) := Real.rpow_nonneg hb (q - 1)
  have hCq : (0:ℝ) ≤ C ^ q := Real.rpow_nonneg hC0 q
  have hCq1 : (0:ℝ) ≤ C ^ (q - 1) := Real.rpow_nonneg hC0 (q - 1)
  have hprod : a * b ^ (q - 1) ≤ C * C ^ (q - 1) := mul_le_mul haC h3 h3' hC0
  have hprod0 : (0:ℝ) ≤ a * b ^ (q - 1) := mul_nonneg ha h3'
  rw [abs_le]
  refine ⟨?_, ?_⟩ <;> unfold bregman <;> nlinarith

/-! ### `lem:marginal` -/

section Marginal

variable (U : Kernel)

/-- Every kernel has a nonnegative uniform bound. -/
theorem kernel_exists_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |U.toFun x y| ≤ C := by
  obtain ⟨C, hC⟩ := U.bdd'
  exact ⟨C, (abs_nonneg _).trans (hC 0 0), hC⟩

/-- Each section `y ↦ U(x,y)^r` is measurable. -/
theorem kernel_measurable_section_rpow (r x : ℝ) : Measurable fun y => U.toFun x y ^ r :=
  (U.meas'.comp measurable_prodMk_left).pow_const r

/-- `d_{U,r}` is measurable. -/
theorem kernel_measurable_degreeMoment (r : ℝ) : Measurable (U.degreeMoment r) :=
  ((U.meas'.pow_const r).stronglyMeasurable.integral_prod_right' (ν := unitμ)).measurable

/-- `d_{U,r}(x) ≥ 0` for a nonnegative kernel. -/
theorem kernel_degreeMoment_nonneg (hU : ∀ x y, 0 ≤ U.toFun x y) (r x : ℝ) :
    0 ≤ U.degreeMoment r x :=
  integral_nonneg fun y => Real.rpow_nonneg (hU x y) r

/-- Each section `y ↦ U(x,y)^r` is integrable. -/
theorem kernel_integrable_section_rpow (hU : ∀ x y, 0 ≤ U.toFun x y) {C : ℝ}
    (hC : ∀ x y, U.toFun x y ≤ C) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    Integrable (fun y => U.toFun x y ^ r) unitμ :=
  integrable_of_abs_le (kernel_measurable_section_rpow U r x) (C ^ r) fun y => by
    rw [abs_of_nonneg (Real.rpow_nonneg (hU x y) r)]
    exact Real.rpow_le_rpow (hU x y) (hC x y) hr

/-- `d_{U,r}(x) ≤ C^r` when `0 ≤ U ≤ C`. -/
theorem kernel_degreeMoment_le (hU : ∀ x y, 0 ≤ U.toFun x y) {C : ℝ}
    (hC : ∀ x y, U.toFun x y ≤ C) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    U.degreeMoment r x ≤ C ^ r := by
  have h := integral_mono (kernel_integrable_section_rpow U hU hC hr x)
    (integrable_const (C ^ r)) fun y => Real.rpow_le_rpow (hU x y) (hC x y) hr
  simpa [Kernel.degreeMoment] using h

/-- `∫ U(x,y) dx = d_{U,1}(y)`, by symmetry of `U`. -/
theorem kernel_integral_fst_eq_degreeMoment (y : ℝ) :
    ∫ x, U.toFun x y ∂unitμ = U.degreeMoment 1 y := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show U.toFun x y = U.toFun y x ^ (1:ℝ)
  rw [Real.rpow_one, U.symm']

/-- `M_1(U) = ∫ d_{U,1}`. -/
theorem kernel_moment_one_eq (hU : ∀ x y, 0 ≤ U.toFun x y) {C : ℝ}
    (hC : ∀ x y, U.toFun x y ≤ C) :
    U.moment 1 = ∫ x, U.degreeMoment 1 x ∂unitμ := by
  have hint : Integrable (fun z : ℝ × ℝ => U.toFun z.1 z.2 ^ (1:ℝ)) (unitμ.prod unitμ) :=
    integrable_of_abs_le (U.meas'.pow_const 1) C fun z => by
      rw [Real.rpow_one, abs_of_nonneg (hU z.1 z.2)]
      exact hC z.1 z.2
  show (∫ z, U.toFun z.1 z.2 ^ (1:ℝ) ∂gμ) = _
  rw [gμ, integral_prod _ hint]
  rfl

/-- **`lem:marginal` (Lemma 6.2).**  For a nonnegative kernel `U` and `1 < q ≤ 2`,
`∫₀¹ d_{U,1}(x)^q dx ≤ (M_q(U) + M_1(U)^q)/2`. -/
theorem integral_degreeMoment_one_rpow_le (hU : ∀ x y, 0 ≤ U.toFun x y)
    {q : ℝ} (hq1 : 1 < q) (hq2 : q ≤ 2) :
    ∫ x, U.degreeMoment 1 x ^ q ∂unitμ ≤ (U.moment q + U.moment 1 ^ q) / 2 := by
  obtain ⟨C, hC0, hCabs⟩ := kernel_exists_bound U
  have hC : ∀ x y, U.toFun x y ≤ C := fun x y => (le_abs_self _).trans (hCabs x y)
  have hdnn : ∀ x, 0 ≤ U.degreeMoment 1 x := kernel_degreeMoment_nonneg U hU 1
  have hdle : ∀ x, U.degreeMoment 1 x ≤ C := fun x => by
    have h := kernel_degreeMoment_le U hU hC (r := 1) zero_le_one x
    rwa [Real.rpow_one] at h
  have hdmeas : Measurable (U.degreeMoment 1) := kernel_measurable_degreeMoment U 1
  have hM1 : U.moment 1 = ∫ x, U.degreeMoment 1 x ∂unitμ := kernel_moment_one_eq U hU hC
  have hM1nn : 0 ≤ U.moment 1 := U.moment_nonneg hU 1
  have hdint : Integrable (U.degreeMoment 1) unitμ :=
    integrable_of_abs_le hdmeas C fun x => by rw [abs_of_nonneg (hdnn x)]; exact hdle x
  have hM1le : U.moment 1 ≤ C := by
    rw [hM1]
    simpa using integral_mono hdint (integrable_const C) hdle
  -- a uniform bound for the Bregman divergence on the relevant range
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ C → b ≤ C → |bregman q a b| ≤ B :=
    ⟨C ^ q + (q - 1) * C ^ q + q * C * C ^ (q - 1),
      fun a b ha hb haC hbC => abs_bregman_le hq1 hC0 ha hb haC hbC⟩
  have hbregmeas : Measurable fun p : ℝ × ℝ => bregman q p.1 p.2 :=
    (continuous_bregman hq1).measurable
  -- the function `Φ (y,x) = R_q(U(x,y), d(x))`
  have hΦmeas : Measurable fun z : ℝ × ℝ =>
      bregman q (U.toFun z.2 z.1) (U.degreeMoment 1 z.2) := by
    refine hbregmeas.comp (Measurable.prodMk ?_ (hdmeas.comp measurable_snd))
    exact U.meas'.comp measurable_swap
  have hΦint : Integrable (fun z : ℝ × ℝ =>
      bregman q (U.toFun z.2 z.1) (U.degreeMoment 1 z.2)) (unitμ.prod unitμ) :=
    integrable_of_abs_le hΦmeas B fun z =>
      hB _ _ (hU z.2 z.1) (hdnn z.2) (hC z.2 z.1) (hdle z.2)
  -- **Jensen's inequality** in `x`, for each fixed `y`
  have hjensen : ∀ y, bregman q (U.degreeMoment 1 y) (U.moment 1)
      ≤ ∫ x, bregman q (U.toFun x y) (U.degreeMoment 1 x) ∂unitμ := by
    intro y
    have hf1 : Integrable (fun x => U.toFun x y) unitμ :=
      integrable_of_abs_le (U.meas'.comp measurable_prodMk_right) C fun x => by
        rw [abs_of_nonneg (hU x y)]; exact hC x y
    have hgi : Integrable (fun x => bregman q (U.toFun x y) (U.degreeMoment 1 x)) unitμ :=
      integrable_of_abs_le
        (hbregmeas.comp (Measurable.prodMk (U.meas'.comp measurable_prodMk_right) hdmeas)) B
        fun x => hB _ _ (hU x y) (hdnn x) (hC x y) (hdle x)
    have hfs : ∀ᵐ x ∂unitμ,
        ((U.toFun x y, U.degreeMoment 1 x) : ℝ × ℝ) ∈ Ici (0:ℝ) ×ˢ Ici (0:ℝ) :=
      Filter.Eventually.of_forall fun x => ⟨hU x y, hdnn x⟩
    have h := (convexOn_bregman hq1 hq2).map_integral_le
      (continuous_bregman hq1).continuousOn (isClosed_Ici.prod isClosed_Ici)
      hfs (hf1.prodMk hdint) hgi
    simp only [integral_pair hf1 hdint] at h
    rwa [kernel_integral_fst_eq_degreeMoment U y, ← hM1] at h
  -- integrate the Jensen inequality in `y`
  have hLint : Integrable (fun y => bregman q (U.degreeMoment 1 y) (U.moment 1)) unitμ :=
    integrable_of_abs_le (hbregmeas.comp (hdmeas.prodMk measurable_const)) B
      fun y => hB _ _ (hdnn y) hM1nn (hdle y) hM1le
  have hRint : Integrable
      (fun y => ∫ x, bregman q (U.toFun x y) (U.degreeMoment 1 x) ∂unitμ) unitμ :=
    hΦint.integral_prod_left
  have hmono := integral_mono hLint hRint hjensen
  -- the left-hand side collapses to `∫ d^q - M_1^q`
  have hdqint : Integrable (fun x => U.degreeMoment 1 x ^ q) unitμ :=
    integrable_of_abs_le (hdmeas.pow_const q) (C ^ q) fun x => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hdnn x) q)]
      exact Real.rpow_le_rpow (hdnn x) (hdle x) (by linarith)
  have hLval : ∫ y, bregman q (U.degreeMoment 1 y) (U.moment 1) ∂unitμ
      = (∫ x, U.degreeMoment 1 x ^ q ∂unitμ) - U.moment 1 ^ q := by
    have e : ∀ y, bregman q (U.degreeMoment 1 y) (U.moment 1)
        = (U.degreeMoment 1 y ^ q + (q - 1) * U.moment 1 ^ q)
          - (q * U.moment 1 ^ (q - 1)) * U.degreeMoment 1 y := by
      intro y; unfold bregman; ring
    have hf : Integrable
        (fun y => U.degreeMoment 1 y ^ q + (q - 1) * U.moment 1 ^ q) unitμ :=
      hdqint.add (integrable_const _)
    have hg : Integrable
        (fun y => q * U.moment 1 ^ (q - 1) * U.degreeMoment 1 y) unitμ :=
      hdint.const_mul _
    simp only [e]
    rw [integral_sub hf hg, integral_add hdqint (integrable_const _)]
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [integral_const_mul, ← hM1]
    have hkey : U.moment 1 * U.moment 1 ^ (q - 1) = U.moment 1 ^ q :=
      self_mul_rpow_sub_one hM1nn hq1
    nlinarith [hkey]
  -- the right-hand side collapses to `M_q - ∫ d^q`
  have hRval : ∫ y, (∫ x, bregman q (U.toFun x y) (U.degreeMoment 1 x) ∂unitμ) ∂unitμ
      = U.moment q - ∫ x, U.degreeMoment 1 x ^ q ∂unitμ := by
    rw [← integral_prod _ hΦint]
    -- rewrite the integrand using the symmetry of `U`
    have hsw : ∀ z : ℝ × ℝ, bregman q (U.toFun z.2 z.1) (U.degreeMoment 1 z.2)
        = U.toFun z.1 z.2 ^ q + (q - 1) * U.degreeMoment 1 z.2 ^ q
          - q * (U.toFun z.1 z.2 * U.degreeMoment 1 z.2 ^ (q - 1)) := by
      intro z
      rw [bregman, U.symm']
      ring
    simp only [hsw]
    have i1 : Integrable (fun z : ℝ × ℝ => U.toFun z.1 z.2 ^ q) (unitμ.prod unitμ) :=
      integrable_of_abs_le (U.meas'.pow_const q) (C ^ q) fun z => by
        rw [abs_of_nonneg (Real.rpow_nonneg (hU z.1 z.2) q)]
        exact Real.rpow_le_rpow (hU z.1 z.2) (hC z.1 z.2) (by linarith)
    have i2' : Integrable (fun z : ℝ × ℝ => U.degreeMoment 1 z.2 ^ q) (unitμ.prod unitμ) :=
      integrable_of_abs_le ((hdmeas.comp measurable_snd).pow_const q) (C ^ q) fun z => by
        rw [abs_of_nonneg (Real.rpow_nonneg (hdnn z.2) q)]
        exact Real.rpow_le_rpow (hdnn z.2) (hdle z.2) (by linarith)
    have i2 : Integrable (fun z : ℝ × ℝ => (q - 1) * U.degreeMoment 1 z.2 ^ q)
        (unitμ.prod unitμ) := i2'.const_mul _
    have i3' : Integrable
        (fun z : ℝ × ℝ => U.toFun z.1 z.2 * U.degreeMoment 1 z.2 ^ (q - 1))
        (unitμ.prod unitμ) := by
      refine integrable_of_abs_le
        (U.meas'.mul ((hdmeas.comp measurable_snd).pow_const (q - 1))) (C * C ^ (q - 1))
        fun z => ?_
      rw [abs_of_nonneg (mul_nonneg (hU z.1 z.2) (Real.rpow_nonneg (hdnn z.2) _))]
      exact mul_le_mul (hC z.1 z.2)
        (Real.rpow_le_rpow (hdnn z.2) (hdle z.2) (by linarith))
        (Real.rpow_nonneg (hdnn z.2) _) hC0
    have i3 : Integrable
        (fun z : ℝ × ℝ => q * (U.toFun z.1 z.2 * U.degreeMoment 1 z.2 ^ (q - 1)))
        (unitμ.prod unitμ) := i3'.const_mul _
    have j1 : Integrable
        (fun z : ℝ × ℝ => U.toFun z.1 z.2 ^ q + (q - 1) * U.degreeMoment 1 z.2 ^ q)
        (unitμ.prod unitμ) := i1.add i2
    rw [integral_sub j1 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
    -- the three pieces
    have e1 : ∫ z : ℝ × ℝ, U.toFun z.1 z.2 ^ q ∂(unitμ.prod unitμ) = U.moment q := rfl
    have e2 : ∫ z : ℝ × ℝ, U.degreeMoment 1 z.2 ^ q ∂(unitμ.prod unitμ)
        = ∫ x, U.degreeMoment 1 x ^ q ∂unitμ := by
      rw [integral_prod _ i2']
      simp
    have e3 : ∫ z : ℝ × ℝ, U.toFun z.1 z.2 * U.degreeMoment 1 z.2 ^ (q - 1) ∂(unitμ.prod unitμ)
        = ∫ x, U.degreeMoment 1 x ^ q ∂unitμ := by
      rw [integral_prod_symm _ i3']
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      show (∫ x, U.toFun x y * U.degreeMoment 1 y ^ (q - 1) ∂unitμ) = U.degreeMoment 1 y ^ q
      rw [integral_mul_const, kernel_integral_fst_eq_degreeMoment U y,
        self_mul_rpow_sub_one (hdnn y) hq1]
    rw [e1, e2, e3]
    ring
  rw [hLval, hRval] at hmono
  linarith

/-! ### `lem:marginal` for a power of a kernel

The three theorems of `sec:families` apply `lem:marginal` not to `U` itself but to a power
`U^r` (`r = a`, `2`, `3`, `λ₁`, …), for which `d_{U^r,1} = d_{U,r}`, `M_q(U^r) = M_{rq}(U)` and
`M_1(U^r) = M_r(U)`.  `integral_degreeMoment_rpow_le` is that form. -/

/-- The pointwise power `U^r` of a nonnegative kernel, again a kernel. -/
noncomputable def kernelRpow (hU : ∀ x y, 0 ≤ U.toFun x y) {r : ℝ} (hr : 0 ≤ r) : Kernel where
  toFun x y := U.toFun x y ^ r
  symm' x y := by rw [U.symm']
  meas' := U.meas'.pow_const r
  bdd' := by
    obtain ⟨C, hC0, hC⟩ := kernel_exists_bound U
    refine ⟨C ^ r, fun x y => ?_⟩
    rw [abs_of_nonneg (Real.rpow_nonneg (hU x y) r)]
    exact Real.rpow_le_rpow (hU x y) ((le_abs_self _).trans (hC x y)) hr

@[simp] theorem kernelRpow_apply (hU : ∀ x y, 0 ≤ U.toFun x y) {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    (kernelRpow U hU hr).toFun x y = U.toFun x y ^ r := rfl

/-- `d_{U^r,1} = d_{U,r}`. -/
theorem degreeMoment_kernelRpow (hU : ∀ x y, 0 ≤ U.toFun x y) {r : ℝ} (hr : 0 ≤ r) (x : ℝ) :
    (kernelRpow U hU hr).degreeMoment 1 x = U.degreeMoment r x := by
  show (∫ y, (U.toFun x y ^ r) ^ (1:ℝ) ∂unitμ) = ∫ y, U.toFun x y ^ r ∂unitμ
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show (U.toFun x y ^ r) ^ (1:ℝ) = U.toFun x y ^ r
  rw [Real.rpow_one]

/-- `M_t(U^r) = M_{rt}(U)`. -/
theorem moment_kernelRpow (hU : ∀ x y, 0 ≤ U.toFun x y) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    (kernelRpow U hU hr).moment t = U.moment (r * t) := by
  show (∫ z : ℝ × ℝ, (U.toFun z.1 z.2 ^ r) ^ t ∂gμ) = ∫ z : ℝ × ℝ, U.toFun z.1 z.2 ^ (r * t) ∂gμ
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show (U.toFun z.1 z.2 ^ r) ^ t = U.toFun z.1 z.2 ^ (r * t)
  rw [← Real.rpow_mul (hU z.1 z.2)]

/-- **`lem:marginal` for a power kernel.**  For a nonnegative kernel `U`, `r ≥ 0` and
`1 < q ≤ 2`, `∫₀¹ d_{U,r}(x)^q dx ≤ (M_{rq}(U) + M_r(U)^q)/2`. -/
theorem integral_degreeMoment_rpow_le (hU : ∀ x y, 0 ≤ U.toFun x y) {r q : ℝ} (hr : 0 ≤ r)
    (hq1 : 1 < q) (hq2 : q ≤ 2) :
    ∫ x, U.degreeMoment r x ^ q ∂unitμ ≤ (U.moment (r * q) + U.moment r ^ q) / 2 := by
  have h := integral_degreeMoment_one_rpow_le (kernelRpow U hU hr)
    (fun x y => Real.rpow_nonneg (hU x y) r) hq1 hq2
  rw [moment_kernelRpow U hU hr q, moment_kernelRpow U hU hr 1, mul_one] at h
  simpa only [degreeMoment_kernelRpow U hU hr] using h

end Marginal

/-! ### `lem:rooted-regular` -/

section Rooted

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The rooted homomorphism density `ρ_{B,S}(x_S)`** of `lem:rooted-regular`: the integral of
`∏_{ab ∈ E(B)} U(z_a, z_b)` over the coordinates outside `S`, the coordinates in `S` being frozen
at `x`.  The integrand does not depend on the coordinates in `S`, so integrating over all of the
coordinates, as here, gives the same value. -/
noncomputable def rootedDensity (U : Kernel) (B : SimpleGraph V) [DecidableRel B.Adj]
    (S : Finset V) (x : V → ℝ) : ℝ :=
  ∫ z : V → ℝ, ∏ e ∈ B.edgeFinset,
      edgeVal U.toFun U.symm' (fun v => if v ∈ S then x v else z v) e
    ∂(Measure.pi fun _ => unitμ)

/-- `ρ_{B,∅} = t(B,U)`. -/
theorem rootedDensity_empty (U : Kernel) (B : SimpleGraph V) [DecidableRel B.Adj] (x : V → ℝ) :
    rootedDensity U B ∅ x = U.tDensity B := rfl

/-- The rooted density of a nonnegative kernel is nonnegative. -/
theorem rootedDensity_nonneg (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (B : SimpleGraph V)
    [DecidableRel B.Adj] (S : Finset V) (x : V → ℝ) : 0 ≤ rootedDensity U B S x := by
  refine integral_nonneg fun z => Finset.prod_nonneg fun e _ => ?_
  induction e using Sym2.ind with
  | _ a b => exact hU _ _

omit [DecidableEq V] in
/-- The integral over `Measure.pi` of a function of a single coordinate. -/
theorem integral_pi_eval_coord {b : V} {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ z : V → ℝ, g (z b) ∂(Measure.pi fun _ : V => unitμ) = ∫ y, g y ∂unitμ := by
  have hmp : MeasurePreserving (fun z : V → ℝ => z b) (Measure.pi fun _ : V => unitμ) unitμ :=
    measurePreserving_eval (μ := fun _ : V => unitμ) b
  have hmeas : Measurable fun z : V → ℝ => z b := measurable_pi_apply b
  calc ∫ z : V → ℝ, g (z b) ∂(Measure.pi fun _ : V => unitμ)
      = ∫ y, g y ∂(Measure.map (fun z : V → ℝ => z b) (Measure.pi fun _ : V => unitμ)) :=
        (integral_map hmeas.aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ y, g y ∂unitμ := by rw [hmp.map_eq]

/-- **`lem:rooted-regular` (Lemma 6.3).**  Let `B` be `d`-regular, let `S ⊆ V(B)` be an
independent set and let `U ≥ 0` be a kernel.  Then
`ρ_{B,S}(x_S) ≤ M_d(U)^{|V(B)|/2 - |S|} ∏_{s ∈ S} d_{U,d}(x_s)`. -/
theorem rootedDensity_le (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (B : SimpleGraph V)
    [DecidableRel B.Adj] {d : ℕ} (hd : 1 ≤ d) (hreg : ∀ v, B.degree v = d)
    (S : Finset V) (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ B.Adj a b) (x : V → ℝ) :
    rootedDensity U B S x
      ≤ U.moment d ^ ((Fintype.card V : ℝ) / 2 - S.card) * ∏ s ∈ S, U.degreeMoment d (x s) := by
  classical
  have hdR : (1:ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hdpos : (0:ℝ) < (d : ℝ) := by linarith
  obtain ⟨C, hCbdd⟩ := U.bdd'
  -- the data for Finner's inequality
  let A := {e // e ∈ B.edgeFinset}
  let w : (V → ℝ) → V → ℝ := fun z v => if v ∈ S then x v else z v
  let supp : A → Finset V := fun α => Finset.univ.filter fun v => v ∈ (α : Sym2 V) ∧ v ∉ S
  let f : A → (V → ℝ) → ℝ := fun α z => edgeVal U.toFun U.symm' (w z) α
  have hwmeas : ∀ v : V, Measurable fun z : V → ℝ => w z v := by
    intro v
    by_cases hv : v ∈ S
    · simp only [w, if_pos hv]; exact measurable_const
    · simp only [w, if_neg hv]; exact measurable_pi_apply v
  have hmeas : ∀ α, Measurable (f α) := by
    rintro ⟨e, -⟩
    induction e using Sym2.ind with
    | _ a b =>
      show Measurable fun z : V → ℝ => U.toFun (w z a) (w z b)
      exact U.meas'.comp ((hwmeas a).prodMk (hwmeas b))
  have hnonneg : ∀ α z, 0 ≤ f α z := by
    rintro ⟨e, -⟩ z
    induction e using Sym2.ind with
    | _ a b => exact hU _ _
  have hbdd : ∀ α, ∃ D, ∀ z, f α z ≤ D := by
    rintro ⟨e, -⟩
    refine ⟨C, fun z => ?_⟩
    induction e using Sym2.ind with
    | _ a b => exact (le_abs_self _).trans (hCbdd _ _)
  have hdep : ∀ α z z', (∀ i ∈ supp α, z i = z' i) → f α z = f α z' := by
    rintro ⟨e, -⟩ z z'
    induction e using Sym2.ind with
    | _ a b =>
      intro h
      show U.toFun (w z a) (w z b) = U.toFun (w z' a) (w z' b)
      have key : ∀ v : V, v ∈ (s(a, b) : Sym2 V) → w z v = w z' v := by
        intro v hv
        by_cases hvS : v ∈ S
        · simp only [w, if_pos hvS]
        · simp only [w, if_neg hvS]
          refine h v ?_
          simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hv, hvS⟩
      rw [key a (by simp), key b (by simp)]
  have hcover : ∀ i : V, ∑ α ∈ Finset.univ.filter (fun α : A => i ∈ supp α), 1 / (d:ℝ) ≤ 1 := by
    intro i
    rw [Finset.sum_const, nsmul_eq_mul]
    have hcard : (Finset.univ.filter (fun α : A => i ∈ supp α)).card ≤ d := by
      calc (Finset.univ.filter (fun α : A => i ∈ supp α)).card
          ≤ (B.edgeFinset.filter fun e => i ∈ e).card := by
            refine Finset.card_le_card_of_injOn (fun α => α.val) ?_ ?_
            · intro α hα
              simp only [supp, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
                true_and] at hα ⊢
              exact ⟨α.2, hα.1⟩
            · intro α _ β _ h
              exact Subtype.ext h
        _ = B.degree i := by
            rw [← B.incidenceFinset_eq_filter i, SimpleGraph.card_incidenceFinset_eq_degree]
        _ = d := hreg i
    have hcardR : ((Finset.univ.filter (fun α : A => i ∈ supp α)).card : ℝ) ≤ (d:ℝ) := by
      exact_mod_cast hcard
    calc ((Finset.univ.filter (fun α : A => i ∈ supp α)).card : ℝ) * (1 / (d:ℝ))
        ≤ (d:ℝ) * (1 / (d:ℝ)) := by gcongr
      _ = 1 := by field_simp
  have hF := finner supp f (fun _ => (d:ℝ)) (fun _ => hdR) hmeas hnonneg hbdd hdep hcover
  -- the left-hand side is `ρ_{B,S}(x_S)`
  have hL : ∫ z, ∏ α, f α z ∂(Measure.pi fun _ : V => unitμ) = rootedDensity U B S x := by
    unfold rootedDensity
    congr 1
    funext z
    exact Finset.prod_coe_sort B.edgeFinset fun e => edgeVal U.toFun U.symm' (w z) e
  rw [hL] at hF
  -- the moment factor attached to each edge
  let F : Sym2 V → ℝ := fun e =>
    (∫ z : V → ℝ, edgeVal U.toFun U.symm' (w z) e ^ (d:ℝ)
      ∂(Measure.pi fun _ : V => unitμ)) ^ (1 / (d:ℝ))
  have hF2 : rootedDensity U B S x ≤ ∏ e ∈ B.edgeFinset, F e :=
    hF.trans (le_of_eq (Finset.prod_coe_sort B.edgeFinset F))
  refine hF2.trans (le_of_eq ?_)
  have hMnn : 0 ≤ U.moment d := U.moment_nonneg hU d
  have hDnn : ∀ v : ℝ, 0 ≤ U.degreeMoment d v := fun v => kernel_degreeMoment_nonneg U hU d v
  -- an edge with no endpoint in `S` contributes `M_d(U)^{1/d}`
  have hFnot : ∀ e ∈ B.edgeFinset, (¬ ∃ s ∈ S, s ∈ e) → F e = U.moment d ^ (1 / (d:ℝ)) := by
    intro e he hne
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact he.ne
      have haS : a ∉ S := fun h => hne ⟨a, h, by simp⟩
      have hbS : b ∉ S := fun h => hne ⟨b, h, by simp⟩
      have heq : (fun z : V → ℝ => edgeVal U.toFun U.symm' (w z) s(a, b) ^ (d:ℝ))
          = fun z : V → ℝ => (fun p : ℝ × ℝ => U.toFun p.1 p.2 ^ (d:ℝ)) (z a, z b) := by
        funext z
        show U.toFun (w z a) (w z b) ^ (d:ℝ) = _
        simp only [w, if_neg haS, if_neg hbS]
      show (∫ z, edgeVal U.toFun U.symm' (w z) s(a, b) ^ (d:ℝ)
        ∂(Measure.pi fun _ : V => unitμ)) ^ (1 / (d:ℝ)) = _
      rw [heq, integral_pi_pair (g := fun p : ℝ × ℝ => U.toFun p.1 p.2 ^ (d:ℝ)) hab
        (U.meas'.pow_const _)]
      rfl
  -- an edge at `s ∈ S` contributes `d_{U,d}(x_s)^{1/d}`
  have hFinc : ∀ s ∈ S, ∀ e ∈ B.incidenceFinset s,
      F e = U.degreeMoment d (x s) ^ (1 / (d:ℝ)) := by
    intro s hs e he
    rw [SimpleGraph.mem_incidenceFinset] at he
    obtain ⟨hee, hse⟩ := he
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : B.Adj a b := hee
      rcases Sym2.mem_iff.mp hse with rfl | rfl
      · have hbS : b ∉ S := fun hb => hS s hs b hb hadj
        have heq : (fun z : V → ℝ => edgeVal U.toFun U.symm' (w z) s(s, b) ^ (d:ℝ))
            = fun z : V → ℝ => (fun y : ℝ => U.toFun (x s) y ^ (d:ℝ)) (z b) := by
          funext z
          show U.toFun (w z s) (w z b) ^ (d:ℝ) = _
          simp only [w, if_pos hs, if_neg hbS]
        show (∫ z, edgeVal U.toFun U.symm' (w z) s(s, b) ^ (d:ℝ)
          ∂(Measure.pi fun _ : V => unitμ)) ^ (1 / (d:ℝ)) = _
        rw [heq, integral_pi_eval_coord (g := fun y : ℝ => U.toFun (x s) y ^ (d:ℝ))
          ((U.meas'.comp measurable_prodMk_left).pow_const _)]
        rfl
      · have haS : a ∉ S := fun ha => hS a ha s hs hadj
        have heq : (fun z : V → ℝ => edgeVal U.toFun U.symm' (w z) s(a, s) ^ (d:ℝ))
            = fun z : V → ℝ => (fun y : ℝ => U.toFun (x s) y ^ (d:ℝ)) (z a) := by
          funext z
          show U.toFun (w z a) (w z s) ^ (d:ℝ) = _
          simp only [w, if_pos hs, if_neg haS]
          rw [U.symm']
        show (∫ z, edgeVal U.toFun U.symm' (w z) s(a, s) ^ (d:ℝ)
          ∂(Measure.pi fun _ : V => unitμ)) ^ (1 / (d:ℝ)) = _
        rw [heq, integral_pi_eval_coord (g := fun y : ℝ => U.toFun (x s) y ^ (d:ℝ))
          ((U.meas'.comp measurable_prodMk_left).pow_const _)]
        rfl
  -- the edges meeting `S` are the disjoint union of the incidence sets of the `s ∈ S`
  have hPeq : B.edgeFinset.filter (fun e => ∃ s ∈ S, s ∈ e)
      = S.biUnion fun s => B.incidenceFinset s := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_biUnion, SimpleGraph.mem_incidenceFinset,
      SimpleGraph.incidenceSet, Set.mem_sep_iff, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨he, s, hs, hse⟩
      exact ⟨s, hs, he, hse⟩
    · rintro ⟨s, hs, he, hse⟩
      exact ⟨he, s, hs, hse⟩
  have hdisj : ∀ s ∈ S, ∀ t ∈ S, s ≠ t →
      Disjoint (B.incidenceFinset s) (B.incidenceFinset t) := by
    intro s hs t ht hst
    rw [Finset.disjoint_left]
    intro e hes het
    rw [SimpleGraph.mem_incidenceFinset] at hes het
    have hE : e = s(s, t) := (Sym2.mem_and_mem_iff hst).mp ⟨hes.2, het.2⟩
    rw [hE] at hes
    exact hS s hs t ht hes.1
  have hprodP : ∏ e ∈ B.edgeFinset.filter (fun e => ∃ s ∈ S, s ∈ e), F e
      = ∏ s ∈ S, U.degreeMoment d (x s) := by
    rw [hPeq, Finset.prod_biUnion (fun s hs t ht hst => hdisj s hs t ht hst)]
    refine Finset.prod_congr rfl fun s hs => ?_
    rw [Finset.prod_congr rfl (fun e he => hFinc s hs e he), Finset.prod_const,
      SimpleGraph.card_incidenceFinset_eq_degree, hreg s,
      ← Real.rpow_natCast (U.degreeMoment d (x s) ^ (1 / (d:ℝ))) d,
      ← Real.rpow_mul (hDnn (x s)), one_div, inv_mul_cancel₀ (ne_of_gt hdpos), Real.rpow_one]
  have hprodNP : ∏ e ∈ B.edgeFinset.filter (fun e => ¬ ∃ s ∈ S, s ∈ e), F e
      = U.moment d ^ (((B.edgeFinset.filter (fun e => ¬ ∃ s ∈ S, s ∈ e)).card : ℝ) / (d:ℝ)) := by
    rw [Finset.prod_congr rfl (fun e he => hFnot e (Finset.mem_filter.mp he).1
      (Finset.mem_filter.mp he).2), Finset.prod_const,
      ← Real.rpow_natCast (U.moment d ^ (1 / (d:ℝ))) _, ← Real.rpow_mul hMnn]
    congr 1
    field_simp
  -- the exponent
  have hcardP : (B.edgeFinset.filter (fun e => ∃ s ∈ S, s ∈ e)).card = S.card * d := by
    rw [hPeq, Finset.card_biUnion (fun s hs t ht hst => hdisj s hs t ht hst),
      Finset.sum_congr rfl (fun s _ => by
        rw [SimpleGraph.card_incidenceFinset_eq_degree, hreg s]), Finset.sum_const, smul_eq_mul]
  have hsplitcard : (B.edgeFinset.filter (fun e => ∃ s ∈ S, s ∈ e)).card
      + (B.edgeFinset.filter (fun e => ¬ ∃ s ∈ S, s ∈ e)).card = B.edgeFinset.card :=
    Finset.card_filter_add_card_filter_not _
  have hdeg : ∑ v : V, B.degree v = Fintype.card V * d := by
    rw [Finset.sum_congr rfl (fun v _ => hreg v), Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have htwice : Fintype.card V * d = 2 * B.edgeFinset.card := by
    rw [← hdeg]; exact B.sum_degrees_eq_twice_card_edges
  have hcard : (((B.edgeFinset.filter (fun e => ¬ ∃ s ∈ S, s ∈ e)).card : ℝ)) / (d:ℝ)
      = (Fintype.card V : ℝ) / 2 - S.card := by
    have e1 : ((S.card * d : ℕ) : ℝ)
        + (((B.edgeFinset.filter (fun e => ¬ ∃ s ∈ S, s ∈ e)).card : ℕ) : ℝ)
        = ((B.edgeFinset.card : ℕ) : ℝ) := by
      rw [← hcardP]; exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) hsplitcard
    have e2 : ((Fintype.card V : ℕ) : ℝ) * (d:ℝ) = 2 * ((B.edgeFinset.card : ℕ) : ℝ) := by
      exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) htwice
    push_cast at e1
    field_simp
    linarith
  rw [← Finset.prod_filter_mul_prod_filter_not B.edgeFinset (fun e => ∃ s ∈ S, s ∈ e) F,
    hprodP, hprodNP, hcard]
  ring

end Rooted

end Families

end UpperTailPhaseBoundaries
