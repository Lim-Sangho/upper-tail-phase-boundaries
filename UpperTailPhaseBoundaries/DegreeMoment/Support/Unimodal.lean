import Mathlib

/-!
# A unimodality lemma for `(1-u) ∑ a_i u^{k_i}` (`lem:at-most-two-zeros`)

Let `a_i > 0` and let the exponents satisfy `A ≤ k_i ≤ 2A + 1` with `A ≥ 1`.  The function
`Φ(u) = (1-u) P(u)`, `P(u) = ∑_i a_i u^{k_i}`, takes no value three times on `(0,1)`
(`no_three_level_points`).

This is the heart of `lem:at-most-two-zeros`, where `Φ(u) = u(1-u)π''_{H,r}(u)` up to a positive
factor and the exponents are `k_v = d_v - 1`.  The proof follows the paper: with the weighted
power sums `S_j(u) = ∑_i a_i k_i^j u^{k_i}` (so `P = S_0`), a critical point `ξ` of `Φ` is a zero
of `G(u) = S_1(u)/S_0(u) - u/(1-u)` with `ξ ≥ A/(A+1)`.  On `[A/(A+1), 1)` the function `G` is
strictly decreasing, because `G' = (S_2 S_0 - S_1²)/(u S_0²) - 1/(1-u)²`, the variance bound
`S_2 S_0 - S_1² ≤ ((A+1)²/4) S_0²` holds, and `(A+1)²(1-u)² < 4u` there.  So `Φ` has at most one
critical point in `(0,1)`, and Rolle's theorem excludes three equal values.
-/

namespace UpperTailPhaseBoundaries

open Set

variable {ι : Type*} [Fintype ι]

/-- The weighted power sum `S_j(u) = ∑_i a_i k_i^j u^{k_i}`. -/
noncomputable def weightedPowerSum (a : ι → ℝ) (k : ι → ℕ) (j : ℕ) (u : ℝ) : ℝ :=
  ∑ i, a i * (k i : ℝ) ^ j * u ^ k i

/-- The derivative of `S_j`: `∑_i a_i k_i^j k_i u^{k_i - 1}`. -/
noncomputable def weightedPowerSumDeriv (a : ι → ℝ) (k : ι → ℕ) (j : ℕ) (u : ℝ) : ℝ :=
  ∑ i, a i * (k i : ℝ) ^ j * ((k i : ℝ) * u ^ (k i - 1))

/-- `S_j` is differentiable, with derivative `S_j'`. -/
theorem hasDerivAt_weightedPowerSum (a : ι → ℝ) (k : ι → ℕ) (j : ℕ) (u : ℝ) :
    HasDerivAt (weightedPowerSum a k j) (weightedPowerSumDeriv a k j u) u := by
  unfold weightedPowerSum weightedPowerSumDeriv
  exact HasDerivAt.fun_sum fun i _ => (hasDerivAt_pow (k i) u).const_mul _

/-- `u · n u^{n-1} = n u^n`. -/
theorem mul_natCast_mul_pow_sub_one (n : ℕ) (u : ℝ) :
    u * ((n : ℝ) * u ^ (n - 1)) = n * u ^ n := by
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, pow_succ]
    ring

/-- `u S_j'(u) = S_{j+1}(u)`. -/
theorem mul_weightedPowerSumDeriv (a : ι → ℝ) (k : ι → ℕ) (j : ℕ) (u : ℝ) :
    u * weightedPowerSumDeriv a k j u = weightedPowerSum a k (j + 1) u := by
  unfold weightedPowerSum weightedPowerSumDeriv
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := mul_natCast_mul_pow_sub_one (k i) u
  calc u * (a i * (k i : ℝ) ^ j * ((k i : ℝ) * u ^ (k i - 1)))
      = a i * (k i : ℝ) ^ j * (u * ((k i : ℝ) * u ^ (k i - 1))) := by ring
    _ = a i * (k i : ℝ) ^ (j + 1) * u ^ k i := by rw [h]; ring

/-- `S_0(u) > 0` for `u > 0`. -/
theorem weightedPowerSum_zero_pos [Nonempty ι] (a : ι → ℝ) (k : ι → ℕ)
    (ha : ∀ i, 0 < a i) {u : ℝ} (hu : 0 < u) : 0 < weightedPowerSum a k 0 u := by
  unfold weightedPowerSum
  refine Finset.sum_pos (fun i _ => ?_) Finset.univ_nonempty
  rw [pow_zero, mul_one]
  exact mul_pos (ha i) (pow_pos hu _)

/-- `S_1 ≥ A S_0` when every exponent is at least `A`. -/
theorem weightedPowerSum_one_ge (a : ι → ℝ) (k : ι → ℕ) (A : ℕ) (ha : ∀ i, 0 < a i)
    (hkA : ∀ i, A ≤ k i) {u : ℝ} (hu : 0 ≤ u) :
    (A : ℝ) * weightedPowerSum a k 0 u ≤ weightedPowerSum a k 1 u := by
  unfold weightedPowerSum
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hk : (A : ℝ) ≤ k i := by exact_mod_cast hkA i
  have hw : 0 ≤ a i * u ^ k i := mul_nonneg (ha i).le (pow_nonneg hu _)
  nlinarith

/-- **The variance bound.**  If `A ≤ k_i ≤ 2A + 1`, then
`S_2 S_0 - S_1² ≤ ((A+1)²/4) S_0²` for `u ≥ 0`. -/
theorem weightedPowerSum_variance_le (a : ι → ℝ) (k : ι → ℕ) (A : ℕ) (ha : ∀ i, 0 < a i)
    (hkA : ∀ i, A ≤ k i) (hkB : ∀ i, k i ≤ 2 * A + 1) {u : ℝ} (hu : 0 ≤ u) :
    weightedPowerSum a k 2 u * weightedPowerSum a k 0 u - weightedPowerSum a k 1 u ^ 2 ≤
      ((A : ℝ) + 1) ^ 2 / 4 * weightedPowerSum a k 0 u ^ 2 := by
  have hsum : 0 ≤ ∑ i, a i * u ^ k i * (((k i : ℝ) - A) * (2 * A + 1 - k i)) := by
    refine Finset.sum_nonneg fun i _ => ?_
    have h1 : (A : ℝ) ≤ k i := by exact_mod_cast hkA i
    have h2 : (k i : ℝ) ≤ 2 * A + 1 := by exact_mod_cast hkB i
    exact mul_nonneg (mul_nonneg (ha i).le (pow_nonneg hu _))
      (mul_nonneg (by linarith) (by linarith))
  have hexp : ∑ i, a i * u ^ k i * (((k i : ℝ) - A) * (2 * A + 1 - k i)) =
      (3 * A + 1) * weightedPowerSum a k 1 u - A * (2 * A + 1) * weightedPowerSum a k 0 u -
        weightedPowerSum a k 2 u := by
    unfold weightedPowerSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hP : 0 ≤ weightedPowerSum a k 0 u := by
    unfold weightedPowerSum
    exact Finset.sum_nonneg fun i _ => by
      simp only [pow_zero, mul_one]; exact mul_nonneg (ha i).le (pow_nonneg hu _)
  rw [hexp] at hsum
  have hmul := mul_nonneg hsum hP
  nlinarith [sq_nonneg (2 * weightedPowerSum a k 1 u - (3 * A + 1) * weightedPowerSum a k 0 u)]

/-- `(A+1)²(1-x)² < 4x` for `x < 1`, `x(A+1) ≥ A`, `A ≥ 1`. -/
theorem sq_mul_one_sub_sq_lt {A x : ℝ} (hA : 1 ≤ A) (hx1 : x < 1) (hxA : A ≤ x * (A + 1)) :
    (A + 1) ^ 2 * (1 - x) ^ 2 < 4 * x := by
  have hs : (A + 1) * (1 - x) ≤ 1 := by linarith
  have hs0 : 0 ≤ (A + 1) * (1 - x) := mul_nonneg (by linarith) (by linarith)
  have hsq : ((A + 1) * (1 - x)) ^ 2 ≤ 1 := by nlinarith
  have hhalf : 1 - x ≤ 1 / 2 := by nlinarith
  nlinarith

/-- The function `G(u) = S_1(u)/S_0(u) - u/(1-u)` has derivative
`(S_1' S_0 - S_1 S_0')/S_0² - 1/(1-u)²`. -/
theorem hasDerivAt_logDerivGap (a : ι → ℝ) (k : ι → ℕ) {u : ℝ}
    (hP : weightedPowerSum a k 0 u ≠ 0) (hu1 : u ≠ 1) :
    HasDerivAt (fun y => weightedPowerSum a k 1 y / weightedPowerSum a k 0 y - y / (1 - y))
      ((weightedPowerSumDeriv a k 1 u * weightedPowerSum a k 0 u -
          weightedPowerSum a k 1 u * weightedPowerSumDeriv a k 0 u) /
          weightedPowerSum a k 0 u ^ 2 - 1 / (1 - u) ^ 2) u := by
  have h1 := (hasDerivAt_weightedPowerSum a k 1 u).fun_div
    (hasDerivAt_weightedPowerSum a k 0 u) hP
  have hne : (1 - u) ≠ 0 := sub_ne_zero.mpr (Ne.symm hu1)
  have h2 := (hasDerivAt_id' u).fun_div ((hasDerivAt_id' u).const_sub (1:ℝ)) hne
  refine (h1.fun_sub h2).congr_deriv ?_
  field_simp
  ring

/-- `G' < 0` on `[A/(A+1), 1)`. -/
theorem logDerivGap_deriv_neg (a : ι → ℝ) (k : ι → ℕ) (A : ℕ) [Nonempty ι]
    (ha : ∀ i, 0 < a i) (hA : 1 ≤ A) (hkA : ∀ i, A ≤ k i) (hkB : ∀ i, k i ≤ 2 * A + 1)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hxA : (A : ℝ) ≤ x * (A + 1)) :
    (weightedPowerSumDeriv a k 1 x * weightedPowerSum a k 0 x -
        weightedPowerSum a k 1 x * weightedPowerSumDeriv a k 0 x) /
        weightedPowerSum a k 0 x ^ 2 - 1 / (1 - x) ^ 2 < 0 := by
  have hP := weightedPowerSum_zero_pos a k ha hx0
  have hvar := weightedPowerSum_variance_le a k A ha hkA hkB hx0.le
  have hsmall := sq_mul_one_sub_sq_lt (A := (A : ℝ)) (by exact_mod_cast hA) hx1 hxA
  have hD0 := mul_weightedPowerSumDeriv a k 0 x
  have hD1 := mul_weightedPowerSumDeriv a k 1 x
  have hP2 : 0 < weightedPowerSum a k 0 x ^ 2 := by positivity
  have h1x : 0 < (1 - x) ^ 2 := by have : 0 < 1 - x := by linarith
                                   positivity
  rw [sub_neg, div_lt_div_iff₀ hP2 h1x, one_mul]
  have key : x * ((weightedPowerSumDeriv a k 1 x * weightedPowerSum a k 0 x -
        weightedPowerSum a k 1 x * weightedPowerSumDeriv a k 0 x) * (1 - x) ^ 2) <
      x * weightedPowerSum a k 0 x ^ 2 := by
    calc x * ((weightedPowerSumDeriv a k 1 x * weightedPowerSum a k 0 x -
          weightedPowerSum a k 1 x * weightedPowerSumDeriv a k 0 x) * (1 - x) ^ 2)
        = (weightedPowerSum a k 2 x * weightedPowerSum a k 0 x -
            weightedPowerSum a k 1 x ^ 2) * (1 - x) ^ 2 := by
          rw [← hD1, ← hD0]; ring
      _ ≤ ((A : ℝ) + 1) ^ 2 / 4 * weightedPowerSum a k 0 x ^ 2 * (1 - x) ^ 2 :=
          mul_le_mul_of_nonneg_right hvar h1x.le
      _ < x * weightedPowerSum a k 0 x ^ 2 := by nlinarith
  exact lt_of_mul_lt_mul_left key hx0.le

/-- The derivative of `Φ(u) = (1-u) S_0(u)`. -/
theorem hasDerivAt_oneSubMulPowerSum (a : ι → ℝ) (k : ι → ℕ) (u : ℝ) :
    HasDerivAt (fun y => (1 - y) * weightedPowerSum a k 0 y)
      (-weightedPowerSum a k 0 u + (1 - u) * weightedPowerSumDeriv a k 0 u) u := by
  have h := ((hasDerivAt_id' u).const_sub (1:ℝ)).fun_mul
    (hasDerivAt_weightedPowerSum a k 0 u)
  refine h.congr_deriv ?_
  ring

/-- A critical point `ξ ∈ (0,1)` of `Φ` is a zero of `G` with `ξ(A+1) ≥ A`. -/
theorem critical_point_props (a : ι → ℝ) (k : ι → ℕ) (A : ℕ) [Nonempty ι]
    (ha : ∀ i, 0 < a i) (hkA : ∀ i, A ≤ k i) {ξ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hcrit : -weightedPowerSum a k 0 ξ + (1 - ξ) * weightedPowerSumDeriv a k 0 ξ = 0) :
    weightedPowerSum a k 1 ξ / weightedPowerSum a k 0 ξ - ξ / (1 - ξ) = 0 ∧
      (A : ℝ) ≤ ξ * (A + 1) := by
  have hP := weightedPowerSum_zero_pos a k ha hξ0
  have hD0 := mul_weightedPowerSumDeriv a k 0 ξ
  have h1ξ : 0 < 1 - ξ := by linarith
  -- `(1 - ξ) S_1 = ξ S_0`
  have hrel : weightedPowerSum a k 1 ξ * (1 - ξ) = ξ * weightedPowerSum a k 0 ξ := by
    rw [← hD0]
    linear_combination ξ * hcrit
  refine ⟨?_, ?_⟩
  · rw [sub_eq_zero, div_eq_div_iff hP.ne' h1ξ.ne']
    exact hrel
  · have hge := weightedPowerSum_one_ge a k A ha hkA hξ0.le
    have h2 : (1 - ξ) * (A * weightedPowerSum a k 0 ξ) ≤ ξ * weightedPowerSum a k 0 ξ := by
      rw [← hrel, mul_comm]
      exact mul_le_mul_of_nonneg_right hge h1ξ.le
    have h3 : (1 - ξ) * A ≤ ξ := by
      have : (1 - ξ) * A * weightedPowerSum a k 0 ξ ≤ ξ * weightedPowerSum a k 0 ξ := by
        linarith
      exact le_of_mul_le_mul_right this hP
    linarith

/-- **Unimodality, `lem:at-most-two-zeros`.**  If `a_i > 0`, `A ≥ 1` and `A ≤ k_i ≤ 2A+1`, then
`Φ(u) = (1-u) ∑_i a_i u^{k_i}` does not take the same value at three points of `(0,1)`. -/
theorem no_three_level_points (a : ι → ℝ) (k : ι → ℕ) (A : ℕ) [Nonempty ι]
    (ha : ∀ i, 0 < a i) (hA : 1 ≤ A) (hkA : ∀ i, A ≤ k i) (hkB : ∀ i, k i ≤ 2 * A + 1)
    {u₁ u₂ u₃ : ℝ} (h0 : 0 < u₁) (h12 : u₁ < u₂) (h23 : u₂ < u₃) (h31 : u₃ < 1)
    (he12 : (1 - u₁) * weightedPowerSum a k 0 u₁ = (1 - u₂) * weightedPowerSum a k 0 u₂)
    (he23 : (1 - u₂) * weightedPowerSum a k 0 u₂ = (1 - u₃) * weightedPowerSum a k 0 u₃) :
    False := by
  have hΦ := hasDerivAt_oneSubMulPowerSum a k
  have hcont : Continuous fun y => (1 - y) * weightedPowerSum a k 0 y :=
    continuous_iff_continuousAt.mpr fun u => (hΦ u).continuousAt
  obtain ⟨ξ₁, hξ₁, hξ₁0⟩ := exists_hasDerivAt_eq_zero h12 hcont.continuousOn he12
    fun x _ => hΦ x
  obtain ⟨ξ₂, hξ₂, hξ₂0⟩ := exists_hasDerivAt_eq_zero h23 hcont.continuousOn he23
    fun x _ => hΦ x
  have hξ₁0' : 0 < ξ₁ := h0.trans hξ₁.1
  have hξ₂1 : ξ₂ < 1 := hξ₂.2.trans h31
  obtain ⟨hG₁, hA₁⟩ := critical_point_props a k A ha hkA hξ₁0' (hξ₁.2.trans (h23.trans h31))
    hξ₁0
  obtain ⟨hG₂, -⟩ := critical_point_props a k A ha hkA (h0.trans (h12.trans hξ₂.1)) hξ₂1 hξ₂0
  -- `G` is strictly decreasing on `[ξ₁, ξ₂]`
  have hlt : ξ₁ < ξ₂ := hξ₁.2.trans hξ₂.1
  have hderiv : ∀ x ∈ Icc ξ₁ ξ₂, HasDerivAt
      (fun y => weightedPowerSum a k 1 y / weightedPowerSum a k 0 y - y / (1 - y))
      ((weightedPowerSumDeriv a k 1 x * weightedPowerSum a k 0 x -
          weightedPowerSum a k 1 x * weightedPowerSumDeriv a k 0 x) /
          weightedPowerSum a k 0 x ^ 2 - 1 / (1 - x) ^ 2) x := fun x hx =>
    hasDerivAt_logDerivGap a k (weightedPowerSum_zero_pos a k ha
      (hξ₁0'.trans_le hx.1)).ne' (hx.2.trans_lt hξ₂1).ne
  have hanti : StrictAntiOn
      (fun y => weightedPowerSum a k 1 y / weightedPowerSum a k 0 y - y / (1 - y))
      (Icc ξ₁ ξ₂) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc ξ₁ ξ₂)
      (fun x hx => (hderiv x hx).continuousAt.continuousWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(hderiv x (Ioo_subset_Icc_self hx)).deriv]
    have hx0 : 0 < x := hξ₁0'.trans hx.1
    have hxA : (A : ℝ) ≤ x * (A + 1) := by
      have : ξ₁ * ((A : ℝ) + 1) ≤ x * (A + 1) :=
        mul_le_mul_of_nonneg_right hx.1.le (by positivity)
      linarith
    exact logDerivGap_deriv_neg a k A ha hA hkA hkB hx0 (hx.2.trans hξ₂1) hxA
  have := hanti ⟨le_rfl, hlt.le⟩ ⟨hlt.le, le_rfl⟩ hlt
  simp only at this
  linarith

end UpperTailPhaseBoundaries
