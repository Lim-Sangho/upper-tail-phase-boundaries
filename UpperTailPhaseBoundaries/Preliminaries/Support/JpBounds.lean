import UpperTailPhaseBoundaries.Preliminaries.LogOdds

/-!
# Elementary bounds for `J_p` and for the tangent remainder of `x ↦ x^d`

Scalar inequalities used in the proof of `lem:kappa-positive`:

* `two_sq_le_Jp` — `J_r(u) ≥ 2(u-r)²` on `[0,1]`, from `J_r'' ≥ 4`;
* `tangentRemainder_bounds` — the remainder
  `C_d(u,r) = u^d - r^d - d r^{d-1}(u-r)` of `eq:tangent-remainder` satisfies
  `0 ≤ C_d(u,r) ≤ d(d-1)/2 (u-r)²` for `u, r ∈ [0,1]`.
-/

namespace UpperTailPhaseBoundaries

open Real

/-- `J_p'' ≥ 4` on `(0,1)`. -/
private theorem four_le_Jp'' {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 4 ≤ Jp'' u := by
  have hpos : 0 < u * (1 - u) := mul_pos hu0 (by linarith)
  rw [Jp'', le_div_iff₀ hpos]
  nlinarith [sq_nonneg (2 * u - 1)]

/-- The derivative of `u ↦ 2(u-p)²`. -/
private theorem hasDerivAt_two_sq_sub (p x : ℝ) :
    HasDerivAt (fun u : ℝ => 2 * (u - p) ^ 2) (4 * (x - p)) x := by
  have h1 : HasDerivAt (fun u : ℝ => u - p) 1 x := (hasDerivAt_id' x).sub_const p
  exact ((h1.pow 2).const_mul (2 : ℝ)).congr_deriv (by norm_num; ring)

/-- `u ↦ J_p(u) - 2(u-p)²` is convex on `[0,1]`. -/
private theorem convexOn_Jp_sub_two_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u : ℝ => Jp p u - 2 * (u - p) ^ 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun u : ℝ => Jp' p u - 4 * (u - p)) (f'' := fun u : ℝ => Jp'' u - 4)
    ((continuousOn_Jp_Icc hp0 hp1).sub (by fun_prop)) ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact ((hasDerivAt_Jp hp0 hp1 hx.1 hx.2).sub (hasDerivAt_two_sq_sub p x)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h4 : HasDerivAt (fun u : ℝ => 4 * (u - p)) 4 x := by
      simpa using ((hasDerivAt_id x).sub_const p).const_mul (4 : ℝ)
    exact ((hasDerivAt_Jp' hp0 hp1 hx.1 hx.2).sub h4).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    linarith [four_le_Jp'' hx.1 hx.2]

/-- **`J_p(u) ≥ 2(u-p)²`** for `u ∈ [0,1]` (Pinsker's inequality for Bernoulli laws). -/
theorem two_sq_le_Jp {p u : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    2 * (u - p) ^ 2 ≤ Jp p u := by
  have hconv := convexOn_Jp_sub_two_sq hp0 hp1
  have hJ : Jp' p p = 0 := by
    unfold Jp'
    rw [show p * (1 - p) / ((1 - p) * p) = 1 by
      field_simp [show (1 - p) ≠ 0 by linarith]]
    simp
  have hderiv : HasDerivAt (fun u : ℝ => Jp p u - 2 * (u - p) ^ 2) 0 p := by
    have h := (hasDerivAt_Jp hp0 hp1 hp0 hp1).sub (hasDerivAt_two_sq_sub p p)
    rw [hJ, sub_self, mul_zero, sub_zero] at h
    exact h
  have hp_mem : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu0, hu1⟩
  have hgp : Jp p p - 2 * (p - p) ^ 2 = 0 := by simp [Jp_self hp0 hp1]
  rcases lt_trichotomy p u with hlt | heq | hgt
  · have h := hconv.le_slope_of_hasDerivAt hp_mem hu_mem hlt hderiv
    rw [slope_def_field, hgp, le_div_iff₀ (by linarith)] at h
    linarith
  · rw [← heq, Jp_self hp0 hp1]; simp
  · have h := hconv.slope_le_of_hasDerivAt hu_mem hp_mem hgt hderiv
    rw [slope_def_field, hgp, div_le_iff₀ (by linarith)] at h
    linarith

/-- **Bounds for the tangent remainder** `C_d(u,r) = u^d - r^d - d r^{d-1}(u-r)` of
`eq:tangent-remainder`, written with `d = n + 1`: for `u, r ∈ [0,1]`,
`0 ≤ C_d(u,r) ≤ d(d-1)/2 (u-r)²`.  By induction, from
`C_{d+1}(u,r) = u C_d(u,r) + d r^{d-1} (u-r)²`. -/
theorem tangentRemainder_bounds (n : ℕ) {u r : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) :
    0 ≤ u ^ (n + 1) - r ^ (n + 1) - (n + 1) * r ^ n * (u - r) ∧
      u ^ (n + 1) - r ^ (n + 1) - (n + 1) * r ^ n * (u - r)
        ≤ (n + 1) * n / 2 * (u - r) ^ 2 := by
  induction n with
  | zero => constructor <;> simp
  | succ n ih =>
    obtain ⟨ih0, ih1⟩ := ih
    have hrec : u ^ (n + 1 + 1) - r ^ (n + 1 + 1) - ((n + 1 : ℕ) + 1 : ℝ) * r ^ (n + 1) * (u - r)
        = u * (u ^ (n + 1) - r ^ (n + 1) - (n + 1) * r ^ n * (u - r))
          + (n + 1) * r ^ n * (u - r) ^ 2 := by
      push_cast; ring
    have hrn0 : 0 ≤ r ^ n := pow_nonneg hr0 n
    have hrn1 : r ^ n ≤ 1 := pow_le_one₀ hr0 hr1
    have hsq : 0 ≤ (u - r) ^ 2 := sq_nonneg _
    rw [hrec]
    constructor
    · have : 0 ≤ (n + 1 : ℝ) * r ^ n * (u - r) ^ 2 := by positivity
      nlinarith [mul_nonneg hu0 ih0]
    · have h1 : u * (u ^ (n + 1) - r ^ (n + 1) - (n + 1) * r ^ n * (u - r))
          ≤ (n + 1) * n / 2 * (u - r) ^ 2 := by
        calc _ ≤ 1 * (u ^ (n + 1) - r ^ (n + 1) - (n + 1) * r ^ n * (u - r)) :=
              mul_le_mul_of_nonneg_right hu1 ih0
          _ ≤ _ := by rw [one_mul]; exact ih1
      have h2 : (n + 1 : ℝ) * r ^ n * (u - r) ^ 2 ≤ (n + 1) * 1 * (u - r) ^ 2 := by
        gcongr
      have h3 : ((n + 1 : ℕ) + 1 : ℝ) * ((n + 1 : ℕ) : ℝ) / 2 * (u - r) ^ 2
          = (n + 1) * n / 2 * (u - r) ^ 2 + (n + 1) * 1 * (u - r) ^ 2 := by
        push_cast; ring
      rw [h3]
      linarith

end UpperTailPhaseBoundaries
