import UpperTailPhaseBoundaries.Stars.Support.LargeStarBipodal

/-!
# The expansion in the block size `ε` (`lem:large-star-eps`)

`largeStar_expansion` is the `ε`-part of `lem:large-star-expansion`: given `r, q, u ∈ (0,1)` and
`κ > 0` for which the first-order coefficient `2J_r(q) - κ D_{K_{1,k},r}(q)` vanishes and the
second-order coefficient `K` of `eq:Kk-explicit` is negative, a bipodal graphon `W_ε` of
`eq:large-star-graphon` (with within-block density `u` on the small block and cross density `q`)
is feasible, has `e(W_ε) < r` and has cost ratio `I_r(W_ε)/(r - e(W_ε)) < κ`.

Instead of the exact `k`-th root of the paper, the degree `d_B` of the large block is the cubic
polynomial `r(1 + x₁ε + x₂ε² + x₃ε³)`, whose coefficients make `t(K_{1,k},W_ε) - r^k` equal to
`r^k ε³` to leading order (`largeStar_bernoulli3`).  `J_r` is bounded above near `r` by its
second-order Taylor polynomial plus an explicit cubic remainder (`largeStar_Jp_le`).
-/

namespace UpperTailPhaseBoundaries.Stars

open UpperTailPhaseBoundaries MeasureTheory Filter Topology

/-- `log(1+y) ≤ y - y²/2 + y³/3 + 2y⁴` for `|y| ≤ 1/2`. -/
theorem largeStar_log_one_add_le {y : ℝ} (hy : |y| ≤ 1 / 2) :
    Real.log (1 + y) ≤ y - y ^ 2 / 2 + y ^ 3 / 3 + 2 * y ^ 4 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 3
  rw [abs_neg] at h
  have hy0 : 0 ≤ |y| := abs_nonneg y
  have h4' : |y| ^ 4 = y ^ 4 := by rw [pow_abs, abs_of_nonneg (by positivity)]
  have h4 : |y| ^ 4 / (1 - |y|) ≤ 2 * y ^ 4 := by
    rw [div_le_iff₀ (by linarith), ← h4']
    have : 0 ≤ |y| ^ 4 := by positivity
    nlinarith
  have h' := (abs_le.mp h).2
  norm_num [Finset.sum_range_succ] at h'
  linarith

/-- The cubic coefficient of the upper bound `largeStar_Jp_le`. -/
noncomputable def largeStarV (r d : ℝ) : ℝ :=
  ((1 / (1 - r)) ^ 2 - (1 / r) ^ 2) / 6 + 7 / 3 * d * ((1 / r) ^ 3 + (1 / (1 - r)) ^ 3)
    + 2 * d ^ 2 * ((1 / r) ^ 4 - (1 / (1 - r)) ^ 4)

/-- `d ↦ V(r,d)` is continuous. -/
theorem largeStarV_continuous (r : ℝ) : Continuous (largeStarV r) := by
  unfold largeStarV; fun_prop

/-- **Upper Taylor bound for `J_r` near `r`**: `J_r(r+d) ≤ d²/(2r(1-r)) + d³V(r,d)` for
`|d| ≤ min(r, 1-r)/2`. -/
theorem largeStar_Jp_le {r d : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hd1 : |d| ≤ r / 2)
    (hd2 : |d| ≤ (1 - r) / 2) :
    Jp r (r + d) ≤ d ^ 2 / (2 * r * (1 - r)) + d ^ 3 * largeStarV r d := by
  have h1r : 0 < 1 - r := by linarith
  have hy1 : |d / r| ≤ 1 / 2 := by
    rw [abs_div, abs_of_pos hr0, div_le_iff₀ hr0]; linarith
  have hy2 : |-d / (1 - r)| ≤ 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos h1r, div_le_iff₀ h1r]; linarith
  have hl1 := largeStar_log_one_add_le hy1
  have hl2 := largeStar_log_one_add_le hy2
  have hA : 0 ≤ r + d := by linarith [neg_abs_le d]
  have hB : 0 ≤ 1 - (r + d) := by linarith [le_abs_self d]
  have e1 : (r + d) / r = 1 + d / r := by field_simp
  have e2 : (1 - (r + d)) / (1 - r) = 1 + -d / (1 - r) := by field_simp; ring
  unfold Jp
  rw [e1, e2]
  have k1 := mul_le_mul_of_nonneg_left hl1 hA
  have k2 := mul_le_mul_of_nonneg_left hl2 hB
  have hid : (r + d) * (d / r - (d / r) ^ 2 / 2 + (d / r) ^ 3 / 3 + 2 * (d / r) ^ 4)
      + (1 - (r + d)) * (-d / (1 - r) - (-d / (1 - r)) ^ 2 / 2 + (-d / (1 - r)) ^ 3 / 3
        + 2 * (-d / (1 - r)) ^ 4)
      = d ^ 2 / (2 * r * (1 - r)) + d ^ 3 * largeStarV r d := by
    unfold largeStarV
    field_simp
    ring
  linarith

/-- **Cubic Bernoulli inequality**: `(1+x)^n ≥ 1 + nx + C(n,2)x² + C(n,3)x³` for `x ≥ -1`. -/
theorem largeStar_bernoulli3 {x : ℝ} (hx : -1 ≤ x) (n : ℕ) :
    1 + n * x + n * (n - 1) / 2 * x ^ 2 + n * (n - 1) * (n - 2) / 6 * x ^ 3 ≤ (1 + x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 0 ≤ 1 + x := by linarith
    have hc : 0 ≤ (n : ℝ) * (n - 1) * (n - 2) / 6 := by
      rcases Nat.lt_or_ge n 2 with h | h
      · interval_cases n <;> norm_num
      · have : (2 : ℝ) ≤ n := by exact_mod_cast h
        have h3 : 0 ≤ (n : ℝ) - 2 := by linarith
        have h4 : 0 ≤ (n : ℝ) - 1 := by linarith
        positivity
    have hstep := mul_le_mul_of_nonneg_right ih h1
    rw [pow_succ (1 + x) n]
    have hx4 : 0 ≤ (n : ℝ) * (n - 1) * (n - 2) / 6 * x ^ 4 := mul_nonneg hc (by positivity)
    push_cast
    linear_combination hstep + hx4

/-- The algebraic identity behind the expansion of `I_r(W_ε) - κ(r - e(W_ε))` in `ε`. -/
theorem largeStar_F_identity {Ju Jq ε r q u κ x₁ x₂ x₃ A : ℝ} (hε : 1 - ε ≠ 0) :
    Ju * ε ^ 2 + Jq * (2 * ε * (1 - ε))
        + (1 - ε) ^ 2 * ((ε * ((r * x₁ + r - q) + r * x₂ * ε + r * x₃ * ε ^ 2) / (1 - ε)) ^ 2
            / (2 * r * (1 - r))
          + (ε * ((r * x₁ + r - q) + r * x₂ * ε + r * x₃ * ε ^ 2) / (1 - ε)) ^ 3 * A)
        - κ * (r - (u * ε ^ 2 + q * (2 * ε * (1 - ε))
          + (r * (1 + (x₁ * ε + x₂ * ε ^ 2 + x₃ * ε ^ 3)) - ε * q) / (1 - ε) * (1 - ε) ^ 2))
      = ε * (2 * Jq - κ * (r - q) + κ * r * x₁)
        + ε ^ 2 * (Ju - 2 * Jq + (r * x₁ + r - q) ^ 2 / (2 * r * (1 - r)) + κ * (u - q)
          + κ * r * (x₂ - x₁)
          + ε * ((2 * (r * x₁ + r - q) * (r * x₂ + r * x₃ * ε) + ε * (r * x₂ + r * x₃ * ε) ^ 2)
              / (2 * r * (1 - r))
            + ((r * x₁ + r - q) + r * x₂ * ε + r * x₃ * ε ^ 2) ^ 3 * A / (1 - ε)
            + κ * r * (x₃ - x₂) - κ * r * x₃ * ε)) := by
  field_simp
  ring

/-- **`lem:large-star-eps`, in the form used for `thm:stars`(d).**  Let `r, q, u ∈ (0,1)` and
`κ > 0`, and let `x₁, x₂, x₃` be the coefficients of the degree `d_B = r(1 + x₁ε + x₂ε² + x₃ε³)`
of the large block.  If the first-order coefficient `2J_r(q) - κ(r - q - rx₁)` vanishes and the
second-order coefficient `K` of `eq:Kk-explicit` is negative, then some bipodal graphon is
feasible for `K_{1,k}`, has edge density below `r`, and has cost ratio below `κ`. -/
theorem largeStar_expansion {k : ℕ} (hk : 2 ≤ k)
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj]
    {r q u κ x₁ x₂ x₃ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hq0 : 0 < q) (hq1 : q < 1) (hu0 : 0 < u)
    (hu1 : u < 1) (hκ : 0 < κ)
    (hx₁ : (k : ℝ) * x₁ = 1 - (q / r) ^ k)
    (hx₂ : (k : ℝ) * x₂ = k * x₁ - k * ((q / r) ^ k * (u - q) / q) - k * (k - 1) * x₁ ^ 2 / 2)
    (hx₃ : (k : ℝ) * x₃ = 1 - k * (k - 1) * x₁ * x₂ - k * (k - 1) * (k - 2) / 6 * x₁ ^ 3
      + k * x₂ + k * (k - 1) / 2 * x₁ ^ 2)
    (hc₁ : 2 * Jp r q - κ * (r - q) + κ * r * x₁ = 0)
    (hK : Jp r u - 2 * Jp r q + (r * x₁ + r - q) ^ 2 / (2 * r * (1 - r)) + κ * (u - q)
      + κ * r * (x₂ - x₁) < 0) :
    ∃ W : Graphon, Feasible (completeBipartiteGraph (Fin 1) (Fin k)) r W ∧ W.edgeDensity < r ∧
      W.Ip r / (r - W.edgeDensity) < κ := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = k := ⟨_, rfl⟩
  rw [← hKdef] at hx₁ hx₂ hx₃
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, σ = (q / r) ^ k := ⟨_, rfl⟩
  rw [← hσ] at hx₁ hx₂
  have hK0 : 0 ≤ K := by rw [hKdef]; positivity
  -- the curves
  obtain ⟨X, hX⟩ : ∃ X : ℝ → ℝ, X = fun ε => x₁ * ε + x₂ * ε ^ 2 + x₃ * ε ^ 3 := ⟨_, rfl⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ → ℝ, z = fun ε => (r * (1 + X ε) - ε * q) / (1 - ε) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℝ, D = fun ε => (r * x₁ + r - q) + r * x₂ * ε + r * x₃ * ε ^ 2 :=
    ⟨_, rfl⟩
  obtain ⟨dd, hdd⟩ : ∃ dd : ℝ → ℝ, dd = fun ε => ε * D ε / (1 - ε) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, Q = fun ε =>
      (2 * (r * x₁ + r - q) * (r * x₂ + r * x₃ * ε) + ε * (r * x₂ + r * x₃ * ε) ^ 2)
        / (2 * r * (1 - r)) + D ε ^ 3 * largeStarV r (dd ε) / (1 - ε)
        + κ * r * (x₃ - x₂) - κ * r * x₃ * ε := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun ε =>
      -K * (K ^ 2 * x₁ ^ 3 - 3 * K ^ 2 * x₁ ^ 2 * x₂ - 3 * K * x₁ ^ 3 + 9 * K * x₁ ^ 2 * x₂
          + 6 * K * x₁ * x₂ - 6 * K * x₁ * x₃ - 3 * K * x₂ ^ 2 + 2 * x₁ ^ 3 - 6 * x₁ ^ 2 * x₂
          - 6 * x₁ * x₂ + 6 * x₁ * x₃ + 3 * x₂ ^ 2 + 6 * x₃) / 6
        + (-K * (K - 1) * (K * x₁ ^ 2 * x₂ - K * x₁ ^ 2 * x₃ - K * x₁ * x₂ ^ 2 - 2 * x₁ ^ 2 * x₂
          + 2 * x₁ ^ 2 * x₃ + 2 * x₁ * x₂ ^ 2 + 2 * x₁ * x₃ + x₂ ^ 2 - 2 * x₂ * x₃) / 2) * ε
        + (-K * (K - 1) * (3 * K * x₁ ^ 2 * x₃ + 3 * K * x₁ * x₂ ^ 2 - 6 * K * x₁ * x₂ * x₃
          - K * x₂ ^ 3 - 6 * x₁ ^ 2 * x₃ - 6 * x₁ * x₂ ^ 2 + 12 * x₁ * x₂ * x₃ + 2 * x₂ ^ 3
          + 6 * x₂ * x₃ - 3 * x₃ ^ 2) / 6) * ε ^ 2
        + (-K * (K - 1) * (6 * K * x₁ * x₂ * x₃ - 3 * K * x₁ * x₃ ^ 2 + K * x₂ ^ 3
          - 3 * K * x₂ ^ 2 * x₃ - 12 * x₁ * x₂ * x₃ + 6 * x₁ * x₃ ^ 2 - 2 * x₂ ^ 3
          + 6 * x₂ ^ 2 * x₃ + 3 * x₃ ^ 2) / 6) * ε ^ 3
        + (-K * x₃ * (K - 2) * (K - 1) * (x₁ * x₃ + x₂ ^ 2 - x₂ * x₃) / 2) * ε ^ 4
        + (-K * x₃ ^ 2 * (K - 2) * (K - 1) * (3 * x₂ - x₃) / 6) * ε ^ 5
        + (-K * x₃ ^ 3 * (K - 2) * (K - 1) / 6) * ε ^ 6 := ⟨_, rfl⟩
  -- continuity at `0`
  have hXc : Continuous X := by rw [hX]; fun_prop
  have hDc : Continuous D := by rw [hD]; fun_prop
  have hzc : ContinuousAt z 0 := by
    rw [hz]
    exact ((continuous_const.mul (continuous_const.add hXc)).sub
      (continuous_id.mul continuous_const)).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by norm_num)
  have hddc : ContinuousAt dd 0 := by
    rw [hdd]
    exact (continuous_id.mul hDc).continuousAt.div (continuous_const.sub continuous_id).continuousAt
      (by norm_num)
  have hQc : ContinuousAt Q 0 := by
    have h1 : ContinuousAt (fun ε : ℝ => largeStarV r (dd ε)) 0 :=
      (largeStarV_continuous r).continuousAt.comp hddc
    rw [hQ]
    fun_prop (disch := norm_num)
  have hPc : Continuous P := by rw [hP]; fun_prop
  have hX0 : X 0 = 0 := by rw [hX]; ring
  have hz0 : z 0 = r := by rw [hz, hX]; simp
  have hdd0 : dd 0 = 0 := by rw [hdd]; simp
  -- the eventual conditions
  have ev1 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < ε ∧ ε < 1 / 2 := by
    have h : ∀ᶠ ε in 𝓝 (0:ℝ), ε < 1 / 2 := eventually_lt_nhds (by norm_num)
    filter_upwards [self_mem_nhdsWithin, h.filter_mono nhdsWithin_le_nhds] with ε h1 h2
    exact ⟨h1, h2⟩
  have ev2 : ∀ᶠ ε in 𝓝[>] (0:ℝ), z ε ∈ Set.Ioo 0 1 := by
    have h : Tendsto z (𝓝 0) (𝓝 r) := by rw [← hz0]; exact hzc.tendsto
    exact (h.eventually (Ioo_mem_nhds hr0 hr1)).filter_mono nhdsWithin_le_nhds
  have ev3 : ∀ᶠ ε in 𝓝[>] (0:ℝ), |dd ε| < min r (1 - r) / 2 := by
    have h : Tendsto (fun ε => |dd ε|) (𝓝 0) (𝓝 0) := by
      have := hddc.tendsto.abs
      rwa [hdd0, abs_zero] at this
    exact (h.eventually_lt_const (by have := lt_min hr0 (sub_pos.mpr hr1); linarith)).filter_mono
      nhdsWithin_le_nhds
  have ev4 : ∀ᶠ ε in 𝓝[>] (0:ℝ), -1 < X ε := by
    have h : Tendsto X (𝓝 0) (𝓝 (X 0)) := hXc.continuousAt.tendsto
    rw [hX0] at h
    exact (h.eventually_const_lt (by norm_num)).filter_mono nhdsWithin_le_nhds
  have ev5 : ∀ᶠ ε in 𝓝[>] (0:ℝ), -2 < ε * (u - q) / q := by
    have h : Tendsto (fun ε : ℝ => ε * (u - q) / q) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ => ε * (u - q) / q) := by fun_prop
      simpa using hc.continuousAt (x := (0:ℝ)) |>.tendsto
    exact (h.eventually_const_lt (by norm_num)).filter_mono nhdsWithin_le_nhds
  have ev6 : ∀ᶠ ε in 𝓝[>] (0:ℝ), 0 < 1 + ε * P ε := by
    have h : Tendsto (fun ε => 1 + ε * P ε) (𝓝 0) (𝓝 1) := by
      have hc : Continuous (fun ε : ℝ => 1 + ε * P ε) := by fun_prop
      simpa using hc.continuousAt (x := (0:ℝ)) |>.tendsto
    exact (h.eventually_const_lt (by norm_num)).filter_mono nhdsWithin_le_nhds
  have ev7 : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      Jp r u - 2 * Jp r q + (r * x₁ + r - q) ^ 2 / (2 * r * (1 - r)) + κ * (u - q)
        + κ * r * (x₂ - x₁) + ε * Q ε < 0 := by
    have h : Tendsto (fun ε => Jp r u - 2 * Jp r q + (r * x₁ + r - q) ^ 2 / (2 * r * (1 - r))
        + κ * (u - q) + κ * r * (x₂ - x₁) + ε * Q ε) (𝓝 0)
        (𝓝 (Jp r u - 2 * Jp r q + (r * x₁ + r - q) ^ 2 / (2 * r * (1 - r)) + κ * (u - q)
          + κ * r * (x₂ - x₁))) := by
      have h1 : Tendsto (fun ε => ε * Q ε) (𝓝 0) (𝓝 0) := by
        have := (tendsto_id (x := 𝓝 (0:ℝ))).mul hQc.tendsto
        simpa using this
      simpa using (tendsto_const_nhds (x := Jp r u - 2 * Jp r q
        + (r * x₁ + r - q) ^ 2 / (2 * r * (1 - r)) + κ * (u - q) + κ * r * (x₂ - x₁))).add h1
    exact (h.eventually_lt_const hK).filter_mono nhdsWithin_le_nhds
  obtain ⟨ε, ⟨hε0, hε1⟩, hzε, hddε, hXε, hyε, hPε, hKε⟩ :=
    (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and (ev6.and ev7)))))).exists
  have hε01 : ε ∈ Set.Icc (0:ℝ) 1 := ⟨hε0.le, by linarith⟩
  have hu01 : u ∈ Set.Icc (0:ℝ) 1 := ⟨hu0.le, hu1.le⟩
  have hq01 : q ∈ Set.Icc (0:ℝ) 1 := ⟨hq0.le, hq1.le⟩
  have hz01 : z ε ∈ Set.Icc (0:ℝ) 1 := ⟨hzε.1.le, hzε.2.le⟩
  have h1ε : 0 < 1 - ε := by linarith
  have hr' : 2 * r * (1 - r) ≠ 0 := by
    have : 0 < 1 - r := by linarith
    positivity
  have hXval : X ε = x₁ * ε + x₂ * ε ^ 2 + x₃ * ε ^ 3 := by rw [hX]
  have hzval : z ε = (r * (1 + X ε) - ε * q) / (1 - ε) := by rw [hz]
  have hDval : D ε = (r * x₁ + r - q) + r * x₂ * ε + r * x₃ * ε ^ 2 := by rw [hD]
  have hddval : dd ε = ε * D ε / (1 - ε) := by rw [hdd]
  have hQval : Q ε = (2 * (r * x₁ + r - q) * (r * x₂ + r * x₃ * ε) + ε * (r * x₂ + r * x₃ * ε) ^ 2)
        / (2 * r * (1 - r)) + D ε ^ 3 * largeStarV r (dd ε) / (1 - ε)
        + κ * r * (x₃ - x₂) - κ * r * x₃ * ε := by rw [hQ]
  have hzdd : z ε = r + dd ε := by
    rw [hzval, hddval, hDval, hXval]
    field_simp
    ring
  have hdB : ε * q + (1 - ε) * z ε = r * (1 + X ε) := by
    rw [hzval]
    field_simp
    ring
  have hdA : ε * u + (1 - ε) * q = q * (1 + ε * (u - q) / q) := by
    field_simp
    ring
  -- feasibility
  have hfeas : Feasible (completeBipartiteGraph (Fin 1) (Fin k)) r
      (largeStarGraphon ε u q (z ε)) := by
    unfold Feasible
    rw [card_edgeFinset_star, largeStarGraphon_tDensity hε01 hu01 hq01 hz01, hdA, hdB, mul_pow,
      mul_pow]
    have hB1 := one_add_mul_le_pow hyε.le k
    have hB3 := largeStar_bernoulli3 hXε.le k
    rw [← hKdef] at hB1 hB3
    have hqk : q ^ k = σ * r ^ k := by
      rw [hσ, div_pow]
      field_simp
    rw [hqk]
    have hσ0 : 0 ≤ σ := by rw [hσ]; positivity
    have hLo : ε * σ + ε ^ 2 * K * (σ * (u - q) / q)
        + (1 - ε) * (1 + K * X ε + K * (K - 1) / 2 * X ε ^ 2 + K * (K - 1) * (K - 2) / 6 * X ε ^ 3)
        - 1 = ε ^ 3 * (1 + ε * P ε) := by
      rw [hXval, hP]
      linear_combination ε * hx₁ + ε ^ 2 * hx₂ + ε ^ 3 * hx₃
    have k1 : ε * (σ * r ^ k) * (1 + K * (ε * (u - q) / q))
        ≤ ε * (σ * r ^ k) * (1 + ε * (u - q) / q) ^ k :=
      mul_le_mul_of_nonneg_left hB1 (by positivity)
    have k2 : (1 - ε) * r ^ k
          * (1 + K * X ε + K * (K - 1) / 2 * X ε ^ 2 + K * (K - 1) * (K - 2) / 6 * X ε ^ 3)
        ≤ (1 - ε) * r ^ k * (1 + X ε) ^ k :=
      mul_le_mul_of_nonneg_left hB3 (by positivity)
    have k3 : 0 < r ^ k * (ε ^ 3 * (1 + ε * P ε)) := by positivity
    have hLo2 : ε * (σ * r ^ k) * (1 + K * (ε * (u - q) / q)) + (1 - ε) * r ^ k
          * (1 + K * X ε + K * (K - 1) / 2 * X ε ^ 2 + K * (K - 1) * (K - 2) / 6 * X ε ^ 3)
        = r ^ k + r ^ k * (ε ^ 3 * (1 + ε * P ε)) := by
      linear_combination r ^ k * hLo
    linear_combination k1 + k2 + k3.le - hLo2
  -- the cost
  have he := largeStarGraphon_edgeDensity hε01 hu01 hq01 hz01
  have hI := largeStarGraphon_Ip hr0 hr1 hε01 hu01 hq01 hz01
  have hJz : Jp r (z ε) ≤ dd ε ^ 2 / (2 * r * (1 - r)) + dd ε ^ 3 * largeStarV r (dd ε) := by
    rw [hzdd]
    exact largeStar_Jp_le hr0 hr1 (by have := min_le_left r (1 - r); linarith)
      (by have := min_le_right r (1 - r); linarith)
  have hF : (largeStarGraphon ε u q (z ε)).Ip r
        - κ * (r - (largeStarGraphon ε u q (z ε)).edgeDensity)
      ≤ ε ^ 2 * (Jp r u - 2 * Jp r q + (r * x₁ + r - q) ^ 2 / (2 * r * (1 - r)) + κ * (u - q)
        + κ * r * (x₂ - x₁) + ε * Q ε) := by
    rw [hI, he]
    have k1 := mul_le_mul_of_nonneg_left hJz (sq_nonneg (1 - ε))
    have hid := largeStar_F_identity (Ju := Jp r u) (Jq := Jp r q) (ε := ε) (r := r) (q := q)
      (u := u) (κ := κ) (x₁ := x₁) (x₂ := x₂) (x₃ := x₃) (A := largeStarV r (dd ε)) h1ε.ne'
    rw [hc₁, ← hDval, ← hXval, ← hzval, ← hddval, ← hQval] at hid
    have hid' : Jp r u * ε ^ 2 + Jp r q * (2 * ε * (1 - ε))
        + (1 - ε) ^ 2 * (dd ε ^ 2 / (2 * r * (1 - r)) + dd ε ^ 3 * largeStarV r (dd ε))
        - κ * (r - (u * ε ^ 2 + q * (2 * ε * (1 - ε)) + z ε * (1 - ε) ^ 2))
        = ε ^ 2 * (Jp r u - 2 * Jp r q + (r * x₁ + r - q) ^ 2 / (2 * r * (1 - r)) + κ * (u - q)
          + κ * r * (x₂ - x₁) + ε * Q ε) := by
      rw [hid]
      ring
    linear_combination k1 + hid'
  have hIp0 := Ip_nonneg (largeStarGraphon ε u q (z ε)) hr0 hr1
  have hneg : ε ^ 2 * (Jp r u - 2 * Jp r q + (r * x₁ + r - q) ^ 2 / (2 * r * (1 - r))
      + κ * (u - q) + κ * r * (x₂ - x₁) + ε * Q ε) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hKε
  have hgap : 0 < r - (largeStarGraphon ε u q (z ε)).edgeDensity := by
    by_contra hcon
    push Not at hcon
    have : κ * (r - (largeStarGraphon ε u q (z ε)).edgeDensity) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hκ.le hcon
    linarith
  refine ⟨largeStarGraphon ε u q (z ε), hfeas, by linarith, ?_⟩
  rw [div_lt_iff₀ hgap]
  linarith

end UpperTailPhaseBoundaries.Stars
