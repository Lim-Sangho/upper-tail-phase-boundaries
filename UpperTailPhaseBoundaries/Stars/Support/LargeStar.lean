import UpperTailPhaseBoundaries.Stars.Main
import UpperTailPhaseBoundaries.Stars.Support.LargeStarCore
import UpperTailPhaseBoundaries.Stars.Support.LargeStarExpansion

/-!
# Stars with many leaves (`thm:stars`(d))

For `k ≥ 15` and `h > 0` put `ω = e^h` and `r(h) = (ω^{k-1} - 1)/(ω^k - 1)`
(`eq:large-star-parameters`).  Then `q = ωr(h)` is the partner `q_{k,r(h)}`, and
`κ*_{K_{1,k}}(r(h)) = 2kh/(ω^{k-1} - 1)` (`largeStar_kappaStar`).  For `0 < kh ≤ 10⁻⁷`,
`largeStar_exists_graphon` produces a feasible graphon whose cost ratio is below `κ*`; it combines
the `ε`-expansion `largeStar_expansion` (`lem:large-star-eps`) with the sign of the second-order
coefficient `K_k(h)` (`largeStar_core`, `eq:Kk-taylor`).  Every `r` slightly below `r_k` is of the
form `r(h)` with such an `h` (intermediate value theorem), so `κ_H(r) < κ*_H(r)` there, and
`thm:coexistence` yields a minimizer with `e(W) < r` (`stars_large`).
-/

namespace UpperTailPhaseBoundaries.Stars

open UpperTailPhaseBoundaries Filter Topology
open scoped ENNReal

/-- The target density `r(h) = (e^{(k-1)h} - 1)/(e^{kh} - 1)` of `eq:large-star-parameters`. -/
noncomputable def largeStarR (k : ℕ) (h : ℝ) : ℝ :=
  (Real.exp h ^ (k - 1) - 1) / (Real.exp h ^ k - 1)

/-- **`K_k(h) < 0` gives a better graphon.**  For `k ≥ 15` and `0 < kh ≤ 10⁻⁷`, some feasible
graphon `W` with `e(W) < r(h)` has cost ratio `I_{r(h)}(W)/(r(h) - e(W)) < 2kh/(e^{(k-1)h} - 1)`. -/
theorem largeStar_exists_graphon {k : ℕ} (hk : 15 ≤ k) [DecidableRel (starGraph k).Adj] {h : ℝ}
    (hh0 : 0 < h) (hh1 : (k : ℝ) * h ≤ 1 / 10000000) :
    ∃ W : Graphon, Feasible (starGraph k) (largeStarR k h) W ∧ W.edgeDensity < largeStarR k h ∧
      W.Ip (largeStarR k h) / (largeStarR k h - W.edgeDensity)
        < 2 * k * h / (Real.exp h ^ (k - 1) - 1) := by
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = k := ⟨_, rfl⟩
  have hK15 : 15 ≤ K := by rw [hKdef]; exact_mod_cast hk
  have hK0 : K ≠ 0 := by positivity
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = Real.exp h := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = ω ^ (k - 1) := ⟨_, rfl⟩
  have hω : 1 < ω := by rw [hωdef]; exact Real.one_lt_exp_iff.mpr hh0
  have hρ : 1 < ρ := by rw [hρdef]; exact one_lt_pow₀ hω (by omega)
  have hω0 : ω ≠ 0 := by positivity
  have hρ0 : ρ ≠ 0 := by positivity
  have hωk : ω ^ k = ω * ρ := by
    rw [hρdef, ← pow_succ']
    congr 1
    omega
  have hlogω : Real.log ω = h := by rw [hωdef, Real.log_exp]
  have hlogρ : Real.log ρ = (K - 1) * h := by
    rw [hρdef, Real.log_pow, hlogω, hKdef, Nat.cast_sub (by omega)]
    push_cast
    ring
  obtain ⟨A, hAdef⟩ : ∃ A, A = ω * ρ - 1 := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B, B = ρ - 1 := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C, C = ω - 1 := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E, E = ω * ρ - ω + 1 := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hAdef]; nlinarith
  have hB0 : 0 < B := by rw [hBdef]; linarith
  have hC0 : 0 < C := by rw [hCdef]; linarith
  have hE0 : 0 < E := by rw [hEdef]; nlinarith
  obtain ⟨r, hr⟩ : ∃ r, r = B / A := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = ω * r := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, u = r * ω ^ 2 * ρ / E := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 2 * K * h / B := ⟨_, rfl⟩
  have hR : largeStarR k h = r := by
    rw [largeStarR, ← hωdef, hωk, ← hρdef, hr, hAdef, hBdef]
  have hκ' : 2 * (k : ℝ) * h / (Real.exp h ^ (k - 1) - 1) = κ := by
    rw [hκ, hBdef, hρdef, hωdef, hKdef]
  rw [hR, hκ']
  -- basic facts
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by
    rw [hr, div_lt_one hA0, hAdef, hBdef]; nlinarith
  have hq' : q = ω * B / A := by rw [hq, hr]; ring
  have hq0 : 0 < q := by rw [hq']; positivity
  have hq1 : q < 1 := by
    rw [hq', div_lt_one hA0, hAdef, hBdef]; nlinarith
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u < 1 := by
    have hid : A * E - B * ω ^ 2 * ρ = C := by
      rw [hAdef, hBdef, hCdef, hEdef]; ring
    rw [hu, hr, div_lt_one hE0, div_mul_eq_mul_div, div_mul_eq_mul_div, div_lt_iff₀ hA0]
    nlinarith
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  have hqr : q / r = ω := by rw [hq]; field_simp
  have h1r : 1 - r = ρ * C / A := by
    rw [hr, eq_div_iff hA0.ne', sub_mul, div_mul_cancel₀ _ hA0.ne', hAdef, hBdef, hCdef]; ring
  have h1q : 1 - q = C / A := by
    rw [hq', eq_div_iff hA0.ne', sub_mul, div_mul_cancel₀ _ hA0.ne', hAdef, hBdef, hCdef]; ring
  -- the two values of `J_r`
  have hJq : Jp r q = q * h - (1 - q) * ((K - 1) * h) := by
    have hratio : (1 - q) / (1 - r) = ρ⁻¹ := by
      rw [h1q, h1r]; field_simp
    unfold Jp
    rw [hqr, hlogω, hratio, Real.log_inv, hlogρ]
    ring
  have hJu : Jp r u = u * ((K + 1) * h - Real.log E) + (1 - u) * (-((K - 1) * h) - Real.log E) := by
    have hratio1 : u / r = ω ^ 2 * ρ / E := by rw [hu]; field_simp
    have h1u : 1 - u = C / (A * E) := by
      rw [hu, hr, eq_div_iff (by positivity)]
      field_simp
      subst hAdef hBdef hCdef hEdef
      ring
    have hratio2 : (1 - u) / (1 - r) = (ρ * E)⁻¹ := by
      rw [h1u, h1r]; field_simp
    unfold Jp
    rw [hratio1, hratio2, Real.log_inv, Real.log_div (by positivity) hE0.ne',
      Real.log_mul (by positivity) hρ0, Real.log_mul hρ0 hE0.ne', Real.log_pow, hlogω, hlogρ]
    push_cast
    ring
  -- the coefficients of `d_B`
  have hqrk : (q / r) ^ k = ω * ρ := by rw [hqr, hωk]
  obtain ⟨x₁, hx₁⟩ : ∃ x₁ : ℝ, x₁ = (1 - ω * ρ) / K := ⟨_, rfl⟩
  obtain ⟨x₂, hx₂⟩ : ∃ x₂ : ℝ,
      x₂ = (K * x₁ - K * (ω * ρ * (u - q) / q) - K * (K - 1) * x₁ ^ 2 / 2) / K := ⟨_, rfl⟩
  obtain ⟨x₃, hx₃⟩ : ∃ x₃ : ℝ, x₃ = (1 - K * (K - 1) * x₁ * x₂ - K * (K - 1) * (K - 2) / 6 * x₁ ^ 3
      + K * x₂ + K * (K - 1) / 2 * x₁ ^ 2) / K := ⟨_, rfl⟩
  have hx₁' : (k : ℝ) * x₁ = 1 - (q / r) ^ k := by
    rw [hqrk, ← hKdef, hx₁]; field_simp
  have hx₂' : (k : ℝ) * x₂
      = k * x₁ - k * ((q / r) ^ k * (u - q) / q) - k * (k - 1) * x₁ ^ 2 / 2 := by
    rw [hqrk, ← hKdef, hx₂]; field_simp
  have hx₃' : (k : ℝ) * x₃ = 1 - k * (k - 1) * x₁ * x₂ - k * (k - 1) * (k - 2) / 6 * x₁ ^ 3
      + k * x₂ + k * (k - 1) / 2 * x₁ ^ 2 := by
    rw [← hKdef, hx₃]; field_simp
  -- the first-order coefficient vanishes
  have hx₁A : x₁ = -A / K := by rw [hx₁, hAdef]; ring
  have hc₁ : 2 * Jp r q - κ * (r - q) + κ * r * x₁ = 0 := by
    rw [hJq, h1q, hq', hκ, hr, hx₁A]
    field_simp
    subst hAdef hBdef hCdef hEdef
    ring
  -- the second-order coefficient is `K_k(h) < 0`
  have huq : u - q = ω * B * C / (A * E) := by
    rw [hu, hq', hr]
    field_simp
    subst hAdef hBdef hCdef hEdef
    ring
  have hτ : ω * ρ * (u - q) / q = ω * ρ * C / E := by
    rw [huq, hq']; field_simp
  have hx21 : x₂ - x₁ = -(ω * ρ * C / E) - (K - 1) * x₁ ^ 2 / 2 := by
    rw [hx₂, hτ]; field_simp; ring
  have hD0 : r * x₁ + r - q = -(B / K) - B * C / A := by
    rw [hq', hr, hx₁A]
    field_simp
    subst hAdef hBdef hCdef hEdef
    ring
  have hidK : Jp r u - 2 * Jp r q + (r * x₁ + r - q) ^ 2 / (2 * r * (1 - r)) + κ * (u - q)
        + κ * r * (x₂ - x₁)
      = K * h * (1 - 1 / K) * (1 - 1 / K * A) - Real.log E
        + (ω * ρ - ω) * (1 / K * A + C) ^ 2 / (2 * C * (ω * ρ)) := by
    have hmain : (u * ((K + 1) * h - Real.log E) + (1 - u) * (-((K - 1) * h) - Real.log E))
        - 2 * (q * h - (1 - q) * ((K - 1) * h))
        = 2 * K * h * (u - q) + (K - 1) * h - Real.log E := by ring
    have hωρ : ω * ρ - ω = ω * B := by rw [hBdef]; ring
    rw [hJu, hJq, hmain, h1r, hx21, hD0, huq, hκ, hr, hx₁A, hωρ]
    field_simp
    subst hAdef hBdef hCdef hEdef
    ring
  have hcore := largeStar_core (s := K * h) (ι := 1 / K) (by positivity) (by rw [hKdef]; exact hh1)
    (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
  have he1 : Real.exp (K * h) = ω * ρ := by rw [hKdef, Real.exp_nat_mul, ← hωdef, hωk]
  have he2 : Real.exp (K * h * (1 / K)) = ω := by
    rw [hωdef]; congr 1; field_simp
  rw [he1, he2, ← hEdef, ← hAdef, ← hCdef] at hcore
  have hK : Jp r u - 2 * Jp r q + (r * x₁ + r - q) ^ 2 / (2 * r * (1 - r)) + κ * (u - q)
      + κ * r * (x₂ - x₁) < 0 := by
    rw [hidK]
    exact hcore
  exact largeStar_expansion (k := k) (by omega) hr0 hr1 hq0 hq1 hu0 hu1 hκ0 hx₁' hx₂' hx₃' hc₁ hK

/-- `r(h) = (ρ - 1)/(ωρ - 1)` with `ω = e^h` and `ρ = ω^{k-1}`. -/
theorem largeStarR_eq {k : ℕ} (hk : 1 ≤ k) (h : ℝ) :
    largeStarR k h = (Real.exp h ^ (k - 1) - 1) / (Real.exp h * Real.exp h ^ (k - 1) - 1) := by
  rw [largeStarR, ← pow_succ']
  congr 3
  omega

/-- `0 < r(h) < 1` for `h > 0`. -/
theorem largeStarR_mem {k : ℕ} (hk : 2 ≤ k) {h : ℝ} (hh : 0 < h) :
    largeStarR k h ∈ Set.Ioo (0:ℝ) 1 := by
  have hω : 1 < Real.exp h := Real.one_lt_exp_iff.mpr hh
  have hρ : 1 < Real.exp h ^ (k - 1) := one_lt_pow₀ hω (by omega)
  rw [largeStarR_eq (by omega)]
  have hA : 0 < Real.exp h * Real.exp h ^ (k - 1) - 1 := by nlinarith
  refine ⟨div_pos (by linarith) hA, (div_lt_one hA).mpr (by nlinarith)⟩

/-- `r(h) < r_k` for `h > 0`. -/
theorem largeStarR_lt_rk {k : ℕ} (hk : 2 ≤ k) {h : ℝ} (hh : 0 < h) : largeStarR k h < rk k := by
  have hω : 1 < Real.exp h := Real.one_lt_exp_iff.mpr hh
  have hρ : 1 < Real.exp h ^ (k - 1) := one_lt_pow₀ hω (by omega)
  have hA : 0 < Real.exp h * Real.exp h ^ (k - 1) - 1 := by nlinarith
  have hk0 : (0:ℝ) < k := by positivity
  have hT := tangentRemainder_pos (d := k) hk (u := 1) (r := Real.exp h) zero_le_one
    (Real.exp_pos h) (ne_of_lt hω)
  have hpow : Real.exp h ^ k = Real.exp h * Real.exp h ^ (k - 1) := by
    rw [← pow_succ']; congr 1; omega
  unfold tangentRemainder at hT
  rw [one_pow, hpow] at hT
  rw [largeStarR_eq (by omega), rk, div_lt_div_iff₀ hA hk0]
  nlinarith

/-- `r(h) → r_k` as `h ↓ 0`. -/
theorem largeStarR_tendsto {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (largeStarR k) (𝓝[>] 0) (𝓝 (rk k)) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hd : ∀ m : ℕ, Tendsto (fun t : ℝ => t⁻¹ * (Real.exp t ^ m - 1)) (𝓝[≠] 0) (𝓝 (m : ℝ)) := by
    intro m
    have h1 : HasDerivAt (fun t : ℝ => Real.exp t ^ m - 1) (m : ℝ) 0 := by
      have := ((Real.hasDerivAt_exp 0).pow m).sub_const 1
      simpa using this
    have h2 := hasDerivAt_iff_tendsto_slope_zero.mp h1
    simpa using h2
  have hq := (hd (k - 1)).div (hd k) hk0
  have hmono : 𝓝[>] (0:ℝ) ≤ 𝓝[≠] 0 := nhdsWithin_mono _ (fun x hx => ne_of_gt hx)
  have hlim : ((k - 1 : ℕ) : ℝ) / k = rk k := by
    rw [rk, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [← hlim]
  refine (hq.mono_left hmono).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  simp only [Pi.div_apply]
  rw [largeStarR, mul_div_mul_left _ _ (inv_ne_zero ht0)]

/-- `r(h)` is continuous on `h > 0`. -/
theorem largeStarR_continuousOn {k : ℕ} (hk : 1 ≤ k) :
    ContinuousOn (largeStarR k) (Set.Ioi 0) := by
  unfold largeStarR
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun h hh => ?_
  have : 1 < Real.exp h ^ k := one_lt_pow₀ (Real.one_lt_exp_iff.mpr hh) (by omega)
  linarith

/-- **`eq:large-star-parameters`.**  For `h > 0`, the partner of `r(h)` is `q_{k,r(h)} = e^h r(h)`
and `κ*_{K_{1,k}}(r(h)) = 2kh/(e^{(k-1)h} - 1)`. -/
theorem largeStar_kappaStar {k : ℕ} (hk : 2 ≤ k) [DecidableRel (starGraph k).Adj] {h : ℝ}
    (hh : 0 < h) :
    starPartner k (largeStarR k h) = Real.exp h * largeStarR k h ∧
      kappaStar (starGraph k) (largeStarR k h) = 2 * k * h / (Real.exp h ^ (k - 1) - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨hr0, hr1⟩ := largeStarR_mem hk hh
  have hrk := largeStarR_lt_rk hk hh
  have hrne : largeStarR (n + 2) h ≠ rk (n + 2) := ne_of_lt hrk
  have hrρ : largeStarR (n + 2) h ≠ rho n := by rwa [rk_eq_rho] at hrne
  obtain ⟨ω, hωdef⟩ : ∃ ω, ω = Real.exp h := ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = ω ^ (n + 1) := ⟨_, rfl⟩
  have hω : 1 < ω := by rw [hωdef]; exact Real.one_lt_exp_iff.mpr hh
  have hρ : 1 < ρ := by rw [hρdef]; exact one_lt_pow₀ hω (by omega)
  have hA : 0 < ω * ρ - 1 := by nlinarith
  have hR : largeStarR (n + 2) h = (ρ - 1) / (ω * ρ - 1) := by
    rw [largeStarR_eq (by omega), ← hωdef, show n + 2 - 1 = n + 1 from rfl, hρdef]
  rw [← hωdef, show n + 2 - 1 = n + 1 from rfl, ← hρdef]
  obtain ⟨r, hr⟩ : ∃ r, r = largeStarR (n + 2) h := ⟨_, rfl⟩
  rw [← hr] at hr0 hr1 hrρ hrne ⊢
  have hrdef : r * (ω * ρ - 1) = ρ - 1 := by rw [hr, hR, div_mul_cancel₀ _ hA.ne']
  -- `ωr` is a partner of `r`
  have hq0 : 0 < ω * r := by positivity
  have hq1 : ω * r < 1 := by nlinarith
  have hqne : ω * r ≠ r := by
    intro heq
    have : (ω - 1) * r = 0 := by linarith
    rcases mul_eq_zero.mp this with h1 | h1
    · linarith
    · linarith
  have hlev : phiFun n (ω * r) = phiFun n r := by
    unfold phiFun
    rw [mul_pow, ← hρdef]
    linear_combination (-r ^ (n + 1)) * hrdef
  obtain ⟨q, -, huniq⟩ := exists_unique_partner hr0 hr1 hrρ
  have hspec := starPartner_spec hr0 hr1 hrρ
  have hpart : starPartner (n + 2) r = ω * r :=
    (huniq _ hspec).trans (huniq _ ⟨⟨hq0, hq1⟩, hqne, hlev⟩).symm
  refine ⟨hpart, ?_⟩
  rw [(star_local (k := n + 2) hk hr0 hr1).1, starLambda_ne hrne, hpart,
    show ω * r / r = ω by field_simp, hωdef, Real.log_exp, ← hωdef, mul_pow, ← hρdef]
  have hr1' : 0 < r ^ (n + 1) := by positivity
  have hB : ρ - 1 ≠ 0 := by linarith
  rw [show n + 2 - 1 = n + 1 from rfl]
  field_simp

/-- **`thm:stars`(d).**  For `k ≥ 15` there is `η > 0` such that `κ_H(r) < κ*_H(r)` for every
`r ∈ (r_k - η, r_k)`, and for each such `r` there is a minimizer `W` at `p = p_H(r)` with
`e(W) < r`. -/
theorem stars_large {k : ℕ} (hk : 15 ≤ k) [DecidableRel (starGraph k).Adj] :
    ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Set.Ioo (rk k - η) (rk k),
      kappaH (starGraph k) r < ENNReal.ofReal (kappaStar (starGraph k) r) ∧
      ∃ W : Graphon, IsMinimizer (starGraph k) (pH (starGraph k) r) r W ∧ W.edgeDensity < r := by
  have hk2 : 2 ≤ k := by omega
  have hkR : (0:ℝ) < k := by positivity
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ, h₀ = 1 / (10000000 * k) := ⟨_, rfl⟩
  have hh₀0 : 0 < h₀ := by rw [hh₀]; positivity
  refine ⟨rk k - largeStarR k h₀, by linarith [largeStarR_lt_rk hk2 hh₀0], ?_⟩
  rintro r ⟨hr₁, hr₂⟩
  have hr₁' : largeStarR k h₀ < r := by linarith
  -- a parameter `h₁ ∈ (0, h₀)` with `r < r(h₁)`
  have ev : ∀ᶠ h in 𝓝[>] (0:ℝ), r < largeStarR k h ∧ h < h₀ := by
    have e1 := (largeStarR_tendsto hk2).eventually_const_lt hr₂
    have e2 : ∀ᶠ h in 𝓝[>] (0:ℝ), h < h₀ :=
      (eventually_lt_nhds hh₀0).filter_mono nhdsWithin_le_nhds
    exact e1.and e2
  obtain ⟨h₁, ⟨hrh₁, hh₁h₀⟩, hh₁0⟩ := (ev.and self_mem_nhdsWithin).exists
  have hh₁0' : (0:ℝ) < h₁ := hh₁0
  -- the intermediate value theorem
  have hcont : ContinuousOn (largeStarR k) (Set.Icc h₁ h₀) :=
    (largeStarR_continuousOn (by omega)).mono fun x hx => lt_of_lt_of_le hh₁0' hx.1
  obtain ⟨h, hhmem, hhr⟩ := intermediate_value_Icc' hh₁h₀.le hcont ⟨hr₁'.le, hrh₁.le⟩
  have hh0 : 0 < h := lt_of_lt_of_le hh₁0' hhmem.1
  have hkh : (k : ℝ) * h ≤ 1 / 10000000 := by
    have : (k : ℝ) * h ≤ k * h₀ := mul_le_mul_of_nonneg_left hhmem.2 hkR.le
    rw [hh₀] at this
    calc (k : ℝ) * h ≤ k * (1 / (10000000 * k)) := this
      _ = 1 / 10000000 := by field_simp
  subst hhr
  obtain ⟨hr0, hr1⟩ := largeStarR_mem hk2 hh0
  obtain ⟨W, hWf, hWe, hWratio⟩ := largeStar_exists_graphon hk hh0 hkh
  have hκ := (largeStar_kappaStar hk2 hh0).2
  have hΔ : 2 ≤ (starGraph k).maxDegree := two_le_maxDegree hk2
  have hκpos : 0 < kappaStar (starGraph k) (largeStarR k h) := (kappaStar_pos _ hΔ hr0 hr1).2.1
  have hgap : kappaH (starGraph k) (largeStarR k h)
      < ENNReal.ofReal (kappaStar (starGraph k) (largeStarR k h)) := by
    have hle : kappaH (starGraph k) (largeStarR k h)
        ≤ ENNReal.ofReal (W.Ip (largeStarR k h) / (largeStarR k h - W.edgeDensity)) := by
      unfold kappaH
      exact iInf₂_le (f := fun (W : Graphon) (_ : Feasible (starGraph k) (largeStarR k h) W ∧
        W.edgeDensity < largeStarR k h) =>
        ENNReal.ofReal (W.Ip (largeStarR k h) / (largeStarR k h - W.edgeDensity))) W ⟨hWf, hWe⟩
    refine hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hκpos).mpr ?_)
    rw [hκ]
    exact hWratio
  obtain ⟨⟨W₀, -, hW₀e, -, hW₀min, -⟩, -⟩ := coexistence (starGraph k) hΔ hr0 hr1 hgap
  exact ⟨hgap, W₀, hW₀min, hW₀e⟩

end UpperTailPhaseBoundaries.Stars
