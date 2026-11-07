import Mathlib

/-!
# The finite-dimensional inequalities behind `lem:spectral-path` (`app:paths`)

`lem:two-point` and `lem:finite-path`.  These are pure real inequalities; see
`paper/sections/appendix_paths.tex`.
-/

namespace UpperTailPhaseBoundaries.Paths

open Finset

/-! ### Elementary tools -/

/-- If `0 ≤ x i ≤ c` on `S` and the weights `a i` are nonnegative, then
`∑ a i * x i ^ (K + 1) ≤ (∑ a i * x i) * c ^ K`. -/
private lemma sum_mul_pow_le {ι : Type*} (S : Finset ι) (a x : ι → ℝ) (c : ℝ) (K : ℕ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hx0 : ∀ i ∈ S, 0 ≤ x i) (hxc : ∀ i ∈ S, x i ≤ c) :
    ∑ i ∈ S, a i * x i ^ (K + 1) ≤ (∑ i ∈ S, a i * x i) * c ^ K := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have h : a i * x i ^ (K + 1) = a i * x i * x i ^ K := by ring
  rw [h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hx0 i hi) (hxc i hi) K)
    (mul_nonneg (ha i hi) (hx0 i hi))

/-- Completing the square: `(m t - B)² ≥ 0` together with `q ≤ B t`. -/
private lemma complete_square {m t q B : ℝ} (hm : 0 ≤ m) (hqB : q ≤ B * t) :
    -B ^ 2 ≤ m ^ 2 * t ^ 2 - 2 * m * q := by
  nlinarith [sq_nonneg (m * t - B), mul_nonneg hm (by linarith : (0 : ℝ) ≤ B * t - q)]

/-! ### The odd case -/

/-- The polynomial heart of the one-variable estimates: with `r = 1/s`, `s ≥ 1`,
`((m+1)(1-r))² ≤ c m (s² - 3 + 2r)` as soon as `(m+1)² ≤ 3 m c`. -/
private lemma poly_aux_gen {m s r c : ℝ} (hm : 0 < m) (hc : 0 < c) (hcond : (m + 1) ^ 2 ≤ 3 * m * c)
    (hs1 : 1 ≤ s) (hsr : s * r = 1) :
    ((m + 1) * (1 - r)) ^ 2 ≤ c * m * (s ^ 2 - 3 + 2 * r) := by
  have hid : s ^ 2 * (c * m * (s ^ 2 - 3 + 2 * r) - (m + 1) ^ 2 * (1 - r) ^ 2)
      = (s - 1) ^ 2 * (c * m * s * (s + 2) - (m + 1) ^ 2) := by
    linear_combination (2 * c * m * s + (m + 1) ^ 2 * (2 * s - s * r - 1)) * hsr
  have hnn : 0 ≤ (s - 1) ^ 2 * (c * m * s * (s + 2) - (m + 1) ^ 2) := by
    refine mul_nonneg (sq_nonneg _) ?_
    nlinarith [mul_nonneg (mul_nonneg hc.le hm.le)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ s - 1) (by linarith : (0 : ℝ) ≤ s + 3))]
  have hs2 : (0 : ℝ) < s ^ 2 := by nlinarith
  nlinarith [hid, hnn, hs2]

/-- The one-variable estimate, in a form with a free constant `c`: with `r = 1/s`, `s ≥ 1`,
`(1 - r^(M+1))² ≤ c (M s² + 2 r^M - M - 2)` as soon as `(M+1)² ≤ 3 M c`. -/
private lemma one_var_gen {M : ℕ} (hM : 2 ≤ M) {s r c : ℝ} (hs1 : 1 ≤ s) (hr0 : 0 < r)
    (hsr : s * r = 1) (hc : 0 < c) (hcond : ((M : ℝ) + 1) ^ 2 ≤ 3 * (M : ℝ) * c) :
    (1 - r ^ (M + 1)) ^ 2 ≤ c * ((M : ℝ) * s ^ 2 + 2 * r ^ M - (M : ℝ) - 2) := by
  have hmm : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hr1 : r ≤ 1 := by nlinarith
  -- Bernoulli's inequality, twice
  have hb1 : 1 + (M : ℝ) * (r - 1) ≤ r ^ M := by
    have h := one_add_mul_le_pow (a := r - 1) (by linarith) M
    rwa [show (1 : ℝ) + (r - 1) = r by ring] at h
  have hb2 : 1 + ((M : ℝ) + 1) * (r - 1) ≤ r ^ (M + 1) := by
    have h := one_add_mul_le_pow (a := r - 1) (by linarith) (M + 1)
    rw [show (1 : ℝ) + (r - 1) = r by ring] at h
    push_cast at h
    linarith
  have hb3 : r ^ (M + 1) ≤ 1 := pow_le_one₀ hr0.le hr1
  have h4 : (0 : ℝ) ≤ 1 - r ^ (M + 1) := by linarith
  have h5 : 1 - r ^ (M + 1) ≤ ((M : ℝ) + 1) * (1 - r) := by linarith
  have h6 : (1 - r ^ (M + 1)) ^ 2 ≤ (((M : ℝ) + 1) * (1 - r)) ^ 2 :=
    pow_le_pow_left₀ h4 h5 2
  have hkey : (((M : ℝ) + 1) * (1 - r)) ^ 2 ≤ c * (M : ℝ) * (s ^ 2 - 3 + 2 * r) :=
    poly_aux_gen (by linarith) hc hcond hs1 hsr
  have hlast : 0 ≤ c * (r ^ M - (1 + (M : ℝ) * (r - 1))) :=
    mul_nonneg hc.le (by linarith)
  nlinarith [h6, hkey, hlast]

/-- The one-variable estimate behind the odd case of `lem:finite-path`:
with `r = 1/s` and `s ≥ 1`, `(1 - r^(M+1))² ≤ M² s² + 2 M r^M - M² - 2M`.
This is the paper's `φ(α) ≥ L+1 + (1 - L⁻²)(1-α)²` combined with `α ≥ σ₊^{-L}`,
cleared of denominators. -/
private lemma odd_one_var {M : ℕ} (hM : 2 ≤ M) {s r : ℝ} (hs1 : 1 ≤ s) (hr0 : 0 < r)
    (hsr : s * r = 1) :
    (1 - r ^ (M + 1)) ^ 2 ≤ (M : ℝ) ^ 2 * s ^ 2 + 2 * (M : ℝ) * r ^ M - (M : ℝ) ^ 2
      - 2 * (M : ℝ) := by
  have hmm : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have h := one_var_gen hM hs1 hr0 hsr (c := (M : ℝ)) (by linarith) (by nlinarith)
  nlinarith [h]

/-- The final linear combination of the odd case. -/
private lemma odd_combine {m s t p q A B : ℝ} (hm : 2 ≤ m)
    (hXA : (1 - A) ^ 2 ≤ m ^ 2 * s ^ 2 + 2 * m * p - m ^ 2 - 2 * m)
    (hcs : -B ^ 2 ≤ m ^ 2 * t ^ 2 - 2 * m * q) (hB2 : B ^ 2 ≤ (1 - A) ^ 2) :
    m + 2 ≤ m * (s ^ 2 + t ^ 2) + 2 * (p - q) := by
  nlinarith

/-- The odd case of `lem:finite-path`, in abstract form.  Here `s, t` are the two
"sign radii" `σ±`, `p, q` the two weighted means `π±` and `A, B` the two masses `α±`;
`M = L - 1`. -/
private lemma odd_core {M : ℕ} (hM : 2 ≤ M) {s t p q A B : ℝ}
    (hs : 0 ≤ s) (_hp : 0 ≤ p) (_hq : 0 ≤ q) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A + B ≤ 1) (hpA : p ≤ A * s) (hqB : q ≤ B * t)
    (hkey : 1 ≤ p * s ^ M) :
    ((M : ℝ) + 2) ≤ (M : ℝ) * (s ^ 2 + t ^ 2) + 2 * (p - q) := by
  have hmm : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hM0 : M ≠ 0 := by omega
  have hs0 : 0 < s := by
    rcases lt_or_eq_of_le hs with h | h
    · exact h
    · exfalso
      rw [← h, zero_pow hM0, mul_zero] at hkey
      linarith
  have hA1 : A ≤ 1 := by linarith
  have hps : p ≤ s := le_trans hpA (mul_le_of_le_one_left hs hA1)
  have hs1 : 1 ≤ s := by
    by_contra hc
    rw [not_le] at hc
    have h2 : p * s ^ M ≤ s * s ^ M := mul_le_mul_of_nonneg_right hps (pow_nonneg hs M)
    have h3 : s * s ^ M < 1 := by
      have he : s * s ^ M = s ^ (M + 1) := by ring
      rw [he]
      exact pow_lt_one₀ hs hc (by omega)
    linarith
  have hs2 : (0 : ℝ) < s ^ 2 := by positivity
  -- the reciprocal
  have hr0 : 0 < s⁻¹ := inv_pos.mpr hs0
  have hsr : s * s⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hs0)
  have hpM : s⁻¹ ^ M ≤ p := by
    have h2 : (0 : ℝ) < s ^ M := pow_pos hs0 M
    have h3 : (s ^ M)⁻¹ * (p * s ^ M) = p := by field_simp
    calc (s⁻¹) ^ M = (s ^ M)⁻¹ := by rw [inv_pow]
      _ ≤ (s ^ M)⁻¹ * (p * s ^ M) := le_mul_of_one_le_right (inv_pos.mpr h2).le hkey
      _ = p := h3
  have core := odd_one_var hM hs1 hr0 hsr
  have hsps : s * s⁻¹ ^ (M + 1) = s⁻¹ ^ M := by
    have he : s * s⁻¹ ^ (M + 1) = s * s⁻¹ * s⁻¹ ^ M := by ring
    rw [he, hsr, one_mul]
  have hstar0 : (s - s⁻¹ ^ M) ^ 2
      ≤ s ^ 2 * ((M : ℝ) ^ 2 * s ^ 2 + 2 * (M : ℝ) * s⁻¹ ^ M - (M : ℝ) ^ 2 - 2 * (M : ℝ)) := by
    have he : s * (1 - s⁻¹ ^ (M + 1)) = s - s⁻¹ ^ M := by rw [mul_sub, mul_one, hsps]
    have h1 : (s - s⁻¹ ^ M) ^ 2 = s ^ 2 * (1 - s⁻¹ ^ (M + 1)) ^ 2 := by
      calc (s - s⁻¹ ^ M) ^ 2 = (s * (1 - s⁻¹ ^ (M + 1))) ^ 2 := by rw [he]
        _ = s ^ 2 * (1 - s⁻¹ ^ (M + 1)) ^ 2 := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_left core hs2.le
  have hstar : (s - p) ^ 2
      ≤ s ^ 2 * ((M : ℝ) ^ 2 * s ^ 2 + 2 * (M : ℝ) * p - (M : ℝ) ^ 2 - 2 * (M : ℝ)) := by
    have h1 : (s - p) ^ 2 ≤ (s - s⁻¹ ^ M) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : s ^ 2 * (2 * (M : ℝ) * s⁻¹ ^ M) ≤ s ^ 2 * (2 * (M : ℝ) * p) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hpM (by linarith : (0 : ℝ) ≤ 2 * (M : ℝ))) hs2.le
    linarith
  -- transfer back to the mass `A`
  have hsq : s ^ 2 * (1 - A) ^ 2 ≤ (s - p) ^ 2 := by
    have h1 : 0 ≤ s * (1 - A) := mul_nonneg hs (by linarith)
    have h2 : s * (1 - A) ≤ s - p := by linarith
    calc s ^ 2 * (1 - A) ^ 2 = (s * (1 - A)) ^ 2 := by ring
      _ ≤ (s - p) ^ 2 := pow_le_pow_left₀ h1 h2 2
  have hXA : (1 - A) ^ 2
      ≤ (M : ℝ) ^ 2 * s ^ 2 + 2 * (M : ℝ) * p - (M : ℝ) ^ 2 - 2 * (M : ℝ) :=
    le_of_mul_le_mul_left (le_trans hsq hstar) hs2
  have hcsq : -B ^ 2 ≤ (M : ℝ) ^ 2 * t ^ 2 - 2 * (M : ℝ) * q :=
    complete_square (by linarith) hqB
  have hB2 : B ^ 2 ≤ (1 - A) ^ 2 := pow_le_pow_left₀ hB (by linarith) 2
  exact odd_combine hmm hXA hcsq hB2

/-! ### Arithmetic–geometric mean and an exponential bound -/

/-- A Bernoulli-type bound: `(1 - nδ)(1 + δ)ⁿ ≤ 1` whenever `1 + δ ≥ 0`. -/
private lemma bernoulli_aux {δ : ℝ} (hδ : 0 ≤ 1 + δ) (n : ℕ) :
    (1 - (n : ℝ) * δ) * (1 + δ) ^ n ≤ 1 := by
  rcases eq_or_lt_of_le hδ with h | h
  · rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; norm_num
    · rw [← h, zero_pow (by omega), mul_zero]; norm_num
  · have hr : (0 : ℝ) < (1 + δ)⁻¹ := inv_pos.mpr h
    have hb : 1 + (n : ℝ) * ((1 + δ)⁻¹ - 1) ≤ ((1 + δ)⁻¹) ^ n := by
      have h' := one_add_mul_le_pow (a := (1 + δ)⁻¹ - 1) (by linarith) n
      rwa [show (1 : ℝ) + ((1 + δ)⁻¹ - 1) = (1 + δ)⁻¹ by ring] at h'
    have hd : -δ ≤ (1 + δ)⁻¹ - 1 := by
      have he : (1 + δ)⁻¹ - 1 + δ = δ ^ 2 / (1 + δ) := by field_simp; ring
      have : (0 : ℝ) ≤ δ ^ 2 / (1 + δ) := by positivity
      linarith
    have h1 : 1 - (n : ℝ) * δ ≤ ((1 + δ)⁻¹) ^ n := by
      have := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)
      linarith
    calc (1 - (n : ℝ) * δ) * (1 + δ) ^ n ≤ ((1 + δ)⁻¹) ^ n * (1 + δ) ^ n :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hδ n)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ (ne_of_gt h), one_pow]

/-- The arithmetic–geometric mean inequality for one copy of `y` and `n` copies of `z/n`:
`(n+1)^(n+1) y zⁿ ≤ nⁿ (y+z)^(n+1)`. -/
private lemma amgm_pow {y z : ℝ} (hy : 0 ≤ y) (hz : 0 ≤ z) {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ (n + 1) * (y * z ^ n) ≤ (n : ℝ) ^ n * (y + z) ^ (n + 1) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ y + z) with hT | hT
  · have hy0 : y = 0 := by linarith
    have hz0 : z = 0 := by linarith
    rw [hy0, hz0, zero_pow (by omega : n ≠ 0)]
    simp
  · obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = ((n : ℝ) + 1) * z / ((n : ℝ) * (y + z)) - 1 := ⟨_, rfl⟩
    have h1 : 1 + δ = ((n : ℝ) + 1) * z / ((n : ℝ) * (y + z)) := by rw [hδdef]; ring
    have h2 : 1 - (n : ℝ) * δ = ((n : ℝ) + 1) * y / (y + z) := by
      rw [hδdef]; field_simp; ring
    have h3 : (0 : ℝ) ≤ 1 + δ := by
      rw [h1]; positivity
    have hkey := bernoulli_aux h3 n
    have heq : ((n : ℝ) + 1) ^ (n + 1) * (y * z ^ n)
        = (n : ℝ) ^ n * (y + z) ^ (n + 1) * ((1 - (n : ℝ) * δ) * (1 + δ) ^ n) := by
      rw [h1, h2, div_pow, mul_pow, mul_pow]
      field_simp
      ring
    rw [heq]
    have hpos : (0 : ℝ) ≤ (n : ℝ) ^ n * (y + z) ^ (n + 1) := by positivity
    calc (n : ℝ) ^ n * (y + z) ^ (n + 1) * ((1 - (n : ℝ) * δ) * (1 + δ) ^ n)
        ≤ (n : ℝ) ^ n * (y + z) ^ (n + 1) * 1 := mul_le_mul_of_nonneg_left hkey hpos
      _ = (n : ℝ) ^ n * (y + z) ^ (n + 1) := mul_one _

/-- `(L+1)^L < (L-1) L^L` for `L ≥ 4`, i.e. `(1 + 1/L)^L ≤ e < 3 ≤ L - 1`. -/
private lemma pow_succ_lt {L : ℕ} (hL : 4 ≤ L) :
    ((L : ℝ) + 1) ^ L < ((L : ℝ) - 1) * (L : ℝ) ^ L := by
  have hL0 : (0 : ℝ) < (L : ℝ) := by
    have : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hL4 : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hfac : ((L : ℝ) + 1) = (L : ℝ) * (1 + 1 / (L : ℝ)) := by field_simp
  have hbern : 1 + 1 / (L : ℝ) ≤ Real.exp (1 / (L : ℝ)) := by
    have := Real.add_one_le_exp (1 / (L : ℝ))
    linarith
  have hpow : (1 + 1 / (L : ℝ)) ^ L ≤ Real.exp 1 := by
    calc (1 + 1 / (L : ℝ)) ^ L ≤ (Real.exp (1 / (L : ℝ))) ^ L :=
          pow_le_pow_left₀ (by positivity) hbern L
      _ = Real.exp ((L : ℝ) * (1 / (L : ℝ))) := by rw [Real.exp_nat_mul]
      _ = Real.exp 1 := by rw [mul_one_div, div_self (ne_of_gt hL0)]
  have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hLm : (3 : ℝ) ≤ (L : ℝ) - 1 := by linarith
  calc ((L : ℝ) + 1) ^ L = (L : ℝ) ^ L * (1 + 1 / (L : ℝ)) ^ L := by
        rw [← mul_pow, ← hfac]
    _ < (L : ℝ) ^ L * ((L : ℝ) - 1) := by
        have hLL : (0 : ℝ) < (L : ℝ) ^ L := by positivity
        exact mul_lt_mul_of_pos_left (lt_of_le_of_lt hpow (lt_of_lt_of_le he hLm)) hLL
    _ = ((L : ℝ) - 1) * (L : ℝ) ^ L := by ring

/-! ### Auxiliary estimates for the two-point lemma -/

/-- `exp 1 < 3`. -/
private lemma exp_one_lt_three : Real.exp 1 < 3 :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

/-- `exp (1/2) ≤ 2`. -/
private lemma exp_half_le_two : Real.exp (1 / 2 : ℝ) ≤ 2 := by
  have hsq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith [hsq, hpos, exp_one_lt_three]

/-- `(2m+1)^m ≤ 4·(2m-1)^m` for `m ≥ 1`: the `m`-th power of `(1+1/(2m))/(1-1/(2m))` is at most
`e^{1/2}/(1/2) ≤ 4`. -/
private lemma odd_ratio_pow_le_four {m : ℕ} (hm : 1 ≤ m) :
    (2 * (m : ℝ) + 1) ^ m ≤ 4 * (2 * (m : ℝ) - 1) ^ m := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht0 : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  have hA : (2 * (m : ℝ) + 1) = 2 * (m : ℝ) * (1 + 1 / (2 * (m : ℝ))) := by field_simp
  have hB : (2 * (m : ℝ) - 1) = 2 * (m : ℝ) * (1 - 1 / (2 * (m : ℝ))) := by field_simp
  have h1 : (1 + 1 / (2 * (m : ℝ))) ^ m ≤ 2 := by
    have e1 : 1 + 1 / (2 * (m : ℝ)) ≤ Real.exp (1 / (2 * (m : ℝ))) := by
      have := Real.add_one_le_exp (1 / (2 * (m : ℝ))); linarith
    have e2 : (1 + 1 / (2 * (m : ℝ))) ^ m ≤ Real.exp (1 / (2 * (m : ℝ))) ^ m :=
      pow_le_pow_left₀ (by positivity) e1 m
    have e3 : Real.exp (1 / (2 * (m : ℝ))) ^ m = Real.exp ((m : ℝ) * (1 / (2 * (m : ℝ)))) :=
      (Real.exp_nat_mul _ _).symm
    have e4 : (m : ℝ) * (1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp
    rw [e3, e4] at e2
    exact le_trans e2 exp_half_le_two
  have h2 : (1 / 2 : ℝ) ≤ (1 - 1 / (2 * (m : ℝ))) ^ m := by
    have hle : (-2 : ℝ) ≤ -(1 / (2 * (m : ℝ))) := by
      rw [neg_le_neg_iff, div_le_iff₀ ht0]
      linarith
    have hb := one_add_mul_le_pow hle m
    have e5 : (1 : ℝ) + (m : ℝ) * -(1 / (2 * (m : ℝ))) = 1 / 2 := by field_simp; ring
    have e6 : (1 : ℝ) + -(1 / (2 * (m : ℝ))) = 1 - 1 / (2 * (m : ℝ)) := by ring
    rw [e5, e6] at hb
    exact hb
  have hpow : (0 : ℝ) < (2 * (m : ℝ)) ^ m := by positivity
  calc (2 * (m : ℝ) + 1) ^ m = (2 * (m : ℝ)) ^ m * (1 + 1 / (2 * (m : ℝ))) ^ m := by
        rw [← mul_pow, ← hA]
    _ ≤ (2 * (m : ℝ)) ^ m * 2 := by nlinarith
    _ ≤ 4 * ((2 * (m : ℝ)) ^ m * (1 - 1 / (2 * (m : ℝ))) ^ m) := by nlinarith
    _ = 4 * (2 * (m : ℝ) - 1) ^ m := by rw [← mul_pow, ← hB]

/-- The core of `eq:two-point-auxiliary`: `4UV(U³+V³) ≤ (U+V)(U²+V²)²`, because the difference
is `(U+V)(U-V)⁴`. -/
private lemma four_cube_le {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    4 * (U * V) * (U ^ 3 + V ^ 3) ≤ (U + V) * (U ^ 2 + V ^ 2) ^ 2 := by
  have hid : (U + V) * (U ^ 2 + V ^ 2) ^ 2 - 4 * (U * V) * (U ^ 3 + V ^ 3)
      = (U + V) * (U - V) ^ 4 := by ring
  have hnn : (0 : ℝ) ≤ (U + V) * (U - V) ^ 4 :=
    mul_nonneg (by linarith) (by positivity)
  linarith

/-- `eq:two-point-auxiliary` with the (amply sufficient) constant `1/4`:
`4UV(U^{2k+3}+V^{2k+3}) ≤ (U+V)(U²+V²)^{k+2}`. -/
private lemma four_pow_le {k : ℕ} {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    4 * (U * V) * (U ^ (2 * k + 3) + V ^ (2 * k + 3))
      ≤ (U + V) * (U ^ 2 + V ^ 2) ^ (k + 2) := by
  have hUk : (U ^ 2) ^ k ≤ (U ^ 2 + V ^ 2) ^ k :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) k
  have hVk : (V ^ 2) ^ k ≤ (U ^ 2 + V ^ 2) ^ k :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) k
  have hsplit : ∀ x : ℝ, x ^ (2 * k + 3) = (x ^ 2) ^ k * x ^ 3 := by
    intro x; rw [pow_add, pow_mul]
  have h1 : U ^ (2 * k + 3) + V ^ (2 * k + 3) ≤ (U ^ 2 + V ^ 2) ^ k * (U ^ 3 + V ^ 3) := by
    rw [hsplit U, hsplit V, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hUk (by positivity))
      (mul_le_mul_of_nonneg_right hVk (by positivity))
  calc 4 * (U * V) * (U ^ (2 * k + 3) + V ^ (2 * k + 3))
      ≤ 4 * (U * V) * ((U ^ 2 + V ^ 2) ^ k * (U ^ 3 + V ^ 3)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = (U ^ 2 + V ^ 2) ^ k * (4 * (U * V) * (U ^ 3 + V ^ 3)) := by ring
    _ ≤ (U ^ 2 + V ^ 2) ^ k * ((U + V) * (U ^ 2 + V ^ 2) ^ 2) :=
        mul_le_mul_of_nonneg_left (four_cube_le hU hV) (by positivity)
    _ = (U + V) * (U ^ 2 + V ^ 2) ^ (k + 2) := by rw [pow_add]; ring

/-- Gauss' sum, in real form. -/
private lemma sum_range_cast (n : ℕ) :
    (∑ j ∈ Finset.range n, (j : ℝ)) * 2 = (n : ℝ) * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      push_cast
      ring

/-- `U^{N+1} - 1 ≤ (N+1) U^N (U-1)` for `U ≥ 1`. -/
private lemma pow_succ_sub_one_le {N : ℕ} {U : ℝ} (hU : 1 ≤ U) :
    U ^ (N + 1) - 1 ≤ ((N : ℝ) + 1) * U ^ N * (U - 1) := by
  have hgeom : (∑ i ∈ Finset.range (N + 1), U ^ i) * (U - 1) = U ^ (N + 1) - 1 :=
    geom_sum_mul U _
  have hbd : (∑ i ∈ Finset.range (N + 1), U ^ i) ≤ ((N : ℝ) + 1) * U ^ N := by
    have hterm : ∀ i ∈ Finset.range (N + 1), U ^ i ≤ U ^ N := fun i hi =>
      pow_le_pow_right₀ hU (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
    calc (∑ i ∈ Finset.range (N + 1), U ^ i) ≤ ∑ _i ∈ Finset.range (N + 1), U ^ N :=
          Finset.sum_le_sum hterm
      _ = ((N : ℝ) + 1) * U ^ N := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast; ring
  calc U ^ (N + 1) - 1 = (∑ i ∈ Finset.range (N + 1), U ^ i) * (U - 1) := hgeom.symm
    _ ≤ ((N : ℝ) + 1) * U ^ N * (U - 1) := mul_le_mul_of_nonneg_right hbd (by linarith)

/-- The sharp quadratic lower bound `N U^{N+2} - (N+2) U^N + 2 ≥ N(N+2)(U-1)²` for `U ≥ 1`.
This is the second-order expansion of `φ` at its minimum in the proof of `lem:finite-path`. -/
private lemma geom_quad_lower {N : ℕ} {U : ℝ} (hU : 1 ≤ U) :
    (N : ℝ) * ((N : ℝ) + 2) * (U - 1) ^ 2
      ≤ (N : ℝ) * U ^ (N + 2) - ((N : ℝ) + 2) * U ^ N + 2 := by
  have hU0 : (0 : ℝ) ≤ U := by linarith
  have hU1 : (0 : ℝ) ≤ U - 1 := by linarith
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ U ^ n := fun n => one_le_pow₀ hU
  have bern : ∀ n : ℕ, (n : ℝ) * (U - 1) ≤ U ^ n - 1 := by
    intro n
    have h := one_add_mul_le_pow (a := U - 1) (by linarith) n
    rw [show (1 : ℝ) + (U - 1) = U by ring] at h
    linarith
  have term : ∀ j ∈ Finset.range N,
      (2 * (N : ℝ) + 1 - 2 * (j : ℝ)) * (U - 1) ≤ U ^ (N + 1) + U ^ N - 2 * U ^ j := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    have hjR : (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast hjN.le
    have e1 : U ^ (N + 1) - U ^ j = U ^ j * (U ^ (N + 1 - j) - 1) := by
      rw [mul_sub, mul_one, ← pow_add]; congr 2; omega
    have e2 : U ^ N - U ^ j = U ^ j * (U ^ (N - j) - 1) := by
      rw [mul_sub, mul_one, ← pow_add]; congr 2; omega
    have c1 : ((N + 1 - j : ℕ) : ℝ) = (N : ℝ) + 1 - (j : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ N + 1)]; push_cast; ring
    have c2 : ((N - j : ℕ) : ℝ) = (N : ℝ) - (j : ℝ) := by
      rw [Nat.cast_sub (by omega : j ≤ N)]
    have b1 := bern (N + 1 - j)
    have b2 := bern (N - j)
    rw [c1] at b1
    rw [c2] at b2
    have p1 : U ^ j * (((N : ℝ) + 1 - (j : ℝ)) * (U - 1)) ≤ U ^ j * (U ^ (N + 1 - j) - 1) :=
      mul_le_mul_of_nonneg_left b1 (by positivity)
    have p2 : U ^ j * (((N : ℝ) - (j : ℝ)) * (U - 1)) ≤ U ^ j * (U ^ (N - j) - 1) :=
      mul_le_mul_of_nonneg_left b2 (by positivity)
    have q1 : ((N : ℝ) + 1 - (j : ℝ)) * (U - 1) ≤ U ^ j * (((N : ℝ) + 1 - (j : ℝ)) * (U - 1)) := by
      nlinarith [hone j, mul_nonneg (by linarith : (0:ℝ) ≤ (N : ℝ) + 1 - (j : ℝ)) hU1]
    have q2 : ((N : ℝ) - (j : ℝ)) * (U - 1) ≤ U ^ j * (((N : ℝ) - (j : ℝ)) * (U - 1)) := by
      nlinarith [hone j, mul_nonneg (by linarith : (0:ℝ) ≤ (N : ℝ) - (j : ℝ)) hU1]
    linarith
  have hsum := Finset.sum_le_sum term
  have hlhs : (∑ j ∈ Finset.range N, (2 * (N : ℝ) + 1 - 2 * (j : ℝ)) * (U - 1))
      = (N : ℝ) * ((N : ℝ) + 2) * (U - 1) := by
    rw [← Finset.sum_mul]
    have hcoef : (∑ j ∈ Finset.range N, (2 * (N : ℝ) + 1 - 2 * (j : ℝ)))
        = (N : ℝ) * ((N : ℝ) + 2) := by
      have hg := sum_range_cast N
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        ← Finset.mul_sum]
      linear_combination -hg
    rw [hcoef]
  have hrhs : (∑ j ∈ Finset.range N, (U ^ (N + 1) + U ^ N - 2 * U ^ j))
      = (N : ℝ) * (U ^ (N + 1) + U ^ N) - 2 * ∑ j ∈ Finset.range N, U ^ j := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
  have hgeom : (∑ j ∈ Finset.range N, U ^ j) * (U - 1) = U ^ N - 1 := geom_sum_mul U N
  rw [hlhs, hrhs] at hsum
  have hprod := mul_le_mul_of_nonneg_right hsum hU1
  rw [show U ^ (N + 2) = U ^ N * U ^ 2 by rw [pow_add]]
  rw [show U ^ (N + 1) = U ^ N * U by rw [pow_succ]] at hprod
  nlinarith [hprod, hgeom]

/-- `U^{2k+1} ≤ 3` when `(2k+3)U² ≤ 2k+5` and `U ≥ 1`; here `3 > e ≥ (1+2/(2k+3))^{k+1}`. -/
private lemma pow_odd_le_three {k : ℕ} {U : ℝ} (hU : 1 ≤ U)
    (hU2 : (2 * (k : ℝ) + 3) * U ^ 2 ≤ 2 * (k : ℝ) + 5) : U ^ (2 * k + 1) ≤ 3 := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hc : (0 : ℝ) < 2 * (k : ℝ) + 3 := by linarith
  have hsq : U ^ 2 ≤ 1 + 2 / (2 * (k : ℝ) + 3) := by
    have h : U ^ 2 - 1 ≤ 2 / (2 * (k : ℝ) + 3) := by
      rw [le_div_iff₀ hc]; nlinarith
    linarith
  have hstep : U ^ (2 * k + 1) ≤ (U ^ 2) ^ (k + 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ hU (by omega)
  have hexp : (1 : ℝ) + 2 / (2 * (k : ℝ) + 3) ≤ Real.exp (2 / (2 * (k : ℝ) + 3)) := by
    have := Real.add_one_le_exp (2 / (2 * (k : ℝ) + 3)); linarith
  have h2 : (U ^ 2) ^ (k + 1) ≤ Real.exp (2 / (2 * (k : ℝ) + 3)) ^ (k + 1) :=
    pow_le_pow_left₀ (by positivity) (le_trans hsq hexp) (k + 1)
  have h3 : Real.exp (2 / (2 * (k : ℝ) + 3)) ^ (k + 1)
      = Real.exp (((k : ℝ) + 1) * (2 / (2 * (k : ℝ) + 3))) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h4 : ((k : ℝ) + 1) * (2 / (2 * (k : ℝ) + 3)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hc]
    linarith
  have h5 : Real.exp (((k : ℝ) + 1) * (2 / (2 * (k : ℝ) + 3))) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr h4
  have h6 := exp_one_lt_three
  rw [h3] at h2
  linarith

/-- The discriminant criterion: a nonnegative quadratic in `V`. -/
private lemma quad_nonneg {P Q R V : ℝ} (hQ : 0 < Q) (hdisc : R ^ 2 ≤ 4 * P * Q) :
    0 ≤ P + Q * V ^ 2 - R * V := by
  nlinarith [sq_nonneg (2 * Q * V - R), hQ]

/-- `geom_quad_lower` for `N = 2k+3`. -/
private lemma geom_quad_lower' {k : ℕ} {U : ℝ} (hU : 1 ≤ U) :
    (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 5) * (U - 1) ^ 2
      ≤ (2 * (k : ℝ) + 3) * U ^ (2 * k + 5) - (2 * (k : ℝ) + 5) * U ^ (2 * k + 3) + 2 := by
  have h := geom_quad_lower (N := 2 * k + 3) hU
  rw [show 2 * k + 3 + 2 = 2 * k + 5 from by omega] at h
  push_cast at h
  linarith

/-- `pow_succ_sub_one_le` for `N = 2k+3`. -/
private lemma pow_succ_sub_one_le' {k : ℕ} {U : ℝ} (hU : 1 ≤ U) :
    U ^ (2 * k + 4) - 1 ≤ (2 * (k : ℝ) + 4) * U ^ (2 * k + 3) * (U - 1) := by
  have h := pow_succ_sub_one_le (N := 2 * k + 3) hU
  rw [show 2 * k + 3 + 1 = 2 * k + 4 from by omega] at h
  push_cast at h
  linarith

/-- The numerical bracket `4(L+1) ≤ (L-1)²(L+1) - L² W` for `W = U^{L-3} ≤ 3`, `L = 2k+4`. -/
private lemma two_point_bracket {k : ℕ} {U W : ℝ} (hU : 1 ≤ U) (hWdef : W = U ^ (2 * k + 1))
    (hU2 : (2 * (k : ℝ) + 3) * U ^ 2 ≤ 2 * (k : ℝ) + 5) :
    4 * (2 * (k : ℝ) + 5)
      ≤ (2 * (k : ℝ) + 3) ^ 2 * (2 * (k : ℝ) + 5) - (2 * (k : ℝ) + 4) ^ 2 * W := by
  have hU0 : (0 : ℝ) < U := by linarith
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have hWU : W = U := by rw [hWdef]; norm_num
    have h3 : (3 : ℝ) * U ^ 2 ≤ 5 := by push_cast at hU2; linarith
    rw [hWU]
    push_cast
    nlinarith [sq_nonneg (4 * U - 5), hU0]
  · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hW3 : W ≤ 3 := by rw [hWdef]; exact pow_odd_le_three hU hU2
    have hu0 : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
    nlinarith [mul_nonneg (sq_nonneg (2 * (k : ℝ) + 4)) (by linarith : (0 : ℝ) ≤ 3 - W),
      mul_nonneg (mul_nonneg hu0 hu0) hu0, mul_nonneg hu0 hu0, hu0]

/-- The main estimate behind the case `V < U` of `lem:two-point`, with `L = 2k+4`.
Here `X = (L-1)(U²+V²) + 2U - (L+1)` is the slack in the conclusion. -/
private lemma two_point_key {k : ℕ} {U V : ℝ} (hU : 1 ≤ U) (hV : 0 ≤ V)
    (hS : (2 * (k : ℝ) + 3) * (U ^ 2 + V ^ 2) ≤ 2 * (k : ℝ) + 5) :
    2 * (U + V) * (U ^ (2 * k + 4) - 1)
      ≤ ((2 * (k : ℝ) + 3) * (U ^ 2 + V ^ 2) + 2 * U - (2 * (k : ℝ) + 5))
          * (U ^ (2 * k + 4) - V ^ (2 * k + 4)) := by
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hU0 : (0 : ℝ) < U := by linarith
  have hc : (0 : ℝ) < 2 * (k : ℝ) + 3 := by linarith
  have hU2ge : (1 : ℝ) ≤ U ^ 2 := one_le_pow₀ hU
  have hcU2 : (0 : ℝ) ≤ (2 * (k : ℝ) + 3) * (U ^ 2 - 1) :=
    mul_nonneg hc.le (by linarith)
  have hcV2 : (0 : ℝ) ≤ (2 * (k : ℝ) + 3) * V ^ 2 :=
    mul_nonneg hc.le (sq_nonneg V)
  -- the two opaque powers
  obtain ⟨W, hWdef⟩ : ∃ W : ℝ, W = U ^ (2 * k + 1) := ⟨_, rfl⟩
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = V ^ (2 * k + 2) := ⟨_, rfl⟩
  have hW1 : (1 : ℝ) ≤ W := by rw [hWdef]; exact one_le_pow₀ hU
  have hZ0 : (0 : ℝ) ≤ Z := by rw [hZdef]; positivity
  have hU3 : U ^ (2 * k + 3) = U ^ 2 * W := by rw [hWdef, ← pow_add]; congr 1; omega
  have hU4 : U ^ (2 * k + 4) = U ^ 3 * W := by rw [hWdef, ← pow_add]; congr 1; omega
  have hU5 : U ^ (2 * k + 5) = U ^ 4 * W := by rw [hWdef, ← pow_add]; congr 1; omega
  have hV4 : V ^ (2 * k + 4) = V ^ 2 * Z := by rw [hZdef, ← pow_add]; congr 1; omega
  -- basic bounds
  have hV2 : (2 * (k : ℝ) + 3) * V ^ 2 ≤ 2 := by linarith [hcU2]
  have hV2le1 : V ^ 2 ≤ 1 := by linarith [mul_nonneg hk0 (sq_nonneg V)]
  have hZle : Z ≤ V ^ 2 := by
    rw [hZdef, show 2 * k + 2 = 2 * (k + 1) from by omega, pow_mul]
    exact pow_le_of_le_one (by positivity) hV2le1 (by omega)
  have hZbound : (2 * (k : ℝ) + 3) * Z ≤ 2 := by
    have := mul_le_mul_of_nonneg_left hZle hc.le
    linarith
  have hX0 : (0 : ℝ) ≤ (2 * (k : ℝ) + 3) * (U ^ 2 + V ^ 2) + 2 * U - (2 * (k : ℝ) + 5) := by
    linarith [hcU2, hcV2]
  have hX2U : (2 * (k : ℝ) + 3) * (U ^ 2 + V ^ 2) + 2 * U - (2 * (k : ℝ) + 5) ≤ 2 * U := by
    linarith
  have h0 : (1 : ℝ) ≤ U ^ 2 * W := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ U ^ 2 - 1) (by linarith : (0 : ℝ) ≤ W - 1)]
  have hUW : U ≤ U ^ 3 * W := by
    linarith [mul_nonneg hU0.le (by linarith : (0 : ℝ) ≤ U ^ 2 * W - 1)]
  -- the quadratic data
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ,
      P = (2 * (k : ℝ) + 3) ^ 2 * (2 * (k : ℝ) + 5) * U * (U - 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℝ, Q = (2 * (k : ℝ) + 3) ^ 2 * (U ^ 3 * W) - 4 * U := ⟨_, rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ,
      R = 2 * (2 * (k : ℝ) + 3) * (2 * (k : ℝ) + 4) * (U ^ 2 * W) * (U - 1) := ⟨_, rfl⟩
  have hQpos : 0 < Q := by
    have h1 : (2 * (k : ℝ) + 3) ^ 2 * U ≤ (2 * (k : ℝ) + 3) ^ 2 * (U ^ 3 * W) :=
      mul_le_mul_of_nonneg_left hUW (by positivity)
    have h2 : (9 : ℝ) * U ≤ (2 * (k : ℝ) + 3) ^ 2 * U := by
      nlinarith [mul_nonneg (mul_nonneg hk0 hk0) hU0.le, mul_nonneg hk0 hU0.le]
    rw [hQdef]; linarith
  -- the bracket bound and the discriminant
  have hbracket := two_point_bracket (k := k) (U := U) (W := W) hU hWdef (by linarith [hcV2])
  have hBnn : (0 : ℝ)
      ≤ (2 * (k : ℝ) + 3) ^ 2 * (2 * (k : ℝ) + 5) - (2 * (k : ℝ) + 4) ^ 2 * W := by
    linarith
  have hmulb : 4 * (2 * (k : ℝ) + 5)
      ≤ U ^ 2 * W * ((2 * (k : ℝ) + 3) ^ 2 * (2 * (k : ℝ) + 5) - (2 * (k : ℝ) + 4) ^ 2 * W) := by
    linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ U ^ 2 * W - 1) hBnn]
  have hcore : (2 * (k : ℝ) + 4) ^ 2 * (U ^ 4 * W ^ 2) ≤ (2 * (k : ℝ) + 5) * U * Q := by
    have hfin : (0 : ℝ) ≤ U ^ 2 *
        (U ^ 2 * W * ((2 * (k : ℝ) + 3) ^ 2 * (2 * (k : ℝ) + 5) - (2 * (k : ℝ) + 4) ^ 2 * W)
          - 4 * (2 * (k : ℝ) + 5)) :=
      mul_nonneg (sq_nonneg U) (by linarith)
    rw [hQdef]; linarith [hfin]
  have hdisc : R ^ 2 ≤ 4 * P * Q := by
    have hsq : (0 : ℝ) ≤ 4 * (2 * (k : ℝ) + 3) ^ 2 * (U - 1) ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcore hsq
    rw [hRdef, hPdef]
    linarith [hmul]
  have hquad : 0 ≤ P + Q * V ^ 2 - R * V := quad_nonneg hQpos hdisc
  -- the three estimates
  have hG := geom_quad_lower' (k := k) hU
  rw [hU5, hU3] at hG
  have hY := pow_succ_sub_one_le' (k := k) hU
  rw [hU4, hU3] at hY
  have step1 : P ≤ (2 * (k : ℝ) + 3) *
      (((2 * (k : ℝ) + 3) * U ^ 2 + 2 * U - (2 * (k : ℝ) + 5)) * (U ^ 3 * W)
        - 2 * U * (U ^ 3 * W - 1)) := by
    have hmul := mul_le_mul_of_nonneg_left hG (by positivity : (0 : ℝ) ≤ (2 * (k : ℝ) + 3) * U)
    rw [hPdef]
    linarith [hmul]
  have step2 : (2 * (k : ℝ) + 3) * (2 * V * (U ^ 3 * W - 1)) ≤ R * V := by
    have hmul := mul_le_mul_of_nonneg_left hY
      (by positivity : (0 : ℝ) ≤ 2 * (2 * (k : ℝ) + 3) * V)
    rw [hRdef]
    linarith [hmul]
  have step3 : (2 * (k : ℝ) + 3) *
      (((2 * (k : ℝ) + 3) * (U ^ 2 + V ^ 2) + 2 * U - (2 * (k : ℝ) + 5)) * (V ^ 2 * Z))
      ≤ 4 * U * V ^ 2 := by
    have a1 : ((2 * (k : ℝ) + 3) * (U ^ 2 + V ^ 2) + 2 * U - (2 * (k : ℝ) + 5)) * (V ^ 2 * Z)
        ≤ 2 * U * (V ^ 2 * Z) :=
      mul_le_mul_of_nonneg_right hX2U (by positivity)
    have a1' := mul_le_mul_of_nonneg_left a1 hc.le
    have a2 : 2 * U * V ^ 2 * ((2 * (k : ℝ) + 3) * Z) ≤ 2 * U * V ^ 2 * 2 :=
      mul_le_mul_of_nonneg_left hZbound (by positivity)
    linarith [a1', a2]
  -- assemble
  rw [hU4, hV4]
  have hbig : (0 : ℝ) ≤ (2 * (k : ℝ) + 3) *
      (((2 * (k : ℝ) + 3) * (U ^ 2 + V ^ 2) + 2 * U - (2 * (k : ℝ) + 5)) * (U ^ 3 * W - V ^ 2 * Z)
        - 2 * (U + V) * (U ^ 3 * W - 1)) := by
    rw [hQdef] at hquad
    linarith [step1, step2, step3, hquad]
  have hfinal := mul_nonneg (inv_nonneg.mpr hc.le) hbig
  rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hc), one_mul] at hfinal
  linarith [hfinal]

/-! ### The two-point lemma -/

-- The hypothesis `0 ≤ a` belongs to the statement of `lem:two-point`, but the proof below
-- never needs it (it follows from the remaining hypotheses).
set_option linter.unusedVariables false in
/-- **`lem:two-point`.**  Let `L ≥ 4` be even and `a, b, U, V ≥ 0` with `a + b ≤ 1`,
`aU ≥ bV` and `aU^L + bV^L ≥ 1`.  Then `(L-1)(U² + V²) + 2(aU - bV) ≥ L + 1`. -/
theorem two_point_ineq {L : ℕ} (hL : 4 ≤ L) (hLeven : Even L) {a b U V : ℝ} (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hU : 0 ≤ U) (hV : 0 ≤ V) (hab : a + b ≤ 1) (hmean : b * V ≤ a * U)
    (hpow : 1 ≤ a * U ^ L + b * V ^ L) :
    (L + 1 : ℝ) ≤ (L - 1) * (U ^ 2 + V ^ 2) + 2 * (a * U - b * V) := by
  obtain ⟨k, rfl⟩ : ∃ k, L = 2 * k + 4 := by
    obtain ⟨j, hj⟩ := hLeven
    exact ⟨j - 2, by omega⟩
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  push_cast
  have hE : 0 ≤ a * U - b * V := by linarith
  by_cases hge0 : 2 * (k : ℝ) + 5 ≤ (2 * (k : ℝ) + 3) * (U ^ 2 + V ^ 2)
  · linarith
  have hge : (2 * (k : ℝ) + 3) * (U ^ 2 + V ^ 2) < 2 * (k : ℝ) + 5 := not_le.mp hge0
  -- neither `U` nor `V` may vanish simultaneously
  have hUV : 0 < U + V := by
    rcases eq_or_lt_of_le (by linarith : (0 : ℝ) ≤ U + V) with h | h
    · exfalso
      have hU0 : U = 0 := by linarith
      have hV0 : V = 0 := by linarith
      rw [hU0, hV0, zero_pow (by omega : 2 * k + 4 ≠ 0)] at hpow
      norm_num at hpow
    · exact h
  -- the master constraint, obtained from `a + b ≤ 1` after multiplying by `U + V`
  have hmaster : U + V ≤ U ^ (2 * k + 4) * V + U * V ^ (2 * k + 4)
      + (a * U - b * V) * (U ^ (2 * k + 4) - V ^ (2 * k + 4)) := by
    have hid : U ^ (2 * k + 4) * V + U * V ^ (2 * k + 4)
        + (a * U - b * V) * (U ^ (2 * k + 4) - V ^ (2 * k + 4))
        - (U + V) * (a * U ^ (2 * k + 4) + b * V ^ (2 * k + 4))
        = (1 - (a + b)) * (U ^ (2 * k + 4) * V + U * V ^ (2 * k + 4)) := by ring
    have h1 : (U + V) * 1 ≤ (U + V) * (a * U ^ (2 * k + 4) + b * V ^ (2 * k + 4)) :=
      mul_le_mul_of_nonneg_left hpow hUV.le
    have h2 : (0 : ℝ) ≤ (1 - (a + b)) * (U ^ (2 * k + 4) * V + U * V ^ (2 * k + 4)) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  rcases le_or_gt U V with hUle | hVlt
  · -- `U ≤ V`: the mass term cannot help, and `eq:two-point-auxiliary` forces `(L-1)S ≥ L+1`
    exfalso
    have hple : U ^ (2 * k + 4) ≤ V ^ (2 * k + 4) := pow_le_pow_left₀ hU hUle _
    have h3 : U + V ≤ U ^ (2 * k + 4) * V + U * V ^ (2 * k + 4) := by
      have := mul_nonneg hE (sub_nonneg.mpr hple)
      linarith
    have h5 : U ^ (2 * k + 4) * V + U * V ^ (2 * k + 4)
        = U * V * (U ^ (2 * k + 3) + V ^ (2 * k + 3)) := by
      have e1 : U ^ (2 * k + 4) = U ^ (2 * k + 3) * U := by
        rw [show 2 * k + 4 = (2 * k + 3) + 1 from by omega, pow_succ]
      have e2 : V ^ (2 * k + 4) = V ^ (2 * k + 3) * V := by
        rw [show 2 * k + 4 = (2 * k + 3) + 1 from by omega, pow_succ]
      rw [e1, e2]; ring
    have h4 : 4 * (U * V) * (U ^ (2 * k + 3) + V ^ (2 * k + 3))
        ≤ (U + V) * (U ^ 2 + V ^ 2) ^ (k + 2) := four_pow_le hU hV
    have h7 : (4 : ℝ) ≤ (U ^ 2 + V ^ 2) ^ (k + 2) :=
      le_of_mul_le_mul_left (by linarith : (U + V) * 4 ≤ (U + V) * (U ^ 2 + V ^ 2) ^ (k + 2)) hUV
    have hr : (2 * (k : ℝ) + 5) ^ (k + 2) ≤ 4 * (2 * (k : ℝ) + 3) ^ (k + 2) := by
      have h := odd_ratio_pow_le_four (m := k + 2) (by omega)
      have e1 : 2 * (((k + 2 : ℕ)) : ℝ) + 1 = 2 * (k : ℝ) + 5 := by push_cast; ring
      have e2 : 2 * (((k + 2 : ℕ)) : ℝ) - 1 = 2 * (k : ℝ) + 3 := by push_cast; ring
      rw [e1, e2] at h
      exact h
    have hlt : ((2 * (k : ℝ) + 3) * (U ^ 2 + V ^ 2)) ^ (k + 2) < (2 * (k : ℝ) + 5) ^ (k + 2) :=
      pow_lt_pow_left₀ hge (by positivity) (by omega)
    rw [mul_pow] at hlt
    have hpos3 : (0 : ℝ) < (2 * (k : ℝ) + 3) ^ (k + 2) := by positivity
    have hS4 : (2 * (k : ℝ) + 3) ^ (k + 2) * 4
        ≤ (2 * (k : ℝ) + 3) ^ (k + 2) * (U ^ 2 + V ^ 2) ^ (k + 2) :=
      mul_le_mul_of_nonneg_left h7 hpos3.le
    linarith
  · -- `V < U`: the estimate `two_point_key` applies
    have hpowlt : V ^ (2 * k + 4) < U ^ (2 * k + 4) := pow_lt_pow_left₀ hVlt hV (by omega)
    have hD : (0 : ℝ) < U ^ (2 * k + 4) - V ^ (2 * k + 4) := by linarith
    have hδ0 : 0 ≤ U - (a * U - b * V) := by
      have h1 : (0 : ℝ) ≤ (1 - a) * U := mul_nonneg (by linarith) hU
      have h2 : (0 : ℝ) ≤ b * V := mul_nonneg hb hV
      nlinarith [h1, h2]
    have hid2 : U ^ (2 * k + 4) * V + U * V ^ (2 * k + 4)
        + (a * U - b * V) * (U ^ (2 * k + 4) - V ^ (2 * k + 4))
        = U ^ (2 * k + 4) * (U + V)
          - (U - (a * U - b * V)) * (U ^ (2 * k + 4) - V ^ (2 * k + 4)) := by ring
    have hcon : (U - (a * U - b * V)) * (U ^ (2 * k + 4) - V ^ (2 * k + 4))
        ≤ (U + V) * (U ^ (2 * k + 4) - 1) := by linarith
    have hU1 : 1 ≤ U := by
      by_contra hcon2
      have hcon3 : U < 1 := not_le.mp hcon2
      have hlt1 : U ^ (2 * k + 4) < 1 := pow_lt_one₀ hU hcon3 (by omega)
      have hnn : (0 : ℝ) ≤ (U - (a * U - b * V)) * (U ^ (2 * k + 4) - V ^ (2 * k + 4)) :=
        mul_nonneg hδ0 hD.le
      have hneg : (U + V) * (U ^ (2 * k + 4) - 1) < 0 :=
        mul_neg_of_pos_of_neg hUV (by linarith)
      linarith
    have hkey := two_point_key (k := k) hU1 hV (by linarith)
    have h8 : 2 * (U - (a * U - b * V)) * (U ^ (2 * k + 4) - V ^ (2 * k + 4))
        ≤ ((2 * (k : ℝ) + 3) * (U ^ 2 + V ^ 2) + 2 * U - (2 * (k : ℝ) + 5))
            * (U ^ (2 * k + 4) - V ^ (2 * k + 4)) := by linarith
    have h9 := le_of_mul_le_mul_right h8 hD
    linarith

/-! ### The even case -/

/-- The even case of `lem:finite-path`, in abstract form; it is a direct application of
`two_point_ineq` with `a = π₊/σ₊`, `b = π₋/σ₋`, `U = σ₊`, `V = σ₋`.  Here `K = L - 1`. -/
private lemma even_core {K : ℕ} (hK : 3 ≤ K) (hKe : Even (K + 1)) {s t p q A B : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hq : 0 ≤ q) (_hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A + B ≤ 1) (hpA : p ≤ A * s) (hqB : q ≤ B * t) (hqp : q ≤ p)
    (hkey : 1 ≤ p * s ^ K + q * t ^ K) :
    ((K : ℝ) + 2) ≤ (K : ℝ) * (s ^ 2 + t ^ 2) + 2 * (p - q) := by
  classical
  have hs0 : 0 < s := by
    rcases lt_or_eq_of_le hs with h | h
    · exact h
    · exfalso
      have hp0 : p = 0 := le_antisymm (by rw [← h, mul_zero] at hpA; exact hpA) hp
      have hq0 : q = 0 := le_antisymm (by linarith) hq
      rw [hp0, hq0] at hkey
      simp only [zero_mul, add_zero] at hkey
      linarith
  obtain ⟨b, hbdef⟩ : ∃ b : ℝ, b = if t = 0 then 0 else q / t := ⟨_, rfl⟩
  have hb0 : 0 ≤ b := by
    rw [hbdef]; split_ifs with h
    · exact le_rfl
    · exact div_nonneg hq ht
  have hbt : b * t = q := by
    rw [hbdef]; split_ifs with h
    · rw [h, mul_zero]
      rw [h, mul_zero] at hqB
      linarith
    · exact div_mul_cancel₀ q h
  have hbB : b ≤ B := by
    rw [hbdef]; split_ifs with h
    · exact hB
    · rw [div_le_iff₀ (lt_of_le_of_ne ht (Ne.symm h))]; exact hqB
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = p / s := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hcdef]; exact div_nonneg hp hs
  have hcsm : c * s = p := by rw [hcdef]; exact div_mul_cancel₀ p (ne_of_gt hs0)
  have hcA : c ≤ A := by rw [hcdef, div_le_iff₀ hs0]; exact hpA
  have hcL : c * s ^ (K + 1) = p * s ^ K := by
    have he : c * s ^ (K + 1) = c * s * s ^ K := by ring
    rw [he, hcsm]
  have hbL : b * t ^ (K + 1) = q * t ^ K := by
    have he : b * t ^ (K + 1) = b * t * t ^ K := by ring
    rw [he, hbt]
  have h := two_point_ineq (L := K + 1) (by omega) hKe hc0 hb0 hs ht (by linarith)
    (by rw [hbt, hcsm]; exact hqp) (by rw [hcL, hbL]; exact hkey)
  rw [hcsm, hbt] at h
  push_cast at h
  linarith

/-! ### Splitting the indices by the sign of `x i` -/

/-- Splitting the index set according to the sign of `x i` produces the six nonnegative
quantities `σ±`, `π±`, `α±` used in the proof of `lem:finite-path`. -/
private lemma split_data {n : ℕ} (K : ℕ) (x a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∃ sp sm pp pm Ap Am : ℝ,
      0 ≤ sp ∧ 0 ≤ sm ∧ 0 ≤ pp ∧ 0 ≤ pm ∧ 0 ≤ Ap ∧ 0 ≤ Am ∧
      Ap + Am = ∑ i, a i ∧
      sp ^ 2 + sm ^ 2 = ∑ i, x i ^ 2 ∧
      pp - pm = ∑ i, a i * x i ∧
      pp ≤ Ap * sp ∧ pm ≤ Am * sm ∧
      (Even (K + 1) → ∑ i, a i * x i ^ (K + 1) ≤ pp * sp ^ K + pm * sm ^ K) ∧
      (Odd (K + 1) → ∑ i, a i * x i ^ (K + 1) ≤ pp * sp ^ K) := by
  classical
  set P : Finset (Fin n) := Finset.univ.filter (fun i => 0 < x i) with hPdef
  set N : Finset (Fin n) := Finset.univ.filter (fun i => ¬ (0 < x i)) with hNdef
  have hmemP : ∀ i ∈ P, 0 < x i := by
    intro i hi; simp only [hPdef, Finset.mem_filter] at hi; exact hi.2
  have hmemN : ∀ i ∈ N, x i ≤ 0 := by
    intro i hi; simp only [hNdef, Finset.mem_filter, not_lt] at hi; exact hi.2
  have hsplit : ∀ f : Fin n → ℝ, (∑ i ∈ P, f i) + (∑ i ∈ N, f i) = ∑ i, f i := by
    intro f
    simp only [hPdef, hNdef]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ _ f
  have hSp0 : (0 : ℝ) ≤ ∑ i ∈ P, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hSm0 : (0 : ℝ) ≤ ∑ i ∈ N, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hxP : ∀ i ∈ P, x i ≤ Real.sqrt (∑ j ∈ P, x j ^ 2) := by
    intro i hi
    exact Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) hi)
  have hxN : ∀ i ∈ N, -x i ≤ Real.sqrt (∑ j ∈ N, x j ^ 2) := by
    intro i hi
    refine Real.le_sqrt_of_sq_le ?_
    have h : (-x i) ^ 2 = x i ^ 2 := by ring
    rw [h]
    exact Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) hi
  have hNneg : ∑ i ∈ N, a i * (-x i) = -∑ i ∈ N, a i * x i := by
    simp [mul_neg]
  refine ⟨Real.sqrt (∑ i ∈ P, x i ^ 2), Real.sqrt (∑ i ∈ N, x i ^ 2),
    ∑ i ∈ P, a i * x i, ∑ i ∈ N, a i * (-x i), ∑ i ∈ P, a i, ∑ i ∈ N, a i,
    Real.sqrt_nonneg _, Real.sqrt_nonneg _,
    Finset.sum_nonneg (fun i hi => mul_nonneg (ha i) (hmemP i hi).le),
    Finset.sum_nonneg (fun i hi => mul_nonneg (ha i) (by linarith [hmemN i hi])),
    Finset.sum_nonneg (fun i _ => ha i), Finset.sum_nonneg (fun i _ => ha i),
    hsplit a, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.sq_sqrt hSp0, Real.sq_sqrt hSm0]; exact hsplit _
  · rw [hNneg, sub_neg_eq_add]; exact hsplit _
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hxP i hi) (ha i)
  · rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hxN i hi) (ha i)
  · intro hev
    have h1 : (∑ i ∈ P, a i * x i ^ (K + 1)) + (∑ i ∈ N, a i * x i ^ (K + 1))
        = ∑ i, a i * x i ^ (K + 1) := hsplit _
    have h2 : ∑ i ∈ N, a i * x i ^ (K + 1) = ∑ i ∈ N, a i * (-x i) ^ (K + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [Even.neg_pow hev]
    have h3 : ∑ i ∈ P, a i * x i ^ (K + 1)
        ≤ (∑ i ∈ P, a i * x i) * (Real.sqrt (∑ j ∈ P, x j ^ 2)) ^ K :=
      sum_mul_pow_le P a x _ K (fun i _ => ha i) (fun i hi => (hmemP i hi).le) hxP
    have h4 : ∑ i ∈ N, a i * (-x i) ^ (K + 1)
        ≤ (∑ i ∈ N, a i * (-x i)) * (Real.sqrt (∑ j ∈ N, x j ^ 2)) ^ K :=
      sum_mul_pow_le N a (fun i => -x i) _ K (fun i _ => ha i)
        (fun i hi => by linarith [hmemN i hi]) hxN
    linarith
  · intro hod
    have h1 : (∑ i ∈ P, a i * x i ^ (K + 1)) + (∑ i ∈ N, a i * x i ^ (K + 1))
        = ∑ i, a i * x i ^ (K + 1) := hsplit _
    have h2 : ∑ i ∈ N, a i * x i ^ (K + 1) ≤ 0 := by
      refine Finset.sum_nonpos fun i hi => ?_
      exact mul_nonpos_of_nonneg_of_nonpos (ha i) (Odd.pow_nonpos hod (hmemN i hi))
    have h3 : ∑ i ∈ P, a i * x i ^ (K + 1)
        ≤ (∑ i ∈ P, a i * x i) * (Real.sqrt (∑ j ∈ P, x j ^ 2)) ^ K :=
      sum_mul_pow_le P a x _ K (fun i _ => ha i) (fun i hi => (hmemP i hi).le) hxP
    linarith

/-! ### The finite-path inequality -/

/-- **`lem:finite-path`.**  Let `L ≥ 3` and `aᵢ ≥ 0` with `∑aᵢ ≤ 1`, `∑aᵢxᵢ ≥ 0`,
`∑aᵢxᵢ^L = 1`.  Then `(L-1)∑xᵢ² + 2∑aᵢxᵢ ≥ L + 1`. -/
theorem finite_path_ineq {L n : ℕ} (hL : 3 ≤ L) (x a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i ≤ 1) (hmean : 0 ≤ ∑ i, a i * x i) (hpow : ∑ i, a i * x i ^ L = 1) :
    (L + 1 : ℝ) ≤ (L - 1) * ∑ i, x i ^ 2 + 2 * ∑ i, a i * x i := by
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  obtain ⟨sp, sm, pp, pm, Ap, Am, hsp, hsm, hpp, hpm, hAp, hAm, hA, hS, hMid, hpA, hmA,
    hEven, hOdd⟩ := split_data K x a ha
  have hAB : Ap + Am ≤ 1 := by rw [hA]; exact hsum
  rw [← hS, ← hMid]
  rcases Nat.even_or_odd (K + 1) with hev | hod
  · have hK3 : 3 ≤ K := by rcases hev with ⟨r, hr⟩; omega
    have hqp : pm ≤ pp := by linarith [hMid, hmean]
    have hkey : 1 ≤ pp * sp ^ K + pm * sm ^ K := by
      have h := hEven hev; rw [hpow] at h; exact h
    have hres := even_core hK3 hev hsp hsm hpp hpm hAp hAm hAB hpA hmA hqp hkey
    push_cast
    linarith
  · have hK2 : 2 ≤ K := by omega
    have hkey : 1 ≤ pp * sp ^ K := by
      have h := hOdd hod; rw [hpow] at h; exact h
    have hres := odd_core hK2 hsp hpp hpm hAp hAm hAB hpA hmA hkey
    push_cast
    linarith

end UpperTailPhaseBoundaries.Paths
