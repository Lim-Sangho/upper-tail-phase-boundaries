import UpperTailPhaseBoundaries.Stars.Support.LargeStarPoly

/-!
# The sign of the second-order coefficient `K_k(h)` (`eq:Kk-taylor`)

In the variables `s = kh` and `ι = 1/k`, the coefficient `K_k(h)` of `eq:Kk-explicit` equals

`s(1-ι)(1 - ι(e^s - 1)) - log(e^s - e^{sι} + 1)`
`  + (e^s - e^{sι})(ι(e^s - 1) + (e^{sι} - 1))²/(2(e^{sι} - 1)e^s)`

(see `largeStar_K_eq` in `LargeStarExpansion.lean`).  `largeStar_core` shows that this is
negative for `0 < ι ≤ 1/15` (that is, `k ≥ 15`) and `0 < s ≤ 10⁻⁷`.  The proof replaces the
logarithm by its Taylor polynomial and the exponentials by Taylor polynomials with explicit
remainders (`Real.exp_bound`), and concludes with the polynomial inequality `largeStar_poly`.
-/

namespace UpperTailPhaseBoundaries.Stars

/-! ### Taylor bounds for the exponential -/

/-- `e^t - 1 ≤ t + (3/4)t²` on `[0,1]`. -/
theorem largeStar_expm1_le_1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ t + (3/4)*t^2 := by
  have h := Real.exp_bound' ht0 ht1 (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^t - 1 ≤ t + t²/2 + (2/9)t³` on `[0,1]`. -/
theorem largeStar_expm1_le_2 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ t + t^2/2 + (2/9)*t^3 := by
  have h := Real.exp_bound' ht0 ht1 (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^t - 1 ≤ t + t²/2 + t³/6 + (5/96)t⁴` on `[0,1]`. -/
theorem largeStar_expm1_le_3 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ t + t^2/2 + t^3/6 + (5/96)*t^4 := by
  have h := Real.exp_bound' ht0 ht1 (n := 4) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^t - 1 ≤ t + t²/2 + t³/6 + t⁴/24 + (1/100)t⁵` on `[0,1]`. -/
theorem largeStar_expm1_le_4 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ t + t^2/2 + t^3/6 + t^4/24 + (1/100)*t^5 := by
  have h := Real.exp_bound' ht0 ht1 (n := 5) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^t - 1 ≤ t + t²/2 + t³/6 + t⁴/24 + t⁵/120 + (7/4320)t⁶` on `[0,1]`. -/
theorem largeStar_expm1_le_5 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp t - 1 ≤ t + t^2/2 + t^3/6 + t^4/24 + t^5/120 + (7/4320)*t^6 := by
  have h := Real.exp_bound' ht0 ht1 (n := 6) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `t + t²/2 + t³/6 ≤ e^t - 1` for `t ≥ 0`. -/
theorem largeStar_le_expm1_3 {t : ℝ} (ht0 : 0 ≤ t) :
    t + t^2/2 + t^3/6 ≤ Real.exp t - 1 := by
  have h := Real.sum_le_exp_of_nonneg ht0 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `t + t²/2 + t³/6 + t⁴/24 ≤ e^t - 1` for `t ≥ 0`. -/
theorem largeStar_le_expm1_4 {t : ℝ} (ht0 : 0 ≤ t) :
    t + t^2/2 + t^3/6 + t^4/24 ≤ Real.exp t - 1 := by
  have h := Real.sum_le_exp_of_nonneg ht0 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `t + t²/2 + t³/6 + t⁴/24 + t⁵/120 ≤ e^t - 1` for `t ≥ 0`. -/
theorem largeStar_le_expm1_5 {t : ℝ} (ht0 : 0 ≤ t) :
    t + t^2/2 + t^3/6 + t^4/24 + t^5/120 ≤ Real.exp t - 1 := by
  have h := Real.sum_le_exp_of_nonneg ht0 6
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith

/-- `e^{-s} ≤ 1 - s + (3/4)s²` on `[0,1]`. -/
theorem largeStar_expneg_le_2 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (-s) ≤ 1 - s + (3/4)*s^2 := by
  have h := Real.exp_bound (x := -s) (by rw [abs_neg, abs_of_nonneg hs0]; exact hs1) (n := 2)
    (by norm_num)
  rw [abs_neg, abs_of_nonneg hs0] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.mp h).2]

/-- `e^{-s} ≤ 1 - s + s²/2 + (2/9)s³` on `[0,1]`. -/
theorem largeStar_expneg_le_3 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (-s) ≤ 1 - s + s^2/2 + (2/9)*s^3 := by
  have h := Real.exp_bound (x := -s) (by rw [abs_neg, abs_of_nonneg hs0]; exact hs1) (n := 3)
    (by norm_num)
  rw [abs_neg, abs_of_nonneg hs0] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.mp h).2]

/-- `e^{-s} ≤ 1 - s + s²/2 - s³/6 + (5/96)s⁴` on `[0,1]`. -/
theorem largeStar_expneg_le_4 {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    Real.exp (-s) ≤ 1 - s + s^2/2 - s^3/6 + (5/96)*s^4 := by
  have h := Real.exp_bound (x := -s) (by rw [abs_neg, abs_of_nonneg hs0]; exact hs1) (n := 4)
    (by norm_num)
  rw [abs_neg, abs_of_nonneg hs0] at h
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  linarith [(abs_le.mp h).2]

/-! ### The logarithm -/

/-- `-log(1-v) ≤ v + v²/2 + v³/3 + v⁴/4 + v⁵/5 + 2v⁶` for `0 ≤ v ≤ 1/2`. -/
theorem largeStar_neg_log_one_sub_le {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1 / 2) :
    -Real.log (1 - v) ≤ v + v^2/2 + v^3/3 + v^4/4 + v^5/5 + 2 * v^6 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := v) (by rw [abs_of_nonneg hv0]; linarith) 5
  rw [abs_of_nonneg hv0] at h
  have h6 : v ^ 6 / (1 - v) ≤ 2 * v ^ 6 := by
    rw [div_le_iff₀ (by linarith)]
    have : 0 ≤ v ^ 6 := by positivity
    nlinarith
  have h' := (abs_le.mp h).1
  norm_num [Finset.sum_range_succ] at h'
  linarith

/-! ### The core inequality -/

/-- **The sign of `K_k(h)`** (`eq:Kk-taylor`), in the variables `s = kh`, `ι = 1/k`: for
`0 < ι ≤ 1/15` and `0 < s ≤ 10⁻⁷`, the explicit form `eq:Kk-explicit` of `K_k(h)` is negative. -/
theorem largeStar_core {s ι : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 10000000) (hι0 : 0 < ι)
    (hι1 : ι ≤ 1 / 15) :
    s * (1 - ι) * (1 - ι * (Real.exp s - 1)) - Real.log (Real.exp s - Real.exp (s * ι) + 1)
      + (Real.exp s - Real.exp (s * ι)) * (ι * (Real.exp s - 1) + (Real.exp (s * ι) - 1)) ^ 2
        / (2 * (Real.exp (s * ι) - 1) * Real.exp s) < 0 := by
  have hs1' : s ≤ 1 := by linarith
  have hx0 : 0 ≤ s * ι := by positivity
  have hx1 : s * ι ≤ 1 := by nlinarith
  obtain ⟨a, ha⟩ : ∃ a, a = Real.exp (s * ι) - 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = Real.exp s - 1 := ⟨_, rfl⟩
  obtain ⟨ν, hν⟩ : ∃ ν, ν = Real.exp (-s) := ⟨_, rfl⟩
  have hea : Real.exp (s * ι) = 1 + a := by rw [ha]; ring
  have heb : Real.exp s = 1 + b := by rw [hb]; ring
  have hbν : (1 + b) * ν = 1 := by rw [← heb, hν, ← Real.exp_add]; simp
  have ha0 : 0 < a := by
    rw [ha]; linarith [Real.add_one_lt_exp (x := s * ι) (by positivity)]
  have hb0 : 0 < b := by
    rw [hb]; linarith [Real.add_one_lt_exp (x := s) hs0.ne']
  have hν0 : 0 < ν := by rw [hν]; exact Real.exp_pos _
  have hν1 : ν ≤ 1 := by rw [hν]; exact Real.exp_le_one_iff.mpr (by linarith)
  -- the polynomial inequality
  have hAH1 := largeStar_expm1_le_1 hx0 hx1
  have hAH2 := largeStar_expm1_le_2 hx0 hx1
  have hAH3 := largeStar_expm1_le_3 hx0 hx1
  have hAH4 := largeStar_expm1_le_4 hx0 hx1
  have hAH5 := largeStar_expm1_le_5 hx0 hx1
  have hAL3 := largeStar_le_expm1_3 hx0
  have hAL4 := largeStar_le_expm1_4 hx0
  have hAL5 := largeStar_le_expm1_5 hx0
  have hBH3 := largeStar_expm1_le_3 hs0.le hs1'
  have hBH4 := largeStar_expm1_le_4 hs0.le hs1'
  have hBL3 := largeStar_le_expm1_3 hs0.le
  have hBL4 := largeStar_le_expm1_4 hs0.le
  have hNH2 := largeStar_expneg_le_2 hs0.le hs1'
  have hNH3 := largeStar_expneg_le_3 hs0.le hs1'
  have hNH4 := largeStar_expneg_le_4 hs0.le hs1'
  rw [← ha] at hAH1 hAH2 hAH3 hAH4 hAH5 hAL3 hAL4 hAL5
  rw [← hb] at hBH3 hBH4 hBL3 hBL4
  rw [← hν] at hNH2 hNH3 hNH4
  have hpoly := largeStar_poly hs0 hs1 hι0 hι1 ha0.le hb0.le hν0.le hν1 rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl hAH1 hAH2 hAH3 hAH4 hAH5 hAL3 hAL4 hAL5 hBH3 hBH4 hBL3 hBL4
    hNH2 hNH3 hNH4
  -- the logarithm
  have hv0 : 0 ≤ a * ν := by positivity
  have hv1 : a * ν ≤ 1 / 2 := by
    have h1 : a ≤ 1 / 2 := by nlinarith
    calc a * ν ≤ 1 / 2 * 1 := mul_le_mul h1 hν1 hν0.le (by norm_num)
      _ = 1 / 2 := by norm_num
  have hlog : Real.log (Real.exp s - Real.exp (s * ι) + 1) = s + Real.log (1 - a * ν) := by
    have h1 : Real.exp s - Real.exp (s * ι) + 1 = Real.exp s * (1 - a * ν) := by
      rw [heb, hea]; linear_combination a * hbν
    rw [h1, Real.log_mul (Real.exp_pos s).ne' (by linarith), Real.log_exp]
  have hser := largeStar_neg_log_one_sub_le hv0 hv1
  -- combine
  rw [hlog, heb, hea, show (1:ℝ) + b - 1 = b by ring, show (1:ℝ) + a - 1 = a by ring,
    show (1:ℝ) + b - (1 + a) = b - a by ring]
  have hD : 0 < 2 * a * (1 + b) := by positivity
  have hane : a ≠ 0 := ha0.ne'
  have hbne : 1 + b ≠ 0 := by linarith
  have heq : s * (1 - ι) * (1 - ι * b) - (s + Real.log (1 - a * ν))
      + (b - a) * (ι * b + a) ^ 2 / (2 * a * (1 + b))
      = (2 * a * (1 + b) * (s * (1 - ι) * (1 - ι * b) - s)
          + 2 * a * (1 + b) * (-Real.log (1 - a * ν)) + (b - a) * (ι * b + a) ^ 2)
        / (2 * a * (1 + b)) := by
    field_simp
    ring
  rw [heq]
  refine div_neg_of_neg_of_pos ?_ hD
  have hmul := mul_le_mul_of_nonneg_left hser hD.le
  have hid : 2 * a * (1 + b) * (s * (1 - ι) * (1 - ι * b) - s)
      + 2 * a * (1 + b) * (a * ν + (a * ν) ^ 2 / 2 + (a * ν) ^ 3 / 3 + (a * ν) ^ 4 / 4
        + (a * ν) ^ 5 / 5 + 2 * (a * ν) ^ 6) + (b - a) * (ι * b + a) ^ 2
      = -2 * a * (1 + b) * s * ι * (1 + (1 - ι) * b) + (2 * a^2 + a^3 * ν + 2/3 * a^4 * ν^2
        + 1/2 * a^5 * ν^3 + 2/5 * a^6 * ν^4) + 4 * a^7 * ν^5 + (b - a) * (ι * b + a)^2 := by
    linear_combination (2 * a^2 + a^3 * ν + 2/3 * a^4 * ν^2 + 1/2 * a^5 * ν^3 + 2/5 * a^6 * ν^4
      + 4 * a^7 * ν^5) * hbν
  linarith

end UpperTailPhaseBoundaries.Stars
