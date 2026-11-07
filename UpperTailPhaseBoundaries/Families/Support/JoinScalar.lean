import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The scalar inequality behind `thm:joins` (`lem:join-scalar`, Lemma B.6)

For a join `G₁ + G₂` of a `ρ₁`-regular graph on `n₁` vertices and a `ρ₂`-regular graph on `n₂`
vertices, `thm:joins` bounds `t(G₁+G₂,U)` by
`A^{n₁ρ₁/(2λ₁)} C^{n₂ρ₂/(2λ₂)} ((C+A^q)/2)^{n₁n₂/λ₂}` with `A = M_{λ₁}(U)`, `C = M_{λ₂}(U)`,
`λ₁ = ρ₁+n₂`, `λ₂ = n₁+ρ₂` and `q = λ₂/λ₁`.  `join_scalar_le_one` is the statement that this
expression is at most one whenever `C ≥ A^q` and `n₁A + n₂C ≤ n₁+n₂`.

The proof follows the appendix.  The left-hand side is nondecreasing in `C`, so one may take
`C = 1 + (n₁/n₂)(1-A)`; the resulting function of `A` is `exp (joinLog n₁ n₂ ρ₁ ρ₂ A)`, it
equals one at `A = 1`, and `joinLog_monotoneOn` shows that it is nondecreasing on `(0,1]`.  The
sign of the derivative is the sign of the polynomial `joinE`, and `joinE_nonneg` is the
elementary estimate `Y ≤ ξ X` of the appendix together with the two integer inequalities there.
-/

namespace UpperTailPhaseBoundaries.Families

open Real

/-! ### Bernoulli's inequality -/

/-- **Bernoulli's inequality**, in the form `A - A^q ≤ (q-1)(1-A)` for `A ≥ 0` and `q ≥ 1`.
This is the bound `Y ≤ (q-1)(1-A)` of `lem:join-scalar`. -/
theorem sub_rpow_le_sub_one_mul {A q : ℝ} (hA : 0 ≤ A) (hq : 1 ≤ q) :
    A - A ^ q ≤ (q - 1) * (1 - A) := by
  have h := one_add_mul_self_le_rpow_one_add (s := A - 1) (by linarith) hq
  rw [show (1 : ℝ) + (A - 1) = A by ring] at h
  nlinarith [h]

/-! ### The polynomial controlling the sign of the derivative -/

section Polynomial

variable {n₁ n₂ ρ₁ ρ₂ : ℝ}

/-- The polynomial `ρ₁λ₂X² + AXP - XYQ - AYR'` of `lem:join-scalar`, with `X = C - A` and
`Y = A - t`.  Up to a positive factor it is the derivative of `joinLog`. -/
noncomputable def joinE (n₁ n₂ ρ₁ ρ₂ A C t : ℝ) : ℝ :=
  ρ₁ * (n₁ + ρ₂) * (C - A) ^ 2
    + A * (C - A) * (2 * ρ₂ * ρ₁ + ρ₂ * n₂ + ρ₁ * n₁)
    - (C - A) * (A - t) * (ρ₂ * ρ₁ + 2 * ρ₂ * n₂ + ρ₁ * n₁ + 2 * n₁ * n₂)
    - A * (A - t) * (ρ₂ * n₂ + ρ₁ * n₁ + 2 * n₁ * n₂)

/-- **The two integer inequalities of `lem:join-scalar`.**  `joinE` is nonnegative as soon as
`X = C - A ≥ 0` and `(2ρ₁+3n₂-ρ₂)(A - t) ≤ n₂X`. -/
theorem joinE_nonneg (hn₂ : 0 < n₂) (hn₂ρ₁ : n₂ ≤ ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂n₂ : ρ₂ ≤ n₂)
    (hn₁ : 0 ≤ n₁) {A C t : ℝ} (hA : 0 ≤ A) (hX : 0 ≤ C - A)
    (hMY : (2 * ρ₁ + 3 * n₂ - ρ₂) * (A - t) ≤ n₂ * (C - A)) :
    0 ≤ joinE n₁ n₂ ρ₁ ρ₂ A C t := by
  have hρ₁ : 0 < ρ₁ := lt_of_lt_of_le hn₂ hn₂ρ₁
  have hM : 0 < 2 * ρ₁ + 3 * n₂ - ρ₂ := by linarith
  -- `K` is the coefficient of `n₁` in both integer inequalities
  have hK : 0 ≤ 2 * ρ₁ ^ 2 + 2 * ρ₁ * n₂ - ρ₁ * ρ₂ - 2 * n₂ ^ 2 := by nlinarith
  have hZ : 0 ≤ 4 * ρ₁ ^ 2 + 8 * ρ₁ * n₂ - 2 * ρ₁ * ρ₂ + 2 * n₂ ^ 2 - ρ₂ * n₂ := by nlinarith
  have hQ : 0 ≤ ρ₂ * ρ₁ + 2 * ρ₂ * n₂ + ρ₁ * n₁ + 2 * n₁ * n₂ := by positivity
  have hR : 0 ≤ ρ₂ * n₂ + ρ₁ * n₁ + 2 * n₁ * n₂ := by positivity
  have key : (2 * ρ₁ + 3 * n₂ - ρ₂) * joinE n₁ n₂ ρ₁ ρ₂ A C t
      = (C - A) ^ 2 * (2 * ρ₁ ^ 2 + 2 * ρ₁ * n₂ - ρ₁ * ρ₂ - 2 * n₂ ^ 2) * (n₁ + ρ₂)
        + A * (C - A) * ((2 * ρ₁ ^ 2 + 2 * ρ₁ * n₂ - ρ₁ * ρ₂ - 2 * n₂ ^ 2) * n₁
            + ρ₂ * (4 * ρ₁ ^ 2 + 8 * ρ₁ * n₂ - 2 * ρ₁ * ρ₂ + 2 * n₂ ^ 2 - ρ₂ * n₂))
        + (n₂ * (C - A) - (2 * ρ₁ + 3 * n₂ - ρ₂) * (A - t))
            * ((C - A) * (ρ₂ * ρ₁ + 2 * ρ₂ * n₂ + ρ₁ * n₁ + 2 * n₁ * n₂)
              + A * (ρ₂ * n₂ + ρ₁ * n₁ + 2 * n₁ * n₂)) := by
    simp only [joinE]; ring
  have hrhs : 0 ≤ (2 * ρ₁ + 3 * n₂ - ρ₂) * joinE n₁ n₂ ρ₁ ρ₂ A C t := by
    rw [key]
    have h1 : 0 ≤ (C - A) ^ 2 * (2 * ρ₁ ^ 2 + 2 * ρ₁ * n₂ - ρ₁ * ρ₂ - 2 * n₂ ^ 2) * (n₁ + ρ₂) := by
      have : (0 : ℝ) ≤ n₁ + ρ₂ := by linarith
      positivity
    have h2 : 0 ≤ A * (C - A) * ((2 * ρ₁ ^ 2 + 2 * ρ₁ * n₂ - ρ₁ * ρ₂ - 2 * n₂ ^ 2) * n₁
        + ρ₂ * (4 * ρ₁ ^ 2 + 8 * ρ₁ * n₂ - 2 * ρ₁ * ρ₂ + 2 * n₂ ^ 2 - ρ₂ * n₂)) := by
      have : 0 ≤ (2 * ρ₁ ^ 2 + 2 * ρ₁ * n₂ - ρ₁ * ρ₂ - 2 * n₂ ^ 2) * n₁
          + ρ₂ * (4 * ρ₁ ^ 2 + 8 * ρ₁ * n₂ - 2 * ρ₁ * ρ₂ + 2 * n₂ ^ 2 - ρ₂ * n₂) := by
        have := mul_nonneg hK hn₁
        have := mul_nonneg hρ₂0 hZ
        linarith
      positivity
    have h3 : 0 ≤ (n₂ * (C - A) - (2 * ρ₁ + 3 * n₂ - ρ₂) * (A - t))
        * ((C - A) * (ρ₂ * ρ₁ + 2 * ρ₂ * n₂ + ρ₁ * n₁ + 2 * n₁ * n₂)
          + A * (ρ₂ * n₂ + ρ₁ * n₁ + 2 * n₁ * n₂)) := by
      have ha : 0 ≤ n₂ * (C - A) - (2 * ρ₁ + 3 * n₂ - ρ₂) * (A - t) := by linarith
      have hb : 0 ≤ (C - A) * (ρ₂ * ρ₁ + 2 * ρ₂ * n₂ + ρ₁ * n₁ + 2 * n₁ * n₂)
          + A * (ρ₂ * n₂ + ρ₁ * n₁ + 2 * n₁ * n₂) :=
        add_nonneg (mul_nonneg hX hQ) (mul_nonneg hA hR)
      exact mul_nonneg ha hb
    linarith
  exact le_of_mul_le_mul_left (by linarith) hM

/-- **The displayed identity of `lem:join-scalar`**: up to the positive factor
`2λ₁λ₂ACu(C+t)/n₁`, the derivative of `joinLog` is `joinE`. -/
theorem joinE_deriv_identity (hn₂ : n₂ ≠ 0) (hlam₁ : ρ₁ + n₂ ≠ 0) (hlam₂ : n₁ + ρ₂ ≠ 0)
    {u c t : ℝ} (hu : u ≠ 0) (hc : c ≠ 0) (hct : c + t ≠ 0) :
    (n₁ * ρ₁ / (2 * (ρ₁ + n₂)) * u⁻¹
        + n₂ * ρ₂ / (2 * (n₁ + ρ₂)) * (-(n₁ / n₂) / c)
        + n₁ * n₂ / (n₁ + ρ₂)
            * ((-(n₁ / n₂) + (n₁ + ρ₂) / (ρ₁ + n₂) * (t / u)) / 2 / ((c + t) / 2)))
      * (2 * (ρ₁ + n₂) * (n₁ + ρ₂) * u * c * (c + t))
      = n₁ * joinE n₁ n₂ ρ₁ ρ₂ u c t := by
  simp only [joinE]
  field_simp
  ring

end Polynomial

/-! ### The logarithm of the left-hand side along the extremal curve -/

/-- `log` of the left-hand side of `lem:join-scalar` at `C = 1 + (n₁/n₂)(1-u)`, the largest
value of `C` allowed by the constraint `n₁A + n₂C ≤ n₁+n₂`. -/
noncomputable def joinLog (n₁ n₂ ρ₁ ρ₂ u : ℝ) : ℝ :=
  n₁ * ρ₁ / (2 * (ρ₁ + n₂)) * Real.log u
    + n₂ * ρ₂ / (2 * (n₁ + ρ₂)) * Real.log (1 + n₁ / n₂ * (1 - u))
    + n₁ * n₂ / (n₁ + ρ₂)
        * Real.log ((1 + n₁ / n₂ * (1 - u) + u ^ ((n₁ + ρ₂) / (ρ₁ + n₂))) / 2)

section Monotone

variable {n₁ n₂ ρ₁ ρ₂ : ℝ}

/-- `joinLog` vanishes at `u = 1`. -/
theorem joinLog_one : joinLog n₁ n₂ ρ₁ ρ₂ 1 = 0 := by
  simp [joinLog, Real.one_rpow]

/-- The derivative of `joinLog` at a point `0 < u ≤ 1`. -/
theorem hasDerivAt_joinLog (hn₂ : 0 < n₂) (hn₁ : 0 ≤ n₁) {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    HasDerivAt (joinLog n₁ n₂ ρ₁ ρ₂)
      (n₁ * ρ₁ / (2 * (ρ₁ + n₂)) * u⁻¹
        + n₂ * ρ₂ / (2 * (n₁ + ρ₂)) * (-(n₁ / n₂) / (1 + n₁ / n₂ * (1 - u)))
        + n₁ * n₂ / (n₁ + ρ₂)
            * ((-(n₁ / n₂) + (n₁ + ρ₂) / (ρ₁ + n₂) * u ^ ((n₁ + ρ₂) / (ρ₁ + n₂) - 1)) / 2
              / ((1 + n₁ / n₂ * (1 - u) + u ^ ((n₁ + ρ₂) / (ρ₁ + n₂))) / 2))) u := by
  have hcpos : 0 < 1 + n₁ / n₂ * (1 - u) := by
    have : 0 ≤ n₁ / n₂ * (1 - u) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hrpos : 0 < u ^ ((n₁ + ρ₂) / (ρ₁ + n₂)) := Real.rpow_pos_of_pos hu0 _
  have hc : HasDerivAt (fun x : ℝ => 1 + n₁ / n₂ * (1 - x)) (-(n₁ / n₂)) u := by
    have h : HasDerivAt (fun x : ℝ => 1 + n₁ / n₂ * (1 - x))
        (0 + n₁ / n₂ * (0 - 1)) u :=
      (hasDerivAt_const u (1 : ℝ)).add
        (((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (n₁ / n₂))
    simpa using h
  have hrp : HasDerivAt (fun x : ℝ => x ^ ((n₁ + ρ₂) / (ρ₁ + n₂)))
      ((n₁ + ρ₂) / (ρ₁ + n₂) * u ^ ((n₁ + ρ₂) / (ρ₁ + n₂) - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hu0))
  have h1 : HasDerivAt (fun x : ℝ => n₁ * ρ₁ / (2 * (ρ₁ + n₂)) * Real.log x)
      (n₁ * ρ₁ / (2 * (ρ₁ + n₂)) * u⁻¹) u :=
    (Real.hasDerivAt_log (ne_of_gt hu0)).const_mul _
  have h2 : HasDerivAt (fun x : ℝ => n₂ * ρ₂ / (2 * (n₁ + ρ₂)) * Real.log (1 + n₁ / n₂ * (1 - x)))
      (n₂ * ρ₂ / (2 * (n₁ + ρ₂)) * (-(n₁ / n₂) / (1 + n₁ / n₂ * (1 - u)))) u :=
    (hc.log (ne_of_gt hcpos)).const_mul _
  have hd : HasDerivAt
      (fun x : ℝ => (1 + n₁ / n₂ * (1 - x) + x ^ ((n₁ + ρ₂) / (ρ₁ + n₂))) / 2)
      ((-(n₁ / n₂) + (n₁ + ρ₂) / (ρ₁ + n₂) * u ^ ((n₁ + ρ₂) / (ρ₁ + n₂) - 1)) / 2) u :=
    (hc.add hrp).div_const 2
  have h3 : HasDerivAt
      (fun x : ℝ => n₁ * n₂ / (n₁ + ρ₂)
        * Real.log ((1 + n₁ / n₂ * (1 - x) + x ^ ((n₁ + ρ₂) / (ρ₁ + n₂))) / 2))
      (n₁ * n₂ / (n₁ + ρ₂)
        * ((-(n₁ / n₂) + (n₁ + ρ₂) / (ρ₁ + n₂) * u ^ ((n₁ + ρ₂) / (ρ₁ + n₂) - 1)) / 2
          / ((1 + n₁ / n₂ * (1 - u) + u ^ ((n₁ + ρ₂) / (ρ₁ + n₂))) / 2))) u :=
    (hd.log (by positivity)).const_mul _
  exact (h1.add h2).add h3

/-- **The derivative of `joinLog` is nonnegative on `(0,1]`.**  This is the displayed identity
of `lem:join-scalar` together with `joinE_nonneg`. -/
theorem joinLog_deriv_nonneg (hn₂ : 0 < n₂) (hn₂ρ₁ : n₂ ≤ ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂n₂ : ρ₂ ≤ n₂)
    (hlam₁₂ : ρ₁ + n₂ ≤ n₁ + ρ₂) (hlam₂₂ : n₁ + ρ₂ ≤ 2 * (ρ₁ + n₂)) {u : ℝ} (hu0 : 0 < u)
    (hu1 : u ≤ 1) :
    0 ≤ n₁ * ρ₁ / (2 * (ρ₁ + n₂)) * u⁻¹
        + n₂ * ρ₂ / (2 * (n₁ + ρ₂)) * (-(n₁ / n₂) / (1 + n₁ / n₂ * (1 - u)))
        + n₁ * n₂ / (n₁ + ρ₂)
            * ((-(n₁ / n₂) + (n₁ + ρ₂) / (ρ₁ + n₂) * u ^ ((n₁ + ρ₂) / (ρ₁ + n₂) - 1)) / 2
              / ((1 + n₁ / n₂ * (1 - u) + u ^ ((n₁ + ρ₂) / (ρ₁ + n₂))) / 2)) := by
  have hρ₁ : 0 < ρ₁ := lt_of_lt_of_le hn₂ hn₂ρ₁
  have hlam₁ : 0 < ρ₁ + n₂ := by linarith
  have hlam₂ : 0 < n₁ + ρ₂ := by linarith
  have hn₁ : 0 ≤ n₁ := by linarith
  have hq1 : (1 : ℝ) ≤ (n₁ + ρ₂) / (ρ₁ + n₂) := (one_le_div hlam₁).2 hlam₁₂
  obtain ⟨t, ht⟩ : ∃ t, t = u ^ ((n₁ + ρ₂) / (ρ₁ + n₂)) := ⟨_, rfl⟩
  have ht0 : 0 < t := ht ▸ Real.rpow_pos_of_pos hu0 _
  have hpow : u ^ ((n₁ + ρ₂) / (ρ₁ + n₂) - 1) = t / u := by
    rw [ht, Real.rpow_sub hu0, Real.rpow_one]
  have hcpos : 0 < 1 + n₁ / n₂ * (1 - u) := by
    have : 0 ≤ n₁ / n₂ * (1 - u) := mul_nonneg (by positivity) (by linarith)
    linarith
  -- `X = C - A ≥ 0`
  have hX : 0 ≤ 1 + n₁ / n₂ * (1 - u) - u := by
    have : 1 + n₁ / n₂ * (1 - u) - u = (1 + n₁ / n₂) * (1 - u) := by ring
    rw [this]
    exact mul_nonneg (by positivity) (by linarith)
  have hn₂X : n₂ * (1 + n₁ / n₂ * (1 - u) - u) = (n₁ + n₂) * (1 - u) := by
    field_simp; ring
  -- `MY ≤ n₂X`, the estimate `eq:join-YX`
  have hMY : (2 * ρ₁ + 3 * n₂ - ρ₂) * (u - t)
      ≤ n₂ * (1 + n₁ / n₂ * (1 - u) - u) := by
    have hY : u - t ≤ ((n₁ + ρ₂) / (ρ₁ + n₂) - 1) * (1 - u) := by
      rw [ht]; exact sub_rpow_le_sub_one_mul hu0.le hq1
    have hMq : (2 * ρ₁ + 3 * n₂ - ρ₂) * ((n₁ + ρ₂) - (ρ₁ + n₂)) ≤ (ρ₁ + n₂) * (n₁ + n₂) := by
      nlinarith [mul_nonneg (show (0:ℝ) ≤ 2 * (ρ₁ + n₂) - (n₁ + ρ₂) by linarith)
        (show (0:ℝ) ≤ ρ₁ + 2 * n₂ - ρ₂ by linarith)]
    have hMq' : (2 * ρ₁ + 3 * n₂ - ρ₂) * ((n₁ + ρ₂) / (ρ₁ + n₂) - 1) ≤ n₁ + n₂ := by
      rw [div_sub_one (ne_of_gt hlam₁), ← mul_div_assoc, div_le_iff₀ hlam₁]
      nlinarith [hMq]
    have hM : (0:ℝ) ≤ 2 * ρ₁ + 3 * n₂ - ρ₂ := by linarith
    calc (2 * ρ₁ + 3 * n₂ - ρ₂) * (u - t)
        ≤ (2 * ρ₁ + 3 * n₂ - ρ₂) * (((n₁ + ρ₂) / (ρ₁ + n₂) - 1) * (1 - u)) := by
          exact mul_le_mul_of_nonneg_left hY hM
      _ = ((2 * ρ₁ + 3 * n₂ - ρ₂) * ((n₁ + ρ₂) / (ρ₁ + n₂) - 1)) * (1 - u) := by ring
      _ ≤ (n₁ + n₂) * (1 - u) := by
          exact mul_le_mul_of_nonneg_right hMq' (by linarith)
      _ = n₂ * (1 + n₁ / n₂ * (1 - u) - u) := hn₂X.symm
  have hE := joinE_nonneg hn₂ hn₂ρ₁ hρ₂0 hρ₂n₂ hn₁ (A := u) (C := 1 + n₁ / n₂ * (1 - u)) (t := t)
    hu0.le hX hMY
  rw [← ht, hpow]
  have hden : 0 < 2 * (ρ₁ + n₂) * (n₁ + ρ₂) * u * (1 + n₁ / n₂ * (1 - u))
      * ((1 + n₁ / n₂ * (1 - u)) + t) := by positivity
  refine le_of_mul_le_mul_right ?_ hden
  rw [zero_mul,
    joinE_deriv_identity (ne_of_gt hn₂) (ne_of_gt hlam₁) (ne_of_gt hlam₂) (ne_of_gt hu0)
      (ne_of_gt hcpos) (by positivity)]
  exact mul_nonneg hn₁ hE

/-- **`joinLog` is nondecreasing on `(0,1]`.** -/
theorem joinLog_monotoneOn (hn₂ : 0 < n₂) (hn₂ρ₁ : n₂ ≤ ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂n₂ : ρ₂ ≤ n₂)
    (hlam₁₂ : ρ₁ + n₂ ≤ n₁ + ρ₂) (hlam₂₂ : n₁ + ρ₂ ≤ 2 * (ρ₁ + n₂)) :
    MonotoneOn (joinLog n₁ n₂ ρ₁ ρ₂) (Set.Ioc 0 1) := by
  have hρ₁ : 0 < ρ₁ := lt_of_lt_of_le hn₂ hn₂ρ₁
  have hn₁ : 0 ≤ n₁ := by linarith
  refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 1) ?_ ?_ ?_
  · intro u hu
    exact (hasDerivAt_joinLog hn₂ hn₁ hu.1 hu.2).continuousAt.continuousWithinAt
  · rw [interior_Ioc]
    intro u hu
    exact (hasDerivAt_joinLog hn₂ hn₁ hu.1 hu.2.le).differentiableAt.differentiableWithinAt
  · rw [interior_Ioc]
    intro u hu
    rw [(hasDerivAt_joinLog hn₂ hn₁ hu.1 hu.2.le).deriv]
    exact joinLog_deriv_nonneg hn₂ hn₂ρ₁ hρ₂0 hρ₂n₂ hlam₁₂ hlam₂₂ hu.1 hu.2.le

end Monotone

/-! ### `lem:join-scalar` -/

/-- **`lem:join-scalar` (Lemma B.6).**  Let `1 ≤ n₂ ≤ ρ₁` and `0 ≤ ρ₂ ≤ n₂`, put
`λ₁ = ρ₁ + n₂`, `λ₂ = n₁ + ρ₂` and `q = λ₂/λ₁`, and assume `λ₁ ≤ λ₂ ≤ 2λ₁`.  If `A, C ≥ 0`
satisfy `C ≥ A^q` and `n₁A + n₂C ≤ n₁ + n₂`, then
`A^{n₁ρ₁/(2λ₁)} C^{n₂ρ₂/(2λ₂)} ((C+A^q)/2)^{n₁n₂/λ₂} ≤ 1`. -/
theorem join_scalar_le_one {n₁ n₂ ρ₁ ρ₂ A C : ℝ}
    (hn₂ : 0 < n₂) (hn₂ρ₁ : n₂ ≤ ρ₁) (hρ₂0 : 0 ≤ ρ₂) (hρ₂n₂ : ρ₂ ≤ n₂)
    (hlam₁₂ : ρ₁ + n₂ ≤ n₁ + ρ₂) (hlam₂₂ : n₁ + ρ₂ ≤ 2 * (ρ₁ + n₂))
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hCA : A ^ ((n₁ + ρ₂) / (ρ₁ + n₂)) ≤ C)
    (hlin : n₁ * A + n₂ * C ≤ n₁ + n₂) :
    A ^ (n₁ * ρ₁ / (2 * (ρ₁ + n₂))) * C ^ (n₂ * ρ₂ / (2 * (n₁ + ρ₂)))
        * ((C + A ^ ((n₁ + ρ₂) / (ρ₁ + n₂))) / 2) ^ (n₁ * n₂ / (n₁ + ρ₂)) ≤ 1 := by
  have hρ₁ : 0 < ρ₁ := lt_of_lt_of_le hn₂ hn₂ρ₁
  have hlam₁ : 0 < ρ₁ + n₂ := by linarith
  have hlam₂ : 0 < n₁ + ρ₂ := by linarith
  have hn₁ : 0 < n₁ := by linarith
  have hq1 : (1 : ℝ) ≤ (n₁ + ρ₂) / (ρ₁ + n₂) := (one_le_div hlam₁).2 hlam₁₂
  have hAq : 0 ≤ A ^ ((n₁ + ρ₂) / (ρ₁ + n₂)) := Real.rpow_nonneg hA _
  -- the constraint forces `A ≤ 1`
  have hA1 : A ≤ 1 := by
    by_contra hcon
    rw [not_le] at hcon
    have h1 : A ≤ A ^ ((n₁ + ρ₂) / (ρ₁ + n₂)) := by
      calc A = A ^ (1 : ℝ) := (Real.rpow_one A).symm
        _ ≤ A ^ ((n₁ + ρ₂) / (ρ₁ + n₂)) := Real.rpow_le_rpow_of_exponent_le hcon.le hq1
    have hC1 : 1 < C := lt_of_lt_of_le hcon (h1.trans hCA)
    nlinarith [mul_pos hn₁ (show (0:ℝ) < A - 1 by linarith),
      mul_pos hn₂ (show (0:ℝ) < C - 1 by linarith)]
  -- the left-hand side is nondecreasing in `C`, so we may take the extremal value
  have hCs : C ≤ 1 + n₁ / n₂ * (1 - A) := by
    have h : n₂ * C ≤ n₂ * (1 + n₁ / n₂ * (1 - A)) := by
      have he : n₂ * (1 + n₁ / n₂ * (1 - A)) = n₂ + n₁ * (1 - A) := by field_simp
      rw [he]; linarith
    exact le_of_mul_le_mul_left h hn₂
  have hCspos : 0 < 1 + n₁ / n₂ * (1 - A) := by
    have : 0 ≤ n₁ / n₂ * (1 - A) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hstep : A ^ (n₁ * ρ₁ / (2 * (ρ₁ + n₂))) * C ^ (n₂ * ρ₂ / (2 * (n₁ + ρ₂)))
        * ((C + A ^ ((n₁ + ρ₂) / (ρ₁ + n₂))) / 2) ^ (n₁ * n₂ / (n₁ + ρ₂))
      ≤ A ^ (n₁ * ρ₁ / (2 * (ρ₁ + n₂)))
          * (1 + n₁ / n₂ * (1 - A)) ^ (n₂ * ρ₂ / (2 * (n₁ + ρ₂)))
          * ((1 + n₁ / n₂ * (1 - A) + A ^ ((n₁ + ρ₂) / (ρ₁ + n₂))) / 2)
              ^ (n₁ * n₂ / (n₁ + ρ₂)) := by
    gcongr
  refine hstep.trans ?_
  -- along the extremal curve the left-hand side is `exp (joinLog …)`
  rcases eq_or_lt_of_le hA with hA0 | hA0
  · rw [← hA0, Real.zero_rpow (by positivity)]
    have h1 : (0 : ℝ) ≤ (1 + n₁ / n₂ * (1 - 0)) ^ (n₂ * ρ₂ / (2 * (n₁ + ρ₂))) := by positivity
    simp only [zero_mul]
    positivity
  · have hDpos : 0 < (1 + n₁ / n₂ * (1 - A) + A ^ ((n₁ + ρ₂) / (ρ₁ + n₂))) / 2 := by positivity
    have hexp : ∀ x y : ℝ, 0 < x → x ^ y = Real.exp (y * Real.log x) := fun x y hx => by
      rw [Real.rpow_def_of_pos hx, mul_comm]
    rw [hexp _ _ hA0, hexp _ _ hCspos, hexp _ _ hDpos, ← Real.exp_add, ← Real.exp_add]
    have hlog : n₁ * ρ₁ / (2 * (ρ₁ + n₂)) * Real.log A
          + n₂ * ρ₂ / (2 * (n₁ + ρ₂)) * Real.log (1 + n₁ / n₂ * (1 - A))
          + n₁ * n₂ / (n₁ + ρ₂)
            * Real.log ((1 + n₁ / n₂ * (1 - A) + A ^ ((n₁ + ρ₂) / (ρ₁ + n₂))) / 2)
        = joinLog n₁ n₂ ρ₁ ρ₂ A := rfl
    rw [hlog]
    have hmono := joinLog_monotoneOn (n₁ := n₁) (n₂ := n₂) (ρ₁ := ρ₁) (ρ₂ := ρ₂)
      hn₂ hn₂ρ₁ hρ₂0 hρ₂n₂ hlam₁₂ hlam₂₂ ⟨hA0, hA1⟩ ⟨one_pos, le_rfl⟩ hA1
    rw [joinLog_one] at hmono
    calc Real.exp (joinLog n₁ n₂ ρ₁ ρ₂ A) ≤ Real.exp 0 := Real.exp_le_exp.2 hmono
      _ = 1 := Real.exp_zero

end UpperTailPhaseBoundaries.Families
