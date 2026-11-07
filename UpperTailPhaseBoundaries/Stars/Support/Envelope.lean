import UpperTailPhaseBoundaries.Stars.Support.PolyBound
import UpperTailPhaseBoundaries.Stars.Support.StarGraph

/-!
# The support polynomial of a touching pair (`eq:star-support-polynomial`)

Let `k = n + 2` and let `0 < a, b < 1` be a *touching pair*, i.e. `a ≠ b` and
`a^{k-1}(1-a) = b^{k-1}(1-b)`.  Writing `g = entIntegrand` for `x log x + (1-x) log(1-x)`,
`lem:star-polynomial-bound` applied with reference density `a` says that the polynomial

`H_{a,b}(x) = A_{a,b} + B_{a,b} x + Λ_{a,b} x^k`

lies below `g` on `[0,1]`, with equality exactly at `x ∈ {a, b}`.  Because `H_{a,b}` involves
only the first and the `k`-th power of `x`, integrating this bound against the law of the degree
function of a graphon produces a lower bound for `∫ g(d_W)` — and hence for `∫ J_r(d_W)` — that
depends on `W` only through `e(W)` and `t(K_{1,k}, W)`.  This is `eq:star-envelope-bound`.
-/

namespace UpperTailPhaseBoundaries.Stars

open MeasureTheory

/-- `Λ_{a,b} = log(b/a)/(b^{k-1} - a^{k-1})`, `eq:star-support-polynomial`, with `k = n + 2`. -/
noncomputable def envLam (n : ℕ) (a b : ℝ) : ℝ :=
  Real.log (b / a) / (b ^ (n + 1) - a ^ (n + 1))

/-- The constant coefficient `𝖠_{a,b} = log(1-a) + (k-1)Λ_{a,b}a^k` of the support polynomial. -/
noncomputable def envA (n : ℕ) (a b : ℝ) : ℝ :=
  Real.log (1 - a) + ((n : ℝ) + 1) * envLam n a b * a ^ (n + 2)

/-- The linear coefficient `𝖡_{a,b} = ℓ(a) - kΛ_{a,b}a^{k-1}` of the support polynomial. -/
noncomputable def envB (n : ℕ) (a b : ℝ) : ℝ :=
  logOdds a - ((n : ℝ) + 2) * envLam n a b * a ^ (n + 1)

/-- The support polynomial `H_{a,b}(x) = 𝖠 + 𝖡x + Λx^k`. -/
noncomputable def envPoly (n : ℕ) (a b x : ℝ) : ℝ :=
  envA n a b + envB n a b * x + envLam n a b * x ^ (n + 2)

/-- **`eq:star-support-polynomial`.**  The support polynomial of a touching pair lies below the
entropy integrand on `[0,1]`. -/
theorem envPoly_le {n : ℕ} {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hba : b ≠ a) (hlev : phiFun n b = phiFun n a) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    envPoly n a b x ≤ entIntegrand x := by
  have hL : envLam n a b = Real.log (b / a) / (b ^ (n + 1) - a ^ (n + 1)) := rfl
  have hZ := (poly_bound_partner (r := a) (q := b) ha0 ha1 hb0 hb1 hba hlev x ⟨hx0, hx1⟩).1
  rw [Zfun, sub_nonneg, ← hL] at hZ
  rw [tangentRemainder_eq] at hZ
  rw [Jp_eq_entIntegrand ha0 ha1 hx0 hx1] at hZ
  have hlo : logOdds a = Real.log a - Real.log (1 - a) := by
    rw [logOdds, Real.log_div ha0.ne' (by linarith)]
  have hid : envPoly n a b x
      = envLam n a b * (x ^ (n + 2) - a ^ (n + 2) - ((n : ℝ) + 2) * a ^ (n + 1) * (x - a))
        + x * Real.log a + (1 - x) * Real.log (1 - a) := by
    rw [envPoly, envA, envB, hlo]; ring
  rw [hid]
  linarith [hZ]

/-- Equality holds at `x = a`. -/
theorem envPoly_self {n : ℕ} {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    envPoly n a b a = entIntegrand a := by
  have hlo : logOdds a = Real.log a - Real.log (1 - a) := by
    rw [logOdds, Real.log_div ha0.ne' (by linarith)]
  rw [envPoly, envA, envB, hlo, entIntegrand]
  ring

/-- Equality holds at `x = b`. -/
theorem envPoly_partner {n : ℕ} {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hba : b ≠ a) (hlev : phiFun n b = phiFun n a) :
    envPoly n a b b = entIntegrand b := by
  have hL : envLam n a b = Real.log (b / a) / (b ^ (n + 1) - a ^ (n + 1)) := rfl
  have hZ := (poly_bound_partner (r := a) (q := b) ha0 ha1 hb0 hb1 hba hlev b
    ⟨hb0.le, hb1.le⟩).2.mpr (Or.inr rfl)
  rw [Zfun, sub_eq_zero, ← hL] at hZ
  rw [tangentRemainder_eq] at hZ
  rw [Jp_eq_entIntegrand ha0 ha1 hb0.le hb1.le] at hZ
  have hlo : logOdds a = Real.log a - Real.log (1 - a) := by
    rw [logOdds, Real.log_div ha0.ne' (by linarith)]
  have hid : envPoly n a b b
      = envLam n a b * (b ^ (n + 2) - a ^ (n + 2) - ((n : ℝ) + 2) * a ^ (n + 1) * (b - a))
        + b * Real.log a + (1 - b) * Real.log (1 - a) := by
    rw [envPoly, envA, envB, hlo]; ring
  rw [hid]
  linarith [hZ]

/-- **`eq:star-envelope-bound`.**  Integrating `eq:star-support-polynomial` against the law of the
degree function of `W` bounds `∫ g(d_W)` from below by a quantity depending on `W` only through
`e(W)` and the `k`-th degree moment. -/
theorem envelope_integral (W : Graphon) {n : ℕ} {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hba : b ≠ a) (hlev : phiFun n b = phiFun n a) :
    envA n a b + envB n a b * W.edgeDensity
        + envLam n a b * (∫ x, W.degree x ^ (n + 2) ∂unitμ)
      ≤ ∫ x, entIntegrand (W.degree x) ∂unitμ := by
  have hint1 : Integrable (fun x => W.degree x ^ (n + 2)) unitμ :=
    W.integrable_comp_degree (h := fun t : ℝ => t ^ (n + 2)) (by continuity)
  have hc : Integrable (fun _ : ℝ => envA n a b) unitμ := integrable_const _
  have hb : Integrable (fun x => envB n a b * W.degree x) unitμ :=
    W.integrable_degree.const_mul _
  have hl : Integrable (fun x => envLam n a b * W.degree x ^ (n + 2)) unitμ :=
    hint1.const_mul _
  have hfun : (fun x => envPoly n a b (W.degree x))
      = fun x => envA n a b + envB n a b * W.degree x
          + envLam n a b * W.degree x ^ (n + 2) := rfl
  have hcb : Integrable (fun x => envA n a b + envB n a b * W.degree x) unitμ := hc.add hb
  have hintP : Integrable (fun x => envPoly n a b (W.degree x)) unitμ := by
    rw [hfun]; exact hcb.add hl
  have hintE : Integrable (fun x => entIntegrand (W.degree x)) unitμ :=
    W.integrable_comp_degree continuous_entIntegrand
  have hmono : ∫ x, envPoly n a b (W.degree x) ∂unitμ
      ≤ ∫ x, entIntegrand (W.degree x) ∂unitμ := by
    refine integral_mono hintP hintE fun x => ?_
    exact envPoly_le ha0 ha1 hb0 hb1 hba hlev (W.degree_nonneg x) (W.degree_le_one x)
  refine le_trans (le_of_eq ?_) hmono
  rw [hfun, integral_add hcb hl, integral_add hc hb,
    integral_const_mul, integral_const_mul, W.integral_degree, integral_const]
  simp

/-- The same bound for `∫ J_r(d_W)`, using `J_r(t) = g(t) - ℓ(r)t - log(1-r)` on `[0,1]`. -/
theorem envelope_integral_Jp (W : Graphon) {n : ℕ} {a b r : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hba : b ≠ a) (hlev : phiFun n b = phiFun n a)
    (hr0 : 0 < r) (hr1 : r < 1) :
    envA n a b + envB n a b * W.edgeDensity
        + envLam n a b * (∫ x, W.degree x ^ (n + 2) ∂unitμ)
        - logOdds r * W.edgeDensity - Real.log (1 - r)
      ≤ ∫ x, Jp r (W.degree x) ∂unitμ := by
  have hlo : logOdds r = Real.log r - Real.log (1 - r) := by
    rw [logOdds, Real.log_div hr0.ne' (by linarith)]
  have hpt : ∀ x : ℝ, Jp r (W.degree x)
      = entIntegrand (W.degree x) - logOdds r * W.degree x - Real.log (1 - r) := by
    intro x
    rw [Jp_eq_entIntegrand hr0 hr1 (W.degree_nonneg x) (W.degree_le_one x), hlo]
    ring
  have hintE : Integrable (fun x => entIntegrand (W.degree x)) unitμ :=
    W.integrable_comp_degree continuous_entIntegrand
  have hval : ∫ x, Jp r (W.degree x) ∂unitμ
      = (∫ x, entIntegrand (W.degree x) ∂unitμ) - logOdds r * W.edgeDensity
        - Real.log (1 - r) := by
    rw [show (fun x => Jp r (W.degree x))
        = fun x => entIntegrand (W.degree x) - (logOdds r * W.degree x + Real.log (1 - r)) from
      funext fun x => by rw [hpt x]; ring]
    have h1 : Integrable (fun x => logOdds r * W.degree x) unitμ :=
      W.integrable_degree.const_mul _
    have h2 : Integrable (fun _ : ℝ => Real.log (1 - r)) unitμ := integrable_const _
    have h12 : Integrable (fun x => logOdds r * W.degree x + Real.log (1 - r)) unitμ := h1.add h2
    rw [integral_sub hintE h12, integral_add h1 h2,
      integral_const_mul, W.integral_degree, integral_const]
    simp
    ring
  rw [hval]
  have := envelope_integral W ha0 ha1 hb0 hb1 hba hlev
  linarith

end UpperTailPhaseBoundaries.Stars
