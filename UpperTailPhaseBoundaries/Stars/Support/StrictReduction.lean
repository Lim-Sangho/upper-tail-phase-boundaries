import UpperTailPhaseBoundaries.Stars.Support.CondMI
import UpperTailPhaseBoundaries.Stars.Support.Envelope
import UpperTailPhaseBoundaries.Stars.Support.MomentPoly

/-!
# Reduction of `prop:star-strict` to one variable (`app:stars-reduction`)

Let `k = n + 2` and `r ∈ (0,1)`.  By `lem:star-active` it suffices to prove `eq:star-strict` for
graphons `W` with `s := e(W) < r` and `t(K_{1,k},W) = ∫ d_W^k = r^k`.  For such a `W` the three
ingredients of `app:stars-reduction` combine into a single lower bound for `I_r(W)`:

* `lem:mutual-information-identity`: `I_r(W) = 2∫J_r(d_W) - J_r(s) + I(Z₁;Z₂|ξ)`;
* `eq:star-envelope-bound`: `∫J_r(d_W) ≥ 𝖠 + 𝖡s + Λr^k - ℓ(r)s - log(1-r)` for every touching
  pair `(a,b)`;
* `lem:mutual-information-variance` together with `lem:star-variance`:
  `I(Z₁;Z₂|ξ) ≥ 8(s-α)²(1-s)/(9s)`, where `α = α_k(s)` solves `eq:alpha-definition`.

The main result `active_of_key` packages this: once one knows, for every `s ∈ (r^k,r)`, a touching
pair for which the resulting affine lower bound already beats `κ_k(r-s)`, `eq:star-strict` follows.
The endpoint `s = r^k` of the paper's range never occurs for a graphon with `0 < e(W) < 1`
(`moment_lt_edgeDensity`): it would force `d_W ∈ {0,1}` almost everywhere, which is incompatible
with the symmetry of `W`.
-/

namespace UpperTailPhaseBoundaries.Stars

open MeasureTheory

/-! ### `λ_{k,r}` in terms of the partner -/

/-- **`eq:star-lambda`** written in terms of `r` and its partner `q = q_{k,r}`, with `k = n + 2`:
`λ = log(q/r)/(q^{k-1} - r^{k-1})`, and `λ = 1/((k-1)r^{k-1})` in the degenerate case `q = r`
(which happens exactly at `r = r_k`). -/
noncomputable def lamOf (n : ℕ) (r q : ℝ) : ℝ :=
  if q = r then 1 / (((n : ℝ) + 1) * r ^ (n + 1))
  else Real.log (q / r) / (q ^ (n + 1) - r ^ (n + 1))

/-- For a genuine partner, `lamOf` is the coefficient `Λ_{r,q}` of `eq:star-support-polynomial`. -/
theorem lamOf_of_ne {n : ℕ} {r q : ℝ} (h : q ≠ r) : lamOf n r q = envLam n r q := by
  rw [lamOf, if_neg h, envLam]

/-! ### The coefficients of a touching pair do not depend on the order of the pair -/

/-- `Λ_{a,b} = Λ_{b,a}`. -/
theorem envLam_comm (n : ℕ) (a b : ℝ) : envLam n a b = envLam n b a := by
  unfold envLam
  rcases eq_or_ne a 0 with ha | ha
  · subst ha; simp
  rcases eq_or_ne b 0 with hb | hb
  · subst hb; simp
  rw [show b / a = (a / b)⁻¹ by rw [inv_div], Real.log_inv, ← neg_sub (a ^ (n + 1)),
    neg_div_neg_eq]

/-- At a touching pair, `𝖡_{a,b} = ℓ(b) - kΛ_{a,b}b^{k-1}` as well: the linear coefficient of the
support polynomial may be computed from either contact point. -/
theorem envB_swap {n : ℕ} {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    (hba : b ≠ a) (hlev : phiFun n b = phiFun n a) :
    envB n a b = logOdds b - ((n : ℝ) + 2) * envLam n a b * b ^ (n + 1) := by
  have hpow : b ^ (n + 1) - a ^ (n + 1) ≠ 0 := by
    intro h
    exact hba ((pow_left_inj₀ hb0.le ha0.le (by omega)).mp (sub_eq_zero.mp h))
  have hL : envLam n a b * (b ^ (n + 1) - a ^ (n + 1)) = Real.log b - Real.log a := by
    unfold envLam
    rw [div_mul_cancel₀ _ hpow, Real.log_div hb0.ne' ha0.ne']
  have hlog : ((n : ℝ) + 1) * Real.log b + Real.log (1 - b)
      = ((n : ℝ) + 1) * Real.log a + Real.log (1 - a) := by
    have h := congrArg Real.log hlev
    unfold phiFun at h
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by positivity) (by linarith),
      Real.log_pow, Real.log_pow] at h
    push_cast at h
    linarith
  have hoa : logOdds a = Real.log a - Real.log (1 - a) := by
    rw [logOdds, Real.log_div ha0.ne' (by linarith)]
  have hob : logOdds b = Real.log b - Real.log (1 - b) := by
    rw [logOdds, Real.log_div hb0.ne' (by linarith)]
  rw [envB, hoa, hob]
  linear_combination ((n : ℝ) + 2) * hL + hlog

/-- The linear coefficient at a contact point `r ∈ {a, b}`. -/
theorem envB_eq_of_mem {n : ℕ} {a b r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hba : b ≠ a) (hlev : phiFun n b = phiFun n a) (hr : r = a ∨ r = b) :
    envB n a b = logOdds r - ((n : ℝ) + 2) * envLam n a b * r ^ (n + 1) := by
  rcases hr with rfl | rfl
  · rfl
  · exact envB_swap ha0 ha1 hb0 hb1 hba hlev

/-- If `r` is one element of a touching pair and `q` is a partner of `r` in the sense of
`eq:star-partner`, then `λ_{k,r}` (written `lamOf`) is the coefficient `Λ` of the pair. -/
theorem lamOf_eq_envLam {n : ℕ} {a b r q : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hba : b ≠ a) (hlev : phiFun n b = phiFun n a) (hr : r = a ∨ r = b)
    (hq : q ∈ Set.Ioo (0:ℝ) 1) (hqr : q ≠ r → phiFun n q = phiFun n r)
    (hqρ : q = r → r = rho n) :
    lamOf n r q = envLam n a b := by
  -- the other element `p` of the pair
  obtain ⟨p, hp, hpr, hplev, hLam⟩ : ∃ p : ℝ, p ∈ Set.Ioo (0:ℝ) 1 ∧ p ≠ r ∧
      phiFun n p = phiFun n r ∧ envLam n r p = envLam n a b := by
    rcases hr with rfl | rfl
    · exact ⟨b, ⟨hb0, hb1⟩, hba, hlev, rfl⟩
    · exact ⟨a, ⟨ha0, ha1⟩, hba.symm, hlev.symm, envLam_comm n _ _⟩
  have hrmem : r ∈ Set.Ioo (0:ℝ) 1 := by rcases hr with rfl | rfl <;> constructor <;> assumption
  have hrρ : r ≠ rho n := by
    intro h
    have := phiFun_lt_rho (n := n) hp.1.le hp.2.le (h ▸ hpr)
    rw [← h, hplev] at this
    exact lt_irrefl _ this
  have hqne : q ≠ r := fun h => hrρ (hqρ h)
  obtain ⟨p', -, huniq⟩ := exists_unique_partner hrmem.1 hrmem.2 hrρ
  have hqp : q = p := (huniq q ⟨hq, hqne, hqr hqne⟩).trans (huniq p ⟨hp, hpr, hplev⟩).symm
  rw [lamOf_of_ne hqne, hqp, hLam]

/-! ### Elementary moment facts -/

/-- Every degree moment of order at least one is at most the edge density, because `0 ≤ d_W ≤ 1`. -/
theorem moment_le_edgeDensity (W : Graphon) {d : ℕ} (hd : 1 ≤ d) :
    (∫ x, W.degree x ^ d ∂unitμ) ≤ W.edgeDensity := by
  rw [← W.integral_degree]
  refine integral_mono (integrable_degree_pow W d) W.integrable_degree fun x => ?_
  have h0 := W.degree_nonneg x
  have h1 := W.degree_le_one x
  calc W.degree x ^ d ≤ W.degree x ^ 1 := pow_le_pow_of_le_one h0 h1 hd
    _ = W.degree x := pow_one _

/-- **`eq:alpha-definition` for `k = 3`.**  For `r³ ≤ s ≤ r < 1` there is `α ∈ [0,s]` with
`α + α² = (s - r³)/(1 - s)`. -/
theorem exists_alpha_three {r s : ℝ} (hs0 : 0 ≤ s) (hle : r ^ 3 ≤ s) (hsr : s ≤ r) :
    ∃ α, 0 ≤ α ∧ α ≤ s ∧ (α + α ^ 2) * (1 - s) = s - r ^ 3 := by
  have hcont : ContinuousOn (fun α : ℝ => (α + α ^ 2) * (1 - s)) (Set.Icc 0 s) := by fun_prop
  have hcube : s ^ 3 ≤ r ^ 3 := by
    have h := pow_le_pow_left₀ hs0 hsr 3
    simpa using h
  have hmem : s - r ^ 3 ∈
      Set.Icc ((0 + (0:ℝ) ^ 2) * (1 - s)) ((s + s ^ 2) * (1 - s)) := by
    constructor
    · simpa using by linarith
    · have : (s + s ^ 2) * (1 - s) = s - s ^ 3 := by ring
      rw [this]; linarith
  obtain ⟨α, hα, hval⟩ := intermediate_value_Icc hs0 hcont hmem
  exact ⟨α, hα.1, hα.2, hval⟩

/-- **`eq:alpha-definition` for `k = 4`.**  For `r⁴ ≤ s ≤ r < 1` there is `α ∈ [0,s]` with
`α + α² + α³ = (s - r⁴)/(1 - s)`. -/
theorem exists_alpha_four {r s : ℝ} (hs0 : 0 ≤ s) (hle : r ^ 4 ≤ s) (hsr : s ≤ r) :
    ∃ α, 0 ≤ α ∧ α ≤ s ∧ (α + α ^ 2 + α ^ 3) * (1 - s) = s - r ^ 4 := by
  have hcont : ContinuousOn (fun α : ℝ => (α + α ^ 2 + α ^ 3) * (1 - s)) (Set.Icc 0 s) := by
    fun_prop
  have hquart : s ^ 4 ≤ r ^ 4 := by
    have h := pow_le_pow_left₀ hs0 hsr 4
    simpa using h
  have hmem : s - r ^ 4 ∈
      Set.Icc ((0 + (0:ℝ) ^ 2 + (0:ℝ) ^ 3) * (1 - s)) ((s + s ^ 2 + s ^ 3) * (1 - s)) := by
    constructor
    · simpa using by linarith
    · have : (s + s ^ 2 + s ^ 3) * (1 - s) = s - s ^ 4 := by ring
      rw [this]; linarith
  obtain ⟨α, hα, hval⟩ := intermediate_value_Icc hs0 hcont hmem
  exact ⟨α, hα.1, hα.2, hval⟩

/-- `e(W)(1-e(W)) ≤ 2(e(W) - ∫d_W²)`.  Pointwise,
`d(x)(1-d(y)) ≤ W(x,y)(1-d(y)) + (1-W(x,y))d(x)`, and both terms on the right integrate to
`∫d_W(1-d_W)` by the symmetry of `W`. -/
theorem edgeDensity_mul_one_sub_le (W : Graphon) :
    W.edgeDensity * (1 - W.edgeDensity) ≤ 2 * (W.edgeDensity - ∫ x, W.degree x ^ 2 ∂unitμ) := by
  have hg : Measurable (fun t : ℝ => 1 - t) := by fun_prop
  have hC : ∀ t ∈ Set.Icc (0:ℝ) 1, |t * (1 - t)| ≤ 1 := by
    intro t ht
    rw [abs_le]
    constructor <;> nlinarith [ht.1, ht.2]
  obtain ⟨hi1, hv1⟩ := W.integral_mul_comp_degree_snd hg 1 hC
  obtain ⟨hi2, hv2⟩ := W.compl.integral_mul_comp_degree_fst hg 1 hC
  simp only [Graphon.compl_apply, Graphon.compl_degree] at hi2 hv2
  have hi3 : Integrable (fun z : ℝ × ℝ => W.degree z.1 * (1 - W.degree z.2)) gμ := by
    rw [gμ]
    exact W.integrable_degree.mul_prod ((integrable_const 1).sub W.integrable_degree)
  have hprod : ∫ z, W.degree z.1 * (1 - W.degree z.2) ∂gμ
      = W.edgeDensity * (1 - W.edgeDensity) := by
    rw [gμ, integral_prod_mul (μ := unitμ) (ν := unitμ) W.degree (fun y => 1 - W.degree y),
      W.integral_degree,
      integral_sub (integrable_const 1) W.integrable_degree, W.integral_degree, integral_const]
    simp
  have hpt : ∀ z : ℝ × ℝ, W.degree z.1 * (1 - W.degree z.2)
      ≤ W.toFun z.1 z.2 * (1 - W.degree z.2)
        + (1 - W.toFun z.1 z.2) * (1 - (1 - W.degree z.1)) := by
    intro z
    have hw := W.mem_Icc z.1 z.2
    have hd1 := W.degree_mem_Icc z.1
    have hd2 := W.degree_mem_Icc z.2
    nlinarith [mul_nonneg hd1.1 hd2.1, mul_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hd1.2),
      mul_nonneg (sub_nonneg.mpr hd1.2) (sub_nonneg.mpr hd2.2),
      mul_nonneg hw.1 (mul_nonneg (sub_nonneg.mpr hd1.2) (sub_nonneg.mpr hd2.2)),
      mul_nonneg (sub_nonneg.mpr hw.2) (mul_nonneg hd1.1 hd2.1)]
  have hmono : ∫ z, W.degree z.1 * (1 - W.degree z.2) ∂gμ
      ≤ ∫ z, (W.toFun z.1 z.2 * (1 - W.degree z.2)
        + (1 - W.toFun z.1 z.2) * (1 - (1 - W.degree z.1))) ∂gμ :=
    integral_mono hi3 (hi1.add hi2) hpt
  rw [integral_add hi1 hi2, hv1, hv2, hprod] at hmono
  have hsq : ∫ x, W.degree x * (1 - W.degree x) ∂unitμ
      = W.edgeDensity - ∫ x, W.degree x ^ 2 ∂unitμ := by
    rw [← W.integral_degree, ← integral_sub W.integrable_degree (integrable_degree_sq W)]
    congr 1
    funext x
    ring
  have hsq' : ∫ x, (1 - W.degree x) * (1 - (1 - W.degree x)) ∂unitμ
      = ∫ x, W.degree x * (1 - W.degree x) ∂unitμ := by
    congr 1
    funext x
    ring
  rw [hsq', hsq] at hmono
  linarith

/-- For a graphon with `0 < e(W) < 1`, every degree moment of order at least two is strictly
smaller than `e(W)`. -/
theorem moment_lt_edgeDensity (W : Graphon) {n : ℕ} (hs0 : 0 < W.edgeDensity)
    (hs1 : W.edgeDensity < 1) : (∫ x, W.degree x ^ (n + 2) ∂unitμ) < W.edgeDensity := by
  have hle : (∫ x, W.degree x ^ (n + 2) ∂unitμ) ≤ ∫ x, W.degree x ^ 2 ∂unitμ := by
    refine integral_mono (integrable_degree_pow W (n + 2)) (integrable_degree_sq W) fun x => ?_
    exact pow_le_pow_of_le_one (W.degree_nonneg x) (W.degree_le_one x) (by omega)
  have hvar := edgeDensity_mul_one_sub_le W
  have hpos : 0 < W.edgeDensity * (1 - W.edgeDensity) := mul_pos hs0 (by linarith)
  linarith

/-! ### The lower bound for `I_r(W)` -/

/-- **`eq:star-reduction`.**  For a graphon `W` with `k`-th degree moment `r^k`, every touching
pair `(a,b)` and every `α ∈ [0, e(W)]` obeying the variance bound of `lem:star-variance` give a
lower bound for `I_r(W)` that depends on `W` only through `e(W)`. -/
theorem Ip_lower_bound (W : Graphon) {n : ℕ} {a b r α : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hb0 : 0 < b) (hb1 : b < 1) (hba : b ≠ a) (hlev : phiFun n b = phiFun n a)
    (hr0 : 0 < r) (hr1 : r < 1) (hs0 : 0 < W.edgeDensity) (hs1 : W.edgeDensity < 1)
    (hmom : (∫ x, W.degree x ^ (n + 2) ∂unitμ) = r ^ (n + 2)) (hαs : α ≤ W.edgeDensity)
    (hvar : (W.edgeDensity - α) * (1 - W.edgeDensity)
      ≤ (∫ x, W.degree x ^ 2 ∂unitμ) - W.edgeDensity ^ 2) :
    2 * (envA n a b + envB n a b * W.edgeDensity + envLam n a b * r ^ (n + 2)
          - logOdds r * W.edgeDensity - Real.log (1 - r))
        - Jp r W.edgeDensity
        + 8 * (W.edgeDensity - α) ^ 2 * (1 - W.edgeDensity) / (9 * W.edgeDensity)
      ≤ W.Ip r := by
  obtain ⟨hid, -⟩ := mutual_information_identity W hr0 hr1 hs0 hs1
  have henv := envelope_integral_Jp W ha0 ha1 hb0 hb1 hba hlev hr0 hr1
  rw [hmom] at henv
  have hmi := condMutualInfo_ge_variance W hs0 hs1
  obtain ⟨s, hsdef⟩ : ∃ s : ℝ, s = W.edgeDensity := ⟨_, rfl⟩
  rw [← hsdef] at hs0 hs1 hαs hvar hid henv hmi ⊢
  obtain ⟨V, hVdef⟩ : ∃ V : ℝ, V = (∫ x, W.degree x ^ 2 ∂unitμ) - s ^ 2 := ⟨_, rfl⟩
  rw [← hVdef] at hvar hmi
  have h1s : (0:ℝ) < 1 - s := by linarith
  -- the variance contribution
  have hnn : 0 ≤ (s - α) * (1 - s) := mul_nonneg (by linarith) h1s.le
  have hsq : ((s - α) * (1 - s)) ^ 2 ≤ V ^ 2 := by nlinarith [hvar, hnn]
  have hden : (0:ℝ) < 9 * s * (1 - s) := by positivity
  have hrw : 8 * (s - α) ^ 2 * (1 - s) / (9 * s)
      = 8 * ((s - α) * (1 - s)) ^ 2 / (9 * s * (1 - s)) := by
    field_simp
  have hVbd : 8 * (s - α) ^ 2 * (1 - s) / (9 * s) ≤ 8 * V ^ 2 / (9 * s * (1 - s)) := by
    rw [hrw]
    gcongr
  rw [hid]
  linarith [hVbd, hmi, henv]

/-! ### The packaged reduction -/

/-- **`app:stars-reduction`.**  Suppose that for every `s ∈ (r^k, r)` and every `α ∈ [0,s]`
satisfying the moment relation `rel` there is a touching pair `(a,b)` whose envelope bound
`eq:star-envelope-bound`, combined with the variance term, already beats `κ(r-s)`.  Then
`eq:star-strict` holds for every graphon with `k`-th degree moment `r^k` and `e(W) < r`. -/
theorem active_of_key {n : ℕ} {r κ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (rel : ℝ → ℝ → Prop)
    (hex : ∀ s : ℝ, 0 ≤ s → s ≤ r → r ^ (n + 2) ≤ s → ∃ α, 0 ≤ α ∧ α ≤ s ∧ rel α s)
    (hvar : ∀ (W : Graphon) (α : ℝ), 0 ≤ α → rel α W.edgeDensity →
      (∫ x, W.degree x ^ (n + 2) ∂unitμ) = r ^ (n + 2) →
      (W.edgeDensity - α) * (1 - W.edgeDensity)
        ≤ (∫ x, W.degree x ^ 2 ∂unitμ) - W.edgeDensity ^ 2)
    (key : ∀ s α : ℝ, r ^ (n + 2) < s → s < r → 0 ≤ α → α ≤ s → rel α s →
      ∃ a b : ℝ, 0 < a ∧ a < 1 ∧ 0 < b ∧ b < 1 ∧ b ≠ a ∧ phiFun n b = phiFun n a ∧
        κ * (r - s) < 2 * (envA n a b + envB n a b * s + envLam n a b * r ^ (n + 2)
              - logOdds r * s - Real.log (1 - r))
            - Jp r s + 8 * (s - α) ^ 2 * (1 - s) / (9 * s)) :
    ∀ W : Graphon, W.edgeDensity < r → (∫ x, W.degree x ^ (n + 2) ∂unitμ) = r ^ (n + 2) →
      κ * (r - W.edgeDensity) < W.Ip r := by
  intro W hsr hmom
  have hrk : r ^ (n + 2) ≤ W.edgeDensity := by
    rw [← hmom]; exact moment_le_edgeDensity W (by omega)
  have hs0 : 0 < W.edgeDensity := lt_of_lt_of_le (by positivity) hrk
  have hs1 : W.edgeDensity < 1 := hsr.trans hr1
  have hrk' : r ^ (n + 2) < W.edgeDensity := by
    rw [← hmom]; exact moment_lt_edgeDensity W hs0 hs1
  obtain ⟨α, hα0, hαs, hrel⟩ := hex _ hs0.le hsr.le hrk
  obtain ⟨a, b, ha0, ha1, hb0, hb1, hba, hlev, hkey⟩ := key _ _ hrk' hsr hα0 hαs hrel
  have hlow := Ip_lower_bound W ha0 ha1 hb0 hb1 hba hlev hr0 hr1 hs0 hs1 hmom hαs
    (hvar W α hα0 hrel hmom)
  linarith

end UpperTailPhaseBoundaries.Stars
