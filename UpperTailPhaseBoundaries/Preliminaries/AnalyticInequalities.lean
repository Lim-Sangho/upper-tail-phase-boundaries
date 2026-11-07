import UpperTailPhaseBoundaries.Preliminaries.PhaseBoundary
import UpperTailPhaseBoundaries.Preliminaries.Support.Moments
import UpperTailPhaseBoundaries.Preliminaries.Support.MutualInfo

/-!
# Three analytic inequalities (`sec:analytic-inequalities`)

* `finner` — the generalized Hölder inequality of Finner, `lem:finner`, **taken as an axiom**
  for products of copies of `([0,1], unitμ)`.  The axiom is declared in
  `Preliminaries/Support/Finner.lean`, because `lem:kappa-positive` in
  `Preliminaries/PhaseBoundary.lean` (imported here) already needs its consequence;
* `finner_max_degree_bound` — `eq:finner-regular-bound`, `t(H,U) ≤ M_{Δ(H)}(U)^{m/Δ(H)}`;
* `moment_log_convexity` — `lem:moment-log-convexity`;
* `condMutualInfo` and `mutual_information_identity` — `lem:mutual-information-identity`,
  with the conditional mutual information written as an explicit integral, and the bound
  `eq:degree-function-bound`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory Real

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **`eq:finner-regular-bound`.**  For a nonnegative kernel `U`,
`t(H,U) ≤ M_{Δ(H)}(U)^{m/Δ(H)}`. -/
theorem finner_max_degree_bound (H : SimpleGraph V) [DecidableRel H.Adj]
    (hΔ : 1 ≤ H.maxDegree) (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) :
    U.tDensity H ≤ U.moment H.maxDegree ^ ((H.edgeFinset.card : ℝ) / H.maxDegree) :=
  kernel_tDensity_le_moment_maxDegree H hΔ U hU

/-- **`lem:moment-log-convexity`.**  For a nonnegative kernel `U` and `0 ≤ a < b < c`,
`M_b(U) ≤ M_a(U)^{(c-b)/(c-a)} M_c(U)^{(b-a)/(c-a)}`. -/
theorem moment_log_convexity (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {a b c : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hbc : b < c) :
    U.moment b ≤ U.moment a ^ ((c - b) / (c - a)) * U.moment c ^ ((b - a) / (c - a)) :=
  kernel_moment_log_convexity U hU ha hab hbc

/-- In particular `M_c(U)^{1/c} ≥ M_b(U)^{1/b}` for `0 < b < c`. -/
theorem moment_rpow_mono (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {b c : ℝ} (hb : 0 < b)
    (hbc : b < c) :
    U.moment b ^ (1 / b) ≤ U.moment c ^ (1 / c) :=
  kernel_moment_rpow_mono U hU hb hbc

/-- The conditional mutual information `I(Z₁;Z₂ | ξ)` of `lem:mutual-information-identity`,
written as an explicit integral: with `P(1|x,y) = W(x,y)`, `P(1|x) = d_W(x)`, `P(1) = s = e(W)`,

`∑_{b ∈ {0,1}} ∫∫ P(b|x,y) log (P(b|x,y) P(b) / (P(b|x) P(b|y))) dx dy`,

with the convention `0 log(·) = 0`. -/
noncomputable def condMutualInfo (W : Graphon) : ℝ :=
  ∫ z, (W.toFun z.1 z.2 *
        Real.log (W.toFun z.1 z.2 * W.edgeDensity / (W.degree z.1 * W.degree z.2)) +
      (1 - W.toFun z.1 z.2) *
        Real.log ((1 - W.toFun z.1 z.2) * (1 - W.edgeDensity) /
          ((1 - W.degree z.1) * (1 - W.degree z.2)))) ∂gμ

/-- **`lem:mutual-information-identity`.**  For a graphon with `s = e(W) ∈ (0,1)` and
`r ∈ (0,1)`, `I_r(W) = 2∫J_r(d_W) - J_r(s) + I(Z₁;Z₂|ξ)` and `I(Z₁;Z₂|ξ) ≥ 0`. -/
theorem mutual_information_identity (W : Graphon) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs0 : 0 < W.edgeDensity) (hs1 : W.edgeDensity < 1) :
    W.Ip r = 2 * ∫ x, Jp r (W.degree x) ∂unitμ - Jp r W.edgeDensity + condMutualInfo W ∧
      0 ≤ condMutualInfo W := by
  have hc0 : 0 < W.compl.edgeDensity := by rw [W.compl_edgeDensity]; linarith
  obtain ⟨hK1, hv1⟩ := W.integral_klTerm hs0
  obtain ⟨hK2, hv2⟩ := W.compl.integral_klTerm hc0
  -- the integrand splits into the two `klTerm`s
  have hsplit : condMutualInfo W = ∫ z, W.klTerm z ∂gμ + ∫ z, W.compl.klTerm z ∂gμ := by
    rw [← integral_add hK1 hK2]
    unfold condMutualInfo
    congr 1
    funext z
    simp only [Graphon.klTerm, Graphon.compl_apply, W.compl_edgeDensity, W.compl_degree]
  refine ⟨?_, hsplit ▸ add_nonneg (W.integral_klTerm_nonneg hs0)
    (W.compl.integral_klTerm_nonneg hc0)⟩
  simp only [W.compl_edgeDensity, W.compl_degree, Graphon.compl_apply] at hv2
  -- `I_r(W)`, `∫ J_r(d_W)` and `J_r(e(W))` in entropy form
  have hIr := integral_Jp_comp (μ := gμ) (f := fun z : ℝ × ℝ => W.toFun z.1 z.2)
    W.measurable_uncurry (fun z => W.mem_Icc z.1 z.2) hr0 hr1
  have hJd := integral_Jp_comp (μ := unitμ) W.measurable_degree W.degree_mem_Icc hr0 hr1
  have hJs := Jp_eq_entIntegrand hr0 hr1 hs0.le hs1.le
  rw [W.integral_degree] at hJd
  change W.Ip r = _ at hIr
  change _ = _ - W.edgeDensity * _ - (1 - W.edgeDensity) * _ at hIr
  rw [hsplit, hv1, hv2, hIr, hJd, hJs, entIntegrand]
  ring

/-- **`eq:degree-function-bound`.**  `I_r(W) ≥ 2∫J_r(d_W) - J_r(e(W))` for every graphon. -/
theorem degree_function_bound (W : Graphon) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    2 * ∫ x, Jp r (W.degree x) ∂unitμ - Jp r W.edgeDensity ≤ W.Ip r := by
  -- an a.e. constant graphon attains equality
  have hconst : ∀ c : ℝ, (∀ᵐ z ∂gμ, W.toFun z.1 z.2 = c) →
      2 * ∫ x, Jp r (W.degree x) ∂unitμ - Jp r W.edgeDensity ≤ W.Ip r := by
    intro c hc
    have he : W.edgeDensity = c := edgeDensity_ae_const W hc
    have hd : ∫ x, Jp r (W.degree x) ∂unitμ = Jp r c := by
      rw [integral_congr_ae ((W.ae_degree_eq_of_ae_eq hc).mono fun x hx => by rw [hx])]
      simp
    have hI : W.Ip r = Jp r c := by
      rw [Graphon.Ip, integral_congr_ae (hc.mono fun z hz => by rw [hz])]
      simp
    rw [he, hd, hI]
    linarith
  rcases (edgeDensity_nonneg W).lt_or_eq with hs0 | hs0
  · rcases (edgeDensity_le_one W).lt_or_eq with hs1 | hs1
    · obtain ⟨h1, h2⟩ := mutual_information_identity W hr0 hr1 hs0 hs1
      linarith
    · -- `e(W) = 1`: `1 - W = 0` almost everywhere
      refine hconst 1 ?_
      have h0 : ∫ z, W.compl.toFun z.1 z.2 ∂gμ = 0 := by
        change W.compl.edgeDensity = 0
        rw [W.compl_edgeDensity, hs1, sub_self]
      have hae := (integral_eq_zero_iff_of_nonneg
        (fun z : ℝ × ℝ => W.compl.nonneg' z.1 z.2) W.compl.integrable_self).mp h0
      filter_upwards [hae] with z hz
      simp only [Graphon.compl_apply, Pi.zero_apply] at hz
      linarith
  · -- `e(W) = 0`: `W = 0` almost everywhere
    refine hconst 0 ?_
    have h0 : ∫ z, W.toFun z.1 z.2 ∂gμ = 0 := hs0.symm
    exact (integral_eq_zero_iff_of_nonneg (fun z : ℝ × ℝ => W.nonneg' z.1 z.2)
      W.integrable_self).mp h0

end UpperTailPhaseBoundaries
