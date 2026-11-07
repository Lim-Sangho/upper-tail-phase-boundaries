import UpperTailPhaseBoundaries.Stars.Support.Strict3
import UpperTailPhaseBoundaries.Stars.Support.Strict4
import UpperTailPhaseBoundaries.Stars.Support.PsiBridge
import UpperTailPhaseBoundaries.Stars.Support.PolyDeriv
import UpperTailPhaseBoundaries.Stars.Support.MomentPoly
import UpperTailPhaseBoundaries.Stars.Support.Envelope
import UpperTailPhaseBoundaries.Stars.Support.Curvature3
import UpperTailPhaseBoundaries.Stars.Support.CondMI
import UpperTailPhaseBoundaries.Stars.Support.DegreeVariance
import UpperTailPhaseBoundaries.Stars.Support.Active
import UpperTailPhaseBoundaries.Stars.Support.CrossKernel
import UpperTailPhaseBoundaries.Stars.Support.PolyBound
import UpperTailPhaseBoundaries.Stars.Support.StarGraph
import UpperTailPhaseBoundaries.Stars.Support.Variance

/-!
# Stars (`sec:stars`)

`K_{1,k}` is `starGraph k = completeBipartiteGraph (Fin 1) (Fin k)`, whose center has degree
`k` and whose leaves have degree one.

* `rk k = (k-1)/k`;
* `starPartner k r` — `q_{k,r}`, `eq:star-partner`;
* `starLambda k r` — `λ_{k,r}`, `eq:star-lambda`;
* `thm:stars` and the lemmas `lem:star-polynomial-bound`, `prop:star-local`,
  `prop:stars-fail-degree-moment`, `prop:star-strict`, `lem:star-active` and
  `lem:mutual-information-variance`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory
open scoped ENNReal

/-- The star `K_{1,k}`. -/
abbrev starGraph (k : ℕ) : SimpleGraph (Fin 1 ⊕ Fin k) := completeBipartiteGraph (Fin 1) (Fin k)

/-- `r_k = (k-1)/k`. -/
noncomputable def rk (k : ℕ) : ℝ := (k - 1) / k

/-- **`q_{k,r}`, `eq:star-partner`.**  For `r ≠ r_k`, the unique `q ∈ (0,1) ∖ {r}` with
`q^{k-1}(1-q) = r^{k-1}(1-r)`; `q_{k,r_k} = r_k`. -/
noncomputable def starPartner (k : ℕ) (r : ℝ) : ℝ := by
  classical
  exact if h : ∃ q : ℝ, q ∈ Set.Ioo (0:ℝ) 1 ∧ q ≠ r ∧ q ^ (k - 1) * (1 - q) = r ^ (k - 1) * (1 - r)
    then h.choose else rk k

/-- **`λ_{k,r}`, `eq:star-lambda`.** -/
noncomputable def starLambda (k : ℕ) (r : ℝ) : ℝ :=
  if r = rk k then 1 / ((k - 1) * rk k ^ (k - 1))
  else Real.log (starPartner k r / r) / (starPartner k r ^ (k - 1) - r ^ (k - 1))

namespace Stars

/-! ### Bridging the definitions of `sec:stars` with the support files -/

/-- `r_k = ρ_n` for `k = n + 2`. -/
theorem rk_eq_rho (n : ℕ) : rk (n + 2) = rho n := by
  unfold rk rho
  push_cast
  ring_nf

/-- For `r ≠ r_k`, `q_{k,r}` is a genuine partner of `r`. -/
theorem starPartner_spec {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hrρ : r ≠ rho n) :
    starPartner (n + 2) r ∈ Set.Ioo (0:ℝ) 1 ∧ starPartner (n + 2) r ≠ r ∧
      phiFun n (starPartner (n + 2) r) = phiFun n r := by
  obtain ⟨q, hq, -⟩ := exists_unique_partner hr0 hr1 hrρ
  have hex : ∃ q : ℝ, q ∈ Set.Ioo (0:ℝ) 1 ∧ q ≠ r ∧
      q ^ (n + 2 - 1) * (1 - q) = r ^ (n + 2 - 1) * (1 - r) := ⟨q, hq.1, hq.2.1, hq.2.2⟩
  unfold starPartner
  rw [dif_pos hex]
  exact hex.choose_spec

/-- `q_{k,r_k} = r_k`. -/
theorem starPartner_of_rho {n : ℕ} {r : ℝ} (hrρ : r = rho n) : starPartner (n + 2) r = r := by
  have hnex : ¬ ∃ q : ℝ, q ∈ Set.Ioo (0:ℝ) 1 ∧ q ≠ r ∧
      q ^ (n + 2 - 1) * (1 - q) = r ^ (n + 2 - 1) * (1 - r) := by
    rintro ⟨q, hq, hqr, hval⟩
    have hlev : phiFun n q = phiFun n r := hval
    rw [hrρ] at hlev
    refine hqr ?_
    rw [hrρ]
    by_contra hne
    exact absurd hlev (phiFun_lt_rho hq.1.le hq.2.le hne).ne
  unfold starPartner
  rw [dif_neg hnex, rk_eq_rho, hrρ]

/-- `λ_{k,r}` for `r ≠ r_k`. -/
theorem starLambda_ne {n : ℕ} {r : ℝ} (h : r ≠ rk (n + 2)) :
    starLambda (n + 2) r
      = Real.log (starPartner (n + 2) r / r)
        / (starPartner (n + 2) r ^ (n + 1) - r ^ (n + 1)) := by
  unfold starLambda
  rw [if_neg h]
  norm_num

/-- `λ_{k,r_k} = 1/((k-1) r_k^{k-1})`. -/
theorem starLambda_rho {n : ℕ} {r : ℝ} (h : r = rk (n + 2)) :
    starLambda (n + 2) r = 1 / (((n : ℝ) + 1) * r ^ (n + 1)) := by
  unfold starLambda
  rw [if_pos h]
  have e1 : ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 := by push_cast; ring
  rw [e1, ← h]
  norm_num

end Stars

/-- **`lem:star-polynomial-bound`.**  `J_r(x) ≥ λ_{k,r} C_k(x,r)` on `[0,1]`; for `r ≠ r_k`
equality holds exactly at `x ∈ {r, q_{k,r}}`, and for `r = r_k` only at `x = r`. -/
theorem star_polynomial_bound {k : ℕ} (hk : 2 ≤ k) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∀ x ∈ Set.Icc (0:ℝ) 1, starLambda k r * tangentRemainder k x r ≤ Jp r x) ∧
      (r ≠ rk k → ∀ x ∈ Set.Icc (0:ℝ) 1,
        (Jp r x = starLambda k r * tangentRemainder k x r ↔ x = r ∨ x = starPartner k r)) ∧
      (r = rk k → ∀ x ∈ Set.Icc (0:ℝ) 1,
        (Jp r x = starLambda k r * tangentRemainder k x r ↔ x = r)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  by_cases hrρ : r = rk (n + 2)
  · have hρ : r = Stars.rho n := by rw [hrρ, Stars.rk_eq_rho]
    have hmain := Stars.poly_bound_rho hρ
    rw [Stars.starLambda_rho hrρ]
    refine ⟨fun x hx => (Stars.Zfun_nonneg_iff _ _ _ _).mp (hmain x hx).1,
      fun hne => absurd hrρ hne, fun _ x hx => ?_⟩
    rw [← Stars.Zfun_eq_zero_iff]
    exact (hmain x hx).2
  · have hρne : r ≠ Stars.rho n := by rwa [Stars.rk_eq_rho] at hrρ
    obtain ⟨hqmem, hqr, hqlev⟩ := Stars.starPartner_spec hr0 hr1 hρne
    have hmain := Stars.poly_bound_partner hr0 hr1 hqmem.1 hqmem.2 hqr hqlev
    rw [Stars.starLambda_ne hrρ]
    refine ⟨fun x hx => (Stars.Zfun_nonneg_iff _ _ _ _).mp (hmain x hx).1, fun _ x hx => ?_,
      fun h => absurd h hrρ⟩
    rw [← Stars.Zfun_eq_zero_iff]
    exact (hmain x hx).2

/-- **`prop:star-local`**, `eq:star-kstar`.  `κ*_{K_{1,k}}(r) = 2kr^{k-1}λ_{k,r}`, attained
exactly at `u = q_{k,r}` for `r ≠ r_k`; `κ*_{K_{1,k}}(r_k) = 2k/(k-1)`. -/
theorem star_local {k : ℕ} (hk : 2 ≤ k) [DecidableRel (starGraph k).Adj] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    kappaStar (starGraph k) r = 2 * k * r ^ (k - 1) * starLambda k r ∧
      (r = rk k → kappaStar (starGraph k) r = 2 * k / (k - 1)) ∧
      (r ≠ rk k → ∀ u ∈ Set.Icc (0:ℝ) 1 \ {r},
        (2 * Jp r u / DHr (starGraph k) r u = kappaStar (starGraph k) r ↔ u = starPartner k r)) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = 2 * ((n : ℝ) + 2) * r ^ (n + 1) := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hβdef]; positivity
  have hC : ∀ u ∈ Set.Icc (0:ℝ) 1 \ {r}, 0 < tangentRemainder (n + 2) u r := by
    rintro u ⟨hu, hne⟩
    exact tangentRemainder_pos (by omega) hu.1 hr0 (by simpa using hne)
  -- the set defining `κ*` in terms of `C_k`
  have himg : (fun u => 2 * Jp r u / DHr (starGraph (n + 2)) r u) '' (Set.Icc (0:ℝ) 1 \ {r})
      = (fun u => β * (Jp r u / tangentRemainder (n + 2) u r)) '' (Set.Icc (0:ℝ) 1 \ {r}) := by
    refine Set.image_congr fun u hu => ?_
    have h1 := (hC u hu).ne'
    rw [Stars.DHr_star (by omega) hr0, hβdef]
    have h2 : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; try ring
    have h3 : (n + 2 - 1) = n + 1 := by omega
    rw [h2, h3]
    have h4 : ((n : ℝ) + 2) * r ^ (n + 1) ≠ 0 := by positivity
    field_simp
  have hset : kappaStar (starGraph (n + 2)) r
      = sInf ((fun u => β * (Jp r u / tangentRemainder (n + 2) u r)) ''
          (Set.Icc (0:ℝ) 1 \ {r})) := by
    unfold kappaStar; rw [himg]
  -- `β λ` is a lower bound
  have hlb : β * starLambda (n + 2) r ∈
      lowerBounds ((fun u => β * (Jp r u / tangentRemainder (n + 2) u r)) ''
        (Set.Icc (0:ℝ) 1 \ {r})) := by
    rintro _ ⟨u, hu, rfl⟩
    have hCpos := hC u hu
    have hpb := (star_polynomial_bound (k := n + 2) (by omega) hr0 hr1).1 u hu.1
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hCpos).mpr (by linarith)) hβ.le
  have hne : ((fun u => β * (Jp r u / tangentRemainder (n + 2) u r)) ''
      (Set.Icc (0:ℝ) 1 \ {r})).Nonempty :=
    ⟨_, 0, ⟨⟨le_rfl, zero_le_one⟩, fun h => hr0.ne (Set.mem_singleton_iff.mp h)⟩, rfl⟩
  -- the infimum is `β λ` in both cases
  have hinf : kappaStar (starGraph (n + 2)) r = β * starLambda (n + 2) r := by
    by_cases hrρ : r = rk (n + 2)
    · -- `r = r_k`: the infimum is not attained
      have hρ : r = Stars.rho n := by rw [hrρ, Stars.rk_eq_rho]
      have hlamval := Stars.starLambda_rho hrρ
      have hglb : IsGLB ((fun u => β * (Jp r u / tangentRemainder (n + 2) u r)) ''
          (Set.Icc (0:ℝ) 1 \ {r})) (β * starLambda (n + 2) r) := by
        refine ⟨hlb, fun b hb => ?_⟩
        by_contra hcon
        push Not at hcon
        have hkey : 1 < (b / β) * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * Stars.phiFun n r := by
          have h1 : starLambda (n + 2) r < b / β := by
            rw [lt_div_iff₀ hβ]; linarith [hcon]
          have h2 : 0 < (((n : ℝ) + 2) * ((n : ℝ) + 1)) * Stars.phiFun n r := by
            have : 0 < Stars.phiFun n r := Stars.phiFun_pos hr0 hr1
            positivity
          have h3 := Stars.lam_rho_mul (n := n) (r := r) hρ
          rw [← hlamval] at h3
          nlinarith [h1, h2]
        obtain ⟨u, hu, hZ⟩ := Stars.exists_Zfun_neg hr0 hr1 hkey
        have humem : u ∈ Set.Icc (0:ℝ) 1 \ {r} :=
          ⟨⟨(hr0.trans hu.1).le, hu.2.le⟩, fun h => absurd (Set.mem_singleton_iff.mp h) hu.1.ne'⟩
        have hCpos := hC u humem
        have hlt : Jp r u < (b / β) * tangentRemainder (n + 2) u r :=
          (Stars.Zfun_neg_iff _ _ _ _).mp hZ
        have hval : β * (Jp r u / tangentRemainder (n + 2) u r) < b := by
          rw [mul_div_assoc'] at *
          rw [div_lt_iff₀ hCpos]
          have : β * Jp r u < β * ((b / β) * tangentRemainder (n + 2) u r) :=
            mul_lt_mul_of_pos_left hlt hβ
          have hbb : β * ((b / β) * tangentRemainder (n + 2) u r)
              = b * tangentRemainder (n + 2) u r := by field_simp
          linarith [hbb ▸ this]
        exact absurd (hb ⟨u, humem, rfl⟩) (not_le.mpr hval)
      rw [hset, hglb.csInf_eq hne]
    · -- `r ≠ r_k`: the infimum is attained at `q_{k,r}`
      have hρne : r ≠ Stars.rho n := by rwa [Stars.rk_eq_rho] at hrρ
      obtain ⟨hqmem, hqr, hqlev⟩ := Stars.starPartner_spec hr0 hr1 hρne
      have hqset : starPartner (n + 2) r ∈ Set.Icc (0:ℝ) 1 \ {r} :=
        ⟨⟨hqmem.1.le, hqmem.2.le⟩, fun h => hqr (Set.mem_singleton_iff.mp h)⟩
      have hCq := hC _ hqset
      have heq : Jp r (starPartner (n + 2) r)
          = starLambda (n + 2) r * tangentRemainder (n + 2) (starPartner (n + 2) r) r :=
        ((star_polynomial_bound (k := n + 2) (by omega) hr0 hr1).2.1 hrρ _ hqset.1).mpr
          (Or.inr rfl)
      have hmem : β * starLambda (n + 2) r ∈
          (fun u => β * (Jp r u / tangentRemainder (n + 2) u r)) '' (Set.Icc (0:ℝ) 1 \ {r}) := by
        refine ⟨starPartner (n + 2) r, hqset, ?_⟩
        simp only []
        rw [heq, mul_div_assoc, div_self hCq.ne', mul_one]
      rw [hset, IsLeast.csInf_eq ⟨hmem, hlb⟩]
  -- the three conclusions
  have hcast : (2 : ℝ) * ((n + 2 : ℕ) : ℝ) * r ^ (n + 2 - 1) = β := by
    rw [hβdef, show (n + 2 - 1) = n + 1 from by omega]
    push_cast
    try ring
  refine ⟨by rw [hinf, ← hcast], fun hrρ => ?_, fun hrρ u hu => ?_⟩
  · rw [hinf, Stars.starLambda_rho hrρ, hβdef]
    have hp : (r : ℝ) ^ (n + 1) ≠ 0 := by positivity
    have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [show ((n + 2 : ℕ) : ℝ) - 1 = (n : ℝ) + 1 from by push_cast; try ring]
    push_cast
    field_simp
  · have hCpos := hC u hu
    have hlamval : β * starLambda (n + 2) r = β * starLambda (n + 2) r := rfl
    rw [Stars.DHr_star (by omega) hr0, hinf,
      show ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 from by push_cast; try ring,
      show (n + 2 - 1) = n + 1 from by omega]
    have hD : ((n : ℝ) + 2) * r ^ (n + 1) ≠ 0 := by positivity
    have hstep : 2 * Jp r u / (tangentRemainder (n + 2) u r / (((n : ℝ) + 2) * r ^ (n + 1)))
        = β * (Jp r u / tangentRemainder (n + 2) u r) := by
      rw [hβdef]; field_simp
    rw [hstep]
    constructor
    · intro h
      have h2 : Jp r u = starLambda (n + 2) r * tangentRemainder (n + 2) u r := by
        have := mul_left_cancel₀ hβ.ne' h
        rw [div_eq_iff hCpos.ne'] at this
        exact this
      have h3 := ((star_polynomial_bound (k := n + 2) (by omega) hr0 hr1).2.1 hrρ u hu.1).mp h2
      rcases h3 with h3 | h3
      · exact absurd h3 (by simpa using hu.2)
      · exact h3
    · intro h
      subst h
      have heq : Jp r (starPartner (n + 2) r)
          = starLambda (n + 2) r * tangentRemainder (n + 2) (starPartner (n + 2) r) r :=
        ((star_polynomial_bound (k := n + 2) (by omega) hr0 hr1).2.1 hrρ _ hu.1).mpr (Or.inr rfl)
      rw [heq, mul_div_assoc, div_self hCpos.ne', mul_one]

namespace Stars

/-! ### `K_{1,2} = P_3` -/

/-- `q_{2,r} = 1 - r` for `r ≠ 1/2`. -/
theorem starPartner_two {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hr : r ≠ 1 / 2) :
    starPartner 2 r = 1 - r := by
  have hρ : rho 0 = 1 / 2 := by unfold rho; norm_num
  have hrρ : r ≠ rho 0 := by rw [hρ]; exact hr
  obtain ⟨hmem, hne, hlev⟩ := starPartner_spec (n := 0) hr0 hr1 hrρ
  obtain ⟨q, -, huniq⟩ := exists_unique_partner (n := 0) hr0 hr1 hrρ
  have h1 : starPartner 2 r = q := huniq _ ⟨hmem, hne, hlev⟩
  have h2 : (1 : ℝ) - r = q := by
    refine huniq _ ⟨⟨by linarith, by linarith⟩, fun h => hr (by linarith), ?_⟩
    unfold phiFun
    ring
  rw [h1, ← h2]

/-- `λ_{2,r} = c_r`. -/
theorem starLambda_two {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    starLambda 2 r = Paths.quadCoeff r := by
  have hrk : rk 2 = 1 / 2 := by unfold rk; norm_num
  by_cases hr : r = 1 / 2
  · rw [starLambda_rho (n := 0) (by rw [hrk]; exact hr), Paths.quadCoeff, if_pos hr, hr]
    norm_num
  · rw [starLambda_ne (n := 0) (by rw [hrk]; exact hr), starPartner_two hr0 hr1 hr]
    unfold Paths.quadCoeff
    rw [if_neg hr, pow_one, pow_one,
      show Real.log ((1 - r) / r) = -logOdds r by unfold logOdds; rw [← Real.log_inv, inv_div],
      show (1 : ℝ) - r - r = -(2 * r - 1) by ring, neg_div_neg_eq]

/-- `κ*_{K_{1,2}} = κ*_{P_3}`. -/
theorem kappaStar_two [DecidableRel (starGraph 2).Adj]
    [DecidableRel (SimpleGraph.pathGraph 3).Adj] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    kappaStar (starGraph 2) r = kappaStar (SimpleGraph.pathGraph 3) r := by
  rw [(star_local (k := 2) (by omega) hr0 hr1).1, starLambda_two hr0 hr1]
  obtain ⟨h1, h2⟩ := path_local_boundary (k := 3) (by omega) hr0 hr1
  by_cases hr : r = 1 / 2
  · rw [h2 hr, hr]
    unfold Paths.quadCoeff
    norm_num
  · rw [h1 hr]
    unfold Paths.quadCoeff
    rw [if_neg hr]
    push_cast
    try ring

/-- `K_{1,2}` and `P_3` have the same feasible graphons. -/
theorem feasible_two_iff [DecidableRel (starGraph 2).Adj]
    [DecidableRel (SimpleGraph.pathGraph 3).Adj] (r : ℝ) (W : Graphon) :
    Feasible (starGraph 2) r W ↔ Feasible (SimpleGraph.pathGraph 3) r W := by
  unfold Feasible
  rw [card_edgeFinset_star, Paths.card_edgeFinset_pathGraph (by omega), tDensity_star,
    Paths.tDensity_pathGraph_three]

/-- **`eq:star-strict` for `k = 2`**, transported from `prop:P3-strict`. -/
theorem star_two_strict [DecidableRel (starGraph 2).Adj] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictTarget (starGraph 2) r := by
  classical
  intro W hf hs
  rw [kappaStar_two hr0 hr1]
  exact P3_strict hr0 hr1 W ((feasible_two_iff r W).mp hf) hs

end Stars

/-- **`prop:stars-fail-degree-moment`.** -/
theorem stars_fail_degree_moment {k : ℕ} (hk : 2 ≤ k) [DecidableRel (starGraph k).Adj] :
    ¬ DegreeMomentInequality (starGraph k) := by
  intro hDM
  have hkR : (2:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk0 : (0:ℝ) < (k : ℝ) := by linarith
  -- the block measure `a = ε^k` with `ε = 1/(4k)`
  obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = 1 / (4 * (k : ℝ)) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hεdef]; positivity
  have hε8 : ε ≤ 1 / 8 := by
    rw [hεdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  obtain ⟨a, hadef⟩ : ∃ a : ℝ, a = ε ^ k := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [hadef]; positivity
  have hae2 : a ≤ ε ^ 2 := by
    rw [hadef]
    exact pow_le_pow_of_le_one hε0.le (by linarith) hk
  have ha64 : a ≤ 1 / 64 := by nlinarith [hae2, hε8, hε0]
  have ha1 : a < 1 := by linarith
  have h1a : (0:ℝ) < 1 - a := by linarith
  have hkε : (k : ℝ) * ε ^ 2 = 1 / (16 * (k : ℝ)) := by rw [hεdef]; field_simp; ring
  have hka : ((k : ℝ) - 1) * a ≤ 1 / 32 := by
    have h1 : ((k : ℝ) - 1) * a ≤ (k : ℝ) * ε ^ 2 := by nlinarith [hae2, ha0.le, hkR]
    have h2 : (k : ℝ) * ε ^ 2 ≤ 1 / 32 := by
      rw [hkε, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  -- the scaling constant `c` with `t(K_{1,k}, U) = 1`
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = a * (1 - a) ^ k + (1 - a) * a ^ k := ⟨_, rfl⟩
  have hτ0 : 0 < τ := by rw [hτdef]; positivity
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (1 / τ) ^ ((k : ℝ)⁻¹) := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hcdef]; exact Real.rpow_pos_of_pos (by positivity) _
  have hck : c ^ k = 1 / τ := by
    rw [hcdef]; exact Real.rpow_inv_natCast_pow (by positivity) (by omega)
  have hτlow : a * (1 - a) ^ k ≤ τ := by
    rw [hτdef]; nlinarith [pow_nonneg ha0.le k, h1a.le]
  have hcbd : c ≤ 1 / (ε * (1 - a)) := by
    refine (pow_le_pow_iff_left₀ (n := k) hc0.le (by positivity) (by omega)).mp ?_
    have he : (1 / (ε * (1 - a))) ^ k = 1 / (a * (1 - a) ^ k) := by
      rw [div_pow, one_pow, mul_pow, hadef]
    rw [hck, he]
    exact one_div_le_one_div_of_le (by positivity) hτlow
  -- the counterexample kernel
  obtain ⟨U, hUdef⟩ : ∃ U : Kernel, U = Stars.crossKernel a c := ⟨_, rfl⟩
  have hUnonneg : ∀ x y, 0 ≤ U.toFun x y := by
    rw [hUdef]; exact Stars.crossKernel_nonneg hc0.le
  have hUt : U.tDensity (starGraph k) = 1 := by
    rw [hUdef, Stars.tDensity_crossKernel ha0.le ha1.le, ← hτdef, hck]
    field_simp
  have hMk : U.moment ((k : ℕ) : ℝ) = c ^ k * (2 * a * (1 - a)) := by
    rw [hUdef]; exact Stars.moment_crossKernel ha0.le ha1.le (by omega)
  have hM1 : U.moment ((1 : ℕ) : ℝ) = c * (2 * a * (1 - a)) := by
    rw [hUdef]
    simpa using Stars.moment_crossKernel (a := a) (c := c) ha0.le ha1.le (d := 1) one_ne_zero
  -- the degree-moment sum
  have hsum := hDM U hUnonneg hUt
  have hcard : (Fintype.card (Fin 1 ⊕ Fin k) : ℝ) = 1 + (k : ℝ) := by simp
  have hsumval : ∑ v, U.moment ((starGraph k).degree v)
      = U.moment ((k : ℕ) : ℝ) + (k : ℝ) * U.moment ((1 : ℕ) : ℝ) := by
    rw [Fintype.sum_sum_type]
    simp only [Stars.degree_inl, Stars.degree_inr, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_one, one_mul]
  rw [hsumval, hcard, hMk, hM1] at hsum
  -- the two numerical bounds
  have hXbd : c ^ k * (2 * a * (1 - a)) ≤ 64 / 31 := by
    have hBern : 1 - ((k : ℝ) - 1) * a ≤ (1 - a) ^ (k - 1) := by
      have h := one_add_mul_le_pow (a := -a) (by linarith) (k - 1)
      rw [Nat.cast_sub (by omega), Nat.cast_one] at h
      have h2 : (1 : ℝ) + (-a) = 1 - a := by ring
      rw [h2] at h
      linarith [h]
    have hpow : (1 - a) ^ k = (1 - a) ^ (k - 1) * (1 - a) := by
      rw [← pow_succ]; congr 1; omega
    have hτbd : a * (1 - a) * (1 - ((k : ℝ) - 1) * a) ≤ τ := by
      have hstep := mul_le_mul_of_nonneg_left hBern (mul_nonneg ha0.le h1a.le)
      rw [hτdef, hpow]
      nlinarith [hstep, pow_nonneg ha0.le k, h1a.le]
    have h31 : (31:ℝ) / 32 ≤ 1 - ((k : ℝ) - 1) * a := by linarith
    rw [hck, div_mul_eq_mul_div, one_mul, div_le_div_iff₀ hτ0 (by norm_num)]
    nlinarith [hτbd, h31, mul_pos ha0 h1a]
  have hYbd : (k : ℝ) * (c * (2 * a * (1 - a))) ≤ 1 / 2 := by
    have h1 : c * (2 * a * (1 - a)) ≤ 1 / (ε * (1 - a)) * (2 * a * (1 - a)) :=
      mul_le_mul_of_nonneg_right hcbd (by positivity)
    have h2 : 1 / (ε * (1 - a)) * (2 * a * (1 - a)) = 2 * (a / ε) := by
      field_simp
    have h3 : a / ε = ε ^ (k - 1) := by
      have he : ε ^ k = ε ^ (k - 1) * ε := by rw [← pow_succ]; congr 1; omega
      rw [hadef, he]
      field_simp
    have h4 : ε ^ (k - 1) ≤ ε := by
      have h := pow_le_pow_of_le_one hε0.le (by linarith) (show 1 ≤ k - 1 by omega)
      simpa using h
    have h5 : (k : ℝ) * (2 * ε) = 1 / 2 := by rw [hεdef]; field_simp; ring
    rw [h2, h3] at h1
    have h6 : (k : ℝ) * (c * (2 * a * (1 - a))) ≤ (k : ℝ) * (2 * ε ^ (k - 1)) :=
      mul_le_mul_of_nonneg_left h1 hk0.le
    have h7 : (k : ℝ) * (2 * ε ^ (k - 1)) ≤ (k : ℝ) * (2 * ε) := by nlinarith [h4, hk0]
    linarith [h6, h7, h5]
  -- contradiction
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at hsum
  linarith [hXbd, hYbd, hkR]

-- `0 < c` is part of the statement, which is fixed, but the proof does not use it.
set_option linter.unusedVariables false in
/-- **`lem:star-active`.**  If `I_r(W) > c(r - e(W))` whenever `e(W) < r` and
`t(K_{1,k},W) = r^k`, the same holds whenever `e(W) < r` and `t(K_{1,k},W) ≥ r^k`. -/
theorem star_active {k : ℕ} (hk : 2 ≤ k) [DecidableRel (starGraph k).Adj] {r c : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hc : 0 < c)
    (h : ∀ W : Graphon, W.edgeDensity < r → W.tDensity (starGraph k) = r ^ k →
      c * (r - W.edgeDensity) < W.Ip r) :
    ∀ W : Graphon, W.edgeDensity < r → r ^ k ≤ W.tDensity (starGraph k) →
      c * (r - W.edgeDensity) < W.Ip r := by
  intro W hs ht
  have hrmem : r ∈ Set.Icc (0:ℝ) 1 := ⟨hr0.le, hr1.le⟩
  have hk0 : (0:ℝ) < (k : ℝ) := by positivity
  have hkR : (2:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hrk : (0:ℝ) < r ^ (k - 1) := by positivity
  -- the parameter at which the second-order bound is already negative
  obtain ⟨θ₁, hθ₁def⟩ : ∃ θ₁ : ℝ, θ₁ = min 1 (r ^ (k - 1) * (r - W.edgeDensity) / (2 * k)) :=
    ⟨_, rfl⟩
  have hθ₁pos : 0 < θ₁ := by
    rw [hθ₁def]
    exact lt_min one_pos (by positivity)
  have hθ₁le : θ₁ ≤ 1 := by rw [hθ₁def]; exact min_le_left _ _
  have hθ₁bd : θ₁ ≤ r ^ (k - 1) * (r - W.edgeDensity) / (2 * k) := by
    rw [hθ₁def]; exact min_le_right _ _
  have hθ₁mem : θ₁ ∈ Set.Icc (0:ℝ) 1 := ⟨hθ₁pos.le, hθ₁le⟩
  -- `t(K_{1,k}, W_{θ₁}) < r^k`
  have hlt : (Wmix W r hrmem θ₁ hθ₁mem).tDensity (starGraph k) < r ^ k := by
    have hbd := Stars.tDensity_Wmix_le (k := k) W hrmem hθ₁mem
    have hstep : (k : ℝ) * r ^ (k - 1) * θ₁ * (W.edgeDensity - r) + (k : ℝ) ^ 2 * θ₁ ^ 2 < 0 := by
      have h1 : (k : ℝ) ^ 2 * θ₁ ≤ (k : ℝ) * r ^ (k - 1) * (r - W.edgeDensity) / 2 := by
        have := mul_le_mul_of_nonneg_left hθ₁bd (le_of_lt (by positivity : (0:ℝ) < (k : ℝ) ^ 2))
        have heq : (k : ℝ) ^ 2 * (r ^ (k - 1) * (r - W.edgeDensity) / (2 * k))
            = (k : ℝ) * r ^ (k - 1) * (r - W.edgeDensity) / 2 := by
          field_simp
        linarith [heq ▸ this]
      have h2 : (0:ℝ) < (k : ℝ) * r ^ (k - 1) * (r - W.edgeDensity) := by
        have : (0:ℝ) < r - W.edgeDensity := by linarith
        positivity
      nlinarith [h1, h2, hθ₁pos]
    linarith [hbd]
  -- the intermediate value theorem on `[θ₁, 1]`
  have hcont : ContinuousOn (mixTDensity W r (starGraph k)) (Set.Icc θ₁ 1) :=
    (mixTDensity_continuousOn W r hrmem (starGraph k)).mono
      (fun y hy => ⟨hθ₁pos.le.trans hy.1, hy.2⟩)
  have hFθ₁ : mixTDensity W r (starGraph k) θ₁ < r ^ k := by
    rw [mixTDensity_eq_tDensity W hrmem (starGraph k) hθ₁mem]; exact hlt
  have hF1 : r ^ k ≤ mixTDensity W r (starGraph k) 1 := by
    rw [mixTDensity_one]; exact ht
  obtain ⟨θ₀, hθ₀mem, hθ₀val⟩ :=
    intermediate_value_Icc hθ₁le hcont ⟨hFθ₁.le, hF1⟩
  have hθ₀pos : 0 < θ₀ := hθ₁pos.trans_le hθ₀mem.1
  have hθ₀mem' : θ₀ ∈ Set.Icc (0:ℝ) 1 := ⟨hθ₀pos.le, hθ₀mem.2⟩
  -- apply the hypothesis to `W_{θ₀}`
  obtain ⟨V, hVdef⟩ : ∃ V : Graphon, V = Wmix W r hrmem θ₀ hθ₀mem' := ⟨_, rfl⟩
  have hVe : V.edgeDensity = (1 - θ₀) * r + θ₀ * W.edgeDensity := by
    rw [hVdef]; exact Stars.edgeDensity_Wmix W hrmem hθ₀mem'
  have hVlt : V.edgeDensity < r := by
    rw [hVe]
    nlinarith [hθ₀pos, hs]
  have hVt : V.tDensity (starGraph k) = r ^ k := by
    rw [hVdef, ← mixTDensity_eq_tDensity W hrmem (starGraph k) hθ₀mem']
    exact hθ₀val
  have hmain := h V hVlt hVt
  have hVIp : V.Ip r ≤ θ₀ * W.Ip r := by
    rw [hVdef]
    exact Stars.Ip_Wmix_le W hr0 hr1 hθ₀mem'
  have hgap : r - V.edgeDensity = θ₀ * (r - W.edgeDensity) := by rw [hVe]; ring
  rw [hgap] at hmain
  have : c * (r - W.edgeDensity) * θ₀ < W.Ip r * θ₀ := by nlinarith [hmain, hVIp]
  exact lt_of_mul_lt_mul_right (by linarith) hθ₀pos.le

/-- **`lem:mutual-information-variance`.**  `I(Z₁;Z₂|ξ) ≥ 8Var(X)²/(9s(1-s))`, where
`Var(X) = ∫d_W² - s²` and `s = e(W) ∈ (0,1)`. -/
theorem mutual_information_variance (W : Graphon) (hs0 : 0 < W.edgeDensity)
    (hs1 : W.edgeDensity < 1) :
    8 * (∫ x, W.degree x ^ 2 ∂unitμ - W.edgeDensity ^ 2) ^ 2
        / (9 * W.edgeDensity * (1 - W.edgeDensity)) ≤ condMutualInfo W :=
  Stars.condMutualInfo_ge_variance W hs0 hs1

namespace Stars

/-! ### `λ_{k,r}` at a touching pair -/

/-- `λ_{k,r}` is `lamOf` evaluated at the partner `q_{k,r}`. -/
theorem starLambda_eq_lamOf {n : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    starLambda (n + 2) r = lamOf n r (starPartner (n + 2) r) := by
  by_cases hrρ : r = rk (n + 2)
  · have hρ : r = rho n := by rw [hrρ, rk_eq_rho]
    rw [starLambda_rho hrρ, lamOf, if_pos (starPartner_of_rho hρ)]
  · have hρne : r ≠ rho n := by rwa [rk_eq_rho] at hrρ
    obtain ⟨-, hqr, -⟩ := starPartner_spec hr0 hr1 hρne
    rw [starLambda_ne hrρ, lamOf, if_neg hqr]

/-- `λ_{k,r} = Λ_{a,b}` for every touching pair `(a,b)` containing `r`. -/
theorem starLambda_eq_envLam {n : ℕ} {a b r : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hba : b ≠ a) (hlev : phiFun n b = phiFun n a) (hr : r = a ∨ r = b)
    (hr0 : 0 < r) (hr1 : r < 1) :
    starLambda (n + 2) r = envLam n a b := by
  rw [starLambda_eq_lamOf hr0 hr1]
  by_cases hρ : r = rho n
  · have hq := starPartner_of_rho hρ
    refine lamOf_eq_envLam ha0 ha1 hb0 hb1 hba hlev hr (by rw [hq]; exact ⟨hr0, hr1⟩)
      (fun h => absurd hq h) (fun _ => hρ)
  · obtain ⟨hq, hqr, hqlev⟩ := starPartner_spec hr0 hr1 hρ
    exact lamOf_eq_envLam ha0 ha1 hb0 hb1 hba hlev hr hq (fun _ => hqlev)
      (fun h => absurd h hqr)

/-- For `k = 3`: `κ_3(r) = 2(ℓ(r) - 𝖡)` at the touching pair `(a(z), b(z))` through `r`
(`app:stars`, the end of the envelope section: `𝖡 = ℓ(r) - κ_k/2`). -/
theorem kappaStar_three_contact [DecidableRel (starGraph 3).Adj] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) (hr : r = za z ∨ r = zb z) :
    kappaStar (starGraph 3) r = 2 * (logOdds r - zB z) := by
  rcases hz0.lt_or_eq with hz | hz
  · have hlam : starLambda 3 r = envLam 1 (za z) (zb z) :=
      starLambda_eq_envLam (za_pos hz1) (za_lt_one hz) (zb_pos hz) (zb_lt_one hz1) (zb_ne_za hz)
        (z_level z) hr hr0 hr1
    have hB := envB_eq_of_mem (za_pos hz1) (za_lt_one hz) (zb_pos hz) (zb_lt_one hz1)
      (zb_ne_za hz) (z_level z) hr
    rw [envB_z hz hz1] at hB
    rw [(star_local (k := 3) (by norm_num) hr0 hr1).1, hlam, hB]
    push_cast
    ring
  · subst hz
    have hr23 : r = 2 / 3 := by rcases hr with h | h <;> simpa using h
    have hrk : r = rk 3 := by rw [hr23, rk]; norm_num
    rw [(star_local (k := 3) (by norm_num) hr0 hr1).2.1 hrk, hr23]
    have hl : logOdds (2 / 3 : ℝ) = Real.log 2 := by unfold logOdds; norm_num
    rw [hl]
    unfold zB
    simp only [zellq_zero]
    norm_num

/-- For `k = 4`: `κ_4(r) = 2(ℓ(r) - 𝖡)` at the touching pair `(a(u), b(u))` through `r`. -/
theorem kappaStar_four_contact [DecidableRel (starGraph 4).Adj] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) (u : ℝ) (hu0 : 0 < u) (hu1 : u ≤ 1) (hr : r = ua u ∨ r = ub u) :
    kappaStar (starGraph 4) r = 2 * (logOdds r - uB u) := by
  rcases hu1.lt_or_eq with hu | hu
  · have hlam : starLambda 4 r = envLam 2 (ua u) (ub u) :=
      starLambda_eq_envLam (ua_pos hu0) (ua_lt_one hu0.le) (ub_pos hu0.le) (ub_lt_one hu0)
        (ub_ne_ua hu0.le hu) (u_level hu0.le) hr hr0 hr1
    have hB := envB_eq_of_mem (ua_pos hu0) (ua_lt_one hu0.le) (ub_pos hu0.le) (ub_lt_one hu0)
      (ub_ne_ua hu0.le hu) (u_level hu0.le) hr
    rw [envB_u hu0 hu] at hB
    rw [(star_local (k := 4) (by norm_num) hr0 hr1).1, hlam, hB]
    push_cast
    ring
  · subst hu
    have hr34 : r = 3 / 4 := by rcases hr with h | h <;> simpa using h
    have hrk : r = rk 4 := by rw [hr34, rk]; norm_num
    rw [(star_local (k := 4) (by norm_num) hr0 hr1).2.1 hrk, hr34]
    have hl : logOdds (3 / 4 : ℝ) = Real.log 3 := by unfold logOdds; norm_num
    rw [hl]
    unfold uB
    simp only [uh_one]
    norm_num

end Stars

/-- **`prop:star-strict`**, `eq:star-strict`, for `k ∈ {3,4}`. -/
theorem star_strict {k : ℕ} (hk : k = 3 ∨ k = 4) [DecidableRel (starGraph k).Adj] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    StrictTarget (starGraph k) r := by
  rcases hk with rfl | rfl
  · -- `k = 3`: `app:stars-reduction` with the three-leaf analysis of `app:stars`
    have hκpos : 0 < kappaStar (starGraph 3) r :=
      (kappaStar_pos _ (Stars.two_le_maxDegree (by norm_num)) hr0 hr1).2.1
    have hmain : ∀ W : Graphon, W.edgeDensity < r → W.tDensity (starGraph 3) = r ^ 3 →
        kappaStar (starGraph 3) r * (r - W.edgeDensity) < W.Ip r := by
      intro W hs ht
      rw [Stars.tDensity_star] at ht
      refine Stars.active_of_key (n := 1) hr0 hr1 (fun α s => (α + α ^ 2) * (1 - s) = s - r ^ 3)
        (fun s hs0 hsr hRs => Stars.exists_alpha_three hs0 hRs hsr) ?_ ?_ W hs ht
      · intro V α hα hrel hmom
        have hm : (∫ x, V.degree x ^ 3 ∂unitμ) = r ^ 3 := hmom
        exact Stars.variance_ge_three V hα (by rw [hm]; exact hrel)
      · intro s α hRs hsr hα0 hαs hrel
        exact Stars.key_three hr0 hr1 (Stars.kappaStar_three_contact hr0 hr1) s α hRs hsr hα0
          hαs hrel
    intro W hf hs
    have hf' : r ^ 3 ≤ W.tDensity (starGraph 3) := by
      unfold Feasible at hf
      rwa [Stars.card_edgeFinset_star] at hf
    exact star_active (k := 3) (by norm_num) hr0 hr1 hκpos hmain W hs hf'
  · -- `k = 4`: `app:stars-reduction` with the four-leaf analysis of `app:stars`
    have hκpos : 0 < kappaStar (starGraph 4) r :=
      (kappaStar_pos _ (Stars.two_le_maxDegree (by norm_num)) hr0 hr1).2.1
    have hmain : ∀ W : Graphon, W.edgeDensity < r → W.tDensity (starGraph 4) = r ^ 4 →
        kappaStar (starGraph 4) r * (r - W.edgeDensity) < W.Ip r := by
      intro W hs ht
      rw [Stars.tDensity_star] at ht
      refine Stars.active_of_key (n := 2) hr0 hr1
        (fun α s => (α + α ^ 2 + α ^ 3) * (1 - s) = s - r ^ 4)
        (fun s hs0 hsr hRs => Stars.exists_alpha_four hs0 hRs hsr) ?_ ?_ W hs ht
      · intro V α hα hrel hmom
        have hm : (∫ x, V.degree x ^ 4 ∂unitμ) = r ^ 4 := hmom
        exact Stars.variance_ge_four V hα (by rw [hm]; exact hrel)
      · intro s α hRs hsr hα0 hαs hrel
        exact Stars.key_four hr0 hr1 (Stars.kappaStar_four_contact hr0 hr1) s α hRs hsr hα0
          hαs hrel
    intro W hf hs
    have hf' : r ^ 4 ≤ W.tDensity (starGraph 4) := by
      unfold Feasible at hf
      rwa [Stars.card_edgeFinset_star] at hf
    exact star_active (k := 4) (by norm_num) hr0 hr1 hκpos hmain W hs hf'

end UpperTailPhaseBoundaries
