import UpperTailBoundary.DegreeMoment.Main
import UpperTailBoundary.Paths.Support.EntropyQuadratic
import UpperTailBoundary.Paths.Support.EtaConvex
import UpperTailBoundary.Paths.Support.FinitePath
import UpperTailBoundary.Paths.Support.PathDensity
import UpperTailBoundary.Paths.Support.PathGraph
import UpperTailBoundary.Paths.Support.Spectral

/-!
# Paths (`sec:paths`)

`P_k` is `SimpleGraph.pathGraph k`.  This file states `thm:paths` and the lemmas of
`sec:paths` and of the appendix on paths: `lem:entropy-quadratic`, `prop:path-local-boundary`,
`prop:P3-strict`, `lem:spectral-path` (in kernel form), `prop:path-degree-moment`,
`lem:path-L2`, `prop:long-path-strict`, `lem:finite-path` and `lem:two-point`.
-/

namespace UpperTailBoundary

open MeasureTheory
open scoped ENNReal

/-- **`eq:path-strict-target`.**  `I_r(W) > κ*_H(r)(r - e(W))` for every feasible `W` with
`e(W) < r`. -/
def StrictTarget {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] (r : ℝ) : Prop :=
  ∀ W : Graphon, Feasible H r W → W.edgeDensity < r →
    kappaStar H r * (r - W.edgeDensity) < W.Ip r

/-- **`lem:entropy-quadratic`.**  For `u ≠ r`, `J_r(u)/(u-r)² ≥ ℓ(r)/(2r-1)` (read as `2` when
`r = 1/2`); for `r ≠ 1/2` equality holds exactly at `u = 1 - r`, and for `r = 1/2` the inequality
is strict. -/
theorem entropy_quadratic {r u : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hur : u ≠ r) :
    (r ≠ 1 / 2 → logOdds r / (2 * r - 1) ≤ Jp r u / (u - r) ^ 2 ∧
        (Jp r u / (u - r) ^ 2 = logOdds r / (2 * r - 1) ↔ u = 1 - r)) ∧
      (r = 1 / 2 → 2 < Jp r u / (u - r) ^ 2) := by
  have hne : u - r ≠ 0 := sub_ne_zero.mpr hur
  have hsq : 0 < (u - r) ^ 2 := by positivity
  have hle : Paths.quadCoeff r ≤ Jp r u / (u - r) ^ 2 :=
    (le_div_iff₀ hsq).mpr (Paths.quad_le_Jp hr0 hr1 hu)
  have heq : Jp r u / (u - r) ^ 2 = Paths.quadCoeff r ↔ u = r ∨ u = 1 - r := by
    rw [div_eq_iff hsq.ne']
    exact Paths.Jp_eq_quad_iff hr0 hr1 hu
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · have hc : Paths.quadCoeff r = logOdds r / (2 * r - 1) := if_neg hr
    rw [hc] at hle heq
    refine ⟨hle, heq.trans ?_⟩
    exact ⟨fun h => h.resolve_left hur, fun h => Or.inr h⟩
  · have hc : Paths.quadCoeff r = 2 := if_pos hr
    rw [hc] at hle heq
    refine lt_of_le_of_ne hle fun h => ?_
    rcases heq.mp h.symm with h' | h'
    · exact hur h'
    · exact hur (by rw [h', hr]; norm_num)

/-- The set defining `κ*_{P_k}(r)`, rewritten with `eq:path-DH`. -/
private theorem kappaStar_pathGraph_image {k : ℕ} (hk : 3 ≤ k)
    [DecidableRel (SimpleGraph.pathGraph k).Adj] {r : ℝ} (hr0 : 0 < r) :
    (fun u => 2 * Jp r u / DHr (SimpleGraph.pathGraph k) r u) '' (Set.Icc (0:ℝ) 1 \ {r})
      = (fun u => 2 * ((k : ℝ) - 1) * r / ((k : ℝ) - 2) * (Jp r u / (u - r) ^ 2)) ''
          (Set.Icc (0:ℝ) 1 \ {r}) := by
  have hk3 : (3:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  refine Set.image_congr fun u hu => ?_
  have hur : u ≠ r := by simpa using hu.2
  have hne : u - r ≠ 0 := sub_ne_zero.mpr hur
  rw [Paths.DHr_pathGraph hk hr0]
  have h1 : ((k : ℝ) - 1) ≠ 0 := by linarith
  have h2 : ((k : ℝ) - 2) ≠ 0 := by linarith
  field_simp

/-- **`prop:path-local-boundary`.**  For `k ≥ 3`,
`κ*_{P_k}(r) = (2(k-1)r/(k-2)) ℓ(r)/(2r-1)` for `r ≠ 1/2` (attained exactly at `u = 1 - r`), and
`κ*_{P_k}(1/2) = 2(k-1)/(k-2)`. -/
theorem path_local_boundary {k : ℕ} (hk : 3 ≤ k) [DecidableRel (SimpleGraph.pathGraph k).Adj]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (r ≠ 1 / 2 → kappaStar (SimpleGraph.pathGraph k) r
        = 2 * (k - 1) * r / (k - 2) * (logOdds r / (2 * r - 1))) ∧
      (r = 1 / 2 → kappaStar (SimpleGraph.pathGraph k) r = 2 * (k - 1) / (k - 2)) := by
  have hk3 : (3:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = 2 * ((k : ℝ) - 1) * r / ((k : ℝ) - 2) := ⟨_, rfl⟩
  have hβ : 0 < β := by
    rw [hβdef]
    apply div_pos <;> nlinarith
  obtain ⟨S, hSdef⟩ : ∃ S : Set ℝ,
      S = (fun u => β * (Jp r u / (u - r) ^ 2)) '' (Set.Icc (0:ℝ) 1 \ {r}) := ⟨_, rfl⟩
  have hset : kappaStar (SimpleGraph.pathGraph k) r = sInf S := by
    unfold kappaStar
    rw [hSdef, hβdef, kappaStar_pathGraph_image hk hr0]
  -- `β c_r` is a lower bound for `S`
  have hlb : β * Paths.quadCoeff r ∈ lowerBounds S := by
    rw [hSdef]
    rintro _ ⟨u, hu, rfl⟩
    have hur : u ≠ r := by simpa using hu.2
    have hsq : 0 < (u - r) ^ 2 := by
      have : u - r ≠ 0 := sub_ne_zero.mpr hur
      positivity
    exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hsq).mpr (Paths.quad_le_Jp hr0 hr1 hu.1)) hβ.le
  have hne : S.Nonempty := by
    refine ⟨β * (Jp r 0 / (0 - r) ^ 2), ?_⟩
    rw [hSdef]
    exact ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simpa using hr0.ne⟩, rfl⟩
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · -- `r ≠ 1/2`: the infimum is attained at `u = 1 - r`
    have hmem : β * Paths.quadCoeff r ∈ S := by
      have h1r : (1 : ℝ) - r ≠ r := fun h => hr (by linarith)
      have hne' : (1 - r) - r ≠ 0 := sub_ne_zero.mpr h1r
      refine hSdef ▸ ⟨1 - r, ⟨⟨by linarith, by linarith⟩, by simpa using h1r⟩, ?_⟩
      have : Jp r (1 - r) / ((1 - r) - r) ^ 2 = Paths.quadCoeff r := by
        rw [div_eq_iff (pow_ne_zero 2 hne')]
        exact (Paths.Jp_eq_quad_iff hr0 hr1 ⟨by linarith, by linarith⟩).mpr (Or.inr rfl)
      simp only []
      rw [this]
    rw [hset, IsLeast.csInf_eq ⟨hmem, hlb⟩, hβdef]
    unfold Paths.quadCoeff
    rw [if_neg hr]
  · -- `r = 1/2`: the infimum is `2β`, approached but not attained
    have hc : Paths.quadCoeff r = 2 := if_pos hr
    have hglb : IsGLB S (β * 2) := by
      refine ⟨hc ▸ hlb, fun b hb => ?_⟩
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨ε, hεdef⟩ : ∃ ε : ℝ, ε = (b - β * 2) / β := ⟨_, rfl⟩
      have hε : 0 < ε := by rw [hεdef]; exact div_pos (by linarith) hβ
      obtain ⟨u, hu, hune, hlt'⟩ := Paths.exists_near_half hε
      have hsq : 0 < (u - 1 / 2) ^ 2 := by
        have : u - 1 / 2 ≠ 0 := sub_ne_zero.mpr hune
        positivity
      have hval : β * (Jp r u / (u - r) ^ 2) < b := by
        subst hr
        have : Jp (1 / 2) u / (u - 1 / 2) ^ 2 < 2 + ε := (div_lt_iff₀ hsq).mpr hlt'
        have h2 : β * (Jp (1 / 2) u / (u - 1 / 2) ^ 2) < β * (2 + ε) :=
          mul_lt_mul_of_pos_left this hβ
        have h3 : β * (2 + ε) = b := by
          rw [hεdef]; field_simp; ring
        linarith
      have hmem : β * (Jp r u / (u - r) ^ 2) ∈ S := by
        refine hSdef ▸ ⟨u, ⟨hu, ?_⟩, rfl⟩
        simpa [hr] using hune
      exact absurd (hb hmem) (not_le.mpr hval)
    rw [hset, hglb.csInf_eq hne, hβdef, hr]
    ring

/-- `κ*_{P_k}(r) = (2(k-1)r/(k-2)) c_r`, uniformly in `r`. -/
private theorem kappaStar_pathGraph_eq {k : ℕ} (hk : 3 ≤ k)
    [DecidableRel (SimpleGraph.pathGraph k).Adj] {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    kappaStar (SimpleGraph.pathGraph k) r
      = 2 * ((k : ℝ) - 1) * r / ((k : ℝ) - 2) * Paths.quadCoeff r := by
  obtain ⟨h1, h2⟩ := path_local_boundary hk hr0 hr1
  by_cases hr : r = 1 / 2
  · subst hr
    rw [h2 rfl]
    unfold Paths.quadCoeff
    rw [if_pos rfl]
    ring
  · rw [h1 hr]
    unfold Paths.quadCoeff
    rw [if_neg hr]

/-- `ℓ(1/2) = 0`. -/
private theorem logOdds_half : logOdds (1 / 2 : ℝ) = 0 := by unfold logOdds; norm_num

/-- The defining relation `c_r (2r-1) = ℓ(r)`, valid also at `r = 1/2`. -/
private theorem quadCoeff_mul (r : ℝ) : Paths.quadCoeff r * (2 * r - 1) = logOdds r := by
  unfold Paths.quadCoeff
  split_ifs with h
  · subst h; rw [logOdds_half]; ring
  · have h1 : 2 * r - 1 ≠ 0 := fun hz => h (by linarith)
    exact div_mul_cancel₀ _ h1

/-- `κ*_{P_3}(r) = 4r c_r = 2ℓ(r) - 2ψ'(r - r²)`. -/
private theorem four_mul_quadCoeff (r : ℝ) :
    4 * r * Paths.quadCoeff r = 2 * logOdds r - Paths.psiSlope r := by
  have hc := quadCoeff_mul r
  by_cases hr : r = 1 / 2
  · subst hr
    unfold Paths.psiSlope Paths.quadCoeff
    rw [if_pos rfl, if_pos rfl, logOdds_half]
    ring
  · have hps : Paths.psiSlope r = -2 * Paths.quadCoeff r := by
      have h1 : 2 * r - 1 ≠ 0 := fun h => hr (by linarith)
      unfold Paths.psiSlope
      rw [if_neg hr, ← hc, show (1:ℝ) - 2 * r = -(2 * r - 1) by ring, div_neg,
        show 2 * (Paths.quadCoeff r * (2 * r - 1)) = 2 * Paths.quadCoeff r * (2 * r - 1) by ring,
        mul_div_assoc, div_self h1, mul_one]
      ring
    rw [hps, ← hc]
    ring

/-- **`prop:P3-strict`.**  `eq:path-strict-target` holds for `P_3`. -/
theorem P3_strict [DecidableRel (SimpleGraph.pathGraph 3).Adj] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) :
    StrictTarget (SimpleGraph.pathGraph 3) r := by
  intro W hW hs
  -- `t(P_3,W) = ∫ d_W²`, so `r² ≤ ∫ d_W² ≤ e(W) = s < r`
  have hcard : (SimpleGraph.pathGraph 3).edgeFinset.card = 2 := by
    simpa using Paths.card_edgeFinset_pathGraph (k := 3) (by omega)
  have hfeas : r ^ 2 ≤ W.tDensity (SimpleGraph.pathGraph 3) := by
    have h := hW; unfold Feasible at h; rwa [hcard] at h
  rw [Paths.tDensity_pathGraph_three W] at hfeas
  have hXint : Integrable (fun x => W.degree x) unitμ := W.integrable_degree
  have hX2int : Integrable (fun x => W.degree x ^ 2) unitμ :=
    W.integrable_comp_degree (h := fun t => t ^ 2) (by fun_prop)
  have hX2le : ∫ x, W.degree x ^ 2 ∂unitμ ≤ W.edgeDensity := by
    have h := integral_mono hX2int hXint fun x => by
      nlinarith [W.degree_nonneg x, W.degree_le_one x]
    rwa [W.integral_degree] at h
  have hsr2 : r ^ 2 ≤ W.edgeDensity := le_trans hfeas hX2le
  -- the auxiliary variable `Y = X(1-X) ∈ [0,1/4]`
  have hYmem : ∀ x, W.degree x * (1 - W.degree x) ∈ Set.Icc (0:ℝ) (1 / 4) := by
    intro x
    have h0 := W.degree_nonneg x
    have h1 := W.degree_le_one x
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (W.degree x - 1 / 2)]⟩
  have hYint : Integrable (fun x => W.degree x * (1 - W.degree x)) unitμ :=
    W.integrable_comp_degree (h := fun t => t * (1 - t)) (by fun_prop)
  have hgint : Integrable (fun x => entIntegrand (W.degree x)) unitμ :=
    W.integrable_comp_degree continuous_entIntegrand
  have hψeq : ∀ x, Paths.psi (W.degree x * (1 - W.degree x)) = entIntegrand (W.degree x) :=
    fun x => Paths.psi_mul_one_sub (W.degree_mem_Icc x)
  have hψint : Integrable (fun x => Paths.psi (W.degree x * (1 - W.degree x))) unitμ :=
    hgint.congr (Filter.Eventually.of_forall fun x => (hψeq x).symm)
  -- `∫ Y = e(W) - ∫ d_W² ≤ s - r²`
  have hYval : ∫ x, W.degree x * (1 - W.degree x) ∂unitμ
      = W.edgeDensity - ∫ x, W.degree x ^ 2 ∂unitμ := by
    have hpt : ∀ x, W.degree x * (1 - W.degree x) = W.degree x - W.degree x ^ 2 := fun x => by
      ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_sub hXint hX2int,
      W.integral_degree]
  have hYle : ∫ x, W.degree x * (1 - W.degree x) ∂unitμ ≤ W.edgeDensity - r ^ 2 := by
    rw [hYval]; linarith
  have hYmem' : (∫ x, W.degree x * (1 - W.degree x) ∂unitμ) ∈ Set.Icc (0:ℝ) (1 / 4) := by
    refine ⟨integral_nonneg fun x => (hYmem x).1, ?_⟩
    have h := integral_mono hYint (integrable_const (1 / 4 : ℝ)) fun x => (hYmem x).2
    simpa using h
  have hsrmem : W.edgeDensity - r ^ 2 ∈ Set.Icc (0:ℝ) (1 / 4) := by
    refine ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (r - 1 / 2)]
  -- Jensen for `ψ`, then monotonicity of `ψ`
  have hjensen : Paths.psi (∫ x, W.degree x * (1 - W.degree x) ∂unitμ)
      ≤ ∫ x, Paths.psi (W.degree x * (1 - W.degree x)) ∂unitμ :=
    Paths.convexOn_psi.map_integral_le Paths.continuousOn_psi isClosed_Icc
      (Filter.Eventually.of_forall hYmem) hYint hψint
  have hanti : Paths.psi (W.edgeDensity - r ^ 2)
      ≤ Paths.psi (∫ x, W.degree x * (1 - W.degree x) ∂unitμ) :=
    Paths.antitoneOn_psi hYmem' hsrmem hYle
  have hgX : Paths.psi (W.edgeDensity - r ^ 2) ≤ ∫ x, entIntegrand (W.degree x) ∂unitμ := by
    refine le_trans (le_trans hanti hjensen) (le_of_eq ?_)
    exact integral_congr_ae (Filter.Eventually.of_forall hψeq)
  -- `eq:degree-function-bound` in entropy form
  have hJint : ∫ x, Jp r (W.degree x) ∂unitμ
      = (∫ x, entIntegrand (W.degree x) ∂unitμ) - entIntegrand r
        - logOdds r * (W.edgeDensity - r) := by
    have hpt : ∀ x, Jp r (W.degree x)
        = (entIntegrand (W.degree x) - logOdds r * W.degree x)
          + (logOdds r * r - entIntegrand r) := by
      intro x
      rw [Paths.Jp_eq_entIntegrand_sub hr0 hr1 (W.degree_mem_Icc x)]
      ring
    have e1 : ∫ x, ((entIntegrand (W.degree x) - logOdds r * W.degree x)
          + (logOdds r * r - entIntegrand r)) ∂unitμ
        = (∫ x, (entIntegrand (W.degree x) - logOdds r * W.degree x) ∂unitμ)
          + ∫ _x : ℝ, (logOdds r * r - entIntegrand r) ∂unitμ :=
      integral_add (hgint.sub (hXint.const_mul _)) (integrable_const _)
    have e2 : ∫ x, (entIntegrand (W.degree x) - logOdds r * W.degree x) ∂unitμ
        = (∫ x, entIntegrand (W.degree x) ∂unitμ) - ∫ x, logOdds r * W.degree x ∂unitμ :=
      integral_sub hgint (hXint.const_mul _)
    have e3 : ∫ x, logOdds r * W.degree x ∂unitμ = logOdds r * W.edgeDensity := by
      rw [integral_const_mul, W.integral_degree]
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), e1, e2, e3]
    simp
    ring
  have hJs : Jp r W.edgeDensity = entIntegrand W.edgeDensity - entIntegrand r
      - logOdds r * (W.edgeDensity - r) :=
    Paths.Jp_eq_entIntegrand_sub hr0 hr1 ⟨edgeDensity_nonneg W, edgeDensity_le_one W⟩
  have hbound := degree_function_bound W hr0 hr1
  rw [hJint, hJs] at hbound
  -- the strict convexity of `F(σ) = 2ψ(σ-r²) - g(σ)`
  have htangent := Paths.P3_tangent_lt hr0 hr1 hsr2 hs
  -- assemble
  have hκ := kappaStar_pathGraph_eq (k := 3) (by omega) hr0 hr1
  have hκ' : kappaStar (SimpleGraph.pathGraph 3) r
      = 2 * logOdds r - Paths.psiSlope r := by
    rw [hκ, ← four_mul_quadCoeff]
    norm_num
  rw [hκ']
  linarith

/-- The iterated kernel integral `⟨φ, T^L φ⟩ = ∫ φ(x₀) U(x₀,x₁) ⋯ U(x_{L-1},x_L) φ(x_L)`. -/
noncomputable def kernelPower (U : Kernel) (φ : ℝ → ℝ) (L : ℕ) : ℝ :=
  ∫ x : Fin (L + 1) → ℝ, φ (x 0) * (∏ i : Fin L, U.toFun (x i.castSucc) (x i.succ)) *
    φ (x (Fin.last L)) ∂(Measure.pi fun _ => unitμ)

/-- **`lem:spectral-path`**, for the integral operator `T` of a bounded symmetric kernel `U`.
Let `L ≥ 3` and `‖φ‖₂ = 1`, and put `μ₁ = ⟨φ,Tφ⟩`, `μ_L = ⟨φ,T^Lφ⟩`.  If `μ₁ ≥ 0` and `μ_L > 0`,
then `ρ = μ_L^{1/L}` satisfies `(L+1)ρ² ≤ (L-1)‖T‖²_HS + 2μ₁ρ`, with `‖T‖²_HS = M₂(U)`. -/
theorem spectral_path (U : Kernel) {L : ℕ} (hL : 3 ≤ L) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ : MemLp φ 2 unitμ) (hnorm : ∫ x, φ x ^ 2 ∂unitμ = 1)
    (hμ₁ : 0 ≤ kernelPower U φ 1) (hμL : 0 < kernelPower U φ L) :
    (L + 1) * (kernelPower U φ L ^ (1 / (L : ℝ))) ^ 2
      ≤ (L - 1) * U.moment 2 + 2 * kernelPower U φ 1 * kernelPower U φ L ^ (1 / (L : ℝ)) := by
  -- `T` is compressed to the Krylov subspace `span {φ, Tφ, …, T^{L-1}φ}`, a finite-dimensional
  -- subspace of `L²([0,1])`.  `Paths.exists_kernel_spectral_data` produces the eigenvalues `λ`
  -- and the squared coordinates `d²` of `φ` in an eigenbasis of the compression; the moments up
  -- to order `L` are unchanged and `∑ λᵢ² ≤ M₂(U)` by Bessel's inequality.
  have hL0 : L ≠ 0 := by omega
  have hLR : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have hkp : ∀ n : ℕ, kernelPower U φ n = Paths.kernelPower2 U φ φ n := fun _ => rfl
  obtain ⟨r, lam, d, hd, hlam, hmoments⟩ :=
    Paths.exists_kernel_spectral_data U hφm hφ (L := L) (by omega)
  rw [hnorm] at hd
  have hM2 : U.moment 2 = ∫ z, U.toFun z.1 z.2 ^ 2 ∂gμ := by
    unfold Kernel.moment
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    show U.toFun z.1 z.2 ^ (2 : ℝ) = U.toFun z.1 z.2 ^ (2 : ℕ)
    rw [← Real.rpow_natCast (U.toFun z.1 z.2) 2]
    norm_num
  -- the normalising factor `ρ = μ_L^{1/L}`
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ, ρ = kernelPower U φ L ^ (1 / (L : ℝ)) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; exact Real.rpow_pos_of_pos hμL _
  have hρL : ρ ^ L = kernelPower U φ L := by
    rw [hρdef, ← Real.rpow_natCast (kernelPower U φ L ^ (1 / (L : ℝ))) L,
      ← Real.rpow_mul hμL.le, one_div, inv_mul_cancel₀ hLne, Real.rpow_one]
  -- the two moment identities
  have hm1 : ∑ i, d i ^ 2 * (lam i / ρ) = kernelPower U φ 1 / ρ := by
    have h := hmoments 1 (by omega)
    have hsplit : ∑ i, d i ^ 2 * (lam i / ρ) = (∑ i, lam i ^ 1 * d i ^ 2) / ρ := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [pow_one]; ring
    rw [hsplit, h, ← hkp]
  have hmL : ∑ i, d i ^ 2 * (lam i / ρ) ^ L = 1 := by
    have h := hmoments L le_rfl
    have hsplit : ∑ i, d i ^ 2 * (lam i / ρ) ^ L = (∑ i, lam i ^ L * d i ^ 2) / ρ ^ L := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by rw [div_pow]; ring
    rw [hsplit, h, ← hkp, hρL]
    exact div_self (ne_of_gt hμL)
  have hsq : ∑ i, (lam i / ρ) ^ 2 = (∑ i, lam i ^ 2) / ρ ^ 2 := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => div_pow _ _ _
  -- `lem:finite-path` applied to the eigenvalues
  have key := Paths.finite_path_ineq (L := L) (n := r) hL (fun i => lam i / ρ)
    (fun i => d i ^ 2) (fun i => sq_nonneg _) (le_of_eq hd)
    (by rw [hm1]; exact div_nonneg hμ₁ hρ0.le) hmL
  rw [hsq, hm1] at key
  -- clear the denominators
  have hρ2 : (0 : ℝ) < ρ ^ 2 := by positivity
  have hfinal : ((L : ℝ) + 1) * ρ ^ 2
      ≤ ((L : ℝ) - 1) * (∑ i, lam i ^ 2) + 2 * kernelPower U φ 1 * ρ := by
    have hmul := mul_le_mul_of_nonneg_right key hρ2.le
    calc ((L : ℝ) + 1) * ρ ^ 2
        ≤ (((L : ℝ) - 1) * ((∑ i, lam i ^ 2) / ρ ^ 2)
            + 2 * (kernelPower U φ 1 / ρ)) * ρ ^ 2 := hmul
      _ = ((L : ℝ) - 1) * (∑ i, lam i ^ 2) + 2 * kernelPower U φ 1 * ρ := by
          field_simp
  rw [← hρdef, hM2]
  have hmono : ((L : ℝ) - 1) * (∑ i, lam i ^ 2)
      ≤ ((L : ℝ) - 1) * ∫ z, U.toFun z.1 z.2 ^ 2 ∂gμ :=
    mul_le_mul_of_nonneg_left hlam (by linarith)
  linarith

/-! ### The constant test function `φ ≡ 1` -/

/-- `M_1(U) = ∫∫ U`. -/
private theorem moment_one_eq (U : Kernel) : U.moment 1 = ∫ z, U.toFun z.1 z.2 ∂gμ := by
  unfold Kernel.moment
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => Real.rpow_one _)

/-- `M_2(U) = ∫∫ U²`. -/
private theorem moment_two_eq (U : Kernel) : U.moment 2 = ∫ z, U.toFun z.1 z.2 ^ 2 ∂gμ := by
  unfold Kernel.moment
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show U.toFun z.1 z.2 ^ (2:ℝ) = U.toFun z.1 z.2 ^ (2:ℕ)
  rw [← Real.rpow_natCast (U.toFun z.1 z.2) 2]
  norm_num

/-- `⟨1, T 1⟩ = M_1(U)`. -/
private theorem kernelPower_one (U : Kernel) : kernelPower U (fun _ => 1) 1 = U.moment 1 := by
  rw [moment_one_eq, ← Paths.integral_pair_pi U]
  unfold kernelPower
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp

/-- `⟨1, T^L 1⟩ = t(P_{L+1}, U)`. -/
private theorem kernelPower_eq_tDensity (U : Kernel) (L : ℕ)
    [DecidableRel (SimpleGraph.pathGraph (L + 1)).Adj] :
    kernelPower U (fun _ => 1) L = U.tDensity (SimpleGraph.pathGraph (L + 1)) := by
  rw [Paths.kernel_tDensity_pathGraph U L]
  unfold kernelPower
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp

/-- The constant function `1` is a unit vector of `L²([0,1])`. -/
private theorem memLp_one : MemLp (fun _ : ℝ => (1:ℝ)) 2 unitμ := memLp_const 1

/-- `‖1‖₂ = 1`, because `unitμ` is a probability measure. -/
private theorem norm_one : ∫ x, (fun _ : ℝ => (1:ℝ)) x ^ 2 ∂unitμ = 1 := by simp

/-- The spectral inequality applied to `φ ≡ 1`: for `L ≥ 3`, if `ρ = t(P_{L+1},U)^{1/L} > 0` and
`M_1(U) ≥ 0`, then `(L+1)ρ² ≤ (L-1)M_2(U) + 2M_1(U)ρ`. -/
private theorem spectral_path_one (U : Kernel) {L : ℕ} (hL : 3 ≤ L)
    [DecidableRel (SimpleGraph.pathGraph (L + 1)).Adj]
    (hM1 : 0 ≤ U.moment 1) (ht : 0 < U.tDensity (SimpleGraph.pathGraph (L + 1))) :
    ((L : ℝ) + 1) * (U.tDensity (SimpleGraph.pathGraph (L + 1)) ^ (1 / (L : ℝ))) ^ 2
      ≤ ((L : ℝ) - 1) * U.moment 2
        + 2 * U.moment 1 * U.tDensity (SimpleGraph.pathGraph (L + 1)) ^ (1 / (L : ℝ)) := by
  have h := spectral_path U hL (φ := fun _ => 1) measurable_const memLp_one norm_one
    (by rw [kernelPower_one]; exact hM1)
    (by rw [kernelPower_eq_tDensity]; exact ht)
  rw [kernelPower_one, kernelPower_eq_tDensity] at h
  exact h

/-- **`prop:path-degree-moment`.**  For `k ≥ 4`, every nonnegative kernel with `t(P_k,U) = 1`
satisfies `2M₁(U) + (k-2)M₂(U) ≥ k`; hence `P_k` satisfies the degree-moment inequality. -/
theorem path_degree_moment {k : ℕ} (hk : 4 ≤ k) [DecidableRel (SimpleGraph.pathGraph k).Adj] :
    (∀ U : Kernel, (∀ x y, 0 ≤ U.toFun x y) → U.tDensity (SimpleGraph.pathGraph k) = 1 →
        (k : ℝ) ≤ 2 * U.moment 1 + (k - 2) * U.moment 2) ∧
      DegreeMomentInequality (SimpleGraph.pathGraph k) := by
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 1 := ⟨k - 1, by omega⟩
  have hL : 3 ≤ L := by omega
  have hLR : (3:ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hmain : ∀ U : Kernel, (∀ x y, 0 ≤ U.toFun x y) →
      U.tDensity (SimpleGraph.pathGraph (L + 1)) = 1 →
      ((L + 1 : ℕ) : ℝ) ≤ 2 * U.moment 1 + (((L + 1 : ℕ) : ℝ) - 2) * U.moment 2 := by
    intro U hU ht
    have hM1 : 0 ≤ U.moment 1 := by
      rw [moment_one_eq]
      exact integral_nonneg fun z => hU _ _
    have h := spectral_path_one U hL hM1 (by rw [ht]; norm_num)
    rw [ht, Real.one_rpow] at h
    push_cast
    linarith
  refine ⟨hmain, ?_⟩
  intro U hU ht
  have h := hmain U hU ht
  have hsum : ∑ v : Fin (L + 1), U.moment (((SimpleGraph.pathGraph (L + 1)).degree v : ℕ) : ℝ)
      = 2 * U.moment 1 + (((L + 1 : ℕ) : ℝ) - 2) * U.moment 2 := by
    have := Paths.sum_comp_degree_pathGraph (k := L + 1) (by omega)
      (fun d => U.moment ((d : ℕ) : ℝ))
    simpa using this
  have hcard : ((Fintype.card (Fin (L + 1)) : ℝ)) = ((L + 1 : ℕ) : ℝ) := by
    rw [Fintype.card_fin]
  have hpos : (0:ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  show 1 ≤ (1 / (Fintype.card (Fin (L + 1)) : ℝ)) * ∑ v, U.moment ((SimpleGraph.pathGraph (L + 1)).degree v)
  rw [hcard, hsum, one_div, inv_mul_eq_div, le_div_iff₀ hpos, one_mul]
  exact h

/-- **`lem:path-L2`.**  For `k ≥ 4`, a graphon with `t(P_k,W) ≥ r^{k-1}` and `s = e(W) < r`
satisfies `∫∫ (W - r)² ≥ (2(k-1)r/(k-2))(r - s)`. -/
theorem path_L2 {k : ℕ} (hk : 4 ≤ k) [DecidableRel (SimpleGraph.pathGraph k).Adj] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {W : Graphon} (hW : Feasible (SimpleGraph.pathGraph k) r W)
    (hs : W.edgeDensity < r) :
    2 * (k - 1) * r / (k - 2) * (r - W.edgeDensity) ≤ ∫ z, (W.toFun z.1 z.2 - r) ^ 2 ∂gμ := by
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 1 := ⟨k - 1, by omega⟩
  have hL : 3 ≤ L := by omega
  have hLR : (3:ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hs0 : 0 ≤ W.edgeDensity := edgeDensity_nonneg W
  -- the feasibility hypothesis in the form `r^L ≤ t(P_{L+1},W)`
  have hcard : (SimpleGraph.pathGraph (L + 1)).edgeFinset.card = L := by
    simpa using Paths.card_edgeFinset_pathGraph (k := L + 1) (by omega)
  have hfeas : r ^ L ≤ W.tDensity (SimpleGraph.pathGraph (L + 1)) := by
    have := hW; unfold Feasible at this; rwa [hcard] at this
  have htpos : 0 < W.tDensity (SimpleGraph.pathGraph (L + 1)) :=
    lt_of_lt_of_le (pow_pos hr0 L) hfeas
  -- `ρ = t^{1/L} ≥ r`
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℝ,
      ρ = W.tDensity (SimpleGraph.pathGraph (L + 1)) ^ (1 / (L : ℝ)) := ⟨_, rfl⟩
  have hLne : (L : ℝ) ≠ 0 := by positivity
  have hrρ : r ≤ ρ := by
    have h1 : (r ^ L : ℝ) ^ (1 / (L : ℝ)) = r := by
      rw [← Real.rpow_natCast r L, ← Real.rpow_mul hr0.le]
      rw [mul_one_div, div_self hLne, Real.rpow_one]
    rw [hρdef, ← h1]
    exact Real.rpow_le_rpow (by positivity) hfeas (by positivity)
  -- the spectral inequality for the kernel of `W`
  have hM1 : (Kernel.ofGraphon W).moment 1 = W.edgeDensity := moment_one_eq _
  have htU : (Kernel.ofGraphon W).tDensity (SimpleGraph.pathGraph (L + 1))
      = W.tDensity (SimpleGraph.pathGraph (L + 1)) := Kernel.tDensity_ofGraphon W _
  have hspec := spectral_path_one (Kernel.ofGraphon W) hL (by rw [hM1]; exact hs0)
    (by rw [htU]; exact htpos)
  rw [htU, hM1, ← hρdef, moment_two_eq] at hspec
  simp only [Kernel.ofGraphon_apply] at hspec
  -- `∫ (W-r)² = M₂ - 2 r e(W) + r²`
  have hW2 : Integrable (fun z : ℝ × ℝ => W.toFun z.1 z.2 ^ 2) gμ :=
    W.integrable_comp (g := fun t => t ^ 2) (by fun_prop) (by fun_prop)
  have hint : ∫ z, (W.toFun z.1 z.2 - r) ^ 2 ∂gμ
      = (∫ z, W.toFun z.1 z.2 ^ 2 ∂gμ) - 2 * r * W.edgeDensity + r ^ 2 := by
    have hpt : ∀ z : ℝ × ℝ, (W.toFun z.1 z.2 - r) ^ 2
        = W.toFun z.1 z.2 ^ 2 - 2 * r * W.toFun z.1 z.2 + r ^ 2 := fun z => by ring
    have e1 : ∫ z, (W.toFun z.1 z.2 ^ 2 - 2 * r * W.toFun z.1 z.2 + r ^ 2) ∂gμ
        = (∫ z, (W.toFun z.1 z.2 ^ 2 - 2 * r * W.toFun z.1 z.2) ∂gμ)
          + ∫ _z : ℝ × ℝ, r ^ 2 ∂gμ :=
      integral_add (hW2.sub (W.integrable_self.const_mul (2 * r))) (integrable_const _)
    have e2 : ∫ z, (W.toFun z.1 z.2 ^ 2 - 2 * r * W.toFun z.1 z.2) ∂gμ
        = (∫ z, W.toFun z.1 z.2 ^ 2 ∂gμ) - ∫ z, 2 * r * W.toFun z.1 z.2 ∂gμ :=
      integral_sub hW2 (W.integrable_self.const_mul (2 * r))
    have e3 : ∫ z, 2 * r * W.toFun z.1 z.2 ∂gμ = 2 * r * W.edgeDensity :=
      integral_const_mul _ _
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), e1, e2, e3]
    simp
  -- the right-hand side of the spectral inequality is increasing in `ρ` for `ρ ≥ r > e(W)`
  have hfac : (0:ℝ) ≤ (ρ - r) * (((L : ℝ) + 1) * (ρ + r) - 2 * W.edgeDensity) := by
    refine mul_nonneg (by linarith) ?_
    nlinarith
  have hmono : ((L : ℝ) + 1) * r ^ 2 - 2 * W.edgeDensity * r
      ≤ ((L : ℝ) + 1) * ρ ^ 2 - 2 * W.edgeDensity * ρ := by nlinarith [hfac]
  have hQ : 2 * (L : ℝ) * r * (r - W.edgeDensity)
      ≤ ((L : ℝ) - 1) * ∫ z, (W.toFun z.1 z.2 - r) ^ 2 ∂gμ := by
    rw [hint]; nlinarith [hspec, hmono]
  push_cast
  rw [show (2:ℝ) * ((L : ℝ) + 1 - 1) * r = 2 * (L : ℝ) * r by ring,
    show ((L : ℝ) + 1 - 2) = (L : ℝ) - 1 by ring, div_mul_eq_mul_div,
    div_le_iff₀ (by linarith : (0:ℝ) < (L : ℝ) - 1)]
  linarith

/-- **`prop:long-path-strict`.**  `eq:path-strict-target` holds for `P_k` with `k ≥ 4`. -/
theorem long_path_strict {k : ℕ} (hk : 4 ≤ k) [DecidableRel (SimpleGraph.pathGraph k).Adj]
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    StrictTarget (SimpleGraph.pathGraph k) r := by
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 1 := ⟨k - 1, by omega⟩
  intro W hW hs
  have hk3 : 3 ≤ L + 1 := by omega
  have hc : 0 < Paths.quadCoeff r := Paths.quadCoeff_pos hr0 hr1
  have hκ := kappaStar_pathGraph_eq hk3 hr0 hr1
  have hL2 := path_L2 hk hr0 hr1 hW hs
  have hIp : W.Ip r = ∫ z, Jp r (W.toFun z.1 z.2) ∂gμ := rfl
  -- integrability of the two integrands
  have hJ : Integrable (fun z : ℝ × ℝ => Jp r (W.toFun z.1 z.2)) gμ :=
    W.integrable_comp (measurable_Jp r) (continuousOn_Jp_Icc hr0 hr1)
  have hQ : Integrable
      (fun z : ℝ × ℝ => Paths.quadCoeff r * (W.toFun z.1 z.2 - r) ^ 2) gμ :=
    (W.integrable_comp (g := fun t => (t - r) ^ 2) (by fun_prop) (by fun_prop)).const_mul _
  have hnn : ∀ z : ℝ × ℝ,
      0 ≤ Jp r (W.toFun z.1 z.2) - Paths.quadCoeff r * (W.toFun z.1 z.2 - r) ^ 2 :=
    fun z => sub_nonneg.mpr (Paths.quad_le_Jp hr0 hr1 (W.mem_Icc z.1 z.2))
  have hsplit : ∫ z, (Jp r (W.toFun z.1 z.2)
        - Paths.quadCoeff r * (W.toFun z.1 z.2 - r) ^ 2) ∂gμ
      = W.Ip r - Paths.quadCoeff r * ∫ z, (W.toFun z.1 z.2 - r) ^ 2 ∂gμ := by
    rw [integral_sub hJ hQ, integral_const_mul, hIp]
  have hΔ : 0 ≤ W.Ip r - Paths.quadCoeff r * ∫ z, (W.toFun z.1 z.2 - r) ^ 2 ∂gμ := by
    rw [← hsplit]; exact integral_nonneg hnn
  rcases hΔ.lt_or_eq with hpos | hzero
  · -- the pointwise inequality is strict on a set of positive measure
    rw [hκ]
    calc 2 * ((L + 1 : ℕ) - 1 : ℝ) * r / (((L + 1 : ℕ) : ℝ) - 2) * Paths.quadCoeff r
          * (r - W.edgeDensity)
        = Paths.quadCoeff r *
            (2 * (((L + 1 : ℕ) : ℝ) - 1) * r / (((L + 1 : ℕ) : ℝ) - 2) * (r - W.edgeDensity)) := by
          ring
      _ ≤ Paths.quadCoeff r * ∫ z, (W.toFun z.1 z.2 - r) ^ 2 ∂gμ :=
          mul_le_mul_of_nonneg_left hL2 hc.le
      _ < W.Ip r := by linarith
  · -- equality forces `W ∈ {r, 1-r}` almost everywhere, which is impossible
    exfalso
    have hint0 : ∫ z, (Jp r (W.toFun z.1 z.2)
        - Paths.quadCoeff r * (W.toFun z.1 z.2 - r) ^ 2) ∂gμ = 0 := by
      rw [hsplit]; linarith
    have hae := (integral_eq_zero_iff_of_nonneg hnn (hJ.sub hQ)).mp hint0
    have hval : ∀ᵐ z ∂gμ, W.toFun z.1 z.2 = r ∨ W.toFun z.1 z.2 = 1 - r := by
      filter_upwards [hae] with z hz
      have heq : Jp r (W.toFun z.1 z.2) = Paths.quadCoeff r * (W.toFun z.1 z.2 - r) ^ 2 := by
        simp only [Pi.zero_apply] at hz; linarith
      exact (Paths.Jp_eq_quad_iff hr0 hr1 (W.mem_Icc z.1 z.2)).mp heq
    rcases le_or_gt r (1 / 2) with hhalf | hhalf
    · -- `W ≥ r` almost everywhere, contradicting `e(W) < r`
      have hge : (fun _ : ℝ × ℝ => r) ≤ᵐ[gμ] fun z => W.toFun z.1 z.2 := by
        filter_upwards [hval] with z hz
        rcases hz with h | h
        · exact h.ge
        · rw [h]; linarith
      have hconst : ∫ _z : ℝ × ℝ, r ∂gμ = r := by simp
      have hmono := integral_mono_ae (integrable_const r) W.integrable_self hge
      rw [hconst] at hmono
      exact absurd hs (not_lt.mpr hmono)
    · -- `W ≤ r` almost everywhere, contradicting feasibility
      have hle : ∀ᵐ z ∂gμ, W.toFun z.1 z.2 ≤ r := by
        filter_upwards [hval] with z hz
        rcases hz with h | h
        · exact h.le
        · rw [h]; linarith
      have hL1 : 1 ≤ L := by omega
      have hb := Paths.tDensity_pathGraph_le_of_le W hr0.le hL1 hle
      have hcard : (SimpleGraph.pathGraph (L + 1)).edgeFinset.card = L := by
        simpa using Paths.card_edgeFinset_pathGraph (k := L + 1) (by omega)
      have hfeas : r ^ L ≤ W.tDensity (SimpleGraph.pathGraph (L + 1)) := by
        have h := hW; unfold Feasible at h; rwa [hcard] at h
      have hpow : r ^ (L - 1) * r = r ^ L := by
        rw [← pow_succ]; congr 1; omega
      have h1 : r ^ (L - 1) * W.edgeDensity < r ^ (L - 1) * r :=
        mul_lt_mul_of_pos_left hs (pow_pos hr0 (L - 1))
      rw [hpow] at h1
      linarith

/-- **`thm:paths`.**  For `k ≥ 3` and `r ∈ (0,1)`, `κ_{P_k}(r) = κ*_{P_k}(r)`,
`ℓ(p_{P_k}(r)) = ((k-2+2r)/((k-2)(1-2r))) ℓ(r)` for `r ≠ 1/2`,
`ℓ(p_{P_k}(1/2)) = -2(k-1)/(k-2)`, and `W ≡ r` is the unique minimizer at `p = p_{P_k}(r)`. -/
theorem paths {k : ℕ} (hk : 3 ≤ k) [DecidableRel (SimpleGraph.pathGraph k).Adj] {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    kappaH (SimpleGraph.pathGraph k) r = ENNReal.ofReal (kappaStar (SimpleGraph.pathGraph k) r) ∧
      (r ≠ 1 / 2 → logOdds (pH (SimpleGraph.pathGraph k) r)
        = (k - 2 + 2 * r) / ((k - 2) * (1 - 2 * r)) * logOdds r) ∧
      (r = 1 / 2 → logOdds (pH (SimpleGraph.pathGraph k) r) = -(2 * (k - 1) / (k - 2))) ∧
      ∀ W : Graphon, IsMinimizer (SimpleGraph.pathGraph k) (pH (SimpleGraph.pathGraph k) r) r W →
        W.IsConst r := by
  have hk3 : (3:ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  -- `eq:path-strict-target` for every `k ≥ 3`
  have hstrict : StrictTarget (SimpleGraph.pathGraph k) r := by
    rcases eq_or_lt_of_le hk with h3 | h4
    · subst h3; exact P3_strict hr0 hr1
    · exact long_path_strict (by omega) hr0 hr1
  have hΔ : 2 ≤ (SimpleGraph.pathGraph k).maxDegree := (Paths.maxDegree_pathGraph hk).ge
  have hm : 1 ≤ (SimpleGraph.pathGraph k).edgeFinset.card := by
    rw [Paths.card_edgeFinset_pathGraph (by omega)]; omega
  have hκ0 : 0 < kappaStar (SimpleGraph.pathGraph k) r :=
    (kappaStar_pos (SimpleGraph.pathGraph k) hΔ hr0 hr1).2.1
  -- `κ_H(r) ≥ κ*_H(r)` from the strict target, and `≤` from `thm:local-boundary`
  have hge : ENNReal.ofReal (kappaStar (SimpleGraph.pathGraph k) r)
      ≤ kappaH (SimpleGraph.pathGraph k) r := by
    unfold kappaH
    refine le_iInf₂ fun W hW => ENNReal.ofReal_le_ofReal ?_
    obtain ⟨hWf, hWe⟩ := hW
    rw [le_div_iff₀ (by linarith)]
    exact (hstrict W hWf hWe).le
  have hle := (local_boundary (SimpleGraph.pathGraph k) hΔ hr0 hr1).2.1
  have hkeq : kappaH (SimpleGraph.pathGraph k) r
      = ENNReal.ofReal (kappaStar (SimpleGraph.pathGraph k) r) := le_antisymm hle hge
  -- the phase boundary on the log-odds scale
  have hpHval : pH (SimpleGraph.pathGraph k) r
      = sigmoid (logOdds r - kappaStar (SimpleGraph.pathGraph k) r) := by
    unfold pH
    rw [if_neg (by rw [hkeq]; exact ENNReal.ofReal_ne_top), hkeq,
      ENNReal.toReal_ofReal hκ0.le]
  have hlog : logOdds (pH (SimpleGraph.pathGraph k) r)
      = logOdds r - kappaStar (SimpleGraph.pathGraph k) r := by
    rw [hpHval, logOdds_sigmoid]
  obtain ⟨hboundary, hhalf⟩ := path_local_boundary hk hr0 hr1
  refine ⟨hkeq, fun hr => ?_, fun hr => ?_, ?_⟩
  · rw [hlog, hboundary hr]
    have h2 : ((k : ℝ) - 2) ≠ 0 := by linarith
    have hrne : 2 * r - 1 ≠ 0 := fun h => hr (by linarith)
    have h1r : (1:ℝ) - 2 * r ≠ 0 := fun h => hr (by linarith)
    field_simp
    ring
  · rw [hlog, hhalf hr, hr]
    unfold logOdds
    norm_num
  · -- uniqueness of the minimizer at `p = p_H(r)`
    intro W hWmin
    by_contra hWc
    have hpH_lt : pH (SimpleGraph.pathGraph k) r < r :=
      ((kappa_positive (SimpleGraph.pathGraph k) hm hr0 hr1).2 hΔ).2
    have hpH_pos : 0 < pH (SimpleGraph.pathGraph k) r := by
      rw [hpHval]; exact (sigmoid_mem_Ioo _).1
    obtain ⟨-, hc⟩ :=
      (phase_characterization (SimpleGraph.pathGraph k) hm hpH_pos hpH_lt hr1).2.2 rfl
    obtain ⟨he, hratio⟩ := hc W hWmin hWc
    have hre : 0 < r - W.edgeDensity := by linarith
    have hratio' : W.Ip r / (r - W.edgeDensity) = kappaStar (SimpleGraph.pathGraph k) r := by
      rw [hkeq] at hratio
      exact (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (Ip_nonneg W hr0 hr1) hre.le)
        hκ0.le).mp hratio
    have hIp : W.Ip r = kappaStar (SimpleGraph.pathGraph k) r * (r - W.edgeDensity) := by
      rw [← hratio', div_mul_cancel₀ _ hre.ne']
    exact absurd hIp (hstrict W hWmin.1 he).ne'

/-- **`lem:finite-path`.**  Let `L ≥ 3` and `aᵢ ≥ 0` with `∑aᵢ ≤ 1`, `∑aᵢxᵢ ≥ 0`,
`∑aᵢxᵢ^L = 1`.  Then `(L-1)∑xᵢ² + 2∑aᵢxᵢ ≥ L + 1`. -/
theorem finite_path {L n : ℕ} (hL : 3 ≤ L) (x a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hsum : ∑ i, a i ≤ 1) (hmean : 0 ≤ ∑ i, a i * x i) (hpow : ∑ i, a i * x i ^ L = 1) :
    (L + 1 : ℝ) ≤ (L - 1) * ∑ i, x i ^ 2 + 2 * ∑ i, a i * x i :=
  Paths.finite_path_ineq hL x a ha hsum hmean hpow

/-- **`lem:two-point`.**  Let `L ≥ 4` be even and `a, b, U, V ≥ 0` with `a + b ≤ 1`,
`aU ≥ bV` and `aU^L + bV^L ≥ 1`.  Then `(L-1)(U² + V²) + 2(aU - bV) ≥ L + 1`. -/
theorem two_point {L : ℕ} (hL : 4 ≤ L) (hLeven : Even L) {a b U V : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hab : a + b ≤ 1) (hmean : b * V ≤ a * U)
    (hpow : 1 ≤ a * U ^ L + b * V ^ L) :
    (L + 1 : ℝ) ≤ (L - 1) * (U ^ 2 + V ^ 2) + 2 * (a * U - b * V) :=
  Paths.two_point_ineq hL hLeven ha hb hU hV hab hmean hpow

end UpperTailBoundary
