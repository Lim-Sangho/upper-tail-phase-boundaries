import UpperTailPhaseBoundaries.Stars.Support.StarGraph

/-!
# The counterexample to the degree-moment inequality (`prop:stars-fail-degree-moment`)

For a block `A = [0,a]` and `c > 0`, the kernel `U_a = c(1_{A×Aᶜ} + 1_{Aᶜ×A})` has

* `t(K_{1,k}, U_a) = c^k (a(1-a)^k + (1-a)a^k)`,
* `M_d(U_a) = c^d · 2a(1-a)` for every `d ≥ 1`.
-/

namespace UpperTailPhaseBoundaries.Stars

open UpperTailPhaseBoundaries MeasureTheory

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `t(H, cU) = c^{e(H)} t(H,U)`. -/
theorem tDensity_smul (H : SimpleGraph V) [DecidableRel H.Adj] (c : ℝ) (U : Kernel) :
    (c • U).tDensity H = c ^ H.edgeFinset.card * U.tDensity H := by
  unfold Kernel.tDensity
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  beta_reduce
  have hval : ∀ e : Sym2 V, edgeVal (c • U).toFun (c • U).symm' x e
      = c * edgeVal U.toFun U.symm' x e := by
    intro e
    induction e using Sym2.ind with | _ p q => rfl
  rw [Finset.prod_congr rfl (fun e _ => hval e), Finset.prod_mul_distrib, Finset.prod_const]

/-- The moment at a natural exponent is the ordinary power integral. -/
theorem moment_natCast (U : Kernel) (d : ℕ) :
    U.moment (d : ℝ) = ∫ z, U.toFun z.1 z.2 ^ d ∂gμ := by
  unfold Kernel.moment
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => Real.rpow_natCast _ d)

/-- The 0/1 "cross" graphon `1_{A×Aᶜ} + 1_{Aᶜ×A}` with `A = [0,a]`. -/
noncomputable def crossGraphon (a : ℝ) : Graphon :=
  bipodalGraphon (Set.Icc 0 a) measurableSet_Icc 0 1 0 ⟨le_rfl, zero_le_one⟩
    ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩

theorem crossGraphon_apply (a x y : ℝ) :
    (crossGraphon a).toFun x y = bipodalValue (Set.Icc 0 a) 0 1 0 (x, y) := rfl

/-- The degree function of the cross graphon. -/
theorem degree_crossGraphon {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (x : ℝ) :
    (crossGraphon a).degree x = if x ∈ Set.Icc (0:ℝ) a then 1 - a else a := by
  have hA : (unitμ (Set.Icc (0:ℝ) a)).toReal = a := unitμ_Icc_toReal ha0 ha1
  have hAc : (unitμ (Set.Icc (0:ℝ) a)ᶜ).toReal = 1 - a := by
    rw [prob_compl_eq_one_sub measurableSet_Icc, ENNReal.toReal_sub_of_le (by
        rw [← measure_univ (μ := unitμ)]; exact measure_mono (Set.subset_univ _)) (by simp), hA]
    simp
  show (∫ y, (crossGraphon a).toFun x y ∂unitμ) = _
  by_cases hx : x ∈ Set.Icc (0:ℝ) a
  · rw [if_pos hx]
    have hfun : ∀ y, (crossGraphon a).toFun x y
        = (Set.Icc (0:ℝ) a)ᶜ.indicator (fun _ => (1:ℝ)) y := by
      intro y
      rw [crossGraphon_apply]
      unfold bipodalValue
      simp only []
      rw [if_pos hx]
      by_cases hy : y ∈ Set.Icc (0:ℝ) a <;> simp [hy]
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun),
      integral_indicator_const _ measurableSet_Icc.compl]
    rw [smul_eq_mul, mul_one]
    exact hAc
  · rw [if_neg hx]
    have hfun : ∀ y, (crossGraphon a).toFun x y
        = (Set.Icc (0:ℝ) a).indicator (fun _ => (1:ℝ)) y := by
      intro y
      rw [crossGraphon_apply]
      unfold bipodalValue
      simp only []
      rw [if_neg hx]
      by_cases hy : y ∈ Set.Icc (0:ℝ) a <;> simp [hy]
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun),
      integral_indicator_const _ measurableSet_Icc]
    rw [smul_eq_mul, mul_one]
    exact hA

/-- The edge density of the cross graphon. -/
theorem edgeDensity_crossGraphon {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (crossGraphon a).edgeDensity = 2 * a * (1 - a) := by
  have h := bipodalGraphon_edgeDensity (Set.Icc 0 a) measurableSet_Icc 0 1 0
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩
  rw [unitμ_Icc_toReal ha0 ha1] at h
  rw [show (crossGraphon a).edgeDensity = (bipodalGraphon (Set.Icc 0 a) measurableSet_Icc 0 1 0
      ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ⟨le_rfl, zero_le_one⟩).edgeDensity from rfl, h]
  ring

/-- The cross graphon takes only the values `0` and `1`. -/
theorem crossGraphon_pow {a : ℝ} {d : ℕ} (hd : d ≠ 0) (x y : ℝ) :
    ((crossGraphon a).toFun x y) ^ d = (crossGraphon a).toFun x y := by
  rw [crossGraphon_apply]
  unfold bipodalValue
  simp only []
  split_ifs <;> simp [zero_pow hd]

/-- Integral of a two-valued step function on the block `[0,a]`. -/
theorem integral_ite_Icc {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (u v : ℝ) :
    ∫ x, (if x ∈ Set.Icc (0:ℝ) a then u else v) ∂unitμ = a * u + (1 - a) * v := by
  have hA : (unitμ (Set.Icc (0:ℝ) a)).toReal = a := unitμ_Icc_toReal ha0 ha1
  have hAc : (unitμ (Set.Icc (0:ℝ) a)ᶜ).toReal = 1 - a := by
    rw [prob_compl_eq_one_sub measurableSet_Icc, ENNReal.toReal_sub_of_le (by
        rw [← measure_univ (μ := unitμ)]; exact measure_mono (Set.subset_univ _)) (by simp), hA]
    simp
  have hpt : ∀ x : ℝ, (if x ∈ Set.Icc (0:ℝ) a then u else v)
      = (Set.Icc (0:ℝ) a).indicator (fun _ => u) x
        + (Set.Icc (0:ℝ) a)ᶜ.indicator (fun _ => v) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0:ℝ) a <;> simp [hx]
  have hi1 : Integrable ((Set.Icc (0:ℝ) a).indicator (fun _ => u)) unitμ :=
    (integrable_const u).indicator measurableSet_Icc
  have hi2 : Integrable ((Set.Icc (0:ℝ) a)ᶜ.indicator (fun _ => v)) unitμ :=
    (integrable_const v).indicator measurableSet_Icc.compl
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_add hi1 hi2,
    integral_indicator_const _ measurableSet_Icc,
    integral_indicator_const _ measurableSet_Icc.compl]
  simp only [smul_eq_mul]
  rw [show unitμ.real (Set.Icc (0:ℝ) a) = a from hA,
    show unitμ.real (Set.Icc (0:ℝ) a)ᶜ = 1 - a from hAc]

/-- The counterexample kernel `U_a = c(1_{A×Aᶜ} + 1_{Aᶜ×A})` of
`prop:stars-fail-degree-moment`. -/
noncomputable def crossKernel (a c : ℝ) : Kernel := c • Kernel.ofGraphon (crossGraphon a)

theorem crossKernel_apply (a c x y : ℝ) :
    (crossKernel a c).toFun x y = c * (crossGraphon a).toFun x y := rfl

theorem crossKernel_nonneg {a c : ℝ} (hc : 0 ≤ c) (x y : ℝ) :
    0 ≤ (crossKernel a c).toFun x y :=
  mul_nonneg hc ((crossGraphon a).nonneg' x y)

/-- `M_d(U_a) = c^d · 2a(1-a)` for `d ≥ 1`. -/
theorem moment_crossKernel {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {d : ℕ} (hd : d ≠ 0) :
    (crossKernel a c).moment (d : ℝ) = c ^ d * (2 * a * (1 - a)) := by
  rw [moment_natCast]
  have hpt : ∀ z : ℝ × ℝ, (crossKernel a c).toFun z.1 z.2 ^ d
      = c ^ d * (crossGraphon a).toFun z.1 z.2 := by
    intro z
    rw [crossKernel_apply, mul_pow, crossGraphon_pow hd]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
    show (∫ z, (crossGraphon a).toFun z.1 z.2 ∂gμ) = (crossGraphon a).edgeDensity from rfl,
    edgeDensity_crossGraphon ha0 ha1]

/-- `t(K_{1,k}, U_a) = c^k (a(1-a)^k + (1-a)a^k)`. -/
theorem tDensity_crossKernel {k : ℕ} [DecidableRel (completeBipartiteGraph (Fin 1) (Fin k)).Adj]
    {a c : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    (crossKernel a c).tDensity (completeBipartiteGraph (Fin 1) (Fin k))
      = c ^ k * (a * (1 - a) ^ k + (1 - a) * a ^ k) := by
  unfold crossKernel
  rw [tDensity_smul, card_edgeFinset_star, Kernel.tDensity_ofGraphon, tDensity_star]
  congr 1
  have hpt : ∀ x : ℝ, (crossGraphon a).degree x ^ k
      = if x ∈ Set.Icc (0:ℝ) a then (1 - a) ^ k else a ^ k := by
    intro x
    rw [degree_crossGraphon ha0 ha1]
    by_cases hx : x ∈ Set.Icc (0:ℝ) a <;> simp [hx]
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), integral_ite_Icc ha0 ha1]

end UpperTailPhaseBoundaries.Stars
