import UpperTailPhaseBoundaries.Families.Support.Ladders

/-!
# `lem:grid-transfer`: the Hilbert–Schmidt bound for the grid transfer operator

For the transfer operator `T_k` of `lem:grid-transfer` (the kernel `ladderKernel U (P_k)` of
`Families/Support/Ladders.lean`), this file proves
`‖T_k‖_HS² ≤ M_3(U)^{4/3} M_4(U)^{(2k-5)/2} R`, `R = ∫ d_{U,3}^{4/3}`.

The paper integrates out the two end rungs `(x₁,y₁)` and `(x_k,y_k)` and applies Finner's
inequality to the rest.  Here the same bound is obtained by a second transfer operator, now
along the rungs: `‖T_k‖_HS² = ∫ τ(x)τ(y)χ(x,y)²` is the iterated kernel integral
`⟨φ, S^{k-1} φ⟩` on `[0,1]²` with `φ(p) = U(p₁,p₂)` and the symmetric kernel
`S(p,q) = φ(p) U(p₁,q₁) U(p₂,q₂) φ(q)` (`grid_hs_eq_pairPow`).  Then `ladderPow_le_hs` gives
`⟨φ, S^{k-1} φ⟩ ≤ ‖S‖_HS^{k-3} ⟨φ, S² φ⟩`, and two applications of Hölder's inequality on
`[0,1]²` give `‖S‖_HS ≤ M_4(U)` (`grid_pair_hs_sq_le`) and
`⟨φ, S² φ⟩ ≤ M_3(U)^{4/3} M_4(U)^{1/2} R` (`grid_pair_pow_two_le`), which is the bound of
the paper for `k = 3`.
-/

namespace UpperTailPhaseBoundaries.Families

open MeasureTheory SimpleGraph Set
open scoped ENNReal

/-! ## Hölder's inequality on `[0,1]` and `[0,1]²` -/

/-- **Hölder's inequality** for nonnegative bounded measurable functions. -/
theorem grid_holder {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f g : α → ℝ} (hf : ladderBdd f) (hg : ladderBdd g) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∫ x, f x * g x ∂ν ≤ (∫ x, f x ^ p ∂ν) ^ (1 / p) * (∫ x, g x ^ q ∂ν) ^ (1 / q) :=
  integral_mul_le_Lp_mul_Lq_of_nonneg hpq (Filter.Eventually.of_forall hf.2.1)
    (Filter.Eventually.of_forall hg.2.1) (ladderBdd_memLp hf _) (ladderBdd_memLp hg _)

/-- **Hölder's inequality on `[0,1]²` against a product**:
`∫ h(z) f(z₁) g(z₂) ≤ ‖h‖_p ‖f‖_q ‖g‖_q`.  This is Finner's inequality for two variables and
three factors. -/
theorem grid_holder_pair {h : ℝ × ℝ → ℝ} {f g : ℝ → ℝ} (hh : ladderBdd h) (hf : ladderBdd f)
    (hg : ladderBdd g) {p q : ℝ} (hpq : p.HolderConjugate q) :
    ∫ z, h z * (f z.1 * g z.2) ∂gμ
      ≤ (∫ z, h z ^ p ∂gμ) ^ (1 / p) *
        ((∫ a, f a ^ q ∂unitμ) ^ (1 / q) * (∫ b, g b ^ q ∂unitμ) ^ (1 / q)) := by
  have hfg : ladderBdd fun z : ℝ × ℝ => f z.1 * g z.2 :=
    ladderBdd_mul (ladderBdd_comp hf measurable_fst) (ladderBdd_comp hg measurable_snd)
  refine (grid_holder hh hfg hpq).trans (le_of_eq ?_)
  congr 1
  have e : ∫ z : ℝ × ℝ, (f z.1 * g z.2) ^ q ∂gμ
      = (∫ a, f a ^ q ∂unitμ) * (∫ b, g b ^ q ∂unitμ) := by
    rw [gμ, ← integral_prod_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    exact Real.mul_rpow (hf.2.1 _) (hg.2.1 _)
  rw [e, Real.mul_rpow (integral_nonneg fun a => Real.rpow_nonneg (hf.2.1 a) q)
    (integral_nonneg fun b => Real.rpow_nonneg (hg.2.1 b) q)]

/-- A kernel evaluated along two measurable maps is nonnegative, bounded and measurable. -/
theorem grid_bdd_kernel {α : Type*} [MeasurableSpace α] (U : Kernel)
    (hU : ∀ x y, 0 ≤ U.toFun x y) {u v : α → ℝ} (hu : Measurable u) (hv : Measurable v) :
    ladderBdd fun z => U.toFun (u z) (v z) := by
  obtain ⟨C, -, hC⟩ := kernel_exists_bound U
  exact ⟨U.meas'.comp (hu.prodMk hv), fun z => hU _ _,
    ⟨C, fun z => (le_abs_self _).trans (hC _ _)⟩⟩

/-- `(t^a)^b = t^(ab)` for `t ≥ 0`. -/
theorem grid_rpow_rpow {t : ℝ} (ht : 0 ≤ t) (a b : ℝ) : (t ^ a) ^ b = t ^ (a * b) :=
  (Real.rpow_mul ht a b).symm

/-- `(t^n)^b = t^(nb)` for `t ≥ 0` and a natural `n`. -/
theorem grid_pow_rpow {t : ℝ} (ht : 0 ≤ t) (n : ℕ) (b : ℝ) : (t ^ n) ^ b = t ^ ((n : ℝ) * b) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht]

/-! ## The transfer operator along the rungs -/

/-- `φ(p) = U(p₁,p₂)`, the weight of one rung `p = (x_i, y_i)`. -/
noncomputable def gridPhiP (U : Kernel) (p : ℝ × ℝ) : ℝ := U.toFun p.1 p.2

/-- `Q(p,q) = U(p₁,q₁) U(p₂,q₂)`, the weight between two consecutive rungs. -/
noncomputable def gridQP (U : Kernel) (p q : ℝ × ℝ) : ℝ := U.toFun p.1 q.1 * U.toFun p.2 q.2

/-- The symmetric kernel `S(p,q) = φ(p) Q(p,q) φ(q)` on `[0,1]²`. -/
noncomputable def gridKP (U : Kernel) (p q : ℝ × ℝ) : ℝ :=
  gridPhiP U p * gridQP U p q * gridPhiP U q

/-- `φ` is nonnegative, bounded and measurable. -/
theorem gridPhiP_bdd (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) : ladderBdd (gridPhiP U) :=
  grid_bdd_kernel U hU measurable_fst measurable_snd

/-- `S` is a nonnegative bounded measurable kernel on `[0,1]²`. -/
theorem gridKP_ker (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) : ladderKer (gridKP U) := by
  have h : ladderBdd fun z : (ℝ × ℝ) × (ℝ × ℝ) => gridKP U z.1 z.2 :=
    ladderBdd_mul (ladderBdd_mul (ladderBdd_comp (gridPhiP_bdd U hU) measurable_fst)
      (ladderBdd_mul (grid_bdd_kernel U hU (measurable_fst.comp measurable_fst)
          (measurable_fst.comp measurable_snd))
        (grid_bdd_kernel U hU (measurable_snd.comp measurable_fst)
          (measurable_snd.comp measurable_snd))))
      (ladderBdd_comp (gridPhiP_bdd U hU) measurable_snd)
  obtain ⟨hm, hnn, C, hC⟩ := h
  exact ⟨hm, fun p q => hnn (p, q), ⟨C, fun p q => hC (p, q)⟩⟩

/-- `S` is symmetric. -/
theorem gridKP_symm (U : Kernel) (p q : ℝ × ℝ) : gridKP U p q = gridKP U q p := by
  unfold gridKP gridQP
  rw [U.symm' p.1 q.1, U.symm' p.2 q.2]
  ring


/-- `d_{U,r}(x)^s` is nonnegative, bounded and measurable. -/
theorem grid_degreeMoment_rpow_bdd (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) : ladderBdd fun x => U.degreeMoment r x ^ s :=
  ladderBdd_rpow (ladder_degreeMoment_bdd U hU hr) hs

/-- **`‖S‖_HS ≤ M_4(U)`**: two applications of Hölder's inequality with exponents `2, 2` on
`[0,1]²`. -/
theorem grid_pair_hs_sq_le (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) :
    ladderHS (gridKP U) gμ ^ 2 ≤ U.moment 4 ^ 2 := by
  have hC0 : 0 ≤ U.moment 4 := U.moment_nonneg hU 4
  have h22 : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have hd4 : ∀ x, 0 ≤ U.degreeMoment 4 x := kernel_degreeMoment_nonneg U hU 4
  have hsq : ∀ z : ℝ, 0 ≤ z → (z ^ 2) ^ (2:ℝ) = z ^ (4:ℝ) := fun z hz => by
    rw [grid_pow_rpow hz]; norm_num
  -- the inner Hölder step
  have hinner : ∀ p : ℝ × ℝ, ∫ q, gridKP U p q ^ 2 ∂gμ
      ≤ gridPhiP U p ^ 2 * (U.moment 4 ^ (1/2:ℝ) *
        (U.degreeMoment 4 p.1 ^ (1/2:ℝ) * U.degreeMoment 4 p.2 ^ (1/2:ℝ))) := by
    intro p
    have hh : ladderBdd fun q : ℝ × ℝ => gridPhiP U q ^ 2 := ladderBdd_sq (gridPhiP_bdd U hU)
    have hf : ladderBdd fun a => U.toFun p.1 a ^ 2 :=
      ladderBdd_sq (grid_bdd_kernel U hU measurable_const measurable_id)
    have hg : ladderBdd fun b => U.toFun p.2 b ^ 2 :=
      ladderBdd_sq (grid_bdd_kernel U hU measurable_const measurable_id)
    have h := grid_holder_pair hh hf hg h22
    have e1 : ∫ q, gridKP U p q ^ 2 ∂gμ
        = gridPhiP U p ^ 2 *
          ∫ q, gridPhiP U q ^ 2 * (U.toFun p.1 q.1 ^ 2 * U.toFun p.2 q.2 ^ 2) ∂gμ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      simp only [gridKP, gridQP]; ring
    have e2 : ∫ q, (gridPhiP U q ^ 2) ^ (2:ℝ) ∂gμ = U.moment 4 := by
      unfold Kernel.moment
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      exact hsq _ (hU _ _)
    have e3 : ∀ x, ∫ a, (U.toFun x a ^ 2) ^ (2:ℝ) ∂unitμ = U.degreeMoment 4 x := by
      intro x
      unfold Kernel.degreeMoment
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      exact hsq _ (hU _ _)
    rw [e2, e3, e3] at h
    rw [e1]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  -- the outer Hölder step
  have hb : ladderBdd fun p : ℝ × ℝ => gridPhiP U p ^ 2 *
      (U.degreeMoment 4 p.1 ^ (1/2:ℝ) * U.degreeMoment 4 p.2 ^ (1/2:ℝ)) :=
    ladderBdd_mul (ladderBdd_sq (gridPhiP_bdd U hU))
      (ladderBdd_mul (ladderBdd_comp (grid_degreeMoment_rpow_bdd U hU (by norm_num) (by norm_num))
        measurable_fst)
        (ladderBdd_comp (grid_degreeMoment_rpow_bdd U hU (by norm_num) (by norm_num))
          measurable_snd))
  have houter : ∫ p, gridPhiP U p ^ 2 *
        (U.degreeMoment 4 p.1 ^ (1/2:ℝ) * U.degreeMoment 4 p.2 ^ (1/2:ℝ)) ∂gμ
      ≤ U.moment 4 ^ (1/2:ℝ) * (U.moment 4 ^ (1/2:ℝ) * U.moment 4 ^ (1/2:ℝ)) := by
    have h := grid_holder_pair (ladderBdd_sq (gridPhiP_bdd U hU))
      (grid_degreeMoment_rpow_bdd U hU (r := 4) (s := 1/2) (by norm_num) (by norm_num))
      (grid_degreeMoment_rpow_bdd U hU (r := 4) (s := 1/2) (by norm_num) (by norm_num)) h22
    have e2 : ∫ q, (gridPhiP U q ^ 2) ^ (2:ℝ) ∂gμ = U.moment 4 := by
      unfold Kernel.moment
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      exact hsq _ (hU _ _)
    have e3 : ∫ a, (U.degreeMoment 4 a ^ (1/2:ℝ)) ^ (2:ℝ) ∂unitμ = U.moment 4 := by
      rw [ladder_moment_eq U hU (r := 4) (by norm_num)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      show (U.degreeMoment 4 a ^ (1/2:ℝ)) ^ (2:ℝ) = U.degreeMoment 4 a
      rw [grid_rpow_rpow (hd4 a)]; norm_num
    rw [e2, e3] at h
    exact h
  rw [ladderHS_sq (gridKP_ker U hU)]
  calc ∫ p, (∫ q, gridKP U p q ^ 2 ∂gμ) ∂gμ
      ≤ ∫ p, gridPhiP U p ^ 2 * (U.moment 4 ^ (1/2:ℝ) *
          (U.degreeMoment 4 p.1 ^ (1/2:ℝ) * U.degreeMoment 4 p.2 ^ (1/2:ℝ))) ∂gμ := by
        refine integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun p => integral_nonneg fun q => by positivity) ?_
          (Filter.Eventually.of_forall hinner)
        have hb' := ladderBdd_integrable (ν := gμ) hb
        refine (hb'.const_mul (U.moment 4 ^ (1/2:ℝ))).congr
          (Filter.Eventually.of_forall fun p => ?_)
        simp only; ring
    _ = U.moment 4 ^ (1/2:ℝ) * ∫ p, gridPhiP U p ^ 2 *
          (U.degreeMoment 4 p.1 ^ (1/2:ℝ) * U.degreeMoment 4 p.2 ^ (1/2:ℝ)) ∂gμ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
        simp only; ring
    _ ≤ U.moment 4 ^ (1/2:ℝ) * (U.moment 4 ^ (1/2:ℝ) * (U.moment 4 ^ (1/2:ℝ) * U.moment 4 ^ (1/2:ℝ))) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = U.moment 4 ^ 2 := by
        have hc : U.moment 4 ^ (1/2:ℝ) * U.moment 4 ^ (1/2:ℝ) = U.moment 4 := by
          rw [← Real.rpow_add' hC0 (by norm_num)]; norm_num
        calc U.moment 4 ^ (1/2:ℝ) * (U.moment 4 ^ (1/2:ℝ) * (U.moment 4 ^ (1/2:ℝ) * U.moment 4 ^ (1/2:ℝ)))
            = (U.moment 4 ^ (1/2:ℝ) * U.moment 4 ^ (1/2:ℝ)) *
              (U.moment 4 ^ (1/2:ℝ) * U.moment 4 ^ (1/2:ℝ)) := by ring
          _ = U.moment 4 ^ 2 := by rw [hc]; ring


/-- **`⟨φ, S² φ⟩ ≤ M_3(U)^{4/3} M_4(U)^{1/2} R`** with `R = ∫ d_{U,3}^{4/3}`: Hölder's
inequality with exponents `3/2, 3, 3` for `S φ`, then with exponents `2, 2, 2`. -/
theorem grid_pair_pow_two_le (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) :
    ladderPow (gridKP U) gμ (gridPhiP U) (gridPhiP U) 2
      ≤ U.moment 3 ^ (4/3:ℝ) * U.moment 4 ^ (1/2:ℝ) *
        ∫ x, U.degreeMoment 3 x ^ (4/3:ℝ) ∂unitμ := by
  have hB0 : 0 ≤ U.moment 3 := U.moment_nonneg hU 3
  have hC0 : 0 ≤ U.moment 4 := U.moment_nonneg hU 4
  have hd3 : ∀ x, 0 ≤ U.degreeMoment 3 x := kernel_degreeMoment_nonneg U hU 3
  have hR0 : 0 ≤ ∫ x, U.degreeMoment 3 x ^ (4/3:ℝ) ∂unitμ :=
    integral_nonneg fun x => Real.rpow_nonneg (hd3 x) _
  have h32 : Real.HolderConjugate (3/2) 3 := by constructor <;> norm_num
  have h22 : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have hphi := gridPhiP_bdd U hU
  -- `S φ = φ · G`
  obtain ⟨G, hG⟩ : ∃ G : ℝ × ℝ → ℝ, G = fun q =>
      ∫ p, gridPhiP U p ^ 2 * (U.toFun q.1 p.1 * U.toFun q.2 p.2) ∂gμ := ⟨_, rfl⟩
  have hSphi : ∀ q, ladderOp (gridKP U) gμ (gridPhiP U) q = gridPhiP U q * G q := by
    intro q
    rw [hG]
    show (∫ p, gridKP U q p * gridPhiP U p ∂gμ) = _
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
    simp only [gridKP, gridQP]; ring
  have hG0 : ∀ q, 0 ≤ G q := fun q => by
    rw [hG]; exact integral_nonneg fun p => by
      have := hU q.1 p.1; have := hU q.2 p.2; positivity
  -- the bound on `G`
  have hGle : ∀ q, G q ≤ U.moment 3 ^ (2/3:ℝ) *
      (U.degreeMoment 3 q.1 ^ (1/3:ℝ) * U.degreeMoment 3 q.2 ^ (1/3:ℝ)) := by
    intro q
    have hf1 : ladderBdd fun a => U.toFun q.1 a :=
      grid_bdd_kernel U hU measurable_const measurable_id
    have hf2 : ladderBdd fun b => U.toFun q.2 b :=
      grid_bdd_kernel U hU measurable_const measurable_id
    have h := grid_holder_pair (ladderBdd_sq hphi) hf1 hf2 h32
    have e2 : ∫ p, (gridPhiP U p ^ 2) ^ (3/2:ℝ) ∂gμ = U.moment 3 := by
      unfold Kernel.moment
      refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
      show (gridPhiP U p ^ 2) ^ (3/2:ℝ) = U.toFun p.1 p.2 ^ (3:ℝ)
      rw [grid_pow_rpow (hphi.2.1 p)]; norm_num; rfl
    have e3 : ∀ x, ∫ a, U.toFun x a ^ (3:ℝ) ∂unitμ = U.degreeMoment 3 x := fun x => rfl
    rw [e2, e3, e3] at h
    rw [hG]
    refine h.trans (le_of_eq ?_)
    norm_num
  -- the square of `S φ`
  have hsq : ∀ q, ladderOp (gridKP U) gμ (gridPhiP U) q * ladderOp (gridKP U) gμ (gridPhiP U) q
      ≤ U.moment 3 ^ (4/3:ℝ) * (gridPhiP U q ^ 2 *
        (U.degreeMoment 3 q.1 ^ (2/3:ℝ) * U.degreeMoment 3 q.2 ^ (2/3:ℝ))) := by
    intro q
    rw [hSphi q]
    have h1 := pow_le_pow_left₀ (hG0 q) (hGle q) 2
    have e : (U.moment 3 ^ (2/3:ℝ) *
        (U.degreeMoment 3 q.1 ^ (1/3:ℝ) * U.degreeMoment 3 q.2 ^ (1/3:ℝ))) ^ 2
        = U.moment 3 ^ (4/3:ℝ) *
          (U.degreeMoment 3 q.1 ^ (2/3:ℝ) * U.degreeMoment 3 q.2 ^ (2/3:ℝ)) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (U.degreeMoment 3 q.1 ^ _),
        ← Real.rpow_natCast (U.degreeMoment 3 q.2 ^ _), ← Real.rpow_mul hB0,
        ← Real.rpow_mul (hd3 _), ← Real.rpow_mul (hd3 _)]
      norm_num
    rw [e] at h1
    calc gridPhiP U q * G q * (gridPhiP U q * G q) = gridPhiP U q ^ 2 * G q ^ 2 := by ring
      _ ≤ gridPhiP U q ^ 2 * (U.moment 3 ^ (4/3:ℝ) *
          (U.degreeMoment 3 q.1 ^ (2/3:ℝ) * U.degreeMoment 3 q.2 ^ (2/3:ℝ))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  -- the outer Hölder step
  have hb : ladderBdd fun q : ℝ × ℝ => gridPhiP U q ^ 2 *
      (U.degreeMoment 3 q.1 ^ (2/3:ℝ) * U.degreeMoment 3 q.2 ^ (2/3:ℝ)) :=
    ladderBdd_mul (ladderBdd_sq hphi)
      (ladderBdd_mul (ladderBdd_comp (grid_degreeMoment_rpow_bdd U hU (by norm_num) (by norm_num))
        measurable_fst)
        (ladderBdd_comp (grid_degreeMoment_rpow_bdd U hU (by norm_num) (by norm_num))
          measurable_snd))
  have houter : ∫ q, gridPhiP U q ^ 2 *
        (U.degreeMoment 3 q.1 ^ (2/3:ℝ) * U.degreeMoment 3 q.2 ^ (2/3:ℝ)) ∂gμ
      ≤ U.moment 4 ^ (1/2:ℝ) * ((∫ x, U.degreeMoment 3 x ^ (4/3:ℝ) ∂unitμ) ^ (1/2:ℝ) *
          (∫ x, U.degreeMoment 3 x ^ (4/3:ℝ) ∂unitμ) ^ (1/2:ℝ)) := by
    have h := grid_holder_pair (ladderBdd_sq hphi)
      (grid_degreeMoment_rpow_bdd U hU (r := 3) (s := 2/3) (by norm_num) (by norm_num))
      (grid_degreeMoment_rpow_bdd U hU (r := 3) (s := 2/3) (by norm_num) (by norm_num)) h22
    have e2 : ∫ q, (gridPhiP U q ^ 2) ^ (2:ℝ) ∂gμ = U.moment 4 := by
      unfold Kernel.moment
      refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
      show (gridPhiP U q ^ 2) ^ (2:ℝ) = U.toFun q.1 q.2 ^ (4:ℝ)
      rw [grid_pow_rpow (hphi.2.1 q)]; norm_num; rfl
    have e3 : ∫ a, (U.degreeMoment 3 a ^ (2/3:ℝ)) ^ (2:ℝ) ∂unitμ
        = ∫ x, U.degreeMoment 3 x ^ (4/3:ℝ) ∂unitμ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
      show (U.degreeMoment 3 a ^ (2/3:ℝ)) ^ (2:ℝ) = U.degreeMoment 3 a ^ (4/3:ℝ)
      rw [grid_rpow_rpow (hd3 a)]; norm_num
    rw [e2, e3] at h
    exact h
  rw [ladderPow_two (gridKP_ker U hU) (gridKP_symm U) hphi]
  calc ∫ q, ladderOp (gridKP U) gμ (gridPhiP U) q * ladderOp (gridKP U) gμ (gridPhiP U) q ∂gμ
      ≤ ∫ q, U.moment 3 ^ (4/3:ℝ) * (gridPhiP U q ^ 2 *
          (U.degreeMoment 3 q.1 ^ (2/3:ℝ) * U.degreeMoment 3 q.2 ^ (2/3:ℝ))) ∂gμ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun q => ?_)
          ((ladderBdd_integrable hb).const_mul _) (Filter.Eventually.of_forall hsq)
        have := (ladderOp_bdd (μ := gμ) (gridKP_ker U hU) hphi).2.1 q
        show 0 ≤ ladderOp (gridKP U) gμ (gridPhiP U) q * ladderOp (gridKP U) gμ (gridPhiP U) q
        positivity
    _ = U.moment 3 ^ (4/3:ℝ) * ∫ q, gridPhiP U q ^ 2 *
          (U.degreeMoment 3 q.1 ^ (2/3:ℝ) * U.degreeMoment 3 q.2 ^ (2/3:ℝ)) ∂gμ :=
        integral_const_mul _ _
    _ ≤ U.moment 3 ^ (4/3:ℝ) * (U.moment 4 ^ (1/2:ℝ) *
          ((∫ x, U.degreeMoment 3 x ^ (4/3:ℝ) ∂unitμ) ^ (1/2:ℝ) *
            (∫ x, U.degreeMoment 3 x ^ (4/3:ℝ) ∂unitμ) ^ (1/2:ℝ))) :=
        mul_le_mul_of_nonneg_left houter (by positivity)
    _ = _ := by
        rw [← Real.rpow_add' hR0 (by norm_num)]
        norm_num
        ring


/-! ## `‖T_k‖_HS²` as an iterated integral along the rungs -/

/-- The edges of `P_{m+1}` are the consecutive pairs `{i, i+1}`. -/
theorem grid_edgeFinset_pathGraph (m : ℕ) [DecidableRel (pathGraph (m + 1)).Adj] :
    (pathGraph (m + 1)).edgeFinset
      = Finset.image (fun i : Fin m => s(i.castSucc, i.succ)) Finset.univ := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    have ha : a.val < m + 1 := a.isLt
    have hb : b.val < m + 1 := b.isLt
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
      Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ]
    constructor
    · rintro (h | h)
      · exact ⟨⟨a.val, by omega⟩, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨⟨b.val, by omega⟩, Or.inr ⟨rfl, h⟩⟩
    · rintro ⟨i, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;> omega

/-- **The column weight of a path**: `τ(x) = ∏_{i<m} U(x_i, x_{i+1})` for `P_{m+1}`. -/
theorem grid_ladderTau_path (U : Kernel) (m : ℕ) [DecidableRel (pathGraph (m + 1)).Adj]
    (x : Fin (m + 1) → ℝ) :
    ladderTau U (pathGraph (m + 1)) x = ∏ i : Fin m, U.toFun (x i.castSucc) (x i.succ) := by
  unfold ladderTau
  rw [grid_edgeFinset_pathGraph m, Finset.prod_image]
  · rfl
  · intro i _ j _ h
    simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
    exact Fin.ext (by omega)

/-- The telescoping identity `a₀ ∏_j (a_j b_j a_{j+1}) a_m = (∏_i a_i²) ∏_j b_j`. -/
theorem grid_telescope {m : ℕ} (a : Fin (m + 1) → ℝ) (b : Fin m → ℝ) :
    a 0 * (∏ j : Fin m, (a j.castSucc * b j * a j.succ)) * a (Fin.last m)
      = (∏ i, a i ^ 2) * ∏ j, b j := by
  have hcs : (∏ j : Fin m, a j.castSucc) * a (Fin.last m) = ∏ i, a i :=
    (Fin.prod_univ_castSucc a).symm
  have hsucc : a 0 * ∏ j : Fin m, a j.succ = ∏ i, a i := (Fin.prod_univ_succ a).symm
  calc a 0 * (∏ j : Fin m, (a j.castSucc * b j * a j.succ)) * a (Fin.last m)
      = ((∏ j : Fin m, a j.castSucc) * a (Fin.last m)) * (a 0 * ∏ j : Fin m, a j.succ) *
          ∏ j, b j := by
        simp only [Finset.prod_mul_distrib]; ring
    _ = (∏ i, a i ^ 2) * ∏ j, b j := by
        rw [hcs, hsucc, ← Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl fun i _ => by ring

/-- **`‖T_{m+1}‖_HS² = ⟨φ, S^m φ⟩`**: the Hilbert–Schmidt norm of the grid transfer operator of
width `m+1` is the iterated kernel integral of the rung kernel `S` over `m+1` rungs. -/
theorem grid_hs_eq_pairPow (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (m : ℕ)
    [DecidableRel (pathGraph (m + 1)).Adj] :
    ladderHS (ladderKernel U (pathGraph (m + 1))) (Measure.pi fun _ : Fin (m + 1) => unitμ) ^ 2
      = ladderPow (gridKP U) gμ (gridPhiP U) (gridPhiP U) m := by
  have hmp := measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin (m + 1))
    (fun _ => unitμ) (fun _ => unitμ)
  have hK2 : ∀ x y : Fin (m + 1) → ℝ, ladderKernel U (pathGraph (m + 1)) x y ^ 2
      = ladderTau U (pathGraph (m + 1)) x *
        (ladderTau U (pathGraph (m + 1)) y * ladderChi U x y ^ 2) := by
    intro x y
    have h : ladderKernel U (pathGraph (m + 1)) x y ^ 2
        = (ladderPhi U (pathGraph (m + 1)) x * ladderPhi U (pathGraph (m + 1)) x) *
          ((ladderPhi U (pathGraph (m + 1)) y * ladderPhi U (pathGraph (m + 1)) y) *
            ladderChi U x y ^ 2) := by
      rw [ladderKernel]; ring
    rw [h, ladderPhi_sq U hU _ x, ladderPhi_sq U hU _ y]
  rw [ladderHS, Real.sq_sqrt (integral_nonneg fun z => by positivity),
    ← hmp.integral_comp', ladderPow]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  show ladderKernel U (pathGraph (m + 1)) (fun i => (p i).1) (fun i => (p i).2) ^ 2
    = gridPhiP U (p 0) * (∏ j : Fin m, gridKP U (p j.castSucc) (p j.succ)) *
      gridPhiP U (p (Fin.last m))
  rw [hK2, grid_ladderTau_path, grid_ladderTau_path]
  have ht := grid_telescope (fun i => gridPhiP U (p i))
    (fun j : Fin m => gridQP U (p j.castSucc) (p j.succ))
  rw [show (∏ j : Fin m, gridKP U (p j.castSucc) (p j.succ))
      = ∏ j : Fin m, (gridPhiP U (p j.castSucc) * gridQP U (p j.castSucc) (p j.succ) *
          gridPhiP U (p j.succ)) from rfl, ht]
  unfold ladderChi gridPhiP gridQP
  rw [Finset.prod_mul_distrib, ← Finset.prod_pow]
  ring


/-- **`lem:grid-transfer`, the Hilbert–Schmidt bound.**  For the transfer operator of width
`j + 3`, `‖T‖_HS² ≤ M_4(U)^j · M_3(U)^{4/3} M_4(U)^{1/2} R`, i.e.
`‖T_k‖_HS² ≤ M_3^{4/3} M_4^{(2k-5)/2} R`. -/
theorem grid_hs_sq_le (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (j : ℕ)
    [DecidableRel (pathGraph (j + 2 + 1)).Adj] :
    ladderHS (ladderKernel U (pathGraph (j + 2 + 1)))
        (Measure.pi fun _ : Fin (j + 2 + 1) => unitμ) ^ 2
      ≤ U.moment 4 ^ j * (U.moment 3 ^ (4/3:ℝ) * U.moment 4 ^ (1/2:ℝ) *
        ∫ x, U.degreeMoment 3 x ^ (4/3:ℝ) ∂unitμ) := by
  have hC0 : 0 ≤ U.moment 4 := U.moment_nonneg hU 4
  rw [grid_hs_eq_pairPow U hU (j + 2)]
  have htr := ladderPow_le_hs (μ := gμ) (gridKP_ker U hU) (gridKP_symm U) (gridPhiP_bdd U hU) j
  have hhs : ladderHS (gridKP U) gμ ≤ U.moment 4 :=
    (pow_le_pow_iff_left₀ (ladderHS_nonneg _ _) hC0 two_ne_zero).mp (grid_pair_hs_sq_le U hU)
  refine htr.trans ?_
  exact mul_le_mul (pow_le_pow_left₀ (ladderHS_nonneg _ _) hhs j) (grid_pair_pow_two_le U hU)
    (ladderPow_nonneg (gridKP_ker U hU) (gridPhiP_bdd U hU) (gridPhiP_bdd U hU) 2) (by positivity)

/-! ## `lem:grid-corner`: the `3 × 3` grid -/

/-- **Fubini for three coordinates** with the middle coordinate outermost:
`∫ f(x₀,x₁) g(x₁) h(x₁,x₂) = ∫_b g(b) (∫_a f(a,b)) (∫_c h(b,c))`. -/
theorem grid_integral_fin3 {f h : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ladderBdd fun z : ℝ × ℝ => f z.1 z.2) (hg : ladderBdd g)
    (hh : ladderBdd fun z : ℝ × ℝ => h z.1 z.2) :
    ∫ x : Fin 3 → ℝ, f (x 0) (x 1) * g (x 1) * h (x 1) (x 2) ∂(Measure.pi fun _ => unitμ)
      = ∫ b, g b * ((∫ a, f a b ∂unitμ) * (∫ c, h b c ∂unitμ)) ∂unitμ := by
  have hmp1 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => unitμ) 1
  have hmp2 := measurePreserving_finTwoArrow unitμ
  obtain ⟨F, hF⟩ : ∃ F : ℝ × (Fin 2 → ℝ) → ℝ,
      F = fun q => f (q.2 0) q.1 * g q.1 * h q.1 (q.2 1) := ⟨_, rfl⟩
  have hFb : ladderBdd F := by
    rw [hF]
    have h1 : ladderBdd fun q : ℝ × (Fin 2 → ℝ) => f (q.2 0) q.1 :=
      ladderBdd_comp hf (u := fun q : ℝ × (Fin 2 → ℝ) => (q.2 0, q.1)) (by fun_prop)
    have h3 : ladderBdd fun q : ℝ × (Fin 2 → ℝ) => h q.1 (q.2 1) :=
      ladderBdd_comp hh (u := fun q : ℝ × (Fin 2 → ℝ) => (q.1, q.2 1)) (by fun_prop)
    exact ladderBdd_mul (ladderBdd_mul h1 (ladderBdd_comp hg measurable_fst)) h3
  have step1 : ∫ x : Fin 3 → ℝ, f (x 0) (x 1) * g (x 1) * h (x 1) (x 2) ∂(Measure.pi fun _ => unitμ)
      = ∫ q, F q ∂(unitμ.prod (Measure.pi fun _ : Fin 2 => unitμ)) := by
    rw [← hmp1.integral_comp' F]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [hF]
    rfl
  rw [step1, integral_prod F (ladderBdd_integrable hFb)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  show ∫ y : Fin 2 → ℝ, F (b, y) ∂(Measure.pi fun _ => unitμ)
    = g b * ((∫ a, f a b ∂unitμ) * (∫ c, h b c ∂unitμ))
  have step2 : ∫ y : Fin 2 → ℝ, F (b, y) ∂(Measure.pi fun _ => unitμ)
      = ∫ z : ℝ × ℝ, g b * (f z.1 b * h b z.2) ∂(unitμ.prod unitμ) := by
    rw [← hmp2.integral_comp' (fun z : ℝ × ℝ => g b * (f z.1 b * h b z.2))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    rw [hF]
    show f (y 0) b * g b * h b (y 1) = g b * (f (y 0) b * h b (y 1))
    ring
  have hpm := integral_prod_mul (μ := unitμ) (ν := unitμ) (fun a => f a b) (fun c => h b c)
  rw [step2, integral_const_mul, hpm]


/-- `∫ U(a,b)² da = d_{U,2}(b)`. -/
theorem grid_integral_sq_eq (U : Kernel) (b : ℝ) :
    ∫ a, U.toFun a b ^ 2 ∂unitμ = U.degreeMoment 2 b := by
  unfold Kernel.degreeMoment
  refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
  show U.toFun a b ^ 2 = U.toFun b a ^ (2:ℝ)
  rw [U.symm' a b]; norm_cast

/-- **Cauchy–Schwarz for a corner**: `∫ U(a,b) U(a,c) da ≤ d_{U,2}(b)^{1/2} d_{U,2}(c)^{1/2}`. -/
theorem grid_corner_cs (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (b c : ℝ) :
    ∫ a, U.toFun a b * U.toFun a c ∂unitμ
      ≤ Real.sqrt (U.degreeMoment 2 b) * Real.sqrt (U.degreeMoment 2 c) := by
  have hb : ladderBdd fun a => U.toFun a b := grid_bdd_kernel U hU measurable_id measurable_const
  have hc : ladderBdd fun a => U.toFun a c := grid_bdd_kernel U hU measurable_id measurable_const
  have h := ladder_integral_mul_le (μ := unitμ) hb hc
  have e : ∀ d, ladderL2 unitμ (fun a => U.toFun a d) = Real.sqrt (U.degreeMoment 2 d) := by
    intro d
    show Real.sqrt (∫ a, U.toFun a d ^ 2 ∂unitμ) = _
    rw [grid_integral_sq_eq]
  rwa [e, e] at h

/-- **`lem:grid-corner`**: `t(P_3 □ P_3, U) ≤ S^{8/3} R` with `S = ∫ d_{U,2}^{3/2}` and
`R = ∫ d_{U,3}^{4/3}`, written as `⟨φ, T_3² φ⟩`. -/
theorem grid_corner_le (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    [DecidableRel (pathGraph 3).Adj] :
    ladderPow (ladderKernel U (pathGraph 3)) (Measure.pi fun _ : Fin 3 => unitμ)
        (ladderPhi U (pathGraph 3)) (ladderPhi U (pathGraph 3)) 2
      ≤ (∫ x, U.degreeMoment 2 x ^ (3/2:ℝ) ∂unitμ) ^ (8/3:ℝ) *
        ∫ x, U.degreeMoment 3 x ^ (4/3:ℝ) ∂unitμ := by
  have hTau := ladderTau_bdd U hU (pathGraph 3)
  have hPhi := ladderPhi_bdd U hU (pathGraph 3)
  have hKer := ladderKernel_ker U hU (pathGraph 3)
  have hd2 : ∀ x, 0 ≤ U.degreeMoment 2 x := kernel_degreeMoment_nonneg U hU 2
  have hd3 : ∀ x, 0 ≤ U.degreeMoment 3 x := kernel_degreeMoment_nonneg U hU 3
  have hd2b := ladder_degreeMoment_bdd U hU (r := 2) (by norm_num)
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ x, U.degreeMoment 2 x ^ (3/2:ℝ) ∂unitμ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∫ x, U.degreeMoment 3 x ^ (4/3:ℝ) ∂unitμ := ⟨_, rfl⟩
  rw [← hS, ← hR]
  have hS0 : 0 ≤ S := by rw [hS]; exact integral_nonneg fun x => Real.rpow_nonneg (hd2 x) _
  have hUker : ladderKer U.toFun := by
    obtain ⟨C, -, hC⟩ := kernel_exists_bound U
    exact ⟨U.meas', hU, ⟨C, fun x y => (le_abs_self _).trans (hC x y)⟩⟩
  -- `T φ = φ · Kf`
  obtain ⟨Kf, hKf⟩ : ∃ Kf : (Fin 3 → ℝ) → ℝ, Kf = fun y =>
      ∫ x, ladderTau U (pathGraph 3) x * ladderChi U y x ∂(Measure.pi fun _ : Fin 3 => unitμ) :=
    ⟨_, rfl⟩
  have hKfOp : Kf = ladderOp (ladderChi U) (Measure.pi fun _ : Fin 3 => unitμ)
      (ladderTau U (pathGraph 3)) := by
    rw [hKf]; funext y
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
  have hKfBdd : ladderBdd Kf := by
    rw [hKfOp]; exact ladderOp_bdd (ladderChi_ker (W := Fin 3) U hU) hTau
  have hTphi : ∀ y : Fin 3 → ℝ,
      ladderOp (ladderKernel U (pathGraph 3)) (Measure.pi fun _ : Fin 3 => unitμ)
        (ladderPhi U (pathGraph 3)) y = ladderPhi U (pathGraph 3) y * Kf y := by
    intro y
    show (∫ x, ladderKernel U (pathGraph 3) y x * ladderPhi U (pathGraph 3) x
        ∂(Measure.pi fun _ : Fin 3 => unitμ)) = ladderPhi U (pathGraph 3) y * Kf y
    rw [hKf, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ladderPhi U (pathGraph 3) y * ladderChi U y x * ladderPhi U (pathGraph 3) x *
        ladderPhi U (pathGraph 3) x
      = ladderPhi U (pathGraph 3) y * (ladderTau U (pathGraph 3) x * ladderChi U y x)
    rw [← ladderPhi_sq U hU (pathGraph 3) x]; ring
  have hpow2 : ladderPow (ladderKernel U (pathGraph 3)) (Measure.pi fun _ : Fin 3 => unitμ)
        (ladderPhi U (pathGraph 3)) (ladderPhi U (pathGraph 3)) 2
      = ∫ y, ladderTau U (pathGraph 3) y * Kf y ^ 2 ∂(Measure.pi fun _ : Fin 3 => unitμ) := by
    rw [ladderPow_two hKer (ladderKernel_symm U (pathGraph 3)) hPhi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show ladderOp (ladderKernel U (pathGraph 3)) (Measure.pi fun _ : Fin 3 => unitμ)
        (ladderPhi U (pathGraph 3)) y *
      ladderOp (ladderKernel U (pathGraph 3)) (Measure.pi fun _ : Fin 3 => unitμ)
        (ladderPhi U (pathGraph 3)) y = ladderTau U (pathGraph 3) y * Kf y ^ 2
    rw [hTphi y]
    calc ladderPhi U (pathGraph 3) y * Kf y * (ladderPhi U (pathGraph 3) y * Kf y)
        = (ladderPhi U (pathGraph 3) y * ladderPhi U (pathGraph 3) y) * Kf y ^ 2 := by ring
      _ = ladderTau U (pathGraph 3) y * Kf y ^ 2 := by rw [ladderPhi_sq U hU (pathGraph 3) y]
  -- the path weights
  have htau3 : ∀ x : Fin 3 → ℝ, ladderTau U (pathGraph 3) x
      = U.toFun (x 0) (x 1) * U.toFun (x 1) (x 2) := by
    intro x
    rw [grid_ladderTau_path U 2 x, Fin.prod_univ_two]
    rfl
  have hchi3 : ∀ x y : Fin 3 → ℝ, ladderChi U x y
      = U.toFun (x 0) (y 0) * U.toFun (x 1) (y 1) * U.toFun (x 2) (y 2) := by
    intro x y
    rw [ladderChi, Fin.prod_univ_three]
  -- `L(e) = ∫ U(e,b) d₂(b) db`
  obtain ⟨L, hL⟩ : ∃ L : ℝ → ℝ, L = fun e => ∫ b, U.toFun e b * U.degreeMoment 2 b ∂unitμ :=
    ⟨_, rfl⟩
  have hLBdd : ladderBdd L := by
    rw [hL]; exact ladderOp_bdd (μ := unitμ) hUker hd2b
  -- the bound on `Kf`
  have hKfle : ∀ y : Fin 3 → ℝ, Kf y ≤ Real.sqrt (U.degreeMoment 2 (y 0)) *
      Real.sqrt (U.degreeMoment 2 (y 2)) * L (y 1) := by
    intro y
    have hfub : ladderBdd fun z : ℝ × ℝ => U.toFun z.1 z.2 * U.toFun z.1 (y 0) :=
      ladderBdd_mul (grid_bdd_kernel U hU measurable_fst measurable_snd)
        (grid_bdd_kernel U hU measurable_fst measurable_const)
    have hhub : ladderBdd fun z : ℝ × ℝ => U.toFun z.1 z.2 * U.toFun z.2 (y 2) :=
      ladderBdd_mul (grid_bdd_kernel U hU measurable_fst measurable_snd)
        (grid_bdd_kernel U hU measurable_snd measurable_const)
    have hgb : ladderBdd fun b => U.toFun b (y 1) :=
      grid_bdd_kernel U hU measurable_id measurable_const
    have e1 : Kf y = ∫ b, U.toFun b (y 1) * ((∫ a, U.toFun a b * U.toFun a (y 0) ∂unitμ) *
        (∫ c, U.toFun b c * U.toFun c (y 2) ∂unitμ)) ∂unitμ := by
      rw [← grid_integral_fin3 hfub hgb hhub, hKf]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      show ladderTau U (pathGraph 3) x * ladderChi U y x
        = U.toFun (x 0) (x 1) * U.toFun (x 0) (y 0) * U.toFun (x 1) (y 1) *
          (U.toFun (x 1) (x 2) * U.toFun (x 2) (y 2))
      rw [htau3, hchi3, U.symm' (y 0), U.symm' (y 1), U.symm' (y 2)]; ring
    rw [e1]
    have hbound : ∀ b, U.toFun b (y 1) * ((∫ a, U.toFun a b * U.toFun a (y 0) ∂unitμ) *
        (∫ c, U.toFun b c * U.toFun c (y 2) ∂unitμ))
        ≤ Real.sqrt (U.degreeMoment 2 (y 0)) * Real.sqrt (U.degreeMoment 2 (y 2)) *
          (U.toFun (y 1) b * U.degreeMoment 2 b) := by
      intro b
      have h1 := grid_corner_cs U hU b (y 0)
      have h2 : ∫ c, U.toFun b c * U.toFun c (y 2) ∂unitμ
          ≤ Real.sqrt (U.degreeMoment 2 b) * Real.sqrt (U.degreeMoment 2 (y 2)) := by
        have := grid_corner_cs U hU b (y 2)
        refine le_of_eq_of_le (integral_congr_ae (Filter.Eventually.of_forall fun c => ?_)) this
        show U.toFun b c * U.toFun c (y 2) = U.toFun c b * U.toFun c (y 2)
        rw [U.symm' b c]
      have hI1 : 0 ≤ ∫ a, U.toFun a b * U.toFun a (y 0) ∂unitμ :=
        integral_nonneg fun a => mul_nonneg (hU _ _) (hU _ _)
      have hI2 : 0 ≤ ∫ c, U.toFun b c * U.toFun c (y 2) ∂unitμ :=
        integral_nonneg fun c => mul_nonneg (hU _ _) (hU _ _)
      have hprod := mul_le_mul h1 h2 hI2 (by positivity)
      have hsq : Real.sqrt (U.degreeMoment 2 b) * Real.sqrt (U.degreeMoment 2 b)
          = U.degreeMoment 2 b := Real.mul_self_sqrt (hd2 b)
      calc U.toFun b (y 1) * ((∫ a, U.toFun a b * U.toFun a (y 0) ∂unitμ) *
            (∫ c, U.toFun b c * U.toFun c (y 2) ∂unitμ))
          ≤ U.toFun b (y 1) * ((Real.sqrt (U.degreeMoment 2 b) * Real.sqrt (U.degreeMoment 2 (y 0))) *
            (Real.sqrt (U.degreeMoment 2 b) * Real.sqrt (U.degreeMoment 2 (y 2)))) :=
            mul_le_mul_of_nonneg_left hprod (hU _ _)
        _ = Real.sqrt (U.degreeMoment 2 (y 0)) * Real.sqrt (U.degreeMoment 2 (y 2)) *
            (U.toFun (y 1) b * (Real.sqrt (U.degreeMoment 2 b) * Real.sqrt (U.degreeMoment 2 b))) := by
            rw [U.symm' b (y 1)]; ring
        _ = _ := by rw [hsq]
    have hint : Integrable (fun b => Real.sqrt (U.degreeMoment 2 (y 0)) *
        Real.sqrt (U.degreeMoment 2 (y 2)) * (U.toFun (y 1) b * U.degreeMoment 2 b)) unitμ :=
      (ladderBdd_integrable (ladderBdd_mul (grid_bdd_kernel U hU measurable_const measurable_id)
        hd2b)).const_mul _
    refine (integral_mono_of_nonneg (Filter.Eventually.of_forall fun b => ?_) hint
      (Filter.Eventually.of_forall hbound)).trans (le_of_eq ?_)
    · have := hU b (y 1)
      have : 0 ≤ ∫ a, U.toFun a b * U.toFun a (y 0) ∂unitμ :=
        integral_nonneg fun a => mul_nonneg (hU _ _) (hU _ _)
      have : 0 ≤ ∫ c, U.toFun b c * U.toFun c (y 2) ∂unitμ :=
        integral_nonneg fun c => mul_nonneg (hU _ _) (hU _ _)
      positivity
    · rw [integral_const_mul, hL]
  -- the outer integral
  have hKf0 : ∀ y, 0 ≤ Kf y := hKfBdd.2.1
  have hsqle : ∀ y : Fin 3 → ℝ, ladderTau U (pathGraph 3) y * Kf y ^ 2
      ≤ U.toFun (y 0) (y 1) * U.degreeMoment 2 (y 0) * L (y 1) ^ 2 *
        (U.toFun (y 1) (y 2) * U.degreeMoment 2 (y 2)) := by
    intro y
    have h1 := pow_le_pow_left₀ (hKf0 y) (hKfle y) 2
    have e : (Real.sqrt (U.degreeMoment 2 (y 0)) * Real.sqrt (U.degreeMoment 2 (y 2)) *
        L (y 1)) ^ 2 = U.degreeMoment 2 (y 0) * U.degreeMoment 2 (y 2) * L (y 1) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (hd2 _), Real.sq_sqrt (hd2 _)]
    rw [e] at h1
    rw [htau3]
    have h01 := hU (y 0) (y 1)
    have h12 := hU (y 1) (y 2)
    calc U.toFun (y 0) (y 1) * U.toFun (y 1) (y 2) * Kf y ^ 2
        ≤ U.toFun (y 0) (y 1) * U.toFun (y 1) (y 2) *
          (U.degreeMoment 2 (y 0) * U.degreeMoment 2 (y 2) * L (y 1) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = _ := by ring
  have hLeq : ∀ b, (∫ a, U.toFun a b * U.degreeMoment 2 a ∂unitμ) = L b := by
    intro b
    rw [hL]
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    show U.toFun a b * U.degreeMoment 2 a = U.toFun b a * U.degreeMoment 2 a
    rw [U.symm' a b]
  have hLeq' : ∀ b, (∫ c, U.toFun b c * U.degreeMoment 2 c ∂unitμ) = L b := fun b => by rw [hL]
  have hstep : ∫ y, ladderTau U (pathGraph 3) y * Kf y ^ 2 ∂(Measure.pi fun _ : Fin 3 => unitμ)
      ≤ ∫ b, L b ^ 2 * (L b * L b) ∂unitμ := by
    have hf1 : ladderBdd fun z : ℝ × ℝ => U.toFun z.1 z.2 * U.degreeMoment 2 z.1 :=
      ladderBdd_mul (grid_bdd_kernel U hU measurable_fst measurable_snd)
        (ladderBdd_comp hd2b measurable_fst)
    have hh1 : ladderBdd fun z : ℝ × ℝ => U.toFun z.1 z.2 * U.degreeMoment 2 z.2 :=
      ladderBdd_mul (grid_bdd_kernel U hU measurable_fst measurable_snd)
        (ladderBdd_comp hd2b measurable_snd)
    have hg1 : ladderBdd fun b => L b ^ 2 := ladderBdd_sq hLBdd
    have e := grid_integral_fin3 (f := fun a b => U.toFun a b * U.degreeMoment 2 a)
      (h := fun b c => U.toFun b c * U.degreeMoment 2 c) hf1 hg1 hh1
    have hbig : ladderBdd fun y : Fin 3 → ℝ => U.toFun (y 0) (y 1) * U.degreeMoment 2 (y 0) *
        L (y 1) ^ 2 * (U.toFun (y 1) (y 2) * U.degreeMoment 2 (y 2)) :=
      ladderBdd_mul (ladderBdd_mul (ladderBdd_comp hf1 (u := fun y : Fin 3 → ℝ => (y 0, y 1))
        (by fun_prop)) (ladderBdd_comp hg1 (measurable_pi_apply 1)))
        (ladderBdd_comp hh1 (u := fun y : Fin 3 → ℝ => (y 1, y 2)) (by fun_prop))
    calc ∫ y, ladderTau U (pathGraph 3) y * Kf y ^ 2 ∂(Measure.pi fun _ : Fin 3 => unitμ)
        ≤ ∫ y, U.toFun (y 0) (y 1) * U.degreeMoment 2 (y 0) * L (y 1) ^ 2 *
            (U.toFun (y 1) (y 2) * U.degreeMoment 2 (y 2)) ∂(Measure.pi fun _ : Fin 3 => unitμ) :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun y =>
            mul_nonneg (hTau.2.1 y) (sq_nonneg _)) (ladderBdd_integrable hbig)
            (Filter.Eventually.of_forall hsqle)
      _ = ∫ b, L b ^ 2 * ((∫ a, U.toFun a b * U.degreeMoment 2 a ∂unitμ) *
            (∫ c, U.toFun b c * U.degreeMoment 2 c ∂unitμ)) ∂unitμ := e
      _ = ∫ b, L b ^ 2 * (L b * L b) ∂unitμ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
          show L b ^ 2 * ((∫ a, U.toFun a b * U.degreeMoment 2 a ∂unitμ) *
            (∫ c, U.toFun b c * U.degreeMoment 2 c ∂unitμ)) = L b ^ 2 * (L b * L b)
          rw [hLeq, hLeq']
  -- Hölder for `L`
  have hLle : ∀ b, L b ≤ U.degreeMoment 3 b ^ (1/3:ℝ) * S ^ (2/3:ℝ) := by
    intro b
    have h3 : Real.HolderConjugate 3 (3/2) := by constructor <;> norm_num
    have hub : ladderBdd fun a => U.toFun b a := grid_bdd_kernel U hU measurable_const measurable_id
    have h := grid_holder (ν := unitμ) hub hd2b h3
    rw [hL]
    refine h.trans (le_of_eq ?_)
    rw [hS]
    congr 1
    norm_num
  have hL4 : ∀ b, L b ^ 2 * (L b * L b) ≤ U.degreeMoment 3 b ^ (4/3:ℝ) * S ^ (8/3:ℝ) := by
    intro b
    have h1 := pow_le_pow_left₀ (hLBdd.2.1 b) (hLle b) 4
    have e : (U.degreeMoment 3 b ^ (1/3:ℝ) * S ^ (2/3:ℝ)) ^ 4
        = U.degreeMoment 3 b ^ (4/3:ℝ) * S ^ (8/3:ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast (S ^ (2/3:ℝ)),
        ← Real.rpow_mul (hd3 b), ← Real.rpow_mul hS0]
      norm_num
    calc L b ^ 2 * (L b * L b) = L b ^ 4 := by ring
      _ ≤ _ := h1.trans (le_of_eq e)
  rw [hpow2]
  refine hstep.trans ?_
  calc ∫ b, L b ^ 2 * (L b * L b) ∂unitμ
      ≤ ∫ b, U.degreeMoment 3 b ^ (4/3:ℝ) * S ^ (8/3:ℝ) ∂unitμ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun b => by
          have := hLBdd.2.1 b; positivity)
          ((ladderBdd_integrable (grid_degreeMoment_rpow_bdd U hU (r := 3) (s := 4/3)
            (by norm_num) (by norm_num))).mul_const _)
          (Filter.Eventually.of_forall hL4)
    _ = S ^ (8/3:ℝ) * R := by rw [integral_mul_const, hR]; ring


/-! ## `t(G □ H, U) = t(H □ G, U)` -/

/-- Swapping the two coordinates of `[0,1]^{α × β}` is measure preserving. -/
theorem grid_measurePreserving_swap (α β : Type*) [Fintype α] [Fintype β] :
    MeasurePreserving (fun x : α × β → ℝ => fun r : β × α => x r.swap)
      (Measure.pi fun _ : α × β => unitμ) (Measure.pi fun _ : β × α => unitμ) := by
  classical
  constructor
  · fun_prop
  · refine (Measure.pi_eq ?_).symm
    intro s hs
    have hpre : (fun x : α × β → ℝ => fun r : β × α => x r.swap) ⁻¹' (Set.univ.pi s)
        = Set.univ.pi fun p : α × β => s p.swap := by
      ext x
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Prod.forall,
        Prod.swap_prod_mk]
      exact forall_comm
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), hpre, Measure.pi_pi]
    exact Fintype.prod_equiv (Equiv.prodComm α β) _ _ fun p => rfl

/-- **`t(G □ H, U) = t(H □ G, U)`**: the box product is commutative up to isomorphism. -/
theorem grid_tDensity_boxProd_comm {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β) [DecidableRel (G □ H).Adj]
    [DecidableRel (H □ G).Adj] (U : Kernel) :
    U.tDensity (G □ H) = U.tDensity (H □ G) := by
  have hmp := grid_measurePreserving_swap α β
  have hmeas : Measurable fun y : β × α → ℝ =>
      ∏ e ∈ (H □ G).edgeFinset, edgeVal U.toFun U.symm' y e := by
    refine Finset.measurable_prod _ fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      show Measurable fun y : β × α → ℝ => U.toFun (y u) (y v)
      exact U.meas'.comp (by fun_prop : Measurable fun y : β × α → ℝ => (y u, y v))
  rw [Kernel.tDensity, Kernel.tDensity, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hmeas.aestronglyMeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show (∏ e ∈ (G □ H).edgeFinset, edgeVal U.toFun U.symm' x e)
    = ∏ e ∈ (H □ G).edgeFinset, edgeVal U.toFun U.symm' (fun r => x r.swap) e
  refine Finset.prod_nbij' (Sym2.map Prod.swap) (Sym2.map Prod.swap) ?_ ?_ ?_ ?_ ?_
  · intro e he
    induction e using Sym2.ind with
    | _ p q =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.map_mk, SimpleGraph.boxProd_adj] at he ⊢
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact he.symm
  · intro e he
    induction e using Sym2.ind with
    | _ p q =>
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        Sym2.map_mk, SimpleGraph.boxProd_adj] at he ⊢
      simp only [Prod.fst_swap, Prod.snd_swap]
      exact he.symm
  · intro e _
    simp [Sym2.map_map]
  · intro e _
    simp [Sym2.map_map]
  · intro e _
    induction e using Sym2.ind with
    | _ p q => rfl

end UpperTailPhaseBoundaries.Families
