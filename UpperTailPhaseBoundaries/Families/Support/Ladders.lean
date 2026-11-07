import UpperTailPhaseBoundaries.Families.Support.Marginal
import UpperTailPhaseBoundaries.Families.Support.Degrees
import UpperTailPhaseBoundaries.Preliminaries.AnalyticInequalities

/-!
# `thm:ladders`: the analytic core of `eq:ladder-degree-moment`

This file proves `UpperTailPhaseBoundaries.Families.ladder_tDensity_le_one_aux`, the statement of
`UpperTailPhaseBoundaries.Families.ladder_tDensity_le_one` in `UpperTailPhaseBoundaries/Families/Main.lean`:
for `n ≥ 3`, `a ≥ 2` and an `(a-1)`-regular graph `F`, a nonnegative kernel `U` with
`2 M_a(U) + (n-2) M_{a+1}(U) ≤ n` satisfies `t(P_n □ F, U) ≤ 1`.

The proof follows `sec:families` and `app:families` of the paper.

## Contents

* `ladderTau`, `ladderChi`, `ladderPhi`, `ladderKernel` — the column weight
  `τ(x) = ∏_{uv ∈ E(F)} U(x_u,x_v)`, the matching weight `χ(x,y) = ∏_v U(x_v,y_v)`, the vector
  `φ = √τ` and the symmetric kernel `K(x,y) = φ(x)χ(x,y)φ(y)` on `[0,1]^{V(F)}`;
* `ladder_tDensity_eq_ladderPow` — `t(P_{m+1} □ F, U) = ⟨φ, T^m φ⟩`, from the decomposition of
  `E(P_n □ F)` into vertical and horizontal edges (`ladder_edgeFinset`) and the identification
  of `[0,1]^{V(P_n □ F)}` with `([0,1]^{V(F)})^n` (`ladder_measurePreserving_uncurry`);
* `ladderPow_le_hs` — **`eq:ladder-transfer`**, `⟨φ, T^{k+2} φ⟩ ≤ ‖T‖_HS^k ⟨φ, T² φ⟩`, proved by
  Cauchy–Schwarz (no spectral theory is needed);
* `ladder_column_finner` — Finner's inequality `lem:finner` for one column, used three times;
* `ladder_hs_le` and `ladder_base_holder` — `‖T‖_HS² ≤ M_{a+1}^{n_F}` and
  **`eq:ladder-base-holder`**;
* `ladderF_le`, `ladder_base_scalar`, `ladder_scalar_convex`, `ladder_transfer_scalar` —
  **`lem:ladder-base-scalar`** and **`lem:ladder-transfer-scalar`** of `app:families`.
-/

namespace UpperTailPhaseBoundaries.Families

open MeasureTheory SimpleGraph Set
open scoped ENNReal

attribute [-instance] SimpleGraph.boxProdFintypeNeighborSet

/-! ## Bounded measurable functions and the transfer operator -/

/-- `(t^u)^N = t^(u*N)` for `t ≥ 0`. -/
theorem ladder_rpow_pow {t : ℝ} (ht : 0 ≤ t) (u : ℝ) (N : ℕ) :
    (t ^ u) ^ N = t ^ (u * N) := by
  rw [← Real.rpow_natCast (t ^ u) N, ← Real.rpow_mul ht]


open MeasureTheory
open scoped ENNReal

/-! ### Nonnegative bounded measurable functions -/

/-- A nonnegative, bounded, measurable function. -/
def ladderBdd {α : Type*} [MeasurableSpace α] (f : α → ℝ) : Prop :=
  Measurable f ∧ (∀ x, 0 ≤ f x) ∧ ∃ C, ∀ x, f x ≤ C

/-- A nonnegative bounded measurable function is integrable for a finite measure. -/
theorem ladderBdd_integrable {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : ladderBdd f) : Integrable f ν := by
  obtain ⟨hm, hnn, C, hC⟩ := hf
  refine integrable_of_abs_le hm C fun x => ?_
  rw [abs_of_nonneg (hnn x)]
  exact hC x

/-- A nonnegative bounded measurable function lies in every `L^p` of a finite measure. -/
theorem ladderBdd_memLp {α : Type*} [MeasurableSpace α] {ν : Measure α} [IsFiniteMeasure ν]
    {f : α → ℝ} (hf : ladderBdd f) (p : ℝ≥0∞) : MemLp f p ν := by
  obtain ⟨hm, hnn, C, hC⟩ := hf
  refine MemLp.of_bound hm.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]
  exact hC x

/-- The square of a nonnegative bounded measurable function is one. -/
theorem ladderBdd_sq {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : ladderBdd f) :
    ladderBdd fun x => f x ^ 2 := by
  obtain ⟨hm, hnn, C, hC⟩ := hf
  exact ⟨hm.pow_const 2, fun x => by positivity,
    ⟨C ^ 2, fun x => pow_le_pow_left₀ (hnn x) (hC x) 2⟩⟩

/-- A product of two nonnegative bounded measurable functions is one. -/
theorem ladderBdd_mul {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : ladderBdd f)
    (hg : ladderBdd g) : ladderBdd fun x => f x * g x := by
  obtain ⟨hm, hnn, C, hC⟩ := hf
  obtain ⟨hm', hnn', D, hD⟩ := hg
  refine ⟨hm.mul hm', fun x => mul_nonneg (hnn x) (hnn' x), ⟨C * D, fun x => ?_⟩⟩
  exact mul_le_mul (hC x) (hD x) (hnn' x) ((hnn x).trans (hC x))

/-- A nonnegative bounded measurable kernel. -/
def ladderKer {β : Type*} [MeasurableSpace β] (K : β → β → ℝ) : Prop :=
  Measurable (Function.uncurry K) ∧ (∀ x y, 0 ≤ K x y) ∧ ∃ C, ∀ x y, K x y ≤ C

/-- A nonnegative bounded measurable function composed with a measurable map is one. -/
theorem ladderBdd_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : β → ℝ}
    (hf : ladderBdd f) {u : α → β} (hu : Measurable u) : ladderBdd fun z => f (u z) :=
  ⟨hf.1.comp hu, fun _ => hf.2.1 _, hf.2.2.imp fun _ hC => fun _ => hC _⟩

/-- A kernel evaluated at two measurable maps is nonnegative, bounded and measurable. -/
theorem ladderBdd_ker_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {K : β → β → ℝ}
    (hK : ladderKer K) {u v : α → β} (hu : Measurable u) (hv : Measurable v) :
    ladderBdd fun z => K (u z) (v z) :=
  ⟨hK.1.comp (hu.prodMk hv), fun _ => hK.2.1 _ _, hK.2.2.imp fun _ hC => fun _ => hC _ _⟩

/-- A finite product of nonnegative bounded measurable functions is one. -/
theorem ladderBdd_prod {α ι : Type*} [MeasurableSpace α] [Fintype ι] {f : ι → α → ℝ}
    (hf : ∀ i, ladderBdd (f i)) : ladderBdd fun x => ∏ i, f i x := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction with
  | empty => exact ⟨measurable_const, fun x => zero_le_one, ⟨1, fun x => le_rfl⟩⟩
  | insert i s hi ih =>
      simpa only [Finset.prod_insert hi] using ladderBdd_mul (hf i) ih

section Transfer

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The `L²` norm of a nonnegative bounded function. -/
noncomputable def ladderL2 (μ : Measure Ω) (f : Ω → ℝ) : ℝ := Real.sqrt (∫ x, f x ^ 2 ∂μ)

/-- The `L²` norm is nonnegative. -/
theorem ladderL2_nonneg (μ : Measure Ω) (f : Ω → ℝ) : 0 ≤ ladderL2 μ f := Real.sqrt_nonneg _

/-- `‖f‖₂² = ∫ f²`. -/
theorem ladderL2_sq (μ : Measure Ω) (f : Ω → ℝ) :
    ladderL2 μ f ^ 2 = ∫ x, f x ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun x => by positivity)

/-- **Cauchy–Schwarz** for nonnegative bounded functions. -/
theorem ladder_integral_mul_le {f g : Ω → ℝ} (hf : ladderBdd f) (hg : ladderBdd g) :
    ∫ x, f x * g x ∂μ ≤ ladderL2 μ f * ladderL2 μ g := by
  have hpq : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have h2 : ENNReal.ofReal (2:ℝ) = 2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, ENNReal.ofReal_natCast]; rfl
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) hpq
    (f := f) (g := g) (Filter.Eventually.of_forall hf.2.1) (Filter.Eventually.of_forall hg.2.1)
    (h2 ▸ ladderBdd_memLp hf 2) (h2 ▸ ladderBdd_memLp hg 2)
  have hrw : ∀ w : Ω → ℝ, (∫ x, w x ^ (2:ℝ) ∂μ) ^ (1/(2:ℝ)) = ladderL2 μ w := by
    intro w
    have hp : ∀ x, w x ^ (2:ℝ) = w x ^ (2:ℕ) := fun x => by
      rw [← Real.rpow_natCast (w x) 2]; norm_num
    simp only [hp, ladderL2]
    rw [Real.sqrt_eq_rpow]
  rw [hrw f, hrw g] at h
  exact h

/-! ### The transfer operator of a symmetric kernel on `Ω` -/

/-- The integral operator `(T f)(x) = ∫ K(x,y) f(y) dy`. -/
noncomputable def ladderOp (K : Ω → Ω → ℝ) (μ : Measure Ω) (f : Ω → ℝ) : Ω → ℝ :=
  fun x => ∫ y, K x y * f y ∂μ

/-- Each section `y ↦ K(x,y)` of a kernel is nonnegative, bounded and measurable. -/
theorem ladderKer_section {K : Ω → Ω → ℝ} (hK : ladderKer K) (x : Ω) :
    ladderBdd fun y => K x y := by
  obtain ⟨hm, hnn, C, hC⟩ := hK
  exact ⟨hm.comp measurable_prodMk_left, fun y => hnn x y, ⟨C, fun y => hC x y⟩⟩

/-- `T f` is nonnegative, bounded and measurable when `K` and `f` are. -/
theorem ladderOp_bdd {K : Ω → Ω → ℝ} (hK : ladderKer K) {f : Ω → ℝ} (hf : ladderBdd f) :
    ladderBdd (ladderOp K μ f) := by
  obtain ⟨hKm, hKnn, C₀, hC₀⟩ := hK
  obtain ⟨hfm, hfnn, D₀, hD₀⟩ := hf
  obtain ⟨C, hCnn, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, K x y ≤ C :=
    ⟨max C₀ 0, le_max_right _ _, fun x y => le_max_of_le_left (hC₀ x y)⟩
  obtain ⟨D, hDnn, hD⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ y, f y ≤ D :=
    ⟨max D₀ 0, le_max_right _ _, fun y => le_max_of_le_left (hD₀ y)⟩
  refine ⟨?_, ?_, ⟨C * D, ?_⟩⟩
  · exact ((hKm.mul (hfm.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
      (ν := μ)).measurable
  · exact fun x => integral_nonneg fun y => mul_nonneg (hKnn x y) (hfnn y)
  · intro x
    have hint : Integrable (fun y => K x y * f y) μ :=
      ladderBdd_integrable (ladderBdd_mul (ladderKer_section ⟨hKm, hKnn, C, hC⟩ x)
        ⟨hfm, hfnn, D, hD⟩)
    have h := integral_mono hint (integrable_const (C * D)) fun y =>
      mul_le_mul (hC x y) (hD y) (hfnn y) hCnn
    show (∫ y, K x y * f y ∂μ) ≤ C * D
    refine h.trans (le_of_eq ?_)
    simp

/-- The iterated operator `T^n f`. -/
noncomputable def ladderIter (K : Ω → Ω → ℝ) (μ : Measure Ω) (f : Ω → ℝ) : ℕ → (Ω → ℝ)
  | 0 => f
  | n + 1 => ladderOp K μ (ladderIter K μ f n)

/-- `T⁰ f = f`. -/
@[simp] theorem ladderIter_zero (K : Ω → Ω → ℝ) (μ : Measure Ω) (f : Ω → ℝ) :
    ladderIter K μ f 0 = f := rfl

/-- `T^{n+1} f = T (T^n f)`. -/
@[simp] theorem ladderIter_succ (K : Ω → Ω → ℝ) (μ : Measure Ω) (f : Ω → ℝ) (n : ℕ) :
    ladderIter K μ f (n + 1) = ladderOp K μ (ladderIter K μ f n) := rfl

/-- Each iterate `T^n f` is nonnegative, bounded and measurable. -/
theorem ladderIter_bdd {K : Ω → Ω → ℝ} (hK : ladderKer K) {f : Ω → ℝ} (hf : ladderBdd f)
    (n : ℕ) : ladderBdd (ladderIter K μ f n) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ladderOp_bdd hK ih

/-- Moving one application of `T` across the iteration. -/
theorem ladderIter_op (K : Ω → Ω → ℝ) (μ : Measure Ω) (f : Ω → ℝ) (n : ℕ) :
    ladderIter K μ (ladderOp K μ f) n = ladderIter K μ f (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [ladderIter_succ, ih, ← ladderIter_succ K μ f (n + 1)]

/-! ### Self-adjointness -/

/-- Fubini: `∫ f · T g = ∫∫ f(x) K(x,y) g(y)`. -/
theorem ladder_integral_mul_op {K : Ω → Ω → ℝ} (hK : ladderKer K) {f g : Ω → ℝ}
    (hf : ladderBdd f) (hg : ladderBdd g) :
    ∫ x, f x * ladderOp K μ g x ∂μ = ∫ z, f z.1 * K z.1 z.2 * g z.2 ∂(μ.prod μ) := by
  have hb : ladderBdd fun z : Ω × Ω => f z.1 * K z.1 z.2 * g z.2 :=
    ladderBdd_mul (ladderBdd_mul (ladderBdd_comp hf measurable_fst)
      (ladderBdd_ker_comp hK measurable_fst measurable_snd)) (ladderBdd_comp hg measurable_snd)
  rw [integral_prod _ (ladderBdd_integrable hb)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show f x * (∫ y, K x y * g y ∂μ) = ∫ y, f x * K x y * g y ∂μ
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

/-- `T` is self-adjoint: `∫ f · T g = ∫ g · T f`. -/
theorem ladder_integral_op_comm {K : Ω → Ω → ℝ} (hK : ladderKer K)
    (hKs : ∀ x y, K x y = K y x) {f g : Ω → ℝ} (hf : ladderBdd f) (hg : ladderBdd g) :
    ∫ x, f x * ladderOp K μ g x ∂μ = ∫ x, g x * ladderOp K μ f x ∂μ := by
  rw [ladder_integral_mul_op hK hf hg, ladder_integral_mul_op hK hg hf]
  rw [← integral_prod_swap (μ := μ) (ν := μ)
    (f := fun z : Ω × Ω => g z.1 * K z.1 z.2 * f z.2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show f z.1 * K z.1 z.2 * g z.2 = g z.2 * K z.2 z.1 * f z.1
  rw [hKs z.2 z.1]
  ring

/-! ### The iterated kernel integral -/

/-- `⟨f, T^L g⟩ = ∫ f(x₀) K(x₀,x₁) ⋯ K(x_{L-1},x_L) g(x_L)`. -/
noncomputable def ladderPow (K : Ω → Ω → ℝ) (μ : Measure Ω) (f g : Ω → ℝ) (L : ℕ) : ℝ :=
  ∫ x : Fin (L + 1) → Ω, f (x 0) * (∏ i : Fin L, K (x i.castSucc) (x i.succ)) *
    g (x (Fin.last L)) ∂(Measure.pi fun _ => μ)

/-- The zero-step iterated integral is the plain inner product. -/
theorem ladderPow_zero (K : Ω → Ω → ℝ) {f g : Ω → ℝ} (hf : ladderBdd f)
    (hg : ladderBdd g) : ladderPow K μ f g 0 = ∫ x, f x * g x ∂μ := by
  have h : ladderPow K μ f g 0
      = ∫ x : Fin 1 → Ω, (fun t => f t * g t) (x 0) ∂(Measure.pi fun _ => μ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show f (x 0) * (∏ i : Fin 0, K (x i.castSucc) (x i.succ)) * g (x (Fin.last 0))
        = f (x 0) * g (x 0)
    simp
  rw [h]
  exact integral_comp_eval (X := fun _ : Fin 1 => Ω) (μ := fun _ : Fin 1 => μ)
    (i := (0 : Fin 1)) (f := fun t : Ω => f t * g t)
    ((ladderBdd_mul hf hg).1.aestronglyMeasurable)

/-- The integrand of `ladderPow` is nonnegative, bounded and measurable. -/
theorem ladderBdd_ladderPow_integrand {K : Ω → Ω → ℝ} (hK : ladderKer K) {f g : Ω → ℝ}
    (hf : ladderBdd f) (hg : ladderBdd g) (L : ℕ) :
    ladderBdd fun x : Fin (L + 1) → Ω =>
      f (x 0) * (∏ i : Fin L, K (x i.castSucc) (x i.succ)) * g (x (Fin.last L)) :=
  ladderBdd_mul (ladderBdd_mul (ladderBdd_comp hf (measurable_pi_apply 0))
      (ladderBdd_prod fun _ => ladderBdd_ker_comp hK (measurable_pi_apply _)
        (measurable_pi_apply _)))
    (ladderBdd_comp hg (measurable_pi_apply _))

/-- Peeling off the last coordinate: `⟨f, T^{L+1} g⟩ = ⟨f, T^L (T g)⟩`. -/
theorem ladderPow_succ {K : Ω → Ω → ℝ} (hK : ladderKer K) {f g : Ω → ℝ} (hf : ladderBdd f)
    (hg : ladderBdd g) (n : ℕ) :
    ladderPow K μ f g (n + 1) = ladderPow K μ f (ladderOp K μ g) n := by
  obtain ⟨G, hGdef⟩ : ∃ G : Ω × (Fin (n + 1) → Ω) → ℝ, G = fun p =>
      f (p.2 0) * (∏ i : Fin n, K (p.2 i.castSucc) (p.2 i.succ)) *
        (K (p.2 (Fin.last n)) p.1 * g p.1) := ⟨_, rfl⟩
  have hGb : ladderBdd G := by
    rw [hGdef]
    exact ladderBdd_mul
      (ladderBdd_mul (ladderBdd_comp hf ((measurable_pi_apply 0).comp measurable_snd))
        (ladderBdd_prod fun i => ladderBdd_ker_comp hK
          ((measurable_pi_apply _).comp measurable_snd)
          ((measurable_pi_apply _).comp measurable_snd)))
      (ladderBdd_mul (ladderBdd_ker_comp hK ((measurable_pi_apply _).comp measurable_snd)
        measurable_fst) (ladderBdd_comp hg measurable_fst))
  have hGint : Integrable G (μ.prod (Measure.pi fun _ : Fin (n + 1) => μ)) :=
    ladderBdd_integrable hGb
  have hmp : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Ω) (Fin.last (n + 1)))
      (Measure.pi fun _ : Fin (n + 2) => μ)
      (μ.prod (Measure.pi fun _ : Fin (n + 1) => μ)) := by
    have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => μ) (Fin.last (n + 1))
    simpa [Fin.succAbove_last] using h
  have hstep1 : ladderPow K μ f g (n + 1)
      = ∫ p, G p ∂(μ.prod (Measure.pi fun _ : Fin (n + 1) => μ)) := by
    rw [← hmp.integral_comp' G]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show f (x 0) * (∏ i : Fin (n + 1), K (x i.castSucc) (x i.succ)) *
        g (x (Fin.last (n + 1)))
      = G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => Ω) (Fin.last (n + 1)) x)
    rw [hGdef]
    show f (x 0) * (∏ i : Fin (n + 1), K (x i.castSucc) (x i.succ)) *
        g (x (Fin.last (n + 1)))
      = f (x ((Fin.last (n + 1)).succAbove 0)) *
          (∏ i : Fin n, K (x ((Fin.last (n + 1)).succAbove i.castSucc))
            (x ((Fin.last (n + 1)).succAbove i.succ))) *
          (K (x ((Fin.last (n + 1)).succAbove (Fin.last n))) (x (Fin.last (n + 1))) *
            g (x (Fin.last (n + 1))))
    rw [Fin.succAbove_last]
    rw [Fin.prod_univ_castSucc (f := fun i : Fin (n + 1) => K (x i.castSucc) (x i.succ))]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
    ring
  rw [hstep1, integral_prod_symm G hGint, ladderPow]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show (∫ t, G (t, y) ∂μ) = f (y 0) * (∏ i : Fin n, K (y i.castSucc) (y i.succ)) *
      ladderOp K μ g (y (Fin.last n))
  rw [hGdef]
  show (∫ t, f (y 0) * (∏ i : Fin n, K (y i.castSucc) (y i.succ)) *
      (K (y (Fin.last n)) t * g t) ∂μ)
    = f (y 0) * (∏ i : Fin n, K (y i.castSucc) (y i.succ)) * ladderOp K μ g (y (Fin.last n))
  rw [integral_const_mul]
  rfl

/-- `⟨f, T^L g⟩ = ∫ f · (T^L g)`. -/
theorem ladderPow_eq_integral {K : Ω → Ω → ℝ} (hK : ladderKer K) {f : Ω → ℝ}
    (hf : ladderBdd f) :
    ∀ (L : ℕ) {g : Ω → ℝ}, ladderBdd g →
      ladderPow K μ f g L = ∫ x, f x * ladderIter K μ g L x ∂μ := by
  intro L
  induction L with
  | zero => intro g hg; exact ladderPow_zero K hf hg
  | succ L ih =>
      intro g hg
      rw [ladderPow_succ hK hf hg, ih (ladderOp_bdd hK hg), ladderIter_op]

/-! ### The Hilbert–Schmidt bound -/

/-- The pointwise square of a kernel is again a kernel. -/
theorem ladderKer_sq {β : Type*} [MeasurableSpace β] {K : β → β → ℝ} (hK : ladderKer K) :
    ladderKer fun x y => K x y ^ 2 := by
  obtain ⟨hm, hnn, C₀, hC₀⟩ := hK
  refine ⟨hm.pow_const 2, fun x y => by positivity, ⟨max C₀ 0 ^ 2, fun x y => ?_⟩⟩
  exact pow_le_pow_left₀ (hnn x y) (le_max_of_le_left (hC₀ x y)) 2

/-- The Hilbert–Schmidt norm `‖T‖_HS = (∫∫ K²)^{1/2}`. -/
noncomputable def ladderHS (K : Ω → Ω → ℝ) (μ : Measure Ω) : ℝ :=
  Real.sqrt (∫ z, K z.1 z.2 ^ 2 ∂(μ.prod μ))

/-- The Hilbert–Schmidt norm is nonnegative. -/
theorem ladderHS_nonneg (K : Ω → Ω → ℝ) (μ : Measure Ω) : 0 ≤ ladderHS K μ := Real.sqrt_nonneg _

/-- `‖T‖_HS² = ∫∫ K²`. -/
theorem ladderHS_sq {K : Ω → Ω → ℝ} (hK : ladderKer K) :
    ladderHS K μ ^ 2 = ∫ x, (∫ y, K x y ^ 2 ∂μ) ∂μ := by
  have hb : ladderBdd fun z : Ω × Ω => K z.1 z.2 ^ 2 :=
    ladderBdd_sq (ladderBdd_ker_comp hK measurable_fst measurable_snd)
  rw [ladderHS, Real.sq_sqrt (integral_nonneg fun z => by positivity),
    integral_prod _ (ladderBdd_integrable hb)]

/-- `‖T f‖₂ ≤ ‖T‖_HS ‖f‖₂`. -/
theorem ladderL2_ladderOp_le {K : Ω → Ω → ℝ} (hK : ladderKer K) {f : Ω → ℝ}
    (hf : ladderBdd f) :
    ladderL2 μ (ladderOp K μ f) ≤ ladderHS K μ * ladderL2 μ f := by
  have hrowBdd : ladderBdd fun x => ∫ y, K x y ^ 2 ∂μ := by
    have h := ladderOp_bdd (μ := μ) (ladderKer_sq hK)
      (f := fun _ : Ω => (1:ℝ)) ⟨measurable_const, fun _ => zero_le_one, ⟨1, fun _ => le_rfl⟩⟩
    have he : (ladderOp (fun x y => K x y ^ 2) μ fun _ => (1:ℝ)) = fun x => ∫ y, K x y ^ 2 ∂μ := by
      funext x
      show (∫ y, K x y ^ 2 * 1 ∂μ) = ∫ y, K x y ^ 2 ∂μ
      simp
    rwa [he] at h
  have hptwise : ∀ x, ladderOp K μ f x ^ 2 ≤ (∫ y, K x y ^ 2 ∂μ) * ladderL2 μ f ^ 2 := by
    intro x
    have hcs : ladderOp K μ f x ≤ ladderL2 μ (fun y => K x y) * ladderL2 μ f :=
      ladder_integral_mul_le (ladderBdd_ker_comp hK measurable_const measurable_id) hf
    have h0 : 0 ≤ ladderOp K μ f x := (ladderOp_bdd hK hf).2.1 x
    have := pow_le_pow_left₀ h0 hcs 2
    rwa [mul_pow, ladderL2_sq] at this
  have hint1 : Integrable (fun x => ladderOp K μ f x ^ 2) μ :=
    ladderBdd_integrable (ladderBdd_sq (ladderOp_bdd hK hf))
  have hint2 : Integrable (fun x => (∫ y, K x y ^ 2 ∂μ) * ladderL2 μ f ^ 2) μ :=
    (ladderBdd_integrable hrowBdd).mul_const _
  have key : ∫ x, ladderOp K μ f x ^ 2 ∂μ ≤ ladderHS K μ ^ 2 * ladderL2 μ f ^ 2 := by
    calc ∫ x, ladderOp K μ f x ^ 2 ∂μ
        ≤ ∫ x, (∫ y, K x y ^ 2 ∂μ) * ladderL2 μ f ^ 2 ∂μ :=
          integral_mono hint1 hint2 hptwise
      _ = (∫ x, (∫ y, K x y ^ 2 ∂μ) ∂μ) * ladderL2 μ f ^ 2 := integral_mul_const _ _
      _ = ladderHS K μ ^ 2 * ladderL2 μ f ^ 2 := by rw [ladderHS_sq hK]
  calc ladderL2 μ (ladderOp K μ f) = Real.sqrt (∫ x, ladderOp K μ f x ^ 2 ∂μ) := rfl
    _ ≤ Real.sqrt ((ladderHS K μ * ladderL2 μ f) ^ 2) := by
        refine Real.sqrt_le_sqrt ?_
        rw [mul_pow]; exact key
    _ = ladderHS K μ * ladderL2 μ f :=
        Real.sqrt_sq (mul_nonneg (ladderHS_nonneg K μ) (ladderL2_nonneg μ f))

/-- `‖T^k f‖₂ ≤ ‖T‖_HS^k ‖f‖₂`. -/
theorem ladderL2_ladderIter_le {K : Ω → Ω → ℝ} (hK : ladderKer K) {f : Ω → ℝ}
    (hf : ladderBdd f) (k : ℕ) :
    ladderL2 μ (ladderIter K μ f k) ≤ ladderHS K μ ^ k * ladderL2 μ f := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc ladderL2 μ (ladderIter K μ f (k + 1))
          ≤ ladderHS K μ * ladderL2 μ (ladderIter K μ f k) :=
            ladderL2_ladderOp_le hK (ladderIter_bdd hK hf k)
        _ ≤ ladderHS K μ * (ladderHS K μ ^ k * ladderL2 μ f) := by
            exact mul_le_mul_of_nonneg_left ih (ladderHS_nonneg K μ)
        _ = ladderHS K μ ^ (k + 1) * ladderL2 μ f := by ring

/-- `⟨φ, T² φ⟩ = ‖T φ‖₂²`. -/
theorem ladderPow_two {K : Ω → Ω → ℝ} (hK : ladderKer K) (hKs : ∀ x y, K x y = K y x)
    {f : Ω → ℝ} (hf : ladderBdd f) :
    ladderPow K μ f f 2 = ∫ x, ladderOp K μ f x * ladderOp K μ f x ∂μ := by
  rw [ladderPow_eq_integral hK hf 2 hf]
  show (∫ x, f x * ladderOp K μ (ladderOp K μ f) x ∂μ) = _
  exact (ladder_integral_op_comm hK hKs (ladderOp_bdd hK hf) hf).symm

omit [IsProbabilityMeasure μ] in
/-- The iterated kernel integral of nonnegative data is nonnegative. -/
theorem ladderPow_nonneg {K : Ω → Ω → ℝ} (hK : ladderKer K) {f g : Ω → ℝ} (hf : ladderBdd f)
    (hg : ladderBdd g) (L : ℕ) : 0 ≤ ladderPow K μ f g L :=
  integral_nonneg fun x => (ladderBdd_ladderPow_integrand hK hf hg L).2.1 x

/-- **`eq:ladder-transfer`.**  `⟨φ, T^{k+2} φ⟩ ≤ ‖T‖_HS^k ⟨φ, T² φ⟩`. -/
theorem ladderPow_le_hs {K : Ω → Ω → ℝ} (hK : ladderKer K) (hKs : ∀ x y, K x y = K y x)
    {f : Ω → ℝ} (hf : ladderBdd f) (k : ℕ) :
    ladderPow K μ f f (k + 2) ≤ ladderHS K μ ^ k * ladderPow K μ f f 2 := by
  have hTf : ladderBdd (ladderOp K μ f) := ladderOp_bdd hK hf
  have hiter : ladderBdd (ladderIter K μ (ladderOp K μ f) k) := ladderIter_bdd hK hTf k
  have h2 := ladderPow_two (μ := μ) hK hKs hf
  have hmain : ladderPow K μ f f (k + 2)
      = ∫ x, ladderIter K μ (ladderOp K μ f) k x * ladderOp K μ f x ∂μ := by
    rw [ladderPow_eq_integral hK hf (k + 2) hf]
    have hstep : ladderIter K μ f (k + 2) = ladderOp K μ (ladderIter K μ (ladderOp K μ f) k) := by
      rw [ladderIter_op K μ f k]
      rfl
    rw [hstep]
    exact ladder_integral_op_comm hK hKs hf hiter
  rw [hmain, h2]
  calc ∫ x, ladderIter K μ (ladderOp K μ f) k x * ladderOp K μ f x ∂μ
      ≤ ladderL2 μ (ladderIter K μ (ladderOp K μ f) k) * ladderL2 μ (ladderOp K μ f) :=
        ladder_integral_mul_le hiter hTf
    _ ≤ (ladderHS K μ ^ k * ladderL2 μ (ladderOp K μ f)) * ladderL2 μ (ladderOp K μ f) := by
        exact mul_le_mul_of_nonneg_right (ladderL2_ladderIter_le hK hTf k) (ladderL2_nonneg _ _)
    _ = ladderHS K μ ^ k * (ladderL2 μ (ladderOp K μ f) ^ 2) := by ring
    _ = ladderHS K μ ^ k * ∫ x, ladderOp K μ f x * ladderOp K μ f x ∂μ := by
        rw [ladderL2_sq]
        congr 1
        exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)

end Transfer



/-! ## The edge decomposition of `P_n □ F` -/

/-- Uncurrying `Fin n → W → ℝ` to `(Fin n × W) → ℝ` is measure preserving. -/
theorem ladder_measurePreserving_uncurry (n : ℕ) (W : Type*) [Fintype W] [DecidableEq W] :
    MeasurePreserving (fun y : Fin n → W → ℝ => fun p : Fin n × W => y p.1 p.2)
      (Measure.pi fun _ : Fin n => (Measure.pi fun _ : W => unitμ))
      (Measure.pi fun _ : Fin n × W => unitμ) := by
  constructor
  · fun_prop
  · refine (Measure.pi_eq ?_).symm
    intro s hs
    have hpre : (fun y : Fin n → W → ℝ => fun p : Fin n × W => y p.1 p.2) ⁻¹' (Set.univ.pi s)
        = Set.univ.pi fun i => Set.univ.pi fun v => s (i, v) := by
      ext y
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Prod.forall]
    rw [Measure.map_apply (by fun_prop) (MeasurableSet.univ_pi hs), hpre,
      Measure.pi_pi]
    have : ∀ i : Fin n, (Measure.pi fun _ : W => unitμ) (Set.univ.pi fun v => s (i, v))
        = ∏ v : W, unitμ (s (i, v)) := by
      intro i; rw [Measure.pi_pi]
    simp only [this]
    rw [Fintype.prod_prod_type]


open MeasureTheory SimpleGraph


variable {n m : ℕ} {W : Type*} [Fintype W] [DecidableEq W]

/-- The vertical edges of `P_n □ F`: the copies of `E(F)` inside the `n` columns. -/
def ladderVertEdges (n : ℕ) (F : SimpleGraph W) [DecidableRel F.Adj] :
    Finset (Sym2 (Fin n × W)) :=
  (Finset.univ ×ˢ F.edgeFinset).image fun q : Fin n × Sym2 W => Sym2.map (fun v => (q.1, v)) q.2

/-- The horizontal edges of `P_{m+1} □ F`: the matchings between consecutive columns. -/
def ladderHorEdges (m : ℕ) (W : Type*) [Fintype W] [DecidableEq W] :
    Finset (Sym2 (Fin (m + 1) × W)) :=
  (Finset.univ : Finset (Fin m × W)).image
    fun q : Fin m × W => s((q.1.castSucc, q.2), (q.1.succ, q.2))

/-- Membership in the set of vertical edges of `P_n □ F`. -/
theorem mem_ladderVertEdges (F : SimpleGraph W) [DecidableRel F.Adj] (i j : Fin n) (u v : W) :
    s((i, u), (j, v)) ∈ ladderVertEdges n F ↔ F.Adj u v ∧ i = j := by
  classical
  constructor
  · rintro h
    simp only [ladderVertEdges, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
      true_and] at h
    obtain ⟨⟨i', e⟩, he, heq⟩ := h
    induction e using Sym2.ind with
    | _ u' v' =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      simp only [Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at heq
      rcases heq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      · subst h2; subst h4; exact ⟨he, by rw [← h1, ← h3]⟩
      · subst h2; subst h4; exact ⟨he.symm, by rw [← h1, ← h3]⟩
  · rintro ⟨hadj, hfst⟩
    subst hfst
    simp only [ladderVertEdges, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨(i, s(u, v)), by simpa using hadj, by simp⟩

/-- Membership in the set of horizontal edges of `P_{m+1} □ F`. -/
theorem mem_ladderHorEdges (i j : Fin (m + 1)) (u v : W) :
    s((i, u), (j, v)) ∈ ladderHorEdges m W ↔ (pathGraph (m + 1)).Adj i j ∧ u = v := by
  classical
  constructor
  · rintro h
    simp only [ladderHorEdges, Finset.mem_image, Finset.mem_univ, true_and] at h
    obtain ⟨⟨k, w⟩, heq⟩ := h
    simp only [Sym2.eq_iff, Prod.mk.injEq] at heq
    rw [SimpleGraph.pathGraph_adj]
    rcases heq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    · subst h2; subst h4
      refine ⟨Or.inl ?_, rfl⟩
      rw [← h1, ← h3]; simp
    · subst h2; subst h4
      refine ⟨Or.inr ?_, rfl⟩
      rw [← h1, ← h3]; simp
  · rintro ⟨hadj, hsnd⟩
    subst hsnd
    rw [SimpleGraph.pathGraph_adj] at hadj
    simp only [ladderHorEdges, Finset.mem_image, Finset.mem_univ, true_and]
    have hi := i.isLt
    have hj := j.isLt
    rcases hadj with h | h
    · refine ⟨(⟨i.val, by omega⟩, u), ?_⟩
      have h1 : (⟨i.val, by omega⟩ : Fin m).castSucc = i := by simp
      have h2 : (⟨i.val, by omega⟩ : Fin m).succ = j := by simp [Fin.ext_iff]; omega
      rw [h1, h2]
    · refine ⟨(⟨j.val, by omega⟩, u), ?_⟩
      have h1 : (⟨j.val, by omega⟩ : Fin m).castSucc = j := by simp
      have h2 : (⟨j.val, by omega⟩ : Fin m).succ = i := by simp [Fin.ext_iff]; omega
      rw [h1, h2]
      exact Sym2.eq_swap


/-- `τ(x) = ∏_{uv ∈ E(F)} U(x_u, x_v)`, the weight of one column. -/
noncomputable def ladderTau (U : Kernel) (F : SimpleGraph W) [DecidableRel F.Adj]
    (x : W → ℝ) : ℝ :=
  ∏ e ∈ F.edgeFinset, edgeVal U.toFun U.symm' x e

/-- `χ(x,y) = ∏_v U(x_v, y_v)`, the weight of the matching between two consecutive columns. -/
noncomputable def ladderChi (U : Kernel) (x y : W → ℝ) : ℝ := ∏ v : W, U.toFun (x v) (y v)

omit [Fintype W] [DecidableEq W] in
/-- An edge of the `i`-th column reads the `i`-th column of the vertex assignment. -/
theorem edgeVal_sym2map (U : Kernel) (i : Fin n) (x : Fin n × W → ℝ) (e : Sym2 W) :
    edgeVal U.toFun U.symm' x (Sym2.map (fun v => (i, v)) e)
      = edgeVal U.toFun U.symm' (fun v => x (i, v)) e := by
  induction e using Sym2.ind with
  | _ u v => rfl

/-- **The edges of `P_{m+1} □ F`** are the vertical ones together with the horizontal ones. -/
theorem ladder_edgeFinset (F : SimpleGraph W) [DecidableRel F.Adj]
    [DecidableRel (SimpleGraph.pathGraph (m + 1) □ F).Adj] :
    (SimpleGraph.pathGraph (m + 1) □ F).edgeFinset
      = ladderVertEdges (m + 1) F ∪ ladderHorEdges m W := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ p q =>
    obtain ⟨i, u⟩ := p
    obtain ⟨j, v⟩ := q
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.boxProd_adj,
      Finset.mem_union, mem_ladderVertEdges, mem_ladderHorEdges]
    exact ⟨fun h => h.symm, fun h => h.symm⟩

/-- No edge of `P_{m+1} □ F` is both vertical and horizontal. -/
theorem ladder_disjoint_edges (F : SimpleGraph W) [DecidableRel F.Adj] :
    Disjoint (ladderVertEdges (m + 1) F) (ladderHorEdges m W) := by
  classical
  rw [Finset.disjoint_left]
  intro e he he'
  induction e using Sym2.ind with
  | _ p q =>
    obtain ⟨i, u⟩ := p
    obtain ⟨j, v⟩ := q
    rw [mem_ladderVertEdges] at he
    rw [mem_ladderHorEdges] at he'
    exact he.1.ne he'.2

/-- **The edge product of `P_{m+1} □ F` factors** into the column weights `τ` and the
matching weights `χ`. -/
theorem ladder_prod_edgeVal (U : Kernel) (F : SimpleGraph W) [DecidableRel F.Adj]
    [DecidableRel (SimpleGraph.pathGraph (m + 1) □ F).Adj] (x : Fin (m + 1) × W → ℝ) :
    (∏ e ∈ (SimpleGraph.pathGraph (m + 1) □ F).edgeFinset, edgeVal U.toFun U.symm' x e)
      = (∏ i : Fin (m + 1), ladderTau U F fun v => x (i, v))
        * ∏ j : Fin m, ladderChi U (fun v => x (j.castSucc, v)) fun v => x (j.succ, v) := by
  classical
  rw [ladder_edgeFinset F, Finset.prod_union (ladder_disjoint_edges F)]
  congr 1
  · rw [ladderVertEdges, Finset.prod_image, Finset.prod_product]
    · exact Finset.prod_congr rfl fun i _ => by
        simp only [edgeVal_sym2map, ladderTau]
    · rintro ⟨i, e⟩ he ⟨i', e'⟩ he' heq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_univ,
        true_and] at he he'
      induction e using Sym2.ind with
      | _ u v =>
        induction e' using Sym2.ind with
        | _ u' v' =>
          simp only [Sym2.map_mk, Sym2.eq_iff, Prod.mk.injEq] at heq
          rcases heq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
          · subst h1; subst h2; subst h4; rfl
          · subst h1; subst h2; subst h4
            simp [Sym2.eq_swap]
  · rw [ladderHorEdges, Finset.prod_image, ← Finset.univ_product_univ, Finset.prod_product]
    · exact Finset.prod_congr rfl fun j _ => by
        simp only [ladderChi]
        rfl
    · rintro ⟨j, w⟩ _ ⟨j', w'⟩ _ heq
      simp only [Sym2.eq_iff, Prod.mk.injEq] at heq
      have hj := j.isLt
      have hj' := j'.isLt
      rcases heq with ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
      · have : j = j' := by
          have := congrArg Fin.val h1
          simp [Fin.ext_iff] at this ⊢
          omega
        simp [this, h2]
      · exfalso
        have e1 := congrArg Fin.val h1
        have e2 := congrArg Fin.val h3
        simp [Fin.val_succ] at e1 e2
        omega



/-! ## The transfer kernel of a ladder -/

section LadderKernel

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `φ = √τ`, the vector to which the transfer operator is applied. -/
noncomputable def ladderPhi (U : Kernel) (F : SimpleGraph W) [DecidableRel F.Adj]
    (x : W → ℝ) : ℝ := Real.sqrt (ladderTau U F x)

/-- The symmetric kernel `K(x,y) = φ(x) χ(x,y) φ(y)` of `eq:ladder-transfer`. -/
noncomputable def ladderKernel (U : Kernel) (F : SimpleGraph W) [DecidableRel F.Adj]
    (x y : W → ℝ) : ℝ := ladderPhi U F x * ladderChi U x y * ladderPhi U F y

omit [DecidableEq W] in
/-- `τ` is nonnegative, bounded and measurable. -/
theorem ladderTau_bdd (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (F : SimpleGraph W)
    [DecidableRel F.Adj] : ladderBdd (ladderTau U F) := by
  obtain ⟨C, hC0, hC⟩ := kernel_exists_bound U
  have hCle : ∀ x y, U.toFun x y ≤ C := fun x y => (le_abs_self _).trans (hC x y)
  refine ⟨?_, ?_, ⟨C ^ F.edgeFinset.card, ?_⟩⟩
  · refine Finset.measurable_prod _ fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v =>
      show Measurable fun x : W → ℝ => U.toFun (x u) (x v)
      exact U.meas'.comp (by fun_prop : Measurable fun x : W → ℝ => (x u, x v))
  · intro x
    refine Finset.prod_nonneg fun e _ => ?_
    induction e using Sym2.ind with
    | _ u v => exact hU _ _
  · intro x
    calc ladderTau U F x ≤ ∏ _e ∈ F.edgeFinset, C := by
          refine Finset.prod_le_prod (fun e _ => ?_) fun e _ => ?_
          · induction e using Sym2.ind with
            | _ u v => exact hU _ _
          · induction e using Sym2.ind with
            | _ u v => exact hCle _ _
      _ = C ^ F.edgeFinset.card := by rw [Finset.prod_const]

omit [DecidableEq W] in
/-- `χ` is a nonnegative bounded measurable kernel on `[0,1]^{V(F)}`. -/
theorem ladderChi_ker (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) :
    ladderKer (fun x y : W → ℝ => ladderChi U x y) := by
  obtain ⟨C, hC0, hC⟩ := kernel_exists_bound U
  have hCle : ∀ x y, U.toFun x y ≤ C := fun x y => (le_abs_self _).trans (hC x y)
  refine ⟨?_, ?_, ⟨C ^ Fintype.card W, ?_⟩⟩
  · refine Finset.measurable_prod _ fun v _ => ?_
    exact U.meas'.comp (by fun_prop :
      Measurable fun z : (W → ℝ) × (W → ℝ) => (z.1 v, z.2 v))
  · exact fun x y => Finset.prod_nonneg fun v _ => hU _ _
  · intro x y
    calc ladderChi U x y ≤ ∏ _v : W, C :=
          Finset.prod_le_prod (fun v _ => hU _ _) fun v _ => hCle _ _
      _ = C ^ Fintype.card W := by rw [Finset.prod_const, Finset.card_univ]

omit [DecidableEq W] in
/-- `χ` is symmetric. -/
theorem ladderChi_symm (U : Kernel) (x y : W → ℝ) : ladderChi U x y = ladderChi U y x :=
  Finset.prod_congr rfl fun _ _ => U.symm' _ _

omit [DecidableEq W] in
/-- `φ` is nonnegative, bounded and measurable. -/
theorem ladderPhi_bdd (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (F : SimpleGraph W)
    [DecidableRel F.Adj] : ladderBdd (ladderPhi U F) := by
  obtain ⟨hm, hnn, C, hC⟩ := ladderTau_bdd U hU F
  refine ⟨Real.continuous_sqrt.measurable.comp hm, fun x => Real.sqrt_nonneg _,
    ⟨Real.sqrt C, fun x => Real.sqrt_le_sqrt (hC x)⟩⟩

omit [DecidableEq W] in
/-- `φ² = τ`. -/
theorem ladderPhi_sq (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (F : SimpleGraph W)
    [DecidableRel F.Adj] (x : W → ℝ) : ladderPhi U F x * ladderPhi U F x = ladderTau U F x :=
  Real.mul_self_sqrt ((ladderTau_bdd U hU F).2.1 x)

omit [DecidableEq W] in
/-- `K` is a nonnegative bounded measurable kernel on `[0,1]^{V(F)}`. -/
theorem ladderKernel_ker (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (F : SimpleGraph W)
    [DecidableRel F.Adj] : ladderKer (ladderKernel U F) := by
  obtain ⟨hpm, hpnn, D, hD⟩ := ladderPhi_bdd U hU F
  obtain ⟨hcm, hcnn, E, hE⟩ := ladderChi_ker (W := W) U hU
  obtain ⟨D', hD'0, hD'⟩ : ∃ D' : ℝ, 0 ≤ D' ∧ ∀ x, ladderPhi U F x ≤ D' :=
    ⟨max D 0, le_max_right _ _, fun x => le_max_of_le_left (hD x)⟩
  obtain ⟨E', hE'0, hE'⟩ : ∃ E' : ℝ, 0 ≤ E' ∧ ∀ x y, ladderChi U x y ≤ E' :=
    ⟨max E 0, le_max_right _ _, fun x y => le_max_of_le_left (hE x y)⟩
  refine ⟨?_, ?_, ⟨D' * E' * D', ?_⟩⟩
  · exact ((hpm.comp measurable_fst).mul hcm).mul (hpm.comp measurable_snd)
  · exact fun x y => mul_nonneg (mul_nonneg (hpnn x) (hcnn x y)) (hpnn y)
  · intro x y
    refine mul_le_mul (mul_le_mul (hD' x) (hE' x y) (hcnn x y) hD'0) (hD' y) (hpnn y)
      (mul_nonneg hD'0 hE'0)

omit [DecidableEq W] in
/-- `K` is symmetric. -/
theorem ladderKernel_symm (U : Kernel) (F : SimpleGraph W) [DecidableRel F.Adj]
    (x y : W → ℝ) : ladderKernel U F x y = ladderKernel U F y x := by
  rw [ladderKernel, ladderKernel, ladderChi_symm]
  ring

omit [DecidableEq W] in
/-- The integrand of `ladderPow` for `K = ladderKernel U F` and `f = g = φ` is
`∏ τ(x_i) ∏ χ(x_i,x_{i+1})`. -/
theorem ladder_integrand_eq (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) (F : SimpleGraph W)
    [DecidableRel F.Adj] {m : ℕ} (y : Fin (m + 1) → (W → ℝ)) :
    ladderPhi U F (y 0) * (∏ j : Fin m, ladderKernel U F (y j.castSucc) (y j.succ)) *
        ladderPhi U F (y (Fin.last m))
      = (∏ i, ladderTau U F (y i)) * ∏ j : Fin m, ladderChi U (y j.castSucc) (y j.succ) := by
  have hcs : (∏ j : Fin m, ladderPhi U F (y j.castSucc)) * ladderPhi U F (y (Fin.last m))
      = ∏ i, ladderPhi U F (y i) :=
    (Fin.prod_univ_castSucc (f := fun i => ladderPhi U F (y i))).symm
  have hsucc : ladderPhi U F (y 0) * ∏ j : Fin m, ladderPhi U F (y j.succ)
      = ∏ i, ladderPhi U F (y i) :=
    (Fin.prod_univ_succ (f := fun i => ladderPhi U F (y i))).symm
  have hsq : (∏ i, ladderPhi U F (y i)) * (∏ i, ladderPhi U F (y i))
      = ∏ i, ladderTau U F (y i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => ladderPhi_sq U hU F (y i)
  calc ladderPhi U F (y 0) * (∏ j : Fin m, ladderKernel U F (y j.castSucc) (y j.succ)) *
        ladderPhi U F (y (Fin.last m))
      = ((∏ j : Fin m, ladderPhi U F (y j.castSucc)) * ladderPhi U F (y (Fin.last m))) *
          (ladderPhi U F (y 0) * ∏ j : Fin m, ladderPhi U F (y j.succ)) *
          (∏ j : Fin m, ladderChi U (y j.castSucc) (y j.succ)) := by
        simp only [ladderKernel, Finset.prod_mul_distrib]
        ring
    _ = (∏ i, ladderPhi U F (y i)) * (∏ i, ladderPhi U F (y i)) *
          (∏ j : Fin m, ladderChi U (y j.castSucc) (y j.succ)) := by rw [hcs, hsucc]
    _ = (∏ i, ladderTau U F (y i)) * ∏ j : Fin m, ladderChi U (y j.castSucc) (y j.succ) := by
        rw [hsq]

/-- **`t(P_{m+1} □ F, U) = ⟨φ, T^m φ⟩`.** -/
theorem ladder_tDensity_eq_ladderPow (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (F : SimpleGraph W) [DecidableRel F.Adj] (m : ℕ)
    [DecidableRel (SimpleGraph.pathGraph (m + 1) □ F).Adj] :
    U.tDensity (SimpleGraph.pathGraph (m + 1) □ F)
      = ladderPow (ladderKernel U F) (Measure.pi fun _ : W => unitμ) (ladderPhi U F)
          (ladderPhi U F) m := by
  classical
  have hmp := ladder_measurePreserving_uncurry (m + 1) W
  have hbig : ladderBdd fun x : (Fin (m + 1) × W) → ℝ =>
      ∏ e ∈ (SimpleGraph.pathGraph (m + 1) □ F).edgeFinset, edgeVal U.toFun U.symm' x e := by
    obtain ⟨C, hC0, hC⟩ := kernel_exists_bound U
    have hCle : ∀ x y, U.toFun x y ≤ C := fun x y => (le_abs_self _).trans (hC x y)
    refine ⟨?_, ?_, ⟨C ^ (SimpleGraph.pathGraph (m + 1) □ F).edgeFinset.card, ?_⟩⟩
    · refine Finset.measurable_prod _ fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v =>
        show Measurable fun x : (Fin (m + 1) × W) → ℝ => U.toFun (x u) (x v)
        exact U.meas'.comp (by fun_prop :
          Measurable fun x : (Fin (m + 1) × W) → ℝ => (x u, x v))
    · intro x
      refine Finset.prod_nonneg fun e _ => ?_
      induction e using Sym2.ind with
      | _ u v => exact hU _ _
    · intro x
      calc (∏ e ∈ (SimpleGraph.pathGraph (m + 1) □ F).edgeFinset,
              edgeVal U.toFun U.symm' x e)
          ≤ ∏ _e ∈ (SimpleGraph.pathGraph (m + 1) □ F).edgeFinset, C := by
            refine Finset.prod_le_prod (fun e _ => ?_) fun e _ => ?_
            · induction e using Sym2.ind with
              | _ u v => exact hU _ _
            · induction e using Sym2.ind with
              | _ u v => exact hCle _ _
        _ = C ^ (SimpleGraph.pathGraph (m + 1) □ F).edgeFinset.card := by rw [Finset.prod_const]
  rw [Kernel.tDensity, ← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hbig.1.aestronglyMeasurable, ladderPow]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show (∏ e ∈ (SimpleGraph.pathGraph (m + 1) □ F).edgeFinset,
      edgeVal U.toFun U.symm' (fun p => y p.1 p.2) e)
    = ladderPhi U F (y 0) * (∏ j : Fin m, ladderKernel U F (y j.castSucc) (y j.succ)) *
      ladderPhi U F (y (Fin.last m))
  rw [ladder_integrand_eq U hU F y]
  exact ladder_prod_edgeVal U F (fun p => y p.1 p.2)

end LadderKernel

/-! ## Finner's inequality for one column -/


open MeasureTheory SimpleGraph

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **The Hölder step for one column.**  For an `(a-1)`-regular graph `F`, a nonnegative kernel
`U` and nonnegative bounded measurable weights `g_v`, Finner's inequality with exponent `p` on
the edge factors and `q` on the vertex factors, where `(a-1)/p + 1/q ≤ 1`. -/
theorem ladder_column_finner (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (F : SimpleGraph W) [DecidableRel F.Adj] {a : ℕ} (ha : 1 ≤ a) (hF : ∀ v, F.degree v = a - 1)
    (g : W → ℝ → ℝ) (hgm : ∀ v, Measurable (g v)) (hgn : ∀ v t, 0 ≤ g v t)
    (hgb : ∀ v, ∃ C, ∀ t, g v t ≤ C) {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hcov : ((a : ℝ) - 1) / p + 1 / q ≤ 1) :
    ∫ y : W → ℝ, (∏ e ∈ F.edgeFinset, edgeVal U.toFun U.symm' y e) * ∏ v, g v (y v)
        ∂(Measure.pi fun _ : W => unitμ)
      ≤ U.moment p ^ ((F.edgeFinset.card : ℝ) / p) *
          ∏ v, (∫ t, g v t ^ q ∂unitμ) ^ (1 / q) := by
  classical
  obtain ⟨C, hCbdd⟩ := U.bdd'
  set A := ({e // e ∈ F.edgeFinset} ⊕ W) with hA
  let S : A → Finset W := fun α =>
    match α with
    | Sum.inl e => Finset.univ.filter fun v => v ∈ (e : Sym2 W)
    | Sum.inr v => {v}
  let fA : A → (W → ℝ) → ℝ := fun α y =>
    match α with
    | Sum.inl e => edgeVal U.toFun U.symm' y (e : Sym2 W)
    | Sum.inr v => g v (y v)
  let pA : A → ℝ := fun α =>
    match α with
    | Sum.inl _ => p
    | Sum.inr _ => q
  have hpA : ∀ α, 1 ≤ pA α := by rintro (e | v) <;> simpa [pA] using ‹_›
  have hmeas : ∀ α, Measurable (fA α) := by
    rintro (⟨e, -⟩ | v)
    · induction e using Sym2.ind with
      | _ u w =>
        show Measurable fun y : W → ℝ => U.toFun (y u) (y w)
        exact U.meas'.comp (by fun_prop : Measurable fun y : W → ℝ => (y u, y w))
    · exact (hgm v).comp (measurable_pi_apply v)
  have hnonneg : ∀ α y, 0 ≤ fA α y := by
    rintro (⟨e, -⟩ | v) y
    · induction e using Sym2.ind with
      | _ u w => exact hU _ _
    · exact hgn v _
  have hbdd : ∀ α, ∃ D, ∀ y, fA α y ≤ D := by
    rintro (⟨e, -⟩ | v)
    · refine ⟨C, fun y => ?_⟩
      induction e using Sym2.ind with
      | _ u w => exact (le_abs_self _).trans (hCbdd _ _)
    · obtain ⟨D, hD⟩ := hgb v
      exact ⟨D, fun y => hD _⟩
  have hdep : ∀ α y y', (∀ i ∈ S α, y i = y' i) → fA α y = fA α y' := by
    rintro (⟨e, -⟩ | v) y y'
    · induction e using Sym2.ind with
      | _ u w =>
        intro h
        show U.toFun (y u) (y w) = U.toFun (y' u) (y' w)
        rw [h u (by simp [S]), h w (by simp [S])]
    · intro h
      show g v (y v) = g v (y' v)
      rw [h v (by simp [S])]
  have hcover : ∀ i : W, ∑ α ∈ Finset.univ.filter (fun α : A => i ∈ S α), 1 / pA α ≤ 1 := by
    intro i
    rw [Finset.sum_filter, Fintype.sum_sum_type]
    have h1 : ∑ e : {e // e ∈ F.edgeFinset}, (if i ∈ S (Sum.inl e) then 1 / pA (Sum.inl e) else 0)
        = ((a : ℝ) - 1) / p := by
      have : ∑ e : {e // e ∈ F.edgeFinset},
          (if i ∈ S (Sum.inl e) then 1 / pA (Sum.inl e) else 0)
          = ∑ e ∈ F.edgeFinset, (if i ∈ e then 1 / p else 0) := by
        rw [← Finset.sum_coe_sort F.edgeFinset (fun e => if i ∈ e then 1 / p else 0)]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp [S, pA]
      rw [this, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, smul_zero,
        add_zero]
      have hcard : (F.edgeFinset.filter fun e => i ∈ e).card = a - 1 := by
        rw [← F.incidenceFinset_eq_filter i, SimpleGraph.card_incidenceFinset_eq_degree, hF]
      rw [hcard, Nat.cast_sub ha, Nat.cast_one]
      ring
    have h2 : ∑ v : W, (if i ∈ S (Sum.inr v) then 1 / pA (Sum.inr v) else 0) = 1 / q := by
      have : ∀ v : W, (if i ∈ S (Sum.inr v) then 1 / pA (Sum.inr v) else 0)
          = (if v = i then 1 / q else 0) := by
        intro v
        simp only [S, pA, Finset.mem_singleton]
        by_cases h : i = v
        · rw [if_pos h, if_pos h.symm]
        · rw [if_neg h, if_neg (fun hh => h hh.symm)]
      rw [Finset.sum_congr rfl fun v _ => this v, Finset.sum_ite_eq' Finset.univ i]
      simp
    rw [h1, h2]
    exact hcov
  have hfin := finner S fA pA hpA hmeas hnonneg hbdd hdep hcover
  have hL : ∫ y : W → ℝ, ∏ α, fA α y ∂(Measure.pi fun _ : W => unitμ)
      = ∫ y : W → ℝ, (∏ e ∈ F.edgeFinset, edgeVal U.toFun U.symm' y e) * ∏ v, g v (y v)
        ∂(Measure.pi fun _ : W => unitμ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show (∏ α : A, fA α y)
        = (∏ e ∈ F.edgeFinset, edgeVal U.toFun U.symm' y e) * ∏ v, g v (y v)
    rw [Fintype.prod_sum_type]
    congr 1
    exact Finset.prod_coe_sort F.edgeFinset fun e => edgeVal U.toFun U.symm' y e
  have hRl : ∀ e : {e // e ∈ F.edgeFinset},
      (∫ y : W → ℝ, fA (Sum.inl e) y ^ pA (Sum.inl e) ∂(Measure.pi fun _ : W => unitμ))
        = U.moment p := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u w =>
      have huw : u ≠ w := by
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
        exact he.ne
      show ∫ y : W → ℝ, U.toFun (y u) (y w) ^ p ∂(Measure.pi fun _ : W => unitμ) = _
      exact integral_pi_pair (g := fun z : ℝ × ℝ => U.toFun z.1 z.2 ^ p) huw
        (U.meas'.pow_const _)
  have hRr : ∀ v : W,
      (∫ y : W → ℝ, fA (Sum.inr v) y ^ pA (Sum.inr v) ∂(Measure.pi fun _ : W => unitμ))
        = ∫ t, g v t ^ q ∂unitμ := by
    intro v
    exact integral_pi_eval_coord (b := v) (g := fun t => g v t ^ q) ((hgm v).pow_const q)
  rw [hL] at hfin
  refine hfin.trans (le_of_eq ?_)
  rw [Fintype.prod_sum_type]
  congr 1
  · have : ∀ e : {e // e ∈ F.edgeFinset},
        (∫ y : W → ℝ, fA (Sum.inl e) y ^ pA (Sum.inl e) ∂(Measure.pi fun _ : W => unitμ))
          ^ (1 / pA (Sum.inl e)) = U.moment p ^ (1 / p) := by
      intro e; rw [hRl e]
    rw [Finset.prod_congr rfl fun e _ => this e, Finset.prod_const, Finset.card_univ,
      Fintype.card_coe, ← Real.rpow_natCast (U.moment p ^ (1 / p)) F.edgeFinset.card,
      ← Real.rpow_mul (U.moment_nonneg hU p)]
    congr 1
    field_simp
  · exact Finset.prod_congr rfl fun v _ => by rw [hRr v]



/-! ## The two Hölder estimates -/

section Estimates

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- A real power of a nonnegative bounded measurable function is one. -/
theorem ladderBdd_rpow {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : ladderBdd f) {s : ℝ}
    (hs : 0 ≤ s) : ladderBdd fun x => f x ^ s := by
  obtain ⟨hm, hnn, C, hC⟩ := hf
  refine ⟨hm.pow_const s, fun x => Real.rpow_nonneg (hnn x) s, ⟨max C 0 ^ s, fun x => ?_⟩⟩
  exact Real.rpow_le_rpow (hnn x) (le_max_of_le_left (hC x)) hs

/-- `d_{U,r}` is nonnegative, bounded and measurable. -/
theorem ladder_degreeMoment_bdd (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {r : ℝ}
    (hr : 0 ≤ r) : ladderBdd (U.degreeMoment r) := by
  obtain ⟨C, hC0, hCabs⟩ := kernel_exists_bound U
  have hC : ∀ x y, U.toFun x y ≤ C := fun x y => (le_abs_self _).trans (hCabs x y)
  exact ⟨kernel_measurable_degreeMoment U r, kernel_degreeMoment_nonneg U hU r,
    ⟨C ^ r, kernel_degreeMoment_le U hU hC hr⟩⟩

/-- `M_r(U) = ∫ d_{U,r}`. -/
theorem ladder_moment_eq (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {r : ℝ} (hr : 0 ≤ r) :
    U.moment r = ∫ t, U.degreeMoment r t ∂unitμ := by
  obtain ⟨C, hC0, hCabs⟩ := kernel_exists_bound U
  have hC : ∀ x y, U.toFun x y ≤ C := fun x y => (le_abs_self _).trans (hCabs x y)
  have hint : Integrable (fun z : ℝ × ℝ => U.toFun z.1 z.2 ^ r) (unitμ.prod unitμ) :=
    integrable_of_abs_le (U.meas'.pow_const r) (C ^ r) fun z => by
      rw [abs_of_nonneg (Real.rpow_nonneg (hU _ _) r)]
      exact Real.rpow_le_rpow (hU _ _) (hC _ _) hr
  show (∫ z, U.toFun z.1 z.2 ^ r ∂gμ) = _
  rw [gμ, integral_prod _ hint]
  rfl

omit [DecidableEq W] in
/-- **Handshake**: `2|E(F)| = n_F (a-1)` for an `(a-1)`-regular `F`. -/
theorem ladder_handshake {a : ℕ} (ha : 1 ≤ a) (F : SimpleGraph W) [DecidableRel F.Adj]
    (hF : ∀ v, F.degree v = a - 1) :
    2 * (F.edgeFinset.card : ℝ) = (Fintype.card W : ℝ) * ((a : ℝ) - 1) := by
  have h : ∑ v : W, F.degree v = 2 * F.edgeFinset.card := F.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl (fun v _ => hF v), Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h
  have h' : ((Fintype.card W * (a - 1) : ℕ) : ℝ) = ((2 * F.edgeFinset.card : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_one, Nat.cast_ofNat] at h'
  linarith

omit [DecidableEq W] in
/-- `χ(x,y)² = ∏_v U(x_v,y_v)²`. -/
theorem ladderChi_sq (U : Kernel) (x y : W → ℝ) :
    ladderChi U x y ^ 2 = ∏ v, U.toFun (x v) (y v) ^ (2 : ℝ) := by
  rw [ladderChi, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← Real.rpow_natCast (U.toFun (x v) (y v)) 2]
  norm_num

/-- The Hölder step of one column with exponent `a+1` on the edges and `(a+1)/2` on the
vertices. -/
theorem ladder_column_step (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {a : ℕ} (ha : 2 ≤ a)
    (F : SimpleGraph W) [DecidableRel F.Adj] (hF : ∀ v, F.degree v = a - 1)
    (g : W → ℝ → ℝ) (hg : ∀ v, ladderBdd (g v)) :
    ∫ y : W → ℝ, ladderTau U F y * ∏ v, g v (y v) ∂(Measure.pi fun _ : W => unitμ)
      ≤ U.moment ((a : ℝ) + 1) ^ ((F.edgeFinset.card : ℝ) / ((a : ℝ) + 1)) *
        ∏ v, (∫ t, g v t ^ (((a : ℝ) + 1) / 2) ∂unitμ) ^ (2 / ((a : ℝ) + 1)) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hcov : ((a : ℝ) - 1) / ((a : ℝ) + 1) + 1 / (((a : ℝ) + 1) / 2) ≤ 1 := by
    rw [one_div_div]
    have h : (0 : ℝ) < (a : ℝ) + 1 := by linarith
    rw [div_add_div _ _ (ne_of_gt h) (ne_of_gt h), div_le_one (by positivity)]
    nlinarith
  have h := ladder_column_finner U hU F (by omega : 1 ≤ a) hF g (fun v => (hg v).1)
    (fun v t => (hg v).2.1 t) (fun v => (hg v).2.2) (p := (a : ℝ) + 1) (q := ((a : ℝ) + 1) / 2)
    (by linarith) (by linarith) hcov
  rw [one_div_div] at h
  exact h

/-- The Hölder step of one column with exponent `a` on both the edges and the vertices. -/
theorem ladder_column_step_a (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y) {a : ℕ} (ha : 2 ≤ a)
    (F : SimpleGraph W) [DecidableRel F.Adj] (hF : ∀ v, F.degree v = a - 1)
    (g : W → ℝ → ℝ) (hg : ∀ v, ladderBdd (g v)) :
    ∫ y : W → ℝ, ladderTau U F y * ∏ v, g v (y v) ∂(Measure.pi fun _ : W => unitμ)
      ≤ U.moment (a : ℝ) ^ ((F.edgeFinset.card : ℝ) / (a : ℝ)) *
        ∏ v, (∫ t, g v t ^ (a : ℝ) ∂unitμ) ^ (1 / (a : ℝ)) := by
  have haR : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hcov : ((a : ℝ) - 1) / (a : ℝ) + 1 / (a : ℝ) ≤ 1 := by
    rw [div_add_div _ _ (by linarith : (a:ℝ) ≠ 0) (by linarith : (a:ℝ) ≠ 0),
      div_le_one (by positivity)]
    nlinarith
  exact ladder_column_finner U hU F (by omega : 1 ≤ a) hF g (fun v => (hg v).1)
    (fun v t => (hg v).2.1 t) (fun v => (hg v).2.2) (p := (a : ℝ)) (q := (a : ℝ))
    (by linarith) (by linarith) hcov

/-- **`‖T‖_HS² ≤ M_{a+1}(U)^{n_F}`**, the Hilbert–Schmidt bound of `eq:ladder-transfer`. -/
theorem ladder_hs_le {a : ℕ} (ha : 2 ≤ a) (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (F : SimpleGraph W) [DecidableRel F.Adj] (hF : ∀ v, F.degree v = a - 1)
    (hY : 0 < U.moment ((a : ℝ) + 1)) :
    ladderHS (ladderKernel U F) (Measure.pi fun _ : W => unitμ) ^ 2
      ≤ U.moment ((a : ℝ) + 1) ^ (Fintype.card W : ℝ) := by
  have haR : (2:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have ha1 : (0:ℝ) < (a:ℝ) + 1 := by linarith
  have hhand := ladder_handshake (by omega : 1 ≤ a) F hF
  have hKer := ladderKernel_ker U hU F
  have hTau := ladderTau_bdd U hU F
  have hdeg := ladder_degreeMoment_bdd U hU (r := (a:ℝ) + 1) (by linarith)
  have hK2 : ∀ x y : W → ℝ, ladderKernel U F x y ^ 2
      = ladderTau U F x * (ladderTau U F y * ladderChi U x y ^ 2) := by
    intro x y
    have h : ladderKernel U F x y ^ 2
        = (ladderPhi U F x * ladderPhi U F x) *
          ((ladderPhi U F y * ladderPhi U F y) * ladderChi U x y ^ 2) := by
      rw [ladderKernel]; ring
    rw [h, ladderPhi_sq U hU F x, ladderPhi_sq U hU F y]
  obtain ⟨Inn, hInn⟩ : ∃ Inn : (W → ℝ) → ℝ, Inn = fun x =>
      ∫ y, ladderTau U F y * ladderChi U x y ^ 2 ∂(Measure.pi fun _ : W => unitμ) := ⟨_, rfl⟩
  have hInnOp : Inn = ladderOp (fun x y => ladderChi U x y ^ 2)
      (Measure.pi fun _ : W => unitμ) (ladderTau U F) := by
    rw [hInn]; funext x
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hInnBdd : ladderBdd Inn := by
    rw [hInnOp]
    exact ladderOp_bdd (ladderKer_sq (ladderChi_ker (W := W) U hU)) hTau
  have hHS : ladderHS (ladderKernel U F) (Measure.pi fun _ : W => unitμ) ^ 2
      = ∫ x, ladderTau U F x * Inn x ∂(Measure.pi fun _ : W => unitμ) := by
    rw [ladderHS_sq hKer]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    rw [hInn]
    show (∫ y, ladderKernel U F x y ^ 2 ∂(Measure.pi fun _ : W => unitμ))
      = ladderTau U F x *
        ∫ y, ladderTau U F y * ladderChi U x y ^ 2 ∂(Measure.pi fun _ : W => unitμ)
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => hK2 x y)
  -- the inner Hölder step
  have hinner : ∀ x : W → ℝ, Inn x
      ≤ U.moment ((a:ℝ) + 1) ^ ((F.edgeFinset.card : ℝ) / ((a:ℝ) + 1)) *
        ∏ v, U.degreeMoment ((a:ℝ) + 1) (x v) ^ (2 / ((a:ℝ) + 1)) := by
    intro x
    obtain ⟨C, hC0, hCabs⟩ := kernel_exists_bound U
    have hgb : ∀ v : W, ladderBdd fun t => U.toFun (x v) t ^ (2:ℝ) := by
      intro v
      refine ⟨(U.meas'.comp measurable_prodMk_left).pow_const 2,
        fun t => Real.rpow_nonneg (hU _ _) 2, ⟨C ^ (2:ℝ), fun t => ?_⟩⟩
      exact Real.rpow_le_rpow (hU _ _) ((le_abs_self _).trans (hCabs _ _)) (by norm_num)
    have h := ladder_column_step U hU ha F hF (fun v t => U.toFun (x v) t ^ (2:ℝ)) hgb
    have hL : (∫ y : W → ℝ, ladderTau U F y * ∏ v, U.toFun (x v) (y v) ^ (2:ℝ)
          ∂(Measure.pi fun _ : W => unitμ)) = Inn x := by
      rw [hInn]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      show ladderTau U F y * ∏ v, U.toFun (x v) (y v) ^ (2:ℝ)
        = ladderTau U F y * ladderChi U x y ^ 2
      rw [ladderChi_sq]
    have hR : ∀ v : W, (∫ t, (U.toFun (x v) t ^ (2:ℝ)) ^ (((a:ℝ) + 1) / 2) ∂unitμ)
        = U.degreeMoment ((a:ℝ) + 1) (x v) := by
      intro v
      show (∫ t, (U.toFun (x v) t ^ (2:ℝ)) ^ (((a:ℝ) + 1) / 2) ∂unitμ)
        = ∫ t, U.toFun (x v) t ^ ((a:ℝ) + 1) ∂unitμ
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show (U.toFun (x v) t ^ (2:ℝ)) ^ (((a:ℝ) + 1) / 2) = U.toFun (x v) t ^ ((a:ℝ) + 1)
      rw [← Real.rpow_mul (hU _ _)]
      congr 1
      field_simp
    rw [hL] at h
    simpa only [hR] using h
  -- the outer Hölder step
  have hprodBdd : ladderBdd fun x : W → ℝ =>
      ∏ v, U.degreeMoment ((a:ℝ) + 1) (x v) ^ (2 / ((a:ℝ) + 1)) :=
    ladderBdd_prod fun v =>
      ladderBdd_comp (ladderBdd_rpow hdeg (by positivity)) (measurable_pi_apply v)
  have houter : ∫ x, ladderTau U F x * Inn x ∂(Measure.pi fun _ : W => unitμ)
      ≤ U.moment ((a:ℝ) + 1) ^ ((F.edgeFinset.card : ℝ) / ((a:ℝ) + 1)) *
        ∫ x, ladderTau U F x * ∏ v, U.degreeMoment ((a:ℝ) + 1) (x v) ^ (2 / ((a:ℝ) + 1))
          ∂(Measure.pi fun _ : W => unitμ) := by
    rw [← integral_const_mul]
    refine integral_mono (ladderBdd_integrable (ladderBdd_mul hTau hInnBdd))
      (ladderBdd_integrable (ladderBdd_mul
        ⟨measurable_const, fun _ => Real.rpow_nonneg hY.le _, ⟨_, fun _ => le_rfl⟩⟩
        (ladderBdd_mul hTau hprodBdd))) fun x => ?_
    have := mul_le_mul_of_nonneg_left (hinner x) (hTau.2.1 x)
    calc ladderTau U F x * Inn x
        ≤ ladderTau U F x * (U.moment ((a:ℝ) + 1) ^ ((F.edgeFinset.card : ℝ) / ((a:ℝ) + 1)) *
            ∏ v, U.degreeMoment ((a:ℝ) + 1) (x v) ^ (2 / ((a:ℝ) + 1))) := this
      _ = U.moment ((a:ℝ) + 1) ^ ((F.edgeFinset.card : ℝ) / ((a:ℝ) + 1)) *
            (ladderTau U F x * ∏ v, U.degreeMoment ((a:ℝ) + 1) (x v) ^ (2 / ((a:ℝ) + 1))) := by
          ring
  have hstep2 : ∫ x, ladderTau U F x * ∏ v, U.degreeMoment ((a:ℝ) + 1) (x v) ^ (2 / ((a:ℝ) + 1))
        ∂(Measure.pi fun _ : W => unitμ)
      ≤ U.moment ((a:ℝ) + 1) ^ ((F.edgeFinset.card : ℝ) / ((a:ℝ) + 1)) *
        (U.moment ((a:ℝ) + 1) ^ (2 / ((a:ℝ) + 1))) ^ (Fintype.card W) := by
    have hgb : ∀ v : W, ladderBdd fun t => U.degreeMoment ((a:ℝ) + 1) t ^ (2 / ((a:ℝ) + 1)) :=
      fun v => ladderBdd_rpow hdeg (by positivity)
    have h := ladder_column_step U hU ha F hF
      (fun _ t => U.degreeMoment ((a:ℝ) + 1) t ^ (2 / ((a:ℝ) + 1))) hgb
    have hR : ∀ v : W,
        (∫ t, (U.degreeMoment ((a:ℝ) + 1) t ^ (2 / ((a:ℝ) + 1))) ^ (((a:ℝ) + 1) / 2) ∂unitμ)
          = U.moment ((a:ℝ) + 1) := by
      intro v
      rw [ladder_moment_eq U hU (r := (a:ℝ) + 1) (by linarith)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show (U.degreeMoment ((a:ℝ) + 1) t ^ (2 / ((a:ℝ) + 1))) ^ (((a:ℝ) + 1) / 2)
        = U.degreeMoment ((a:ℝ) + 1) t
      rw [← Real.rpow_mul (kernel_degreeMoment_nonneg U hU _ t),
        show 2 / ((a:ℝ) + 1) * (((a:ℝ) + 1) / 2) = 1 by field_simp, Real.rpow_one]
    rw [Finset.prod_congr rfl (fun v _ => by rw [hR v]), Finset.prod_const,
      Finset.card_univ] at h
    exact h
  rw [hHS]
  refine houter.trans ?_
  refine (mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg hY.le _)).trans ?_
  rw [ladder_rpow_pow hY.le, ← Real.rpow_add hY, ← Real.rpow_add hY]
  refine le_of_eq ?_
  congr 1
  field_simp
  nlinarith [hhand]

/-- **`eq:ladder-base-holder`.**  `t(P_3 □ F, U) ≤ Φ(M_a, M_{a+1})^{n_F}`. -/
theorem ladder_base_holder {a : ℕ} (ha : 2 ≤ a) (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (F : SimpleGraph W) [DecidableRel F.Adj] (hF : ∀ v, F.degree v = a - 1) :
    ladderPow (ladderKernel U F) (Measure.pi fun _ : W => unitμ) (ladderPhi U F)
        (ladderPhi U F) 2
      ≤ (U.moment (a:ℝ) ^ (((a:ℝ) - 1) / (a:ℝ)) *
          U.moment ((a:ℝ) + 1) ^ (((a:ℝ) - 1) / (2 * ((a:ℝ) + 1))) *
          ((U.moment ((a:ℝ) + 1) + U.moment (a:ℝ) ^ (((a:ℝ) + 1) / (a:ℝ))) / 2)
            ^ (2 / ((a:ℝ) + 1))) ^ (Fintype.card W : ℝ) := by
  have haR : (2:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have ha0 : (0:ℝ) < (a:ℝ) := by linarith
  have ha1 : (0:ℝ) < (a:ℝ) + 1 := by linarith
  have hhand := ladder_handshake (by omega : 1 ≤ a) F hF
  have hXnn : 0 ≤ U.moment (a:ℝ) := U.moment_nonneg hU _
  have hYnn : 0 ≤ U.moment ((a:ℝ) + 1) := U.moment_nonneg hU _
  have hSnn : (0:ℝ) ≤ (U.moment ((a:ℝ) + 1) + U.moment (a:ℝ) ^ (((a:ℝ) + 1) / (a:ℝ))) / 2 := by
    have := Real.rpow_nonneg hXnn (((a:ℝ) + 1) / (a:ℝ))
    linarith
  have hTau := ladderTau_bdd U hU F
  have hPhi := ladderPhi_bdd U hU F
  have hKer := ladderKernel_ker U hU F
  have hdeg := ladder_degreeMoment_bdd U hU (r := (a:ℝ)) (by linarith)
  -- `T φ = φ · Kfun`
  obtain ⟨Kfun, hKfun⟩ : ∃ Kfun : (W → ℝ) → ℝ, Kfun = fun x =>
      ∫ y, ladderTau U F y * ladderChi U x y ∂(Measure.pi fun _ : W => unitμ) := ⟨_, rfl⟩
  have hKfunOp : Kfun = ladderOp (ladderChi U) (Measure.pi fun _ : W => unitμ)
      (ladderTau U F) := by
    rw [hKfun]; funext x
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => mul_comm _ _)
  have hKfunBdd : ladderBdd Kfun := by
    rw [hKfunOp]; exact ladderOp_bdd (ladderChi_ker (W := W) U hU) hTau
  have hTphi : ∀ x : W → ℝ,
      ladderOp (ladderKernel U F) (Measure.pi fun _ : W => unitμ) (ladderPhi U F) x
        = ladderPhi U F x * Kfun x := by
    intro x
    show (∫ y, ladderKernel U F x y * ladderPhi U F y ∂(Measure.pi fun _ : W => unitμ))
      = ladderPhi U F x * Kfun x
    rw [hKfun, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    show ladderPhi U F x * ladderChi U x y * ladderPhi U F y * ladderPhi U F y
      = ladderPhi U F x * (ladderTau U F y * ladderChi U x y)
    rw [← ladderPhi_sq U hU F y]; ring
  have hpow2 : ladderPow (ladderKernel U F) (Measure.pi fun _ : W => unitμ) (ladderPhi U F)
        (ladderPhi U F) 2
      = ∫ x, ladderTau U F x * Kfun x ^ 2 ∂(Measure.pi fun _ : W => unitμ) := by
    rw [ladderPow_two hKer (ladderKernel_symm U F) hPhi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show ladderOp (ladderKernel U F) (Measure.pi fun _ : W => unitμ) (ladderPhi U F) x *
        ladderOp (ladderKernel U F) (Measure.pi fun _ : W => unitμ) (ladderPhi U F) x
      = ladderTau U F x * Kfun x ^ 2
    rw [hTphi x]
    calc ladderPhi U F x * Kfun x * (ladderPhi U F x * Kfun x)
        = (ladderPhi U F x * ladderPhi U F x) * Kfun x ^ 2 := by ring
      _ = ladderTau U F x * Kfun x ^ 2 := by rw [ladderPhi_sq U hU F x]
  -- the first Hölder step
  have hKbound : ∀ x : W → ℝ, Kfun x
      ≤ U.moment (a:ℝ) ^ ((F.edgeFinset.card : ℝ) / (a:ℝ)) *
        ∏ v, U.degreeMoment (a:ℝ) (x v) ^ (1 / (a:ℝ)) := by
    intro x
    obtain ⟨C, hC0, hCabs⟩ := kernel_exists_bound U
    have hgb : ∀ v : W, ladderBdd fun t => U.toFun (x v) t := by
      intro v
      exact ⟨U.meas'.comp measurable_prodMk_left, fun t => hU _ _,
        ⟨C, fun t => (le_abs_self _).trans (hCabs _ _)⟩⟩
    have h := ladder_column_step_a U hU ha F hF (fun v t => U.toFun (x v) t) hgb
    rw [show (∫ y : W → ℝ, ladderTau U F y * ∏ v, U.toFun (x v) (y v)
        ∂(Measure.pi fun _ : W => unitμ)) = Kfun x from by simp only [hKfun]; rfl] at h
    exact h
  have hprodBdd : ladderBdd fun x : W → ℝ => ∏ v, U.degreeMoment (a:ℝ) (x v) ^ (2 / (a:ℝ)) :=
    ladderBdd_prod fun v =>
      ladderBdd_comp (ladderBdd_rpow hdeg (by positivity)) (measurable_pi_apply v)
  have hstep1 : ∫ x, ladderTau U F x * Kfun x ^ 2 ∂(Measure.pi fun _ : W => unitμ)
      ≤ (U.moment (a:ℝ) ^ ((F.edgeFinset.card : ℝ) / (a:ℝ))) ^ 2 *
        ∫ x, ladderTau U F x * ∏ v, U.degreeMoment (a:ℝ) (x v) ^ (2 / (a:ℝ))
          ∂(Measure.pi fun _ : W => unitμ) := by
    rw [← integral_const_mul]
    refine integral_mono (ladderBdd_integrable (ladderBdd_mul hTau (ladderBdd_sq hKfunBdd)))
      (ladderBdd_integrable (ladderBdd_mul
        ⟨measurable_const, fun _ => by positivity, ⟨_, fun _ => le_rfl⟩⟩
        (ladderBdd_mul hTau hprodBdd))) fun x => ?_
    have hsq : Kfun x ^ 2
        ≤ (U.moment (a:ℝ) ^ ((F.edgeFinset.card : ℝ) / (a:ℝ))) ^ 2 *
          ∏ v, U.degreeMoment (a:ℝ) (x v) ^ (2 / (a:ℝ)) := by
      have h1 := pow_le_pow_left₀ (hKfunBdd.2.1 x) (hKbound x) 2
      rw [mul_pow, ← Finset.prod_pow] at h1
      refine h1.trans (le_of_eq ?_)
      congr 1
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [ladder_rpow_pow (kernel_degreeMoment_nonneg U hU _ (x v))]
      congr 1
      push_cast
      ring
    calc ladderTau U F x * Kfun x ^ 2
        ≤ ladderTau U F x * ((U.moment (a:ℝ) ^ ((F.edgeFinset.card : ℝ) / (a:ℝ))) ^ 2 *
            ∏ v, U.degreeMoment (a:ℝ) (x v) ^ (2 / (a:ℝ))) :=
          mul_le_mul_of_nonneg_left hsq (hTau.2.1 x)
      _ = (U.moment (a:ℝ) ^ ((F.edgeFinset.card : ℝ) / (a:ℝ))) ^ 2 *
            (ladderTau U F x * ∏ v, U.degreeMoment (a:ℝ) (x v) ^ (2 / (a:ℝ))) := by ring
  -- the second Hölder step
  have hRle : (∫ t, U.degreeMoment (a:ℝ) t ^ (((a:ℝ) + 1) / (a:ℝ)) ∂unitμ)
      ≤ (U.moment ((a:ℝ) + 1) + U.moment (a:ℝ) ^ (((a:ℝ) + 1) / (a:ℝ))) / 2 := by
    have h := integral_degreeMoment_rpow_le U hU (r := (a:ℝ)) (q := ((a:ℝ) + 1) / (a:ℝ))
      (by linarith) (by rw [lt_div_iff₀ ha0]; linarith)
      (by rw [div_le_iff₀ ha0]; linarith)
    rwa [show (a:ℝ) * (((a:ℝ) + 1) / (a:ℝ)) = (a:ℝ) + 1 by field_simp] at h
  have hstep2 : ∫ x, ladderTau U F x * ∏ v, U.degreeMoment (a:ℝ) (x v) ^ (2 / (a:ℝ))
        ∂(Measure.pi fun _ : W => unitμ)
      ≤ U.moment ((a:ℝ) + 1) ^ ((F.edgeFinset.card : ℝ) / ((a:ℝ) + 1)) *
        (((U.moment ((a:ℝ) + 1) + U.moment (a:ℝ) ^ (((a:ℝ) + 1) / (a:ℝ))) / 2)
          ^ (2 / ((a:ℝ) + 1))) ^ (Fintype.card W) := by
    have hgb : ∀ v : W, ladderBdd fun t => U.degreeMoment (a:ℝ) t ^ (2 / (a:ℝ)) :=
      fun v => ladderBdd_rpow hdeg (by positivity)
    have h := ladder_column_step U hU ha F hF
      (fun _ t => U.degreeMoment (a:ℝ) t ^ (2 / (a:ℝ))) hgb
    have hR : ∀ v : W,
        (∫ t, (U.degreeMoment (a:ℝ) t ^ (2 / (a:ℝ))) ^ (((a:ℝ) + 1) / 2) ∂unitμ)
          = ∫ t, U.degreeMoment (a:ℝ) t ^ (((a:ℝ) + 1) / (a:ℝ)) ∂unitμ := by
      intro v
      refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
      show (U.degreeMoment (a:ℝ) t ^ (2 / (a:ℝ))) ^ (((a:ℝ) + 1) / 2)
        = U.degreeMoment (a:ℝ) t ^ (((a:ℝ) + 1) / (a:ℝ))
      rw [← Real.rpow_mul (kernel_degreeMoment_nonneg U hU _ t)]
      congr 1
      field_simp
    rw [Finset.prod_congr rfl (fun v _ => by rw [hR v]), Finset.prod_const,
      Finset.card_univ] at h
    refine h.trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hYnn _)
    refine pow_le_pow_left₀ (Real.rpow_nonneg (integral_nonneg fun t =>
      Real.rpow_nonneg (kernel_degreeMoment_nonneg U hU _ t) _) _) ?_ _
    exact Real.rpow_le_rpow (integral_nonneg fun t =>
      Real.rpow_nonneg (kernel_degreeMoment_nonneg U hU _ t) _) hRle (by positivity)
  -- combine
  rw [hpow2]
  refine hstep1.trans ?_
  refine (mul_le_mul_of_nonneg_left hstep2 (by positivity)).trans ?_
  refine le_of_eq ?_
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hSnn _),
    Real.mul_rpow (Real.rpow_nonneg hXnn _) (Real.rpow_nonneg hYnn _),
    ← Real.rpow_natCast (((U.moment ((a:ℝ) + 1) + U.moment (a:ℝ) ^ (((a:ℝ) + 1) / (a:ℝ))) / 2)
      ^ (2 / ((a:ℝ) + 1))) (Fintype.card W),
    ladder_rpow_pow hXnn, ← Real.rpow_mul hXnn, ← Real.rpow_mul hYnn]
  have e1 : (F.edgeFinset.card : ℝ) / (a:ℝ) * ((2:ℕ):ℝ)
      = ((a:ℝ) - 1) / (a:ℝ) * (Fintype.card W : ℝ) := by
    push_cast
    field_simp
    linarith [hhand]
  have e2 : (F.edgeFinset.card : ℝ) / ((a:ℝ) + 1)
      = ((a:ℝ) - 1) / (2 * ((a:ℝ) + 1)) * (Fintype.card W : ℝ) := by
    field_simp
    linarith [hhand]
  rw [e1, e2]
  ring

end Estimates

/-! ## The scalar inequalities of `app:families` -/


open Set

/-- The polynomial `F_a` of `lem:ladder-base-scalar`, with `a = b + 2`. -/
noncomputable def ladderF (b : ℕ) (x : ℝ) : ℝ :=
  x ^ (2 * b ^ 2 + 8 * b + 5 + 1) * (3 - 2 * x ^ (b + 1 + 1)) ^ (b + 1) *
    (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x) ^ 4

/-- The derivative of `ladderF b`. -/
noncomputable def ladderFderiv (b : ℕ) (x : ℝ) : ℝ :=
  (((2 * b ^ 2 + 8 * b + 5 + 1 : ℕ) * x ^ (2 * b ^ 2 + 8 * b + 5) *
            (3 - 2 * x ^ (b + 1 + 1)) ^ (b + 1) +
          x ^ (2 * b ^ 2 + 8 * b + 5 + 1) *
            ((b + 1 : ℕ) * (3 - 2 * x ^ (b + 1 + 1)) ^ b * (-(2 * ((b + 1 + 1 : ℕ) * x ^ (b + 1)))))) *
          (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x) ^ 4
        + x ^ (2 * b ^ 2 + 8 * b + 5 + 1) * (3 - 2 * x ^ (b + 1 + 1)) ^ (b + 1) *
            ((4 : ℕ) * (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x) ^ 3 *
              (-(2 * ((b + 1 + 1 : ℕ) * x ^ (b + 1))) +
                ((b + 1 + 1 : ℕ) * x ^ (b + 1) * x + x ^ (b + 1 + 1) * 1))))

/-- The derivative of `ladderF b`. -/
theorem ladderF_hasDerivAt (b : ℕ) (x : ℝ) :
    HasDerivAt (ladderF b) (ladderFderiv b x) x := by
  rw [ladderFderiv]
  have hp : HasDerivAt (fun t : ℝ => t ^ (b + 1 + 1)) ((b + 1 + 1 : ℕ) * x ^ (b + 1)) x :=
    hasDerivAt_pow (b + 1 + 1) x
  have hG : HasDerivAt (fun t : ℝ => 3 - 2 * t ^ (b + 1 + 1))
      (-(2 * ((b + 1 + 1 : ℕ) * x ^ (b + 1)))) x := by
    simpa using (hp.const_mul (2:ℝ)).const_sub (3:ℝ)
  have hH : HasDerivAt (fun t : ℝ => 3 - 2 * t ^ (b + 1 + 1) + t ^ (b + 1 + 1) * t)
      (-(2 * ((b + 1 + 1 : ℕ) * x ^ (b + 1))) +
        ((b + 1 + 1 : ℕ) * x ^ (b + 1) * x + x ^ (b + 1 + 1) * 1)) x :=
    hG.add (hp.mul (hasDerivAt_id x))
  have hX : HasDerivAt (fun t : ℝ => t ^ (2 * b ^ 2 + 8 * b + 5 + 1))
      ((2 * b ^ 2 + 8 * b + 5 + 1 : ℕ) * x ^ (2 * b ^ 2 + 8 * b + 5)) x :=
    hasDerivAt_pow (2 * b ^ 2 + 8 * b + 5 + 1) x
  exact ((hX.mul (hG.pow (b + 1))).mul (hH.pow 4))

/-- `P`, the factor of `F'` whose sign has to be determined. -/
noncomputable def ladderP (b : ℕ) (x : ℝ) : ℝ :=
  2 * (((b : ℝ) + 2) ^ 2 - 1) * (3 - 2 * x ^ (b + 1 + 1)) *
      (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x)
    - 2 * ((b : ℝ) + 2) * ((b : ℝ) + 1) * x ^ (b + 1 + 1) *
      (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x)
    + 4 * x ^ (b + 1 + 1) * (3 - 2 * x ^ (b + 1 + 1)) *
      (((b : ℝ) + 3) * x - 2 * ((b : ℝ) + 2))

/-- **The factorization of `F_a'`**: `F_a' = x^{2a²-3} g^{a-2} h³ P`. -/
theorem ladderFderiv_eq (b : ℕ) (x : ℝ) :
    ladderFderiv b x = x ^ (2 * b ^ 2 + 8 * b + 5) * (3 - 2 * x ^ (b + 1 + 1)) ^ b *
      (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x) ^ 3 * ladderP b x := by
  rw [ladderFderiv, ladderP]
  push_cast
  ring

/-- `P > 0` on `(0,1)`, by the identity
`P = 2(a+1) g h B + 2a(a-1) x^a h (g-1) + 2 x^a g (2a-(a+1)x)(h-2)` with all factors
nonnegative. -/
theorem ladderP_pos (b : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < ladderP b x := by
  have hx0' : (0:ℝ) ≤ x := hx0.le
  have hX0 : (0:ℝ) < x ^ (b + 1 + 1) := pow_pos hx0 _
  have hX1 : x ^ (b + 1 + 1) < 1 := pow_lt_one₀ hx0' hx1 (by omega)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = ∑ i ∈ Finset.range (b + 1 + 1), x ^ i := ⟨_, rfl⟩
  have hsmul : s * (1 - x) = 1 - x ^ (b + 1 + 1) := by
    have h := geom_sum_mul x (b + 1 + 1)
    rw [hs]; linear_combination -h
  have hs1 : (1:ℝ) ≤ s := by
    rw [hs]
    calc (1:ℝ) = x ^ 0 := (pow_zero x).symm
      _ ≤ ∑ i ∈ Finset.range (b + 1 + 1), x ^ i :=
        Finset.single_le_sum (f := fun i => x ^ i) (fun i _ => pow_nonneg hx0' i)
          (Finset.mem_range.mpr (by omega))
  have hg1 : (1:ℝ) ≤ 3 - 2 * x ^ (b + 1 + 1) := by linarith
  have hheq : 3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x - 2
      = (1 - x) * (s - x ^ (b + 1 + 1)) := by linear_combination -hsmul
  have hh2 : (2:ℝ) ≤ 3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x := by
    nlinarith [hheq, hs1, hX1, hx1]
  have hBeq : ((b:ℝ) + 1) - ((b:ℝ) + 2) * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x
      = (1 - x) * (((b:ℝ) + 1) * s - x ^ (b + 1 + 1)) := by
    linear_combination (-((b:ℝ) + 1)) * hsmul
  have hbnn : (0:ℝ) ≤ (b:ℝ) := Nat.cast_nonneg b
  have hB : 0 < ((b:ℝ) + 1) - ((b:ℝ) + 2) * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x := by
    rw [hBeq]
    have h1 : (0:ℝ) < 1 - x := by linarith
    have h2 : (0:ℝ) < ((b:ℝ) + 1) * s - x ^ (b + 1 + 1) := by nlinarith
    positivity
  have hPid : ladderP b x
      = 2 * ((b:ℝ) + 3) * (3 - 2 * x ^ (b + 1 + 1)) *
          (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x) *
          (((b:ℝ) + 1) - ((b:ℝ) + 2) * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x)
        + 2 * ((b:ℝ) + 2) * ((b:ℝ) + 1) * x ^ (b + 1 + 1) *
          (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x) * (3 - 2 * x ^ (b + 1 + 1) - 1)
        + 2 * x ^ (b + 1 + 1) * (3 - 2 * x ^ (b + 1 + 1)) *
          (2 * ((b:ℝ) + 2) - ((b:ℝ) + 3) * x) *
          (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x - 2) := by
    rw [ladderP]; ring
  rw [hPid]
  have t1 : 0 < 2 * ((b:ℝ) + 3) * (3 - 2 * x ^ (b + 1 + 1)) *
      (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x) *
      (((b:ℝ) + 1) - ((b:ℝ) + 2) * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x) := by
    have : (0:ℝ) < 3 - 2 * x ^ (b + 1 + 1) := by linarith
    have : (0:ℝ) < 3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x := by linarith
    positivity
  have t2 : 0 ≤ 2 * ((b:ℝ) + 2) * ((b:ℝ) + 1) * x ^ (b + 1 + 1) *
      (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x) * (3 - 2 * x ^ (b + 1 + 1) - 1) := by
    have h1 : (0:ℝ) ≤ 3 - 2 * x ^ (b + 1 + 1) - 1 := by linarith
    have h2 : (0:ℝ) ≤ 3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x := by linarith
    positivity
  have t3 : 0 ≤ 2 * x ^ (b + 1 + 1) * (3 - 2 * x ^ (b + 1 + 1)) *
      (2 * ((b:ℝ) + 2) - ((b:ℝ) + 3) * x) *
      (3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x - 2) := by
    have h1 : (0:ℝ) ≤ 3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x - 2 := by linarith
    have h2 : (0:ℝ) ≤ 3 - 2 * x ^ (b + 1 + 1) := by linarith
    have h3 : (0:ℝ) ≤ 2 * ((b:ℝ) + 2) - ((b:ℝ) + 3) * x := by nlinarith
    positivity
  linarith

/-- `F_a' > 0` on `(0,1)`. -/
theorem ladderFderiv_pos (b : ℕ) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < ladderFderiv b x := by
  rw [ladderFderiv_eq]
  have hX1 : x ^ (b + 1 + 1) < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  have hg : (0:ℝ) < 3 - 2 * x ^ (b + 1 + 1) := by linarith
  have hh : (0:ℝ) < 3 - 2 * x ^ (b + 1 + 1) + x ^ (b + 1 + 1) * x := by
    have : (0:ℝ) < x ^ (b + 1 + 1) := pow_pos hx0 _
    nlinarith
  have hP := ladderP_pos b hx0 hx1
  have hxN : (0:ℝ) < x ^ (2 * b ^ 2 + 8 * b + 5) := pow_pos hx0 _
  positivity

/-- `F_a(1) = 16`. -/
theorem ladderF_one (b : ℕ) : ladderF b 1 = 16 := by
  rw [ladderF]; norm_num

/-- **`lem:ladder-base-scalar`, the analytic core**: `F_a ≤ 16` on `[0,1]`. -/
theorem ladderF_le (b : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ladderF b x ≤ 16 := by
  have hmono : StrictMonoOn (ladderF b) (Set.Icc (0:ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) ?_ ?_
    · have : Continuous (ladderF b) := by
        unfold ladderF; fun_prop
      exact this.continuousOn
    · intro y hy
      rw [interior_Icc] at hy
      rw [(ladderF_hasDerivAt b y).deriv]
      exact ladderFderiv_pos b hy.1 hy.2
  rcases eq_or_lt_of_le hx1 with h | h
  · rw [h, ladderF_one]
  · have := hmono (Set.mem_Icc.mpr ⟨hx0, hx1⟩) (Set.mem_Icc.mpr ⟨zero_le_one, le_rfl⟩) h
    rw [ladderF_one] at this
    exact this.le


/-- **`lem:ladder-base-scalar`.** -/
theorem ladder_base_scalar {a : ℕ} (ha : 2 ≤ a) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hAB : A ^ (((a : ℝ) + 1) / (a : ℝ)) ≤ B) (hcon : 2 * A + B ≤ 3) :
    A ^ (((a : ℝ) - 1) / (a : ℝ)) * B ^ (((a : ℝ) - 1) / (2 * ((a : ℝ) + 1))) *
      ((B + A ^ (((a : ℝ) + 1) / (a : ℝ))) / 2) ^ (2 / ((a : ℝ) + 1)) ≤ 1 := by
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 2 := ⟨a - 2, by omega⟩
  have hcast : ((b + 2 : ℕ) : ℝ) = (b : ℝ) + 2 := by push_cast; ring
  rw [hcast] at hAB ⊢
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = A ^ (1 / ((b : ℝ) + 2)) := ⟨_, rfl⟩
  have hbpos : (0 : ℝ) < (b : ℝ) + 2 := by positivity
  have hx0 : 0 ≤ x := by rw [hxdef]; exact Real.rpow_nonneg hA _
  have hpow : ∀ n : ℕ, x ^ n = A ^ ((n : ℝ) / ((b : ℝ) + 2)) := by
    intro n
    rw [hxdef, ← Real.rpow_natCast (A ^ (1 / ((b : ℝ) + 2))) n, ← Real.rpow_mul hA]
    congr 1
    field_simp
  have hA1 : A ^ (((b : ℝ) + 2 - 1) / ((b : ℝ) + 2)) = x ^ (b + 1) := by
    rw [hpow (b + 1)]; push_cast; ring_nf
  have hA3 : A ^ (((b : ℝ) + 2 + 1) / ((b : ℝ) + 2)) = x ^ (b + 3) := by
    rw [hpow (b + 3)]; push_cast; ring_nf
  have hA2 : x ^ (b + 2) = A := by
    rw [hpow (b + 2)]
    push_cast
    rw [show ((b : ℝ) + 2) / ((b : ℝ) + 2) = 1 by field_simp, Real.rpow_one]
  -- `x ≤ 1`
  have hx1 : x ≤ 1 := by
    by_contra hcon2
    replace hcon2 : (1:ℝ) < x := lt_of_not_ge hcon2
    have h1 : (1 : ℝ) < x ^ (b + 2) := one_lt_pow₀ hcon2 (by omega)
    have h2 : (1 : ℝ) < x ^ (b + 3) := one_lt_pow₀ hcon2 (by omega)
    rw [hA2] at h1
    rw [← hA3] at h2
    linarith
  -- replace `B` by `3 - 2A`
  have hB0 : B ≤ 3 - 2 * A := by linarith
  have hB0nn : (0 : ℝ) ≤ 3 - 2 * A := le_trans hB hB0
  have hq : (0 : ℝ) ≤ 2 / ((b : ℝ) + 2 + 1) := by positivity
  have hbn : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg b
  have hr : (0 : ℝ) ≤ ((b : ℝ) + 2 - 1) / (2 * ((b : ℝ) + 2 + 1)) := by
    apply div_nonneg <;> linarith
  have hAr : (0 : ℝ) ≤ A ^ (((b : ℝ) + 2 + 1) / ((b : ℝ) + 2)) := Real.rpow_nonneg hA _
  have hAp : (0 : ℝ) ≤ A ^ (((b : ℝ) + 2 - 1) / ((b : ℝ) + 2)) := Real.rpow_nonneg hA _
  have m1 : B ^ (((b : ℝ) + 2 - 1) / (2 * ((b : ℝ) + 2 + 1)))
      ≤ (3 - 2 * A) ^ (((b : ℝ) + 2 - 1) / (2 * ((b : ℝ) + 2 + 1))) :=
    Real.rpow_le_rpow hB hB0 hr
  have m2 : ((B + A ^ (((b : ℝ) + 2 + 1) / ((b : ℝ) + 2))) / 2) ^ (2 / ((b : ℝ) + 2 + 1))
      ≤ ((3 - 2 * A + A ^ (((b : ℝ) + 2 + 1) / ((b : ℝ) + 2))) / 2) ^ (2 / ((b : ℝ) + 2 + 1)) :=
    Real.rpow_le_rpow (by positivity) (by linarith) hq
  have hstep : A ^ (((b : ℝ) + 2 - 1) / ((b : ℝ) + 2)) *
        B ^ (((b : ℝ) + 2 - 1) / (2 * ((b : ℝ) + 2 + 1))) *
        ((B + A ^ (((b : ℝ) + 2 + 1) / ((b : ℝ) + 2))) / 2) ^ (2 / ((b : ℝ) + 2 + 1))
      ≤ A ^ (((b : ℝ) + 2 - 1) / ((b : ℝ) + 2)) *
        (3 - 2 * A) ^ (((b : ℝ) + 2 - 1) / (2 * ((b : ℝ) + 2 + 1))) *
        ((3 - 2 * A + A ^ (((b : ℝ) + 2 + 1) / ((b : ℝ) + 2))) / 2) ^ (2 / ((b : ℝ) + 2 + 1)) := by
    have hSB : (0 : ℝ) ≤ (B + A ^ (((b : ℝ) + 2 + 1) / ((b : ℝ) + 2))) / 2 := by linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left m1 hAp) m2 (Real.rpow_nonneg hSB _)
      (mul_nonneg hAp (Real.rpow_nonneg hB0nn _))
  refine le_trans hstep ?_
  rw [hA1, hA3, ← hA2]
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = x ^ (b + 1) *
      (3 - 2 * x ^ (b + 2)) ^ (((b : ℝ) + 2 - 1) / (2 * ((b : ℝ) + 2 + 1))) *
      ((3 - 2 * x ^ (b + 2) + x ^ (b + 3)) / 2) ^ (2 / ((b : ℝ) + 2 + 1)) := ⟨_, rfl⟩
  rw [← hLdef]
  have hB0nn' : (0 : ℝ) ≤ 3 - 2 * x ^ (b + 2) := by rw [hA2]; exact hB0nn
  have hSnn : (0 : ℝ) ≤ (3 - 2 * x ^ (b + 2) + x ^ (b + 3)) / 2 := by positivity
  have hL0 : 0 ≤ L := by
    rw [hLdef]
    have h1 : (0 : ℝ) ≤ x ^ (b + 1) := by positivity
    have h2 : (0 : ℝ) ≤ (3 - 2 * x ^ (b + 2)) ^ (((b : ℝ) + 2 - 1) / (2 * ((b : ℝ) + 2 + 1))) :=
      Real.rpow_nonneg hB0nn' _
    have h3 : (0 : ℝ) ≤ ((3 - 2 * x ^ (b + 2) + x ^ (b + 3)) / 2) ^ (2 / ((b : ℝ) + 2 + 1)) :=
      Real.rpow_nonneg hSnn _
    positivity
  refine (pow_le_one_iff_of_nonneg hL0 (n := 2 * (b + 3)) (by omega)).mp ?_
  have hLN : L ^ (2 * (b + 3)) = ladderF b x / 16 := by
    rw [hLdef, mul_pow, mul_pow, ladder_rpow_pow hB0nn', ladder_rpow_pow hSnn, ladderF]
    have e1 : ((b : ℝ) + 2 - 1) / (2 * ((b : ℝ) + 2 + 1)) * ((2 * (b + 3) : ℕ) : ℝ)
        = ((b + 1 : ℕ) : ℝ) := by push_cast; field_simp; ring
    have e2 : 2 / ((b : ℝ) + 2 + 1) * ((2 * (b + 3) : ℕ) : ℝ) = ((4 : ℕ) : ℝ) := by
      push_cast; field_simp; ring
    rw [e1, e2, Real.rpow_natCast, Real.rpow_natCast, div_pow]
    have e3 : (x ^ (b + 1)) ^ (2 * (b + 3)) = x ^ (2 * b ^ 2 + 8 * b + 5 + 1) := by
      rw [← pow_mul]; congr 1; ring
    have e4 : x ^ (b + 3) = x ^ (b + 1 + 1) * x := by rw [← pow_succ]
    rw [e3, e4]
    norm_num
    ring
  rw [hLN]
  have := ladderF_le b hx0 hx1
  linarith



open Set

/-- `G(y) = 3y^{-s} - y^p + (3s+p)y - (3s+p+2)`, the function of `lem:ladder-transfer-scalar`. -/
noncomputable def ladderG0 (s p y : ℝ) : ℝ := 3 * y ^ (-s) - y ^ p + (3 * s + p) * y - (3 * s + p + 2)

/-- The derivative of `ladderG0`. -/
noncomputable def ladderG1 (s p y : ℝ) : ℝ :=
  3 * (-s * y ^ (-s - 1)) - p * y ^ (p - 1) + (3 * s + p)

/-- The second derivative of `ladderG0`. -/
noncomputable def ladderG2 (s p y : ℝ) : ℝ :=
  3 * (-s * ((-s - 1) * y ^ (-s - 1 - 1))) - p * ((p - 1) * y ^ (p - 1 - 1))

/-- `ladderG1` is the derivative of `ladderG0`. -/
theorem ladderG0_hasDerivAt (s p : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (ladderG0 s p) (ladderG1 s p y) y := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (-s)) ((-s) * y ^ (-s - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy)
  have h2 : HasDerivAt (fun t : ℝ => t ^ p) (p * y ^ (p - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy)
  have h3 : HasDerivAt (fun t : ℝ => (3 * s + p) * t) (3 * s + p) y := by
    simpa using (hasDerivAt_id y).const_mul (3 * s + p)
  exact (((h1.const_mul 3).sub h2).add h3).sub_const _

/-- `ladderG2` is the derivative of `ladderG1`. -/
theorem ladderG1_hasDerivAt (s p : ℝ) {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt (ladderG1 s p) (ladderG2 s p y) y := by
  have h1 : HasDerivAt (fun t : ℝ => t ^ (-s - 1)) ((-s - 1) * y ^ (-s - 1 - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy)
  have h2 : HasDerivAt (fun t : ℝ => t ^ (p - 1)) ((p - 1) * y ^ (p - 1 - 1)) y :=
    Real.hasDerivAt_rpow_const (Or.inl hy)
  exact (((h1.const_mul (-s)).const_mul 3).sub (h2.const_mul p)).add_const _

/-- `G'' ≥ 0` on `[1,M]` under the hypothesis of `ladder_scalar_convex`. -/
theorem ladderG2_nonneg {s p M y : ℝ}
    (hcond : ∀ z : ℝ, 1 ≤ z → z ≤ M → p * (p - 1) * z ^ (p + s) ≤ 3 * s * (s + 1))
    (hy1 : 1 ≤ y) (hy2 : y ≤ M) : 0 ≤ ladderG2 s p y := by
  have h0 : (0 : ℝ) < y := lt_of_lt_of_le zero_lt_one hy1
  have hpow : y ^ (p + s) * y ^ (-s - 2) = y ^ (p - 2) := by
    rw [← Real.rpow_add h0]; congr 1; ring
  have hyneg : (0 : ℝ) < y ^ (-s - 2) := Real.rpow_pos_of_pos h0 _
  have he1 : (-s - 1 - 1) = (-s - 2) := by ring
  have he2 : (p - 1 - 1) = (p - 2) := by ring
  rw [ladderG2, he1, he2]
  have key : p * (p - 1) * y ^ (p - 2) ≤ 3 * s * (s + 1) * y ^ (-s - 2) := by
    calc p * (p - 1) * y ^ (p - 2) = (p * (p - 1) * y ^ (p + s)) * y ^ (-s - 2) := by
          rw [← hpow]; ring
      _ ≤ (3 * s * (s + 1)) * y ^ (-s - 2) :=
          mul_le_mul_of_nonneg_right (hcond y hy1 hy2) hyneg.le
  nlinarith [key]

/-- **`lem:ladder-transfer-scalar`, abstract form.**  If `p(p-1)y^{p+s} ≤ 3s(s+1)` on `[1,M]`,
then `3y^{-s} - y^p + (3s+p)y - (3s+p+2) ≥ 0` there. -/
theorem ladder_scalar_convex {s p M : ℝ}
    (hcond : ∀ z : ℝ, 1 ≤ z → z ≤ M → p * (p - 1) * z ^ (p + s) ≤ 3 * s * (s + 1))
    {y : ℝ} (hy1 : 1 ≤ y) (hy2 : y ≤ M) : 0 ≤ ladderG0 s p y := by
  have hpos : ∀ z ∈ Set.Icc (1 : ℝ) M, z ≠ 0 := by
    intro z hz
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hz.1)
  have hposI : ∀ z ∈ interior (Set.Icc (1 : ℝ) M), z ≠ 0 := by
    intro z hz
    rw [interior_Icc] at hz
    exact ne_of_gt (lt_of_lt_of_le zero_lt_one hz.1.le)
  -- `G'` is monotone
  have hmono1 : MonotoneOn (ladderG1 s p) (Set.Icc 1 M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 M) ?_ ?_ ?_
    · exact fun z hz => ((ladderG1_hasDerivAt s p (hpos z hz)).continuousAt).continuousWithinAt
    · exact fun z hz => ((ladderG1_hasDerivAt s p (hposI z hz)).differentiableAt).differentiableWithinAt
    · intro z hz
      rw [(ladderG1_hasDerivAt s p (hposI z hz)).deriv]
      rw [interior_Icc] at hz
      exact ladderG2_nonneg hcond hz.1.le hz.2.le
  have hG1one : ladderG1 s p 1 = 0 := by
    rw [ladderG1, Real.one_rpow, Real.one_rpow]; ring
  have hG1nn : ∀ z ∈ Set.Icc (1 : ℝ) M, 0 ≤ ladderG1 s p z := by
    intro z hz
    have := hmono1 (Set.mem_Icc.mpr ⟨le_rfl, hz.1.trans hz.2⟩) hz hz.1
    rwa [hG1one] at this
  -- `G` is monotone
  have hmono0 : MonotoneOn (ladderG0 s p) (Set.Icc 1 M) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 1 M) ?_ ?_ ?_
    · exact fun z hz => ((ladderG0_hasDerivAt s p (hpos z hz)).continuousAt).continuousWithinAt
    · exact fun z hz => ((ladderG0_hasDerivAt s p (hposI z hz)).differentiableAt).differentiableWithinAt
    · intro z hz
      rw [(ladderG0_hasDerivAt s p (hposI z hz)).deriv]
      rw [interior_Icc] at hz
      exact hG1nn z (Set.mem_Icc.mpr ⟨hz.1.le, hz.2.le⟩)
  have hG0one : ladderG0 s p 1 = 0 := by
    rw [ladderG0, Real.one_rpow, Real.one_rpow]; ring
  have := hmono0 (Set.mem_Icc.mpr ⟨le_rfl, hy1.trans hy2⟩) (Set.mem_Icc.mpr ⟨hy1, hy2⟩) hy1
  rwa [hG0one] at this

/-- `e^{10/7} < 27/4`. -/
theorem ladder_exp_lt : Real.exp (10 / 7) < 27 / 4 := by
  have h1 : Real.exp (10 / 7) ≤ Real.exp (3 / 2) := Real.exp_le_exp.mpr (by norm_num)
  have h2 : Real.exp (3 / 2) ^ 2 = Real.exp 1 ^ 3 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp 1 ^ 3 < (27 / 4 : ℝ) ^ 2 := by
    have he := Real.exp_one_lt_d9
    have he0 : (0:ℝ) ≤ Real.exp 1 := (Real.exp_pos 1).le
    calc Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by
          exact pow_lt_pow_left₀ he he0 (by norm_num)
      _ < (27 / 4 : ℝ) ^ 2 := by norm_num
  have h4 : Real.exp (3 / 2) < 27 / 4 := by
    refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
    rw [h2]; exact h3
  linarith

/-- `α = (n-3)/(3a+1)`. -/
noncomputable def ladderAlpha (a n : ℕ) : ℝ := ((n : ℝ) - 3) / (3 * (a : ℝ) + 1)

/-- `α ≥ 0` for `n ≥ 3`. -/
theorem ladderAlpha_nonneg {a n : ℕ} (hn : 3 ≤ n) : 0 ≤ ladderAlpha a n := by
  have h1 : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h2 : (0:ℝ) < 3 * (a:ℝ) + 1 := by positivity
  exact div_nonneg (by linarith) h2.le

/-- `3 α a + (1 + α) = n - 2`. -/
theorem ladderAlpha_sum (a n : ℕ) :
    3 * (ladderAlpha a n * a) + (1 + ladderAlpha a n) = (n : ℝ) - 2 := by
  have h2 : (0:ℝ) < 3 * (a:ℝ) + 1 := by positivity
  rw [ladderAlpha]
  field_simp
  ring

/-- **`lem:ladder-transfer-scalar`.** -/
theorem ladder_transfer_scalar {a n : ℕ} (ha : 2 ≤ a) (hn : 4 ≤ n) {y : ℝ} (hy1 : 1 ≤ y)
    (hy2 : ((n : ℝ) - 2) * y ≤ n) :
    0 ≤ ladderG0 (ladderAlpha a n * a) (1 + ladderAlpha a n) y := by
  have haR : (2:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have hnR : (4:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hn2 : (0:ℝ) < (n:ℝ) - 2 := by linarith
  have h3a : (0:ℝ) < 3 * (a:ℝ) + 1 := by linarith
  have hα : ladderAlpha a n = ((n:ℝ) - 3) / (3 * (a:ℝ) + 1) := rfl
  have hα0 : 0 < ladderAlpha a n := by
    rw [hα]; apply div_pos <;> linarith
  have hM : y ≤ (n:ℝ) / ((n:ℝ) - 2) := by
    rw [le_div_iff₀ hn2]; linarith [hy2]
  refine ladder_scalar_convex (M := (n:ℝ) / ((n:ℝ) - 2)) ?_ hy1 hM
  intro z hz1 hz2
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 1 + ladderAlpha a n + ladderAlpha a n * a := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  have hz0 : (0:ℝ) ≤ z := le_trans zero_le_one hz1
  have hMeq : (n:ℝ) / ((n:ℝ) - 2) = 1 + 2 / ((n:ℝ) - 2) := by field_simp; ring
  have hstep1 : z ^ q ≤ Real.exp (2 / ((n:ℝ) - 2) * q) := by
    calc z ^ q ≤ ((n:ℝ) / ((n:ℝ) - 2)) ^ q := Real.rpow_le_rpow hz0 hz2 hq0
      _ = (1 + 2 / ((n:ℝ) - 2)) ^ q := by rw [hMeq]
      _ ≤ (Real.exp (2 / ((n:ℝ) - 2))) ^ q := by
          refine Real.rpow_le_rpow (by positivity) ?_ hq0
          have := Real.add_one_le_exp (2 / ((n:ℝ) - 2))
          linarith
      _ = Real.exp (2 / ((n:ℝ) - 2) * q) := (Real.exp_mul _ _).symm
  have hstep3 : 2 / ((n:ℝ) - 2) * q ≤ 10 / 7 := by
    rw [hq, hα, ← sub_nonneg]
    have expand : 10 / 7 - 2 / ((n:ℝ) - 2) *
          (1 + ((n:ℝ) - 3) / (3 * (a:ℝ) + 1) + ((n:ℝ) - 3) / (3 * (a:ℝ) + 1) * (a:ℝ))
        = (4 * (4 * (a:ℝ) * (n:ℝ) - (n:ℝ) - 15 * (a:ℝ) + 2)) /
          (7 * ((n:ℝ) - 2) * (3 * (a:ℝ) + 1)) := by
      field_simp
      ring
    rw [expand]
    have key : 0 ≤ 4 * (a:ℝ) * (n:ℝ) - (n:ℝ) - 15 * (a:ℝ) + 2 := by
      nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 4 * (a:ℝ) - 1)
        (by linarith : (0:ℝ) ≤ (n:ℝ) - 4)]
    exact div_nonneg (by linarith) (by positivity)
  have hstep4 : z ^ q ≤ 27 / 4 := by
    calc z ^ q ≤ Real.exp (2 / ((n:ℝ) - 2) * q) := hstep1
      _ ≤ Real.exp (10 / 7) := Real.exp_le_exp.mpr hstep3
      _ ≤ 27 / 4 := ladder_exp_lt.le
  have hstep5 : (1 + ladderAlpha a n) * (27 / 4) ≤ 3 * (a:ℝ) * (ladderAlpha a n * a + 1) := by
    rw [hα, ← sub_nonneg]
    have expand : 3 * (a:ℝ) * (((n:ℝ) - 3) / (3 * (a:ℝ) + 1) * (a:ℝ) + 1)
          - (1 + ((n:ℝ) - 3) / (3 * (a:ℝ) + 1)) * (27 / 4)
        = (12 * (a:ℝ) ^ 2 * (n:ℝ) - 27 * (n:ℝ) - 69 * (a:ℝ) + 54) / (4 * (3 * (a:ℝ) + 1)) := by
      field_simp
      ring
    rw [expand]
    have key : 0 ≤ 12 * (a:ℝ) ^ 2 * (n:ℝ) - 27 * (n:ℝ) - 69 * (a:ℝ) + 54 := by
      nlinarith [mul_nonneg (by nlinarith : (0:ℝ) ≤ 12 * (a:ℝ) ^ 2 - 27)
        (by linarith : (0:ℝ) ≤ (n:ℝ) - 4),
        mul_nonneg (by linarith : (0:ℝ) ≤ (a:ℝ) - 2)
          (by linarith : (0:ℝ) ≤ 16 * (a:ℝ) + 9)]
    exact div_nonneg key (by positivity)
  have h1α : (0:ℝ) ≤ 1 + ladderAlpha a n := by linarith
  calc (1 + ladderAlpha a n) * (1 + ladderAlpha a n - 1) *
        z ^ (1 + ladderAlpha a n + ladderAlpha a n * (a:ℝ))
      = ladderAlpha a n * ((1 + ladderAlpha a n) * z ^ q) := by rw [← hq]; ring
    _ ≤ ladderAlpha a n * ((1 + ladderAlpha a n) * (27 / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep4 h1α) hα0.le
    _ ≤ ladderAlpha a n * (3 * (a:ℝ) * (ladderAlpha a n * a + 1)) :=
        mul_le_mul_of_nonneg_left hstep5 hα0.le
    _ = 3 * (ladderAlpha a n * (a:ℝ)) * (ladderAlpha a n * (a:ℝ) + 1) := by ring


/-! ## The scalar inequality of `thm:ladders` -/

/-- The combination of `lem:ladder-base-scalar` and `lem:ladder-transfer-scalar` used in the
proof of `thm:ladders`: with `X = M_a(U)` and `Y = M_{a+1}(U)`, the bracket of
`eq:ladder-base-holder`, multiplied by `Y^{(n-3)/2}`, is at most one. -/
theorem ladder_scalar_main {a n : ℕ} (ha : 2 ≤ a) (hn : 3 ≤ n) {X Y : ℝ} (hX : 0 ≤ X)
    (hY1 : 1 ≤ Y) (hXY : X ^ (((a:ℝ) + 1) / (a:ℝ)) ≤ Y)
    (hcon : 2 * X + ((n:ℝ) - 2) * Y ≤ n) :
    Y ^ (((n:ℝ) - 3) / 2) *
      (X ^ (((a:ℝ) - 1) / (a:ℝ)) * Y ^ (((a:ℝ) - 1) / (2 * ((a:ℝ) + 1))) *
        ((Y + X ^ (((a:ℝ) + 1) / (a:ℝ))) / 2) ^ (2 / ((a:ℝ) + 1))) ≤ 1 := by
  have haR : (2:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have hnR : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have ha0 : (0:ℝ) < (a:ℝ) := by linarith
  have ha1 : (0:ℝ) < (a:ℝ) + 1 := by linarith
  have hY0 : (0:ℝ) < Y := by linarith
  have hα0 : 0 ≤ ladderAlpha a n := ladderAlpha_nonneg hn
  have hαdef : ladderAlpha a n * (3 * (a:ℝ) + 1) = (n:ℝ) - 3 := by
    rw [ladderAlpha]; field_simp
  have hXr : (0:ℝ) ≤ X ^ (((a:ℝ) + 1) / (a:ℝ)) := Real.rpow_nonneg hX _
  have hSnn : (0:ℝ) ≤ (Y + X ^ (((a:ℝ) + 1) / (a:ℝ))) / 2 := by linarith
  -- `G(Y) ≥ 0`
  have hG : 0 ≤ ladderG0 (ladderAlpha a n * a) (1 + ladderAlpha a n) Y := by
    rcases eq_or_lt_of_le hn with h3 | h4
    · have hα : ladderAlpha a n = 0 := by
        rw [ladderAlpha, ← h3]; norm_num
      rw [hα]
      simp only [ladderG0]
      norm_num
    · exact ladder_transfer_scalar ha h4 hY1 (by linarith)
  rw [ladderG0, ladderAlpha_sum a n] at hG
  -- the rescaled pair `(A, B)`
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = X * Y ^ (ladderAlpha a n * (a:ℝ)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = Y ^ (1 + ladderAlpha a n * ((a:ℝ) + 1)) := ⟨_, rfl⟩
  have hAnn : 0 ≤ A := by rw [hA]; positivity
  have hBnn : 0 ≤ B := by rw [hB]; positivity
  have hBsplit : B = Y * Y ^ (ladderAlpha a n * ((a:ℝ) + 1)) := by
    rw [hB, Real.rpow_add hY0, Real.rpow_one]
  have hApow : A ^ (((a:ℝ) + 1) / (a:ℝ))
      = X ^ (((a:ℝ) + 1) / (a:ℝ)) * Y ^ (ladderAlpha a n * ((a:ℝ) + 1)) := by
    rw [hA, Real.mul_rpow hX (Real.rpow_nonneg hY0.le _), ← Real.rpow_mul hY0.le]
    congr 2
    field_simp
  have hABle : A ^ (((a:ℝ) + 1) / (a:ℝ)) ≤ B := by
    rw [hApow, hBsplit]
    exact mul_le_mul_of_nonneg_right hXY (Real.rpow_nonneg hY0.le _)
  -- `2A + B ≤ 3`
  have hkey : 2 * A + B ≤ 3 := by
    have hpos : (0:ℝ) < Y ^ (ladderAlpha a n * (a:ℝ)) := Real.rpow_pos_of_pos hY0 _
    have h1 : 2 * X + Y ^ (1 + ladderAlpha a n) ≤ 3 * Y ^ (-(ladderAlpha a n * (a:ℝ))) := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    have e1 : (2 * X + Y ^ (1 + ladderAlpha a n)) * Y ^ (ladderAlpha a n * (a:ℝ))
        = 2 * A + B := by
      have hBe : Y ^ (1 + ladderAlpha a n) * Y ^ (ladderAlpha a n * (a:ℝ)) = B := by
        rw [hB, ← Real.rpow_add hY0]; congr 1; ring
      rw [hA, add_mul, hBe]; ring
    have e2 : 3 * Y ^ (-(ladderAlpha a n * (a:ℝ))) * Y ^ (ladderAlpha a n * (a:ℝ)) = 3 := by
      rw [mul_assoc, ← Real.rpow_add hY0]
      norm_num
    rw [e1, e2] at h2
    exact h2
  have hbase := ladder_base_scalar ha hAnn hBnn hABle hkey
  refine le_trans (le_of_eq ?_) hbase
  -- the homogeneity identity
  have r1 : A ^ (((a:ℝ) - 1) / (a:ℝ))
      = X ^ (((a:ℝ) - 1) / (a:ℝ)) * Y ^ (ladderAlpha a n * ((a:ℝ) - 1)) := by
    rw [hA, Real.mul_rpow hX (Real.rpow_nonneg hY0.le _), ← Real.rpow_mul hY0.le]
    congr 2
    field_simp
  have r2 : B ^ (((a:ℝ) - 1) / (2 * ((a:ℝ) + 1)))
      = Y ^ (((a:ℝ) - 1) / (2 * ((a:ℝ) + 1))) * Y ^ (ladderAlpha a n * ((a:ℝ) - 1) / 2) := by
    rw [hB, ← Real.rpow_mul hY0.le, ← Real.rpow_add hY0]
    congr 1
    field_simp
  have r4 : (B + A ^ (((a:ℝ) + 1) / (a:ℝ))) / 2
      = Y ^ (ladderAlpha a n * ((a:ℝ) + 1)) * ((Y + X ^ (((a:ℝ) + 1) / (a:ℝ))) / 2) := by
    rw [hApow, hBsplit]; ring
  have r5 : ((B + A ^ (((a:ℝ) + 1) / (a:ℝ))) / 2) ^ (2 / ((a:ℝ) + 1))
      = Y ^ (2 * ladderAlpha a n) *
        ((Y + X ^ (((a:ℝ) + 1) / (a:ℝ))) / 2) ^ (2 / ((a:ℝ) + 1)) := by
    rw [r4, Real.mul_rpow (Real.rpow_nonneg hY0.le _) hSnn, ← Real.rpow_mul hY0.le]
    congr 2
    field_simp
  have r6 : Y ^ (ladderAlpha a n * ((a:ℝ) - 1)) * Y ^ (ladderAlpha a n * ((a:ℝ) - 1) / 2) *
      Y ^ (2 * ladderAlpha a n) = Y ^ (((n:ℝ) - 3) / 2) := by
    rw [← Real.rpow_add hY0, ← Real.rpow_add hY0]
    congr 1
    linear_combination hαdef / 2
  rw [r1, r2, r5, ← r6]
  ring

/-! ## `eq:ladder-degree-moment` -/

/-- **`eq:ladder-degree-moment`** for `n ≥ 3`: a nonnegative kernel with
`2 M_a(U) + (n-2) M_{a+1}(U) ≤ n` satisfies `t(P_n □ F, U) ≤ 1`.  This is the analytic core of
`thm:ladders`, and it is the statement of `UpperTailPhaseBoundaries.Families.ladder_tDensity_le_one`. -/
theorem ladder_tDensity_le_one_aux {n a : ℕ} (hn : 3 ≤ n) (ha : 2 ≤ a) {W : Type*} [Fintype W]
    [DecidableEq W] [Nonempty W] (F : SimpleGraph W) [DecidableRel F.Adj]
    (hF : ∀ v, F.degree v = a - 1) [DecidableRel (SimpleGraph.pathGraph n □ F).Adj]
    (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (hmom : 2 * U.moment a + ((n : ℝ) - 2) * U.moment ((a : ℝ) + 1) ≤ n) :
    U.tDensity (SimpleGraph.pathGraph n □ F) ≤ 1 := by
  classical
  have haR : (2:ℝ) ≤ (a:ℝ) := by exact_mod_cast ha
  have hnR : (3:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have ha0 : (0:ℝ) < (a:ℝ) := by linarith
  have hXnn : 0 ≤ U.moment (a:ℝ) := U.moment_nonneg hU _
  have hYnn : 0 ≤ U.moment ((a:ℝ) + 1) := U.moment_nonneg hU _
  -- the maximum degree of `P_n □ F` is `a + 1`
  have hdegle : ∀ v : Fin n × W, (SimpleGraph.pathGraph n □ F).degree v ≤ a + 1 := by
    intro v
    have h := degree_boxProd (SimpleGraph.pathGraph n) F v
    have h2 := degree_pathGraph_le_two (k := n) (by omega) v.1
    rw [h, hF]
    omega
  have hmaxdeg : (SimpleGraph.pathGraph n □ F).maxDegree = a + 1 := by
    obtain ⟨w⟩ : Nonempty W := inferInstance
    have hv : (SimpleGraph.pathGraph n □ F).degree ((⟨1, by omega⟩ : Fin n), w) = a + 1 := by
      have h := degree_boxProd (SimpleGraph.pathGraph n) F ((⟨1, by omega⟩ : Fin n), w)
      rw [h, hF, degree_pathGraph (k := n) (by omega), if_neg (by simp; omega)]
      omega
    have h1 := SimpleGraph.degree_le_maxDegree (SimpleGraph.pathGraph n □ F)
      ((⟨1, by omega⟩ : Fin n), w)
    have h2 := SimpleGraph.maxDegree_le_of_forall_degree_le (SimpleGraph.pathGraph n □ F)
      (a + 1) hdegle
    omega
  by_cases hY1 : 1 ≤ U.moment ((a:ℝ) + 1)
  · -- the main case
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 + 1 := ⟨n - 3, by omega⟩
    have hK := ladderKernel_ker U hU F
    have hPhi := ladderPhi_bdd U hU F
    have hY0 : (0:ℝ) < U.moment ((a:ℝ) + 1) := by linarith
    have hnF : (0:ℝ) < (Fintype.card W : ℝ) := by
      have : 0 < Fintype.card W := Fintype.card_pos
      exact_mod_cast this
    -- the transfer bound
    have htr := ladderPow_le_hs (μ := Measure.pi fun _ : W => unitμ) hK
      (ladderKernel_symm U F) hPhi k
    -- the Hilbert–Schmidt bound
    have hhs : ladderHS (ladderKernel U F) (Measure.pi fun _ : W => unitμ)
        ≤ U.moment ((a:ℝ) + 1) ^ ((Fintype.card W : ℝ) / 2) := by
      have h1 := ladder_hs_le ha U hU F hF hY0
      have h2 : (U.moment ((a:ℝ) + 1) ^ ((Fintype.card W : ℝ) / 2)) ^ 2
          = U.moment ((a:ℝ) + 1) ^ (Fintype.card W : ℝ) := by
        rw [ladder_rpow_pow hYnn]
        congr 1
        push_cast
        ring
      refine (pow_le_pow_iff_left₀ (ladderHS_nonneg _ _)
        (Real.rpow_nonneg hYnn _) (two_ne_zero)).mp ?_
      rw [h2]
      exact h1
    have hhsk : ladderHS (ladderKernel U F) (Measure.pi fun _ : W => unitμ) ^ k
        ≤ (U.moment ((a:ℝ) + 1) ^ ((Fintype.card W : ℝ) / 2)) ^ k :=
      pow_le_pow_left₀ (ladderHS_nonneg _ _) hhs k
    have hbase := ladder_base_holder ha U hU F hF
    -- combine
    obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ, Φ = U.moment (a:ℝ) ^ (((a:ℝ) - 1) / (a:ℝ)) *
        U.moment ((a:ℝ) + 1) ^ (((a:ℝ) - 1) / (2 * ((a:ℝ) + 1))) *
        ((U.moment ((a:ℝ) + 1) + U.moment (a:ℝ) ^ (((a:ℝ) + 1) / (a:ℝ))) / 2)
          ^ (2 / ((a:ℝ) + 1)) := ⟨_, rfl⟩
    have hΦnn : 0 ≤ Φ := by
      rw [hΦ]
      have h1 : (0:ℝ) ≤ (U.moment ((a:ℝ) + 1) + U.moment (a:ℝ) ^ (((a:ℝ) + 1) / (a:ℝ))) / 2 := by
        have := Real.rpow_nonneg hXnn (((a:ℝ) + 1) / (a:ℝ))
        linarith
      have h2 := Real.rpow_nonneg h1 (2 / ((a:ℝ) + 1))
      have h3 := Real.rpow_nonneg hXnn (((a:ℝ) - 1) / (a:ℝ))
      have h4 := Real.rpow_nonneg hYnn (((a:ℝ) - 1) / (2 * ((a:ℝ) + 1)))
      positivity
    rw [← hΦ] at hbase
    have hchain : U.tDensity (SimpleGraph.pathGraph (k + 2 + 1) □ F)
        ≤ (U.moment ((a:ℝ) + 1) ^ ((Fintype.card W : ℝ) / 2)) ^ k * Φ ^ (Fintype.card W : ℝ) := by
      rw [ladder_tDensity_eq_ladderPow U hU F (k + 2)]
      refine htr.trans ?_
      refine mul_le_mul hhsk hbase
        (ladderPow_nonneg (μ := Measure.pi fun _ : W => unitμ) hK hPhi hPhi 2) (by positivity)
    refine hchain.trans ?_
    -- rewrite as a single `n_F`-th power
    have he : (U.moment ((a:ℝ) + 1) ^ ((Fintype.card W : ℝ) / 2)) ^ k
        = (U.moment ((a:ℝ) + 1) ^ ((((k + 2 + 1 : ℕ) : ℝ) - 3) / 2)) ^ (Fintype.card W : ℝ) := by
      rw [ladder_rpow_pow hYnn, ← Real.rpow_mul hYnn]
      congr 1
      push_cast
      ring
    rw [he, ← Real.mul_rpow (Real.rpow_nonneg hYnn _) hΦnn]
    refine Real.rpow_le_one (by positivity) ?_ (by positivity)
    rw [hΦ]
    have hXY : U.moment (a:ℝ) ^ (((a:ℝ) + 1) / (a:ℝ)) ≤ U.moment ((a:ℝ) + 1) := by
      have h := moment_rpow_mono U hU (b := (a:ℝ)) (c := (a:ℝ) + 1) ha0 (by linarith)
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hXnn _) h
        (by positivity : (0:ℝ) ≤ (a:ℝ) + 1)
      rw [← Real.rpow_mul hXnn, ← Real.rpow_mul hYnn,
        show 1 / ((a:ℝ) + 1) * ((a:ℝ) + 1) = 1 by field_simp, Real.rpow_one,
        show 1 / (a:ℝ) * ((a:ℝ) + 1) = ((a:ℝ) + 1) / (a:ℝ) by field_simp] at h2
      exact h2
    exact ladder_scalar_main ha (by omega : 3 ≤ k + 2 + 1) hXnn hY1 hXY hmom
  · -- `M_{a+1}(U) < 1`
    replace hY1 : U.moment ((a:ℝ) + 1) < 1 := lt_of_not_ge hY1
    have hmax1 : 1 ≤ (SimpleGraph.pathGraph n □ F).maxDegree := by omega
    have h := kernel_tDensity_le_moment_maxDegree (SimpleGraph.pathGraph n □ F) hmax1 U hU
    rw [hmaxdeg] at h
    refine h.trans ?_
    have hcast : ((a + 1 : ℕ) : ℝ) = (a:ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact Real.rpow_le_one hYnn hY1.le (by positivity)

end UpperTailPhaseBoundaries.Families
