import UpperTailPhaseBoundaries.Paths.Support.PathDensity

/-!
# The spectral inequality for paths (`lem:spectral-path`)

`lem:spectral-path` is deduced from the finite-dimensional inequality `lem:finite-path` by
compressing the integral operator `T_U` to the finite-dimensional Krylov subspace
`span {φ, T φ, …, T^{L-1} φ}` of `L²([0,1])`.  The compression is a symmetric operator on a
finite-dimensional inner product space, so it is diagonalised by the spectral theorem for real
symmetric matrices, its moments `⟨φ, T^j φ⟩` for `j ≤ L` agree with those of `T`, and its
Hilbert–Schmidt norm is at most `M₂(U)` by Bessel's inequality.  No approximation or limit is
needed.
-/

namespace UpperTailPhaseBoundaries.Paths

open UpperTailPhaseBoundaries MeasureTheory
open scoped ENNReal

/-! ### The integral operator of a kernel -/

/-- The integral operator of a kernel: `(T_U f)(x) = ∫ U(x,y) f(y) dy`. -/
noncomputable def kop (U : Kernel) (f : ℝ → ℝ) : ℝ → ℝ :=
  fun x => ∫ y, U.toFun x y * f y ∂unitμ

/-- A kernel has a nonnegative uniform bound. -/
theorem exists_kernel_bound (U : Kernel) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, |U.toFun x y| ≤ C := by
  obtain ⟨C, hC⟩ := U.bdd'
  exact ⟨C, le_trans (abs_nonneg _) (hC 0 0), hC⟩

/-- `x ↦ U(x,y) f(y)` integrated in `y` is measurable in `x`. -/
theorem measurable_kop (U : Kernel) {f : ℝ → ℝ} (hf : Measurable f) : Measurable (kop U f) := by
  have h : Measurable fun p : ℝ × ℝ => U.toFun p.1 p.2 * f p.2 :=
    U.meas'.mul (hf.comp measurable_snd)
  exact (h.stronglyMeasurable.integral_prod_right' (ν := unitμ)).measurable

/-- For fixed `x`, `y ↦ U(x,y) f(y)` is integrable when `f` is. -/
theorem integrable_kernel_mul (U : Kernel) {C : ℝ} (hC : ∀ x y, |U.toFun x y| ≤ C) {f : ℝ → ℝ}
    (hf : Integrable f unitμ) (x : ℝ) : Integrable (fun y => U.toFun x y * f y) unitμ := by
  refine Integrable.mono' (hf.abs.const_mul C) ?_ ?_
  · have h1 : Measurable fun y => U.toFun x y :=
      U.meas'.comp (measurable_prodMk_left (x := x))
    exact (h1.aestronglyMeasurable.mul hf.1)
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC x y) (abs_nonneg _)

/-- The uniform bound `|T_U f| ≤ C ∫ |f|`. -/
theorem abs_kop_le (U : Kernel) {C : ℝ} (hC : ∀ x y, |U.toFun x y| ≤ C) {f : ℝ → ℝ}
    (hf : Integrable f unitμ) (x : ℝ) : |kop U f x| ≤ C * ∫ y, |f y| ∂unitμ := by
  calc |kop U f x| ≤ ∫ y, |U.toFun x y * f y| ∂unitμ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, C * |f y| ∂unitμ := by
        refine integral_mono (integrable_kernel_mul U hC hf x).abs (hf.abs.const_mul C)
          fun y => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hC x y) (abs_nonneg _)
    _ = C * ∫ y, |f y| ∂unitμ := integral_const_mul _ _

/-- `T_U f` is bounded, hence lies in every `L^p([0,1])`. -/
theorem memLp_kop (U : Kernel) {f : ℝ → ℝ} (hfm : Measurable f) (hf : Integrable f unitμ)
    (p : ℝ≥0∞) : MemLp (kop U f) p unitμ := by
  obtain ⟨C, _, hC⟩ := exists_kernel_bound U
  exact MemLp.of_bound (measurable_kop U hfm).aestronglyMeasurable (C * ∫ y, |f y| ∂unitμ)
    (Filter.Eventually.of_forall fun x => by
      simpa [Real.norm_eq_abs] using abs_kop_le U hC hf x)

/-- `T_U f` is integrable. -/
theorem integrable_kop (U : Kernel) {f : ℝ → ℝ} (hfm : Measurable f) (hf : Integrable f unitμ) :
    Integrable (kop U f) unitμ :=
  memLp_one_iff_integrable.mp (memLp_kop U hfm hf 1)

/-- The kernel sandwich `(x,y) ↦ f(x) U(x,y) g(y)` is integrable on `[0,1]²`. -/
theorem integrable_sandwich (U : Kernel) {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f unitμ) (hg : Integrable g unitμ) :
    Integrable (fun z : ℝ × ℝ => f z.1 * U.toFun z.1 z.2 * g z.2) (unitμ.prod unitμ) := by
  obtain ⟨C, hC0, hC⟩ := exists_kernel_bound U
  refine Integrable.mono' ((hf.abs.const_mul C).mul_prod hg.abs) ?_ ?_
  · exact (((hfm.comp measurable_fst).aestronglyMeasurable.mul
      U.meas'.aestronglyMeasurable).mul (hgm.comp measurable_snd).aestronglyMeasurable)
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have h1 : |f z.1| * |U.toFun z.1 z.2| ≤ C * |f z.1| := by
      rw [mul_comm C]
      exact mul_le_mul_of_nonneg_left (hC z.1 z.2) (abs_nonneg _)
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- Fubini: `∫ f · T_U g = ∫∫ f(x) U(x,y) g(y)`. -/
theorem integral_mul_kop (U : Kernel) {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f unitμ) (hg : Integrable g unitμ) :
    ∫ x, f x * kop U g x ∂unitμ = ∫ z, f z.1 * U.toFun z.1 z.2 * g z.2 ∂gμ := by
  have hint := integrable_sandwich U hfm hgm hf hg
  rw [gμ, integral_prod _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [kop]
  rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)

/-- The bilinear form of a kernel is symmetric. -/
theorem integral_mul_kop_comm (U : Kernel) {f g : ℝ → ℝ} (hfm : Measurable f)
    (hgm : Measurable g) (hf : Integrable f unitμ) (hg : Integrable g unitμ) :
    ∫ x, f x * kop U g x ∂unitμ = ∫ x, g x * kop U f x ∂unitμ := by
  rw [integral_mul_kop U hfm hgm hf hg, integral_mul_kop U hgm hfm hg hf, gμ]
  rw [← integral_prod_swap (μ := unitμ) (ν := unitμ)
    (f := fun z : ℝ × ℝ => g z.1 * U.toFun z.1 z.2 * f z.2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  show f z.1 * U.toFun z.1 z.2 * g z.2 = g z.2 * U.toFun z.2 z.1 * f z.1
  rw [U.symm' z.2 z.1]
  ring

/-! ### The iterated kernel integral -/

/-- The two-function iterated kernel integral
`⟨f, T_U^L g⟩ = ∫ f(x₀) U(x₀,x₁) ⋯ U(x_{L-1},x_L) g(x_L)`.  With `f = g = φ` this is
`kernelPower U φ L`. -/
noncomputable def kernelPower2 (U : Kernel) (f g : ℝ → ℝ) (L : ℕ) : ℝ :=
  ∫ x : Fin (L + 1) → ℝ, f (x 0) * (∏ i : Fin L, U.toFun (x i.castSucc) (x i.succ)) *
    g (x (Fin.last L)) ∂(Measure.pi fun _ => unitμ)

/-- The zero-step iterated integral is the plain inner product. -/
theorem kernelPower2_zero (U : Kernel) {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g) :
    kernelPower2 U f g 0 = ∫ x, f x * g x ∂unitμ := by
  have h : kernelPower2 U f g 0
      = ∫ x : Fin 1 → ℝ, (fun t => f t * g t) (x 0) ∂(Measure.pi fun _ => unitμ) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show f (x 0) * (∏ i : Fin 0, U.toFun (x i.castSucc) (x i.succ)) * g (x (Fin.last 0))
        = f (x 0) * g (x 0)
    simp
  rw [h]
  exact integral_comp_eval (X := fun _ : Fin 1 => ℝ) (μ := fun _ : Fin 1 => unitμ)
    (i := (0 : Fin 1)) (f := fun t : ℝ => f t * g t)
    (show AEStronglyMeasurable (fun t => f t * g t) unitμ from
      (hfm.mul hgm).aestronglyMeasurable)

/-- Peeling off the last coordinate: `⟨f, T^{L+1} g⟩ = ⟨f, T^L (T g)⟩`. -/
theorem kernelPower2_succ (U : Kernel) {f g : ℝ → ℝ} (hfm : Measurable f) (hgm : Measurable g)
    (hf : Integrable f unitμ) (hg : Integrable g unitμ) (n : ℕ) :
    kernelPower2 U f g (n + 1) = kernelPower2 U f (kop U g) n := by
  obtain ⟨C, hC0, hC⟩ := exists_kernel_bound U
  -- the function on the split space
  obtain ⟨G, hGdef⟩ : ∃ G : ℝ × (Fin (n + 1) → ℝ) → ℝ, G = fun p =>
      f (p.2 0) * (∏ i : Fin n, U.toFun (p.2 i.castSucc) (p.2 i.succ)) *
        (U.toFun (p.2 (Fin.last n)) p.1 * g p.1) := ⟨_, rfl⟩
  have hGm : Measurable G := by
    rw [hGdef]
    refine Measurable.mul (Measurable.mul ?_ ?_) (Measurable.mul ?_ ?_)
    · exact hfm.comp ((measurable_pi_apply 0).comp measurable_snd)
    · exact Finset.measurable_prod _ fun i _ =>
        U.meas'.comp (by fun_prop : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) =>
          (p.2 i.castSucc, p.2 i.succ))
    · exact U.meas'.comp (by fun_prop : Measurable fun p : ℝ × (Fin (n + 1) → ℝ) =>
        (p.2 (Fin.last n), p.1))
    · exact hgm.comp measurable_fst
  have hGint : Integrable G (unitμ.prod (Measure.pi fun _ : Fin (n + 1) => unitμ)) := by
    refine Integrable.mono' (g := fun p : ℝ × (Fin (n + 1) → ℝ) =>
      (C ^ n * C) * |g p.1| * |f (p.2 0)|) ?_ hGm.aestronglyMeasurable ?_
    · have hfe : Integrable (fun y : Fin (n + 1) → ℝ => |f (y 0)|)
          (Measure.pi fun _ : Fin (n + 1) => unitμ) :=
        integrable_comp_eval (X := fun _ : Fin (n + 1) => ℝ)
          (μ := fun _ : Fin (n + 1) => unitμ) (i := (0 : Fin (n + 1)))
          (f := fun t : ℝ => |f t|) hf.abs
      exact (hg.abs.const_mul (C ^ n * C)).mul_prod hfe
    · refine Filter.Eventually.of_forall fun p => ?_
      simp only [hGdef]
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      have hprod : |∏ i : Fin n, U.toFun (p.2 i.castSucc) (p.2 i.succ)| ≤ C ^ n := by
        rw [Finset.abs_prod]
        calc (∏ i : Fin n, |U.toFun (p.2 i.castSucc) (p.2 i.succ)|) ≤ ∏ _i : Fin n, C :=
              Finset.prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => hC _ _)
          _ = C ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h1 : |f (p.2 0)| * |∏ i : Fin n, U.toFun (p.2 i.castSucc) (p.2 i.succ)|
          ≤ |f (p.2 0)| * C ^ n := mul_le_mul_of_nonneg_left hprod (abs_nonneg _)
      have h2 : |U.toFun (p.2 (Fin.last n)) p.1 * g p.1| ≤ C * |g p.1| := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hC _ _) (abs_nonneg _)
      calc |f (p.2 0)| * |∏ i : Fin n, U.toFun (p.2 i.castSucc) (p.2 i.succ)|
              * |U.toFun (p.2 (Fin.last n)) p.1 * g p.1|
          ≤ (|f (p.2 0)| * C ^ n) * (C * |g p.1|) := by
            refine mul_le_mul h1 h2 (abs_nonneg _) ?_
            positivity
        _ = C ^ n * C * |g p.1| * |f (p.2 0)| := by ring
  -- transport the pi-integral to the product
  have hmp : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1)))
      (Measure.pi fun _ : Fin (n + 2) => unitμ)
      (unitμ.prod (Measure.pi fun _ : Fin (n + 1) => unitμ)) := by
    have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 2) => unitμ) (Fin.last (n + 1))
    simpa [Fin.succAbove_last] using h
  have hstep1 : kernelPower2 U f g (n + 1)
      = ∫ p, G p ∂(unitμ.prod (Measure.pi fun _ : Fin (n + 1) => unitμ)) := by
    rw [← hmp.integral_comp' G]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    show f (x 0) * (∏ i : Fin (n + 1), U.toFun (x i.castSucc) (x i.succ)) *
        g (x (Fin.last (n + 1)))
      = G (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 2) => ℝ) (Fin.last (n + 1)) x)
    rw [hGdef]
    show f (x 0) * (∏ i : Fin (n + 1), U.toFun (x i.castSucc) (x i.succ)) *
        g (x (Fin.last (n + 1)))
      = f (x ((Fin.last (n + 1)).succAbove 0)) *
          (∏ i : Fin n, U.toFun (x ((Fin.last (n + 1)).succAbove i.castSucc))
            (x ((Fin.last (n + 1)).succAbove i.succ))) *
          (U.toFun (x ((Fin.last (n + 1)).succAbove (Fin.last n))) (x (Fin.last (n + 1))) *
            g (x (Fin.last (n + 1))))
    rw [Fin.succAbove_last]
    rw [Fin.prod_univ_castSucc (f := fun i : Fin (n + 1) => U.toFun (x i.castSucc) (x i.succ))]
    simp only [Fin.castSucc_zero, Fin.succ_castSucc, Fin.succ_last]
    ring
  -- Fubini in the last coordinate
  rw [hstep1, integral_prod_symm G hGint, kernelPower2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  show (∫ t, G (t, y) ∂unitμ) = f (y 0) * (∏ i : Fin n, U.toFun (y i.castSucc) (y i.succ)) *
      kop U g (y (Fin.last n))
  rw [hGdef]
  show (∫ t, f (y 0) * (∏ i : Fin n, U.toFun (y i.castSucc) (y i.succ)) *
      (U.toFun (y (Fin.last n)) t * g t) ∂unitμ)
    = f (y 0) * (∏ i : Fin n, U.toFun (y i.castSucc) (y i.succ)) * kop U g (y (Fin.last n))
  rw [integral_const_mul]
  rfl

/-! ### The Krylov vectors `T^n φ` -/

/-- The iterated operator `T_U^n f`. -/
noncomputable def iterKop (U : Kernel) (f : ℝ → ℝ) : ℕ → (ℝ → ℝ)
  | 0 => f
  | n + 1 => kop U (iterKop U f n)

/-- `T_U^0 f = f`. -/
@[simp] theorem iterKop_zero (U : Kernel) (f : ℝ → ℝ) : iterKop U f 0 = f := rfl

/-- `T_U^{n+1} f = T_U (T_U^n f)`. -/
@[simp] theorem iterKop_succ (U : Kernel) (f : ℝ → ℝ) (n : ℕ) :
    iterKop U f (n + 1) = kop U (iterKop U f n) := rfl

/-- Each Krylov vector is measurable. -/
theorem measurable_iterKop (U : Kernel) {f : ℝ → ℝ} (hfm : Measurable f) (n : ℕ) :
    Measurable (iterKop U f n) := by
  induction n with
  | zero => exact hfm
  | succ n ih => exact measurable_kop U ih

/-- Each Krylov vector is integrable. -/
theorem integrable_iterKop (U : Kernel) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf : Integrable f unitμ) (n : ℕ) : Integrable (iterKop U f n) unitμ := by
  induction n with
  | zero => exact hf
  | succ n ih => exact integrable_kop U (measurable_iterKop U hfm n) ih

/-- Moving one application of `T_U` across the iteration. -/
theorem iterKop_kop (U : Kernel) (f : ℝ → ℝ) (n : ℕ) :
    iterKop U (kop U f) n = iterKop U f (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterKop_succ, ih, ← iterKop_succ U f (n + 1)]

/-- `⟨f, T^n g⟩ = ∫ f · (T^n g)`. -/
theorem kernelPower2_eq_integral (U : Kernel) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf : Integrable f unitμ) :
    ∀ (n : ℕ) {g : ℝ → ℝ}, Measurable g → Integrable g unitμ →
      kernelPower2 U f g n = ∫ x, f x * iterKop U g n x ∂unitμ := by
  intro n
  induction n with
  | zero => intro g hgm _; exact kernelPower2_zero U hfm hgm
  | succ n ih =>
      intro g hgm hg
      rw [kernelPower2_succ U hfm hgm hf hg,
        ih (measurable_kop U hgm) (integrable_kop U hgm hg), iterKop_kop]

/-- The Gram identity `⟨T^a φ, T^b φ⟩ = ⟨φ, T^{a+b} φ⟩`. -/
theorem integral_iterKop_mul (U : Kernel) {f : ℝ → ℝ} (hfm : Measurable f)
    (hf : Integrable f unitμ) :
    ∀ a b : ℕ, ∫ x, iterKop U f a x * iterKop U f b x ∂unitμ = kernelPower2 U f f (a + b) := by
  intro a
  induction a with
  | zero =>
      intro b
      rw [Nat.zero_add, kernelPower2_eq_integral U hfm hf b hfm hf]
      simp
  | succ a ih =>
      intro b
      have h1 : ∫ x, iterKop U f (a + 1) x * iterKop U f b x ∂unitμ
          = ∫ x, iterKop U f a x * iterKop U f (b + 1) x ∂unitμ := by
        rw [iterKop_succ, iterKop_succ]
        have h2 : ∫ x, kop U (iterKop U f a) x * iterKop U f b x ∂unitμ
            = ∫ x, iterKop U f b x * kop U (iterKop U f a) x ∂unitμ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
        rw [h2]
        exact integral_mul_kop_comm U (measurable_iterKop U hfm b)
          (measurable_iterKop U hfm a) (integrable_iterKop U hfm hf b)
          (integrable_iterKop U hfm hf a)
      rw [h1, ih (b + 1)]
      congr 1
      omega

/-! ### An orthonormal basis of the Krylov subspace -/

/-- The inner product of `L²([0,1])` is `∫ f g`. -/
private theorem l2_inner_eq (f g : Lp ℝ 2 unitμ) :
    inner ℝ f g = ∫ x, (⇑f) x * (⇑g) x ∂unitμ := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  show (inner ℝ ((f : ℝ → ℝ) x) ((g : ℝ → ℝ) x) : ℝ) = (f : ℝ → ℝ) x * (g : ℝ → ℝ) x
  rw [RCLike.inner_apply]
  simp [mul_comm]

/-- **An orthonormal basis of the Krylov subspace** `span {φ, T φ, …, T^{L-1} φ}` of
`L²([0,1])`, together with Bessel's inequality and the expansion of the Krylov vectors. -/
theorem exists_orthonormal_krylov (U : Kernel) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ : MemLp φ 2 unitμ) (L : ℕ) :
    ∃ (r : ℕ) (e : Fin r → ℝ → ℝ),
      (∀ i, Measurable (e i)) ∧ (∀ i, MemLp (e i) 2 unitμ) ∧
      (∀ i j, ∫ x, e i x * e j x ∂unitμ = if i = j then 1 else 0) ∧
      (∀ w : ℝ → ℝ, MemLp w 2 unitμ →
        ∑ i, (∫ y, e i y * w y ∂unitμ) ^ 2 ≤ ∫ y, w y ^ 2 ∂unitμ) ∧
      (∀ w : ℝ → ℝ, MemLp w 2 unitμ → ∀ n, n < L →
        ∫ x, w x * iterKop U φ n x ∂unitμ
          = ∑ i, (∫ y, e i y * iterKop U φ n y ∂unitμ) * ∫ y, e i y * w y ∂unitμ) := by
  classical
  have hφint : Integrable φ unitμ := hφ.integrable one_le_two
  have hmem : ∀ n : ℕ, MemLp (iterKop U φ n) 2 unitμ := by
    intro n
    cases n with
    | zero => exact hφ
    | succ m =>
        exact memLp_kop U (measurable_iterKop U hφm m) (integrable_iterKop U hφm hφint m) 2
  obtain ⟨ψ, hψ⟩ : ∃ ψ : Fin L → Lp ℝ 2 unitμ,
      ψ = fun n : Fin L => MemLp.toLp _ (hmem (n : ℕ)) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Submodule ℝ (Lp ℝ 2 unitμ), V = Submodule.span ℝ (Set.range ψ) :=
    ⟨_, rfl⟩
  have hfd : FiniteDimensional ℝ ↥V := by
    rw [hV]; exact FiniteDimensional.span_of_finite ℝ (Set.finite_range ψ)
  have bb : OrthonormalBasis (Fin (Module.finrank ℝ ↥V)) ℝ ↥V := stdOrthonormalBasis ℝ ↥V
  have horth : Orthonormal ℝ fun i => ((bb i : ↥V) : Lp ℝ 2 unitμ) :=
    bb.orthonormal.comp_linearIsometry V.subtypeₗᵢ
  refine ⟨Module.finrank ℝ ↥V, fun i => ⇑((bb i : ↥V) : Lp ℝ 2 unitμ), ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i => (Lp.stronglyMeasurable _).measurable
  · exact fun i => Lp.memLp _
  · intro i j
    have h := (orthonormal_iff_ite.mp horth) i j
    rwa [l2_inner_eq] at h
  · intro w hw
    have hb := horth.sum_inner_products_le (MemLp.toLp w hw) (s := Finset.univ)
    have hco : ∀ i, inner ℝ ((bb i : ↥V) : Lp ℝ 2 unitμ) (MemLp.toLp w hw)
        = ∫ y, (⇑((bb i : ↥V) : Lp ℝ 2 unitμ)) y * w y ∂unitμ := by
      intro i
      rw [l2_inner_eq]
      exact integral_congr_ae ((hw.coeFn_toLp).mono fun y hy => by simp only [hy])
    have hnorm : ‖(MemLp.toLp w hw)‖ ^ 2 = ∫ y, w y ^ 2 ∂unitμ := by
      rw [← real_inner_self_eq_norm_sq, l2_inner_eq]
      exact integral_congr_ae ((hw.coeFn_toLp).mono fun y hy => by simp only [hy, pow_two])
    rw [hnorm] at hb
    refine le_trans (le_of_eq ?_) hb
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hco i, Real.norm_eq_abs, sq_abs]
  · intro w hw n hn
    have hmemV : ψ ⟨n, hn⟩ ∈ V := by
      rw [hV]; exact Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩
    have hrepr := bb.sum_repr' ⟨ψ ⟨n, hn⟩, hmemV⟩
    have hcoe : ∑ i, (inner ℝ (bb i) (⟨ψ ⟨n, hn⟩, hmemV⟩ : ↥V)) •
        ((bb i : ↥V) : Lp ℝ 2 unitμ) = ψ ⟨n, hn⟩ := by
      have := congrArg (fun v : ↥V => (v : Lp ℝ 2 unitμ)) hrepr
      simpa using this
    have hinner := congrArg (fun v : Lp ℝ 2 unitμ => inner ℝ (MemLp.toLp w hw) v) hcoe
    simp only [inner_sum, real_inner_smul_right] at hinner
    have hbi : ∀ i, inner ℝ (bb i) (⟨ψ ⟨n, hn⟩, hmemV⟩ : ↥V)
        = inner ℝ ((bb i : ↥V) : Lp ℝ 2 unitμ) (ψ ⟨n, hn⟩) := fun i => rfl
    have hψn : (⇑(ψ ⟨n, hn⟩)) =ᵐ[unitμ] iterKop U φ n := by
      rw [hψ]; exact (hmem n).coeFn_toLp
    have hwn : (⇑(MemLp.toLp w hw)) =ᵐ[unitμ] w := hw.coeFn_toLp
    have hL : inner ℝ (MemLp.toLp w hw) (ψ ⟨n, hn⟩) = ∫ x, w x * iterKop U φ n x ∂unitμ := by
      rw [l2_inner_eq]
      exact integral_congr_ae (hwn.mp (hψn.mono fun x h1 h2 => by simp only [h1, h2]))
    have hR : ∀ i, inner ℝ ((bb i : ↥V) : Lp ℝ 2 unitμ) (ψ ⟨n, hn⟩)
        = ∫ y, (⇑((bb i : ↥V) : Lp ℝ 2 unitμ)) y * iterKop U φ n y ∂unitμ := by
      intro i
      rw [l2_inner_eq]
      exact integral_congr_ae (hψn.mono fun y hy => by simp only [hy])
    have hS : ∀ i, inner ℝ (MemLp.toLp w hw) ((bb i : ↥V) : Lp ℝ 2 unitμ)
        = ∫ y, (⇑((bb i : ↥V) : Lp ℝ 2 unitμ)) y * w y ∂unitμ := by
      intro i
      rw [l2_inner_eq]
      refine integral_congr_ae (hwn.mono fun y hy => ?_)
      simp only [hy]
      rw [mul_comm]
    rw [hL] at hinner
    rw [← hinner]
    exact Finset.sum_congr rfl fun i _ => by rw [hbi i, hR i, hS i]

/-! ### Diagonalising a real symmetric matrix -/

open Matrix in
/-- The spectral theorem for real symmetric matrices, in the form used below: the quadratic
forms `c ⬝ᵥ Aⁿ c` are the moments of the eigenvalues weighted by the squared coordinates of
`c` in the eigenbasis, and `∑ λᵢ² = ∑ᵢⱼ Aᵢⱼ²` is the Frobenius norm. -/
theorem exists_spectral_data {r : ℕ} (A : Matrix (Fin r) (Fin r) ℝ) (hA : A.IsHermitian)
    (c : Fin r → ℝ) :
    ∃ lam d : Fin r → ℝ, (∑ i, d i ^ 2 = ∑ i, c i ^ 2) ∧
      (∑ i, lam i ^ 2 = ∑ i, ∑ j, A i j ^ 2) ∧
      ∀ n : ℕ, c ⬝ᵥ ((A ^ n) *ᵥ c) = ∑ i, lam i ^ n * d i ^ 2 := by
  classical
  have hdot : ∀ v : Fin r → ℝ, v ⬝ᵥ v = ∑ i, v i ^ 2 := by
    intro v; simp [dotProduct, pow_two]
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix (Fin r) (Fin r) ℝ,
      Q = (hA.eigenvectorUnitary : Matrix (Fin r) (Fin r) ℝ) := ⟨_, rfl⟩
  obtain ⟨lam, hlamdef⟩ : ∃ l : Fin r → ℝ, l = hA.eigenvalues := ⟨_, rfl⟩
  have hstar : star Q = Qᵀ := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hQQ : Qᵀ * Q = 1 := by rw [← hstar, hQdef]; exact hA.eigenvectorUnitary.2.1
  have hQQ' : Q * Qᵀ = 1 := by rw [← hstar, hQdef]; exact hA.eigenvectorUnitary.2.2
  have hspec : A = Q * diagonal lam * Qᵀ := by
    have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have he : (RCLike.ofReal ∘ hA.eigenvalues : Fin r → ℝ) = hA.eigenvalues := by
      funext i; simp
    rw [he] at h
    rw [← hstar, hQdef, hlamdef]
    exact h
  have hpow : ∀ n : ℕ, A ^ n = Q * diagonal (lam ^ n) * Qᵀ := by
    intro n
    induction n with
    | zero => simp [hQQ']
    | succ n ih =>
        rw [pow_succ, ih, hspec,
          show Q * diagonal (lam ^ n) * Qᵀ * (Q * diagonal lam * Qᵀ)
            = Q * diagonal (lam ^ n) * (Qᵀ * Q) * diagonal lam * Qᵀ by noncomm_ring,
          hQQ, mul_one, mul_assoc Q (diagonal (lam ^ n)) (diagonal lam),
          Matrix.diagonal_mul_diagonal]
        congr 1
  refine ⟨lam, Qᵀ *ᵥ c, ?_, ?_, ?_⟩
  · have h1 : (Qᵀ *ᵥ c) ⬝ᵥ (Qᵀ *ᵥ c) = c ⬝ᵥ c := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hQQ']
      simp
    rw [← hdot, ← hdot]
    exact h1
  · have htr : (A * A).trace = ∑ i, lam i ^ 2 := by
      have h2 : A * A = Q * diagonal (lam ^ 2) * Qᵀ := by
        have h3 := hpow 2
        rwa [pow_two] at h3
      rw [h2, Matrix.trace_mul_cycle, hQQ, one_mul, Matrix.trace_diagonal]
      exact Finset.sum_congr rfl fun i _ => rfl
    have htr2 : (A * A).trace = ∑ i, ∑ j, A i j ^ 2 := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have hji : A j i = A i j := by
        have := hA.apply i j
        simpa using this
      rw [hji, pow_two]
    rw [← htr, htr2]
  · intro n
    rw [hpow n]
    have h1 : (Q * diagonal (lam ^ n) * Qᵀ) *ᵥ c
        = Q *ᵥ (diagonal (lam ^ n) *ᵥ (Qᵀ *ᵥ c)) := by
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [h1, Matrix.dotProduct_mulVec]
    have h2 : c ᵥ* Q = Qᵀ *ᵥ c := by
      rw [← Matrix.transpose_transpose Q, Matrix.vecMul_transpose, Matrix.transpose_transpose]
    rw [h2]
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mulVec_diagonal]
    simp only [Pi.pow_apply]
    ring

/-! ### The spectral data of a kernel -/

open Matrix in
/-- **The finite-dimensional data behind `lem:spectral-path`.**  For a bounded symmetric kernel
`U` and `φ ∈ L²([0,1])` there are reals `λᵢ` and weights `dᵢ²` of total mass `‖φ‖²` such that
`∑ λᵢ² ≤ M₂(U)` and `∑ λᵢⁿ dᵢ² = ⟨φ, T_U^n φ⟩` for every `n ≤ L`.  These are the eigenvalues of
the compression of `T_U` to the Krylov subspace `span {φ, T φ, …, T^{L-1} φ}`. -/
theorem exists_kernel_spectral_data (U : Kernel) {φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ : MemLp φ 2 unitμ) {L : ℕ} (hL : 1 ≤ L) :
    ∃ (r : ℕ) (lam d : Fin r → ℝ),
      (∑ i, d i ^ 2 = ∫ x, φ x ^ 2 ∂unitμ) ∧
      (∑ i, lam i ^ 2 ≤ ∫ z, U.toFun z.1 z.2 ^ 2 ∂gμ) ∧
      (∀ n, n ≤ L → ∑ i, lam i ^ n * d i ^ 2 = kernelPower2 U φ φ n) := by
  classical
  obtain ⟨C, hC0, hC⟩ := exists_kernel_bound U
  have hφint : Integrable φ unitμ := hφ.integrable one_le_two
  have hmem : ∀ n : ℕ, MemLp (iterKop U φ n) 2 unitμ := by
    intro n
    cases n with
    | zero => exact hφ
    | succ m => exact memLp_kop U (measurable_iterKop U hφm m) (integrable_iterKop U hφm hφint m) 2
  obtain ⟨r, e, hem, heL, horth, hbessel, hexp⟩ := exists_orthonormal_krylov U hφm hφ L
  have eint : ∀ i, Integrable (e i) unitμ := fun i => (heL i).integrable one_le_two
  have hkopmem : ∀ i, MemLp (kop U (e i)) 2 unitμ :=
    fun i => memLp_kop U (hem i) (eint i) 2
  -- the coordinates of the Krylov vectors and the compression matrix
  obtain ⟨v, hvdef⟩ : ∃ v : ℕ → Fin r → ℝ,
      v = fun n i => ∫ y, e i y * iterKop U φ n y ∂unitμ := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : Matrix (Fin r) (Fin r) ℝ,
      A = fun i k => ∫ y, e i y * kop U (e k) y ∂unitμ := ⟨_, rfl⟩
  have hsymm : ∀ i k, A i k = A k i := by
    intro i k
    rw [hAdef]
    exact integral_mul_kop_comm U (hem i) (hem k) (eint i) (eint k)
  have hHerm : A.IsHermitian :=
    Matrix.isHermitian_iff_isSymm.mpr (Matrix.ext fun i k => hsymm k i)
  -- the compression acts on the Krylov coordinates as the shift
  have hstep : ∀ n, n < L → A *ᵥ v n = v (n + 1) := by
    intro n hn
    funext i
    have h1 := hexp (kop U (e i)) (hkopmem i) n hn
    have h2 : (A *ᵥ v n) i = ∑ k, A i k * v n k := rfl
    have h3 : ∑ k, A i k * v n k
        = ∑ k, (∫ y, e k y * iterKop U φ n y ∂unitμ) * ∫ y, e k y * kop U (e i) y ∂unitμ := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hsymm i k, hAdef, hvdef]
      exact mul_comm _ _
    have h4 : ∫ x, kop U (e i) x * iterKop U φ n x ∂unitμ
        = ∫ x, e i x * kop U (iterKop U φ n) x ∂unitμ := by
      have h5 : ∫ x, kop U (e i) x * iterKop U φ n x ∂unitμ
          = ∫ x, iterKop U φ n x * kop U (e i) x ∂unitμ :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)
      rw [h5]
      exact integral_mul_kop_comm U (measurable_iterKop U hφm n) (hem i)
        (integrable_iterKop U hφm hφint n) (eint i)
    rw [h2, h3, ← h1, h4]
    simp only [hvdef, iterKop_succ]
  have hApow : ∀ n, n ≤ L → (A ^ n) *ᵥ v 0 = v n := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
        intro hn
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega), hstep n (by omega)]
  -- the moments
  have hmom : ∀ n, n ≤ L → v 0 ⬝ᵥ v n = kernelPower2 U φ φ n := by
    intro n hn
    have h1 := hexp (iterKop U φ n) (hmem n) 0 (by omega)
    have h2 : ∫ x, iterKop U φ n x * iterKop U φ 0 x ∂unitμ = kernelPower2 U φ φ n := by
      rw [integral_iterKop_mul U hφm hφint n 0, Nat.add_zero]
    rw [h2] at h1
    have h3 : v 0 ⬝ᵥ v n = ∑ i, (∫ y, e i y * iterKop U φ 0 y ∂unitμ) *
        ∫ y, e i y * iterKop U φ n y ∂unitμ := by
      simp only [hvdef, dotProduct]
    rw [h3, ← h1]
  -- Bessel's inequality bounds the Frobenius norm of the compression by `M₂(U)`
  have hUrow : ∀ y : ℝ, MemLp (fun z => U.toFun y z) 2 unitμ := by
    intro y
    refine MemLp.of_bound ?_ C (Filter.Eventually.of_forall fun z => ?_)
    · exact (U.meas'.comp (measurable_prodMk_left (x := y))).aestronglyMeasurable
    · simpa [Real.norm_eq_abs] using hC y z
  have hrow : ∀ i, ∑ k, A i k ^ 2 ≤ ∫ y, kop U (e i) y ^ 2 ∂unitμ := by
    intro i
    refine le_trans (le_of_eq ?_) (hbessel (kop U (e i)) (hkopmem i))
    exact Finset.sum_congr rfl fun k _ => by rw [hsymm i k, hAdef]
  have hptwise : ∀ y : ℝ, ∑ i, kop U (e i) y ^ 2 ≤ ∫ z, U.toFun y z ^ 2 ∂unitμ := by
    intro y
    refine le_trans (le_of_eq ?_) (hbessel (fun z => U.toFun y z) (hUrow y))
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _)
  have hUsqint : Integrable (fun w : ℝ × ℝ => U.toFun w.1 w.2 ^ 2) (unitμ.prod unitμ) := by
    refine integrable_of_abs_le (U.meas'.pow_const 2) (C ^ 2) fun w => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC _ _) 2
  have hsqint : ∀ i, Integrable (fun y => kop U (e i) y ^ 2) unitμ := by
    intro i
    obtain ⟨D, hD⟩ : ∃ D : ℝ, ∀ x, |kop U (e i) x| ≤ D :=
      ⟨C * ∫ y, |e i y| ∂unitμ, fun x => abs_kop_le U hC (eint i) x⟩
    refine integrable_of_abs_le ((measurable_kop U (hem i)).pow_const 2) (D ^ 2) fun x => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hD x) 2
  have hsumint : Integrable (fun y => ∑ i, kop U (e i) y ^ 2) unitμ :=
    integrable_finsetSum _ fun i _ => hsqint i
  have hUint : Integrable (fun y => ∫ z, U.toFun y z ^ 2 ∂unitμ) unitμ :=
    hUsqint.integral_prod_left
  have hbess : ∑ i, ∑ k, A i k ^ 2 ≤ ∫ z, U.toFun z.1 z.2 ^ 2 ∂gμ := by
    calc ∑ i, ∑ k, A i k ^ 2 ≤ ∑ i, ∫ y, kop U (e i) y ^ 2 ∂unitμ :=
          Finset.sum_le_sum fun i _ => hrow i
      _ = ∫ y, (∑ i, kop U (e i) y ^ 2) ∂unitμ :=
          (integral_finsetSum _ fun i _ => hsqint i).symm
      _ ≤ ∫ y, (∫ z, U.toFun y z ^ 2 ∂unitμ) ∂unitμ :=
          integral_mono hsumint hUint hptwise
      _ = ∫ z, U.toFun z.1 z.2 ^ 2 ∂gμ := by
          rw [gμ, integral_prod _ hUsqint]
  -- diagonalise
  obtain ⟨lam, d, hd, hlam, hquad⟩ := exists_spectral_data A hHerm (v 0)
  refine ⟨r, lam, d, ?_, ?_, ?_⟩
  · rw [hd]
    have h0 := hmom 0 (by omega)
    rw [kernelPower2_eq_integral U hφm hφint 0 hφm hφint] at h0
    simp only [iterKop_zero] at h0
    calc ∑ i, v 0 i ^ 2 = v 0 ⬝ᵥ v 0 := by
          simp only [dotProduct]
          exact Finset.sum_congr rfl fun i _ => pow_two _
      _ = ∫ x, φ x * φ x ∂unitμ := h0
      _ = ∫ x, φ x ^ 2 ∂unitμ :=
          integral_congr_ae (Filter.Eventually.of_forall fun x => (pow_two _).symm)
  · rw [hlam]; exact hbess
  · intro n hn
    rw [← hquad n, hApow n hn, hmom n hn]

end UpperTailPhaseBoundaries.Paths
