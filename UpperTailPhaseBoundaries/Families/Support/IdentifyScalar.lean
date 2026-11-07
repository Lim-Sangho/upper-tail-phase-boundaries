import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# The scalar inequalities of `app:families` for identifications and edge joinings

* `Families.identification_scalar` — **`lem:identification-scalar` (Lemma B.4)**: for `b ≥ 1`,
  `L ≥ (1+√5)b` and `A, C ≥ 0` with `C ≥ A²` and `LA + bC ≤ L + b`,
  `A^{L/2-b} ((C+A²)/2)^b ≤ 1`;
* `Families.edgeJoining_scalar` — **`lem:edge-joining-scalar` (Lemma B.5)**: for `d ≥ 2`,
  `b ≥ 1`, `L ≥ 3b` and `A, C ≥ 0` with `C ≥ A^{(d+1)/d}` and `LA + 2bC ≤ L + 2b`,
  `A^{L/2-b} [C^{1/(d+1)} ((C+A^{(d+1)/d})/2)^{2d/(d+1)}]^b ≤ 1`.

Both follow the paper: the constraint forces `A ≤ 1`, the left-hand side is nondecreasing in `C`,
so `C` may be replaced by its largest admissible value, and the resulting one-variable function of
`A` is shown to be nondecreasing on `(0,1]` with value `1` at `A = 1`.
-/

namespace UpperTailPhaseBoundaries

namespace Families

open Real Set

/-! ### `lem:identification-scalar` (Lemma B.4) -/

/-- The core one-variable inequality behind `lem:identification-scalar`: for `ρ ≥ 1+√5` and
`0 < A ≤ 1`, `A^{ρ/2-1}(A² - ρA + ρ + 1)/2 ≤ 1`. -/
theorem identification_core {ρ A : ℝ} (hρ : 1 + Real.sqrt 5 ≤ ρ) (hA0 : 0 < A) (hA1 : A ≤ 1) :
    A ^ (ρ / 2 - 1) * ((A ^ 2 - ρ * A + ρ + 1) / 2) ≤ 1 := by
  have h5nn : (0:ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5one : (1:ℝ) ≤ Real.sqrt 5 := by nlinarith
  have hρ2 : (2:ℝ) ≤ ρ := by linarith
  -- `ρ ≥ 1 + √5` is exactly `ρ² - 2ρ - 4 ≥ 0`
  have hkey : 0 ≤ ρ ^ 2 - 2 * ρ - 4 := by nlinarith [hρ, h5sq, h5nn]
  have hmono : MonotoneOn (fun t : ℝ => t ^ (ρ / 2 - 1) * (t ^ 2 - ρ * t + ρ + 1))
      (Set.Icc A 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc A 1) ?_
      (f' := fun t : ℝ =>
        t ^ (ρ / 2 - 1 - 1) * (((ρ + 2) * t ^ 2 - ρ ^ 2 * t + (ρ ^ 2 - ρ - 2)) / 2)) ?_ ?_
    · have h1 : ContinuousOn (fun t : ℝ => t ^ (ρ / 2 - 1)) (Set.Icc A 1) :=
        continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hA0 ht.1).ne'
      exact h1.mul (by fun_prop)
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans hA0 ht.1
      have h1 : HasDerivAt (fun y : ℝ => y ^ (ρ / 2 - 1))
          (1 * (ρ / 2 - 1) * t ^ (ρ / 2 - 1 - 1)) t :=
        (hasDerivAt_id t).rpow_const (Or.inl ht0.ne')
      have ha : HasDerivAt (fun y : ℝ => y ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      have hb : HasDerivAt (fun y : ℝ => ρ * y) ρ t := by
        simpa using (hasDerivAt_id t).const_mul ρ
      have h2 : HasDerivAt (fun y : ℝ => y ^ 2 - ρ * y + ρ + 1) (2 * t - ρ) t := by
        simpa using ((ha.sub hb).add_const ρ).add_const 1
      have hsplit : t ^ (ρ / 2 - 1 - 1) * t = t ^ (ρ / 2 - 1) := by
        have h := Real.rpow_add ht0 (ρ / 2 - 1 - 1) 1
        rw [Real.rpow_one] at h
        rw [← h]
        congr 1
        ring
      refine ((h1.mul h2).congr_deriv ?_).hasDerivWithinAt
      rw [← hsplit]
      ring
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans hA0 ht.1
      have ht1 : t ≤ 1 := le_of_lt ht.2
      have hN : 0 ≤ (ρ + 2) * t ^ 2 - ρ ^ 2 * t + (ρ ^ 2 - ρ - 2) := by
        nlinarith [sq_nonneg (1 - t), hkey, ht1, ht0.le]
      exact mul_nonneg (Real.rpow_nonneg ht0.le _) (by linarith)
  have hcomp := hmono (Set.mem_Icc.mpr ⟨le_rfl, hA1⟩) (Set.mem_Icc.mpr ⟨hA1, le_rfl⟩) hA1
  simp only [Real.one_rpow] at hcomp
  have : A ^ (ρ / 2 - 1) * (A ^ 2 - ρ * A + ρ + 1) ≤ 2 := by linarith [hcomp]
  linarith

/-- **`lem:identification-scalar` (Lemma B.4).**  Let `b ≥ 1`, `L ≥ (1+√5)b` and let `A, C ≥ 0`
satisfy `C ≥ A²` and `LA + bC ≤ L + b`.  Then `A^{L/2-b} ((C+A²)/2)^b ≤ 1`. -/
theorem identification_scalar {b L A C : ℝ} (hb : 1 ≤ b) (hL : (1 + Real.sqrt 5) * b ≤ L)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hCA : A ^ 2 ≤ C) (hcon : L * A + b * C ≤ L + b) :
    A ^ (L / 2 - b) * ((C + A ^ 2) / 2) ^ b ≤ 1 := by
  have h5nn : (0:ℝ) ≤ Real.sqrt 5 := Real.sqrt_nonneg 5
  have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5two : (2:ℝ) ≤ Real.sqrt 5 := by nlinarith
  have hb0 : (0:ℝ) < b := lt_of_lt_of_le one_pos hb
  have hL3 : 3 * b ≤ L := le_trans (by nlinarith) hL
  have hL0 : (0:ℝ) < L := by linarith
  have hexp : 0 < L / 2 - b := by linarith
  have hρ : 1 + Real.sqrt 5 ≤ L / b := (le_div_iff₀ hb0).mpr hL
  have hA1 : A ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hCA hb0.le, mul_nonneg hb0.le hA, sq_nonneg (A - 1)]
  rcases eq_or_lt_of_le hA with hA0 | hA0
  · rw [← hA0, Real.zero_rpow hexp.ne', zero_mul]
    norm_num
  · have hρ0 : 0 < L / b := by positivity
    have hbρ : b * (L / b) = L := by field_simp
    have hC0 : C ≤ 1 + L / b * (1 - A) := by
      have h : b * C ≤ b * (1 + L / b * (1 - A)) := by
        have hrw : b * (1 + L / b * (1 - A)) = b + L * (1 - A) := by
          rw [show b * (1 + L / b * (1 - A)) = b + b * (L / b) * (1 - A) by ring, hbρ]
        rw [hrw]; linarith
      exact le_of_mul_le_mul_left h hb0
    have hC0nn : 0 ≤ 1 + L / b * (1 - A) := by nlinarith
    -- replace `C` by its largest admissible value
    have hstep : ((C + A ^ 2) / 2) ^ b ≤ ((1 + L / b * (1 - A) + A ^ 2) / 2) ^ b :=
      Real.rpow_le_rpow (by nlinarith [sq_nonneg A]) (by linarith) hb0.le
    refine le_trans (mul_le_mul_of_nonneg_left hstep (Real.rpow_nonneg hA0.le _)) ?_
    -- the remaining inequality is the `b`-th power of `identification_core`
    have hL2 : L / 2 - b = (L / b / 2 - 1) * b := by field_simp
    have hQ : 1 + L / b * (1 - A) + A ^ 2 = A ^ 2 - L / b * A + L / b + 1 := by ring
    rw [hL2, Real.rpow_mul hA0.le, hQ, ← Real.mul_rpow (Real.rpow_nonneg hA0.le _)
      (by nlinarith [sq_nonneg A])]
    refine Real.rpow_le_one (mul_nonneg (Real.rpow_nonneg hA0.le _) (by nlinarith))
      (identification_core hρ hA0 hA1) hb0.le

/-! ### `lem:edge-joining-scalar` (Lemma B.5) -/

/-- `1 - x^d = (1-x)(1 + x + … + x^{d-1}) ≥ d x^d (1-x)` on `[0,1]`.  This is the elementary
estimate `Y ≤ X/((β+1)d)` of the proof of `lem:edge-joining-scalar`. -/
theorem pow_mul_one_sub_le {d : ℕ} {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (d : ℝ) * (x ^ d * (1 - x)) ≤ 1 - x ^ d := by
  have hgeom : (∑ i ∈ Finset.range d, x ^ i) * (1 - x) = 1 - x ^ d := by
    have h := geom_sum_mul x d
    have hrw : (∑ i ∈ Finset.range d, x ^ i) * (1 - x)
        = -((∑ i ∈ Finset.range d, x ^ i) * (x - 1)) := by ring
    rw [hrw, h]; ring
  have hsum : (d : ℝ) * x ^ d ≤ ∑ i ∈ Finset.range d, x ^ i := by
    calc (d : ℝ) * x ^ d = ∑ _i ∈ Finset.range d, x ^ d := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.range d, x ^ i :=
          Finset.sum_le_sum fun i hi =>
            pow_le_pow_of_le_one hx0 hx1 (Finset.mem_range.mp hi).le
  calc (d : ℝ) * (x ^ d * (1 - x)) = ((d : ℝ) * x ^ d) * (1 - x) := by ring
    _ ≤ (∑ i ∈ Finset.range d, x ^ i) * (1 - x) :=
        mul_le_mul_of_nonneg_right hsum (by linarith)
    _ = 1 - x ^ d := hgeom

/-- The algebraic heart of `lem:edge-joining-scalar`, in the paper's variables `X = C - A` and
`Y = A - A^{(d+1)/d}`: if `(β+1)dY ≤ X` then the numerator of `(log F)'` is nonnegative. -/
theorem edgeJoining_numerator_aux {D β a X Y : ℝ} (hD : 2 ≤ D) (hβ : 3 / 2 ≤ β)
    (ha0 : 0 ≤ a) (hX0 : 0 ≤ X) (hcomb : (β + 1) * D * Y ≤ X) :
    0 ≤ a * X * (β * (D + 2) - (D + 1)) + X ^ 2 * (β - 1) * (D + 1)
      - Y * (a * (D * (β + 1) + 1) + X * (β + 1) * (D + 1)) := by
  have hβ0 : (0:ℝ) < β + 1 := by linarith
  have hD0 : (0:ℝ) < D := by linarith
  have hpos : 0 < (β + 1) * D := mul_pos hβ0 hD0
  have hbr : 0 ≤ a * (D * (β + 1) + 1) + X * (β + 1) * (D + 1) := by
    have h1 : 0 ≤ a * (D * (β + 1) + 1) :=
      mul_nonneg ha0 (by nlinarith [mul_pos hD0 hβ0])
    have h2 : 0 ≤ X * (β + 1) * (D + 1) :=
      mul_nonneg (mul_nonneg hX0 hβ0.le) (by linarith)
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb hbr
  have h1 : 0 ≤ β ^ 2 * D * (D + 2) - (D + 1) ^ 2 := by nlinarith [sq_nonneg (β - 3 / 2)]
  have h2 : 0 ≤ D * (β - 1) - 1 := by nlinarith
  have hnn1 : 0 ≤ a * X * (β ^ 2 * D * (D + 2) - (D + 1) ^ 2) :=
    mul_nonneg (mul_nonneg ha0 hX0) h1
  have hnn2 : 0 ≤ X ^ 2 * ((β + 1) * (D + 1)) * (D * (β - 1) - 1) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) (by nlinarith)) h2
  have hkey : (β + 1) * D * (a * X * (β * (D + 2) - (D + 1)) + X ^ 2 * (β - 1) * (D + 1)
        - Y * (a * (D * (β + 1) + 1) + X * (β + 1) * (D + 1)))
      = a * X * (β ^ 2 * D * (D + 2) - (D + 1) ^ 2)
        + X ^ 2 * ((β + 1) * (D + 1)) * (D * (β - 1) - 1)
        + (X * (a * (D * (β + 1) + 1) + X * (β + 1) * (D + 1))
          - ((β + 1) * D * Y) * (a * (D * (β + 1) + 1) + X * (β + 1) * (D + 1))) := by
    ring
  refine le_of_mul_le_mul_left ?_ hpos
  rw [mul_zero, hkey]
  linarith

/-- **The numerator `N` of `(log F)'` in the proof of `lem:edge-joining-scalar` is nonnegative.**
Here `D = d`, `a = A`, `t·a = A^{(d+1)/d}` and `1 + β(1-a) = C`. -/
theorem edgeJoining_numerator_nonneg {D β a t : ℝ} (hD : 2 ≤ D) (hβ : 3 / 2 ≤ β)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hgap : D * (a * (1 - t)) ≤ 1 - a) :
    0 ≤ (D + 1) * (β - 1) * (1 + β * (1 - a)) ^ 2
      + (D + 1) * (β + 1) * (1 + β * (1 - a)) * (t * a)
      - β * (2 * D + 1) * a * (1 + β * (1 - a))
      - β * t * a ^ 2 := by
  have hβ0 : (0:ℝ) < β + 1 := by linarith
  have hX0 : 0 ≤ (β + 1) * (1 - a) := mul_nonneg hβ0.le (by linarith)
  have hcomb : (β + 1) * D * (a * (1 - t)) ≤ (β + 1) * (1 - a) :=
    calc (β + 1) * D * (a * (1 - t)) = (β + 1) * (D * (a * (1 - t))) := by ring
      _ ≤ (β + 1) * (1 - a) := mul_le_mul_of_nonneg_left hgap hβ0.le
  have hid : (D + 1) * (β - 1) * (1 + β * (1 - a)) ^ 2
      + (D + 1) * (β + 1) * (1 + β * (1 - a)) * (t * a)
      - β * (2 * D + 1) * a * (1 + β * (1 - a))
      - β * t * a ^ 2
      = a * ((β + 1) * (1 - a)) * (β * (D + 2) - (D + 1))
        + ((β + 1) * (1 - a)) ^ 2 * (β - 1) * (D + 1)
        - (a * (1 - t)) * (a * (D * (β + 1) + 1)
            + ((β + 1) * (1 - a)) * (β + 1) * (D + 1)) := by ring
  rw [hid]
  exact edgeJoining_numerator_aux hD hβ ha0 hX0 hcomb

/-- The core one-variable inequality behind `lem:edge-joining-scalar`, written in the variable
`x = A^{1/d}` with `d = e + 1`.  The function
`F(x) = x^{d(d+1)(β-1)} C (C + x^{d+1})^{2d} 2^{-2d}`, `C = 1 + β(1 - x^d)`,
is nondecreasing on `(0,1]` and equals `1` at `x = 1`. -/
theorem edgeJoining_core_aux {e : ℕ} (he : 1 ≤ e) {β x : ℝ} (hβ : 3 / 2 ≤ β)
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    x ^ (((e : ℝ) + 1) * ((e : ℝ) + 2) * (β - 1)) *
      ((1 + β * (1 - x ^ (e + 1))) *
        ((1 + β * (1 - x ^ (e + 1)) + x ^ (e + 2)) / 2) ^ (2 * e + 2)) ≤ 1 := by
  have hE1 : (1:ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hβ0 : (0:ℝ) < β := by linarith
  have hmono : MonotoneOn (fun t : ℝ => t ^ (((e : ℝ) + 1) * ((e : ℝ) + 2) * (β - 1)) *
      ((1 + β * (1 - t ^ (e + 1))) *
        ((1 + β * (1 - t ^ (e + 1)) + t ^ (e + 2)) / 2) ^ (2 * e + 2))) (Set.Icc x 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc x 1) ?_
      (f' := fun t : ℝ => t ^ (((e : ℝ) + 1) * ((e : ℝ) + 2) * (β - 1) - 1) *
        (((1 + β * (1 - t ^ (e + 1)) + t ^ (e + 2)) / 2) ^ (2 * e + 1) *
          (((e : ℝ) + 1) *
            ((((e : ℝ) + 1) + 1) * (β - 1) * (1 + β * (1 - t ^ (e + 1))) ^ 2
              + (((e : ℝ) + 1) + 1) * (β + 1) * (1 + β * (1 - t ^ (e + 1))) * (t * t ^ (e + 1))
              - β * (2 * ((e : ℝ) + 1) + 1) * t ^ (e + 1) * (1 + β * (1 - t ^ (e + 1)))
              - β * t * (t ^ (e + 1)) ^ 2) / 2))) ?_ ?_
    · have h1 : ContinuousOn
          (fun t : ℝ => t ^ (((e : ℝ) + 1) * ((e : ℝ) + 2) * (β - 1))) (Set.Icc x 1) :=
        continuousOn_id.rpow_const fun t ht => Or.inl (lt_of_lt_of_le hx0 ht.1).ne'
      exact h1.mul (by fun_prop)
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans hx0 ht.1
      have hA : HasDerivAt (fun y : ℝ => y ^ (e + 1)) (((e : ℝ) + 1) * t ^ e) t := by
        simpa using hasDerivAt_pow (e + 1) t
      have hA2 : HasDerivAt (fun y : ℝ => y ^ (e + 2)) (((e : ℝ) + 2) * t ^ (e + 1)) t := by
        simpa using hasDerivAt_pow (e + 2) t
      have hcc : HasDerivAt (fun y : ℝ => 1 + β * (1 - y ^ (e + 1)))
          (β * -(((e : ℝ) + 1) * t ^ e)) t := ((hA.const_sub 1).const_mul β).const_add 1
      have hmm : HasDerivAt (fun y : ℝ => (1 + β * (1 - y ^ (e + 1)) + y ^ (e + 2)) / 2)
          ((β * -(((e : ℝ) + 1) * t ^ e) + ((e : ℝ) + 2) * t ^ (e + 1)) / 2) t :=
        (hcc.add hA2).div_const 2
      have hmmpow := hmm.pow (2 * e + 2)
      have hP := hcc.mul hmmpow
      have hpow : HasDerivAt (fun y : ℝ => y ^ (((e : ℝ) + 1) * ((e : ℝ) + 2) * (β - 1)))
          (1 * (((e : ℝ) + 1) * ((e : ℝ) + 2) * (β - 1)) *
            t ^ (((e : ℝ) + 1) * ((e : ℝ) + 2) * (β - 1) - 1)) t :=
        (hasDerivAt_id t).rpow_const (Or.inl ht0.ne')
      have hsplit : t ^ (((e : ℝ) + 1) * ((e : ℝ) + 2) * (β - 1))
          = t ^ (((e : ℝ) + 1) * ((e : ℝ) + 2) * (β - 1) - 1) * t := by
        have h := Real.rpow_add ht0 (((e : ℝ) + 1) * ((e : ℝ) + 2) * (β - 1) - 1) 1
        rw [Real.rpow_one] at h
        rw [← h]
        congr 1
        ring
      have hsplitmm : ∀ M : ℝ, M ^ (2 * e + 2) = M ^ (2 * e + 1) * M := fun M => by ring
      refine ((hpow.mul hP).congr_deriv ?_).hasDerivWithinAt
      simp only [Pi.mul_apply, Pi.pow_apply]
      push_cast
      rw [hsplit, hsplitmm]
      ring
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := lt_trans hx0 ht.1
      have ht1 : t ≤ 1 := le_of_lt ht.2
      have ha0 : (0:ℝ) ≤ t ^ (e + 1) := pow_nonneg ht0.le _
      have ha1 : t ^ (e + 1) ≤ 1 := pow_le_one₀ ht0.le ht1
      have hgap : ((e : ℝ) + 1) * (t ^ (e + 1) * (1 - t)) ≤ 1 - t ^ (e + 1) := by
        have h := pow_mul_one_sub_le (d := e + 1) ht0.le ht1
        push_cast at h
        exact h
      have hNN := edgeJoining_numerator_nonneg (D := (e : ℝ) + 1) (β := β)
        (a := t ^ (e + 1)) (t := t) (by linarith) hβ ha0 ha1 hgap
      have hmm0 : (0:ℝ) ≤ (1 + β * (1 - t ^ (e + 1)) + t ^ (e + 2)) / 2 := by
        have : (0:ℝ) ≤ t ^ (e + 2) := pow_nonneg ht0.le _
        nlinarith
      refine mul_nonneg (Real.rpow_nonneg ht0.le _) (mul_nonneg (pow_nonneg hmm0 _) ?_)
      have hE0 : (0:ℝ) ≤ (e : ℝ) + 1 := by linarith
      exact div_nonneg (mul_nonneg hE0 hNN) (by norm_num)
  have hcomp := hmono (Set.mem_Icc.mpr ⟨le_rfl, hx1⟩) (Set.mem_Icc.mpr ⟨hx1, le_rfl⟩) hx1
  simp only [one_pow, Real.one_rpow] at hcomp
  norm_num at hcomp
  exact hcomp

/-- The core one-variable inequality behind `lem:edge-joining-scalar`, in the variable `A`
(with `d = e + 1`): `F(A) = A^{β-1} C^{1/(d+1)} ((C+A^{(d+1)/d})/2)^{2d/(d+1)} ≤ 1` for
`C = 1 + β(1-A)` and `0 < A ≤ 1`. -/
theorem edgeJoining_core {e : ℕ} (he : 1 ≤ e) {β A : ℝ} (hβ : 3 / 2 ≤ β) (hA0 : 0 < A)
    (hA1 : A ≤ 1) :
    A ^ (β - 1) * ((1 + β * (1 - A)) ^ (1 / ((e : ℝ) + 2)) *
      ((1 + β * (1 - A) + A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1))) / 2) ^
        (2 * ((e : ℝ) + 1) / ((e : ℝ) + 2))) ≤ 1 := by
  have hE1 : (1:ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hβ0 : (0:ℝ) < β := by linarith
  have hEpos : (0:ℝ) < (e : ℝ) + 1 := by linarith
  have hEpos2 : (0:ℝ) < (e : ℝ) + 2 := by linarith
  obtain ⟨x, hxdef⟩ : ∃ x : ℝ, x = A ^ (1 / ((e : ℝ) + 1)) := ⟨_, rfl⟩
  have hx0 : 0 < x := by rw [hxdef]; exact Real.rpow_pos_of_pos hA0 _
  have hx1 : x ≤ 1 := by
    rw [hxdef]; exact Real.rpow_le_one hA0.le hA1 (by positivity)
  have hxA : x ^ (e + 1) = A := by
    rw [hxdef, ← Real.rpow_natCast (A ^ (1 / ((e : ℝ) + 1))) (e + 1), ← Real.rpow_mul hA0.le]
    rw [show (1 / ((e : ℝ) + 1)) * ((e + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp]
    exact Real.rpow_one A
  have hxA2 : x ^ (e + 2) = A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1)) := by
    rw [hxdef, ← Real.rpow_natCast (A ^ (1 / ((e : ℝ) + 1))) (e + 2), ← Real.rpow_mul hA0.le]
    congr 1
    push_cast
    field_simp
  -- nonnegativity of the two bases
  have hu0 : (0:ℝ) ≤ 1 + β * (1 - A) := by nlinarith
  have hApnn : (0:ℝ) ≤ A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1)) := Real.rpow_nonneg hA0.le _
  have hv0 : (0:ℝ) ≤ (1 + β * (1 - A) + A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1))) / 2 := by linarith
  have hT0 : 0 ≤ A ^ (β - 1) * ((1 + β * (1 - A)) ^ (1 / ((e : ℝ) + 2)) *
      ((1 + β * (1 - A) + A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1))) / 2) ^
        (2 * ((e : ℝ) + 1) / ((e : ℝ) + 2))) :=
    mul_nonneg (Real.rpow_nonneg hA0.le _)
      (mul_nonneg (Real.rpow_nonneg hu0 _) (Real.rpow_nonneg hv0 _))
  -- raising to the power `d + 1 = e + 2` turns the statement into `edgeJoining_core_aux`
  have hcomp : (A ^ (β - 1) * ((1 + β * (1 - A)) ^ (1 / ((e : ℝ) + 2)) *
      ((1 + β * (1 - A) + A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1))) / 2) ^
        (2 * ((e : ℝ) + 1) / ((e : ℝ) + 2)))) ^ (e + 2)
      = x ^ (((e : ℝ) + 1) * ((e : ℝ) + 2) * (β - 1)) *
        ((1 + β * (1 - x ^ (e + 1))) *
          ((1 + β * (1 - x ^ (e + 1)) + x ^ (e + 2)) / 2) ^ (2 * e + 2)) := by
    rw [← hxA2, ← hxA, mul_pow, mul_pow]
    congr 1
    · have s1 : (x : ℝ) ^ (e + 1 : ℕ) = x ^ (((e : ℝ) + 1)) := by
        rw [← Real.rpow_natCast x (e + 1)]; push_cast; ring_nf
      rw [s1, ← Real.rpow_mul hx0.le, ← Real.rpow_natCast (x ^ (((e : ℝ) + 1) * (β - 1))) (e + 2),
        ← Real.rpow_mul hx0.le]
      congr 1
      push_cast
      ring
    · congr 1
      · rw [← Real.rpow_natCast ((1 + β * (1 - x ^ (e + 1))) ^ (1 / ((e : ℝ) + 2))) (e + 2),
          ← Real.rpow_mul (by rw [hxA]; exact hu0)]
        rw [show (1 / ((e : ℝ) + 2)) * ((e + 2 : ℕ) : ℝ) = 1 by push_cast; field_simp]
        exact Real.rpow_one _
      · rw [← Real.rpow_natCast (((1 + β * (1 - x ^ (e + 1)) + x ^ (e + 2)) / 2) ^
            (2 * ((e : ℝ) + 1) / ((e : ℝ) + 2))) (e + 2),
          ← Real.rpow_mul (by rw [hxA, hxA2]; exact hv0),
          ← Real.rpow_natCast ((1 + β * (1 - x ^ (e + 1)) + x ^ (e + 2)) / 2) (2 * e + 2)]
        congr 1
        push_cast
        field_simp
  have hkey : (A ^ (β - 1) * ((1 + β * (1 - A)) ^ (1 / ((e : ℝ) + 2)) *
      ((1 + β * (1 - A) + A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1))) / 2) ^
        (2 * ((e : ℝ) + 1) / ((e : ℝ) + 2)))) ^ (e + 2) ≤ 1 := by
    rw [hcomp]
    exact edgeJoining_core_aux he hβ hx0 hx1
  exact (pow_le_one_iff_of_nonneg hT0 (by omega)).mp hkey

/-- **`lem:edge-joining-scalar` (Lemma B.5).**  Let `d ≥ 2`, `b ≥ 1`, `L ≥ 3b` and let
`A, C ≥ 0` satisfy `C ≥ A^{(d+1)/d}` and `LA + 2bC ≤ L + 2b`.  Then
`A^{L/2-b} [C^{1/(d+1)} ((C+A^{(d+1)/d})/2)^{2d/(d+1)}]^b ≤ 1`. -/
theorem edgeJoining_scalar {d : ℕ} (hd : 2 ≤ d) {b L A C : ℝ} (hb : 1 ≤ b) (hL : 3 * b ≤ L)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hCA : A ^ (((d : ℝ) + 1) / (d : ℝ)) ≤ C)
    (hcon : L * A + 2 * b * C ≤ L + 2 * b) :
    A ^ (L / 2 - b) *
      (C ^ (1 / ((d : ℝ) + 1)) *
        ((C + A ^ (((d : ℝ) + 1) / (d : ℝ))) / 2) ^ (2 * (d : ℝ) / ((d : ℝ) + 1))) ^ b ≤ 1 := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have he : 1 ≤ e := by omega
  rw [show ((e + 1 : ℕ) : ℝ) = (e : ℝ) + 1 from by push_cast; ring] at hCA ⊢
  rw [show (e : ℝ) + 1 + 1 = (e : ℝ) + 2 from by ring] at hCA ⊢
  have hE1 : (1:ℝ) ≤ (e : ℝ) := by exact_mod_cast he
  have hb0 : (0:ℝ) < b := lt_of_lt_of_le one_pos hb
  have hL0 : (0:ℝ) < L := by linarith
  have hexp : 0 < L / 2 - b := by linarith
  have hβ : 3 / 2 ≤ L / (2 * b) := by rw [le_div_iff₀ (by linarith)]; linarith
  have hppos : (0:ℝ) < ((e : ℝ) + 2) / ((e : ℝ) + 1) := by positivity
  have hA1 : A ≤ 1 := by
    by_contra hgt
    rw [not_le] at hgt
    have h1 : (1:ℝ) < A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1)) := by
      have h := Real.rpow_lt_rpow zero_le_one hgt hppos
      rwa [Real.one_rpow] at h
    nlinarith
  rcases eq_or_lt_of_le hA with hA0 | hA0
  · rw [← hA0, Real.zero_rpow hexp.ne', zero_mul]
    norm_num
  · have hApnn : (0:ℝ) ≤ A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1)) := Real.rpow_nonneg hA0.le _
    have hbb : (2 * b) * (L / (2 * b)) = L := by field_simp
    have hC0 : C ≤ 1 + L / (2 * b) * (1 - A) := by
      have h : (2 * b) * C ≤ (2 * b) * (1 + L / (2 * b) * (1 - A)) := by
        have hrw : (2 * b) * (1 + L / (2 * b) * (1 - A))
            = 2 * b + ((2 * b) * (L / (2 * b))) * (1 - A) := by ring
        rw [hrw, hbb]; linarith
      exact le_of_mul_le_mul_left h (by linarith)
    have hC0nn : (0:ℝ) ≤ 1 + L / (2 * b) * (1 - A) := by
      have : (0:ℝ) ≤ L / (2 * b) * (1 - A) := mul_nonneg (by positivity) (by linarith)
      linarith
    -- replace `C` by its largest admissible value
    have hstep1 : C ^ (1 / ((e : ℝ) + 2)) ≤ (1 + L / (2 * b) * (1 - A)) ^ (1 / ((e : ℝ) + 2)) :=
      Real.rpow_le_rpow hC hC0 (by positivity)
    have hstep2 : ((C + A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1))) / 2) ^
          (2 * ((e : ℝ) + 1) / ((e : ℝ) + 2))
        ≤ ((1 + L / (2 * b) * (1 - A) + A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1))) / 2) ^
          (2 * ((e : ℝ) + 1) / ((e : ℝ) + 2)) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have hstep : C ^ (1 / ((e : ℝ) + 2)) *
          ((C + A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1))) / 2) ^
            (2 * ((e : ℝ) + 1) / ((e : ℝ) + 2))
        ≤ (1 + L / (2 * b) * (1 - A)) ^ (1 / ((e : ℝ) + 2)) *
          ((1 + L / (2 * b) * (1 - A) + A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1))) / 2) ^
            (2 * ((e : ℝ) + 1) / ((e : ℝ) + 2)) :=
      mul_le_mul hstep1 hstep2 (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg hC0nn _)
    have hinner0 : (0:ℝ) ≤ C ^ (1 / ((e : ℝ) + 2)) *
        ((C + A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1))) / 2) ^
          (2 * ((e : ℝ) + 1) / ((e : ℝ) + 2)) :=
      mul_nonneg (Real.rpow_nonneg hC _) (Real.rpow_nonneg (by linarith) _)
    have hstepb := Real.rpow_le_rpow hinner0 hstep hb0.le
    refine le_trans (mul_le_mul_of_nonneg_left hstepb (Real.rpow_nonneg hA0.le _)) ?_
    have hinner0' : (0:ℝ) ≤ (1 + L / (2 * b) * (1 - A)) ^ (1 / ((e : ℝ) + 2)) *
        ((1 + L / (2 * b) * (1 - A) + A ^ (((e : ℝ) + 2) / ((e : ℝ) + 1))) / 2) ^
          (2 * ((e : ℝ) + 1) / ((e : ℝ) + 2)) :=
      mul_nonneg (Real.rpow_nonneg hC0nn _) (Real.rpow_nonneg (by linarith) _)
    have hL2 : L / 2 - b = (L / (2 * b) - 1) * b := by field_simp
    rw [hL2, Real.rpow_mul hA0.le, ← Real.mul_rpow (Real.rpow_nonneg hA0.le _) hinner0']
    exact Real.rpow_le_one (mul_nonneg (Real.rpow_nonneg hA0.le _) hinner0')
      (edgeJoining_core he hβ hA0 hA1) hb0.le
