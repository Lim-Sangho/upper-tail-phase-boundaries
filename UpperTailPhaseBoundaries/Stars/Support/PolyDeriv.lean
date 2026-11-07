import Mathlib

/-!
# Derivatives of explicit polynomials

The one-variable analysis behind `prop:star-strict` manipulates a handful of explicit rational
functions.  This file provides a single lemma differentiating a polynomial of degree at most
twelve written out in the monomial basis; the concrete polynomials are matched to it with `ring`.
-/

namespace UpperTailPhaseBoundaries.Stars

/-- The derivative of a polynomial of degree at most twelve, in the monomial basis. -/
theorem hasDerivAt_poly12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : ℝ) :
    HasDerivAt (fun y : ℝ => c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4 + c5 * y ^ 5
        + c6 * y ^ 6 + c7 * y ^ 7 + c8 * y ^ 8 + c9 * y ^ 9 + c10 * y ^ 10 + c11 * y ^ 11
        + c12 * y ^ 12)
      (c1 + 2 * c2 * x + 3 * c3 * x ^ 2 + 4 * c4 * x ^ 3 + 5 * c5 * x ^ 4 + 6 * c6 * x ^ 5
        + 7 * c7 * x ^ 6 + 8 * c8 * x ^ 7 + 9 * c9 * x ^ 8 + 10 * c10 * x ^ 9
        + 11 * c11 * x ^ 10 + 12 * c12 * x ^ 11) x := by
  have h : ∀ (m : ℕ) (c : ℝ),
      HasDerivAt (fun y : ℝ => c * y ^ (m + 1)) (c * (((m : ℝ) + 1) * x ^ m)) x := by
    intro m c
    simpa using (hasDerivAt_pow (m + 1) x).const_mul c
  have heq : (fun y : ℝ => c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4 + c5 * y ^ 5
        + c6 * y ^ 6 + c7 * y ^ 7 + c8 * y ^ 8 + c9 * y ^ 9 + c10 * y ^ 10 + c11 * y ^ 11
        + c12 * y ^ 12)
      = fun y : ℝ => c0 + c1 * y ^ (0 + 1) + c2 * y ^ (1 + 1) + c3 * y ^ (2 + 1)
        + c4 * y ^ (3 + 1) + c5 * y ^ (4 + 1) + c6 * y ^ (5 + 1) + c7 * y ^ (6 + 1)
        + c8 * y ^ (7 + 1) + c9 * y ^ (8 + 1) + c10 * y ^ (9 + 1) + c11 * y ^ (10 + 1)
        + c12 * y ^ (11 + 1) := by
    funext y; norm_num
  rw [heq]
  have H : HasDerivAt (fun y : ℝ => c0 + c1 * y ^ (0 + 1) + c2 * y ^ (1 + 1) + c3 * y ^ (2 + 1)
        + c4 * y ^ (3 + 1) + c5 * y ^ (4 + 1) + c6 * y ^ (5 + 1) + c7 * y ^ (6 + 1)
        + c8 * y ^ (7 + 1) + c9 * y ^ (8 + 1) + c10 * y ^ (9 + 1) + c11 * y ^ (10 + 1)
        + c12 * y ^ (11 + 1))
      (0 + c1 * ((((0 : ℕ) : ℝ) + 1) * x ^ 0) + c2 * ((((1 : ℕ) : ℝ) + 1) * x ^ 1)
        + c3 * ((((2 : ℕ) : ℝ) + 1) * x ^ 2) + c4 * ((((3 : ℕ) : ℝ) + 1) * x ^ 3)
        + c5 * ((((4 : ℕ) : ℝ) + 1) * x ^ 4) + c6 * ((((5 : ℕ) : ℝ) + 1) * x ^ 5)
        + c7 * ((((6 : ℕ) : ℝ) + 1) * x ^ 6) + c8 * ((((7 : ℕ) : ℝ) + 1) * x ^ 7)
        + c9 * ((((8 : ℕ) : ℝ) + 1) * x ^ 8) + c10 * ((((9 : ℕ) : ℝ) + 1) * x ^ 9)
        + c11 * ((((10 : ℕ) : ℝ) + 1) * x ^ 10)
        + c12 * ((((11 : ℕ) : ℝ) + 1) * x ^ 11)) x :=
    ((((((((((((hasDerivAt_const x c0).add (h 0 c1)).add (h 1 c2)).add (h 2 c3)).add
      (h 3 c4)).add (h 4 c5)).add (h 5 c6)).add (h 6 c7)).add (h 7 c8)).add (h 8 c9)).add
      (h 9 c10)).add (h 10 c11)).add (h 11 c12)
  exact H.congr_deriv (by push_cast; ring)

/-- Convenience form of `hasDerivAt_poly12`: to differentiate a concrete polynomial `f`, match
its coefficients with `ring` and simplify the derivative with `ring`. -/
theorem hasDerivAt_poly12' {f : ℝ → ℝ} {d : ℝ}
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x : ℝ)
    (hf : ∀ y : ℝ, f y = c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4 + c5 * y ^ 5
        + c6 * y ^ 6 + c7 * y ^ 7 + c8 * y ^ 8 + c9 * y ^ 9 + c10 * y ^ 10 + c11 * y ^ 11
        + c12 * y ^ 12)
    (hd : d = c1 + 2 * c2 * x + 3 * c3 * x ^ 2 + 4 * c4 * x ^ 3 + 5 * c5 * x ^ 4 + 6 * c6 * x ^ 5
        + 7 * c7 * x ^ 6 + 8 * c8 * x ^ 7 + 9 * c9 * x ^ 8 + 10 * c10 * x ^ 9
        + 11 * c11 * x ^ 10 + 12 * c12 * x ^ 11) :
    HasDerivAt f d x := by
  have heq : f = fun y : ℝ => c0 + c1 * y + c2 * y ^ 2 + c3 * y ^ 3 + c4 * y ^ 4 + c5 * y ^ 5
      + c6 * y ^ 6 + c7 * y ^ 7 + c8 * y ^ 8 + c9 * y ^ 9 + c10 * y ^ 10 + c11 * y ^ 11
      + c12 * y ^ 12 := funext hf
  rw [heq, hd]
  exact hasDerivAt_poly12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 x

end UpperTailPhaseBoundaries.Stars
