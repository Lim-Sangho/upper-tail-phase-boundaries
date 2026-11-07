import UpperTailPhaseBoundaries.Families.Support.GridTransfer
import UpperTailPhaseBoundaries.Families.Support.GridScalar

/-!
# `thm:grids`: the analytic core of `eq:grid-degree-moment`

This file proves `UpperTailPhaseBoundaries.Families.grid_tDensity_le_one_aux`, the statement of
`UpperTailPhaseBoundaries.Families.grid_tDensity_le_one` in `UpperTailPhaseBoundaries/Families/Main.lean`:
for `n, k ≥ 3`, a nonnegative kernel `U` with
`4 M_2(U) + 2(n+k-4) M_3(U) + (n-2)(k-2) M_4(U) ≤ nk` satisfies `t(P_n □ P_k, U) ≤ 1`.

The proof is the one of `sec:families`, with `A = M_2(U)`, `B = M_3(U)`, `C = M_4(U)`,
`S = ∫ d_{U,2}^{3/2}` and `R = ∫ d_{U,3}^{4/3}`:

* `P_n □ P_k` is the ladder `P_n □ F` with `F = P_k`, so `t(P_n □ P_k, U) = ⟨φ, T_k^{n-1} φ⟩`
  (`ladder_tDensity_eq_ladderPow`) and `ladderPow_le_hs` gives
  `t(P_n □ P_k, U) ≤ ‖T_k‖_HS^{n-3} t(P_3 □ P_k, U)` (`lem:grid-transfer`);
* `t(P_3 □ P_k, U) = t(P_k □ P_3, U)` (`grid_tDensity_boxProd_comm`), and the same argument
  with `F = P_3` gives `t(P_k □ P_3, U) ≤ ‖T_3‖_HS^{k-3} t(P_3 □ P_3, U)`;
* `t(P_3 □ P_3, U) ≤ S^{8/3} R` (`grid_corner_le`, `lem:grid-corner`) and
  `‖T_k‖_HS² ≤ M_4^{k-3} M_3^{4/3} M_4^{1/2} R` (`grid_hs_sq_le`);
* `lem:marginal` bounds `S` and `R` (`eq:grid-marginals`), `lem:moment-log-convexity` gives
  `A^{3/2} ≤ B`, `B^{4/3} ≤ C`, `B² ≤ AC`, and `grid_scalar` (`lem:grid-scalar`) shows that
  the resulting bound `eq:grid-moment-bound` is at most one.
-/

namespace UpperTailPhaseBoundaries.Families

open MeasureTheory SimpleGraph

attribute [-instance] SimpleGraph.boxProdFintypeNeighborSet

/-- **`eq:grid-degree-moment`**: a nonnegative kernel with
`4 M_2(U) + 2(n+k-4) M_3(U) + (n-2)(k-2) M_4(U) ≤ nk` satisfies `t(P_n □ P_k, U) ≤ 1`.  This is
the analytic core of `thm:grids`, and it is the statement of
`UpperTailPhaseBoundaries.Families.grid_tDensity_le_one`. -/
theorem grid_tDensity_le_one_aux {n k : ℕ} (hn : 3 ≤ n) (hk : 3 ≤ k)
    [DecidableRel (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k).Adj]
    (U : Kernel) (hU : ∀ x y, 0 ≤ U.toFun x y)
    (hmom : 4 * U.moment 2 + 2 * ((n : ℝ) + (k : ℝ) - 4) * U.moment 3
      + ((n : ℝ) - 2) * ((k : ℝ) - 2) * U.moment 4 ≤ (n : ℝ) * (k : ℝ)) :
    U.tDensity (SimpleGraph.pathGraph n □ SimpleGraph.pathGraph k) ≤ 1 := by
  classical
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 2 + 1 := ⟨n - 3, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 + 1 := ⟨k - 3, by omega⟩
  have hA0 : 0 ≤ U.moment 2 := U.moment_nonneg hU 2
  have hB0 : 0 ≤ U.moment 3 := U.moment_nonneg hU 3
  have hC0 : 0 ≤ U.moment 4 := U.moment_nonneg hU 4
  have hd2 : ∀ x, 0 ≤ U.degreeMoment 2 x := kernel_degreeMoment_nonneg U hU 2
  have hd3 : ∀ x, 0 ≤ U.degreeMoment 3 x := kernel_degreeMoment_nonneg U hU 3
  obtain ⟨S, hS⟩ : ∃ S, S = ∫ x, U.degreeMoment 2 x ^ (3/2:ℝ) ∂unitμ := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = ∫ x, U.degreeMoment 3 x ^ (4/3:ℝ) ∂unitμ := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := by rw [hS]; exact integral_nonneg fun x => Real.rpow_nonneg (hd2 x) _
  have hR0 : 0 ≤ R := by rw [hR]; exact integral_nonneg fun x => Real.rpow_nonneg (hd3 x) _
  -- the transfer operators of widths `k` and `3`
  have hKk := ladderKernel_ker U hU (pathGraph (j + 2 + 1))
  have hPk := ladderPhi_bdd U hU (pathGraph (j + 2 + 1))
  have hK3 := ladderKernel_ker U hU (pathGraph 3)
  have hP3 := ladderPhi_bdd U hU (pathGraph 3)
  -- `t(P_n □ P_k) ≤ ‖T_k‖_HS^i t(P_3 □ P_k)`
  have e1 := ladder_tDensity_eq_ladderPow U hU (pathGraph (j + 2 + 1)) (i + 2)
  have t1 := ladderPow_le_hs (μ := Measure.pi fun _ : Fin (j + 2 + 1) => unitμ) hKk
    (ladderKernel_symm U _) hPk i
  have e2 : ladderPow (ladderKernel U (pathGraph (j + 2 + 1)))
      (Measure.pi fun _ : Fin (j + 2 + 1) => unitμ) (ladderPhi U (pathGraph (j + 2 + 1)))
      (ladderPhi U (pathGraph (j + 2 + 1))) 2
        = U.tDensity (pathGraph 3 □ pathGraph (j + 2 + 1)) :=
    (ladder_tDensity_eq_ladderPow U hU (pathGraph (j + 2 + 1)) 2).symm
  -- `t(P_3 □ P_k) = t(P_k □ P_3) ≤ ‖T_3‖_HS^j t(P_3 □ P_3)`
  have e3 := grid_tDensity_boxProd_comm (pathGraph 3) (pathGraph (j + 2 + 1)) U
  have e4 := ladder_tDensity_eq_ladderPow U hU (pathGraph 3) (j + 2)
  have t2 := ladderPow_le_hs (μ := Measure.pi fun _ : Fin 3 => unitμ) hK3
    (ladderKernel_symm U _) hP3 j
  have t3 := grid_corner_le U hU
  rw [← hS, ← hR] at t3
  -- the Hilbert–Schmidt bounds
  have hsk := grid_hs_sq_le U hU j
  rw [← hR] at hsk
  have hs3 : ladderHS (ladderKernel U (pathGraph 3)) (Measure.pi fun _ : Fin 3 => unitμ) ^ 2
      ≤ U.moment 3 ^ (4/3:ℝ) * U.moment 4 ^ (1/2:ℝ) * R := by
    have e : ladderHS (ladderKernel U (pathGraph 3)) (Measure.pi fun _ : Fin 3 => unitμ) ^ 2
        = ladderPow (gridKP U) gμ (gridPhiP U) (gridPhiP U) 2 := grid_hs_eq_pairPow U hU 2
    rw [e, hR]
    exact grid_pair_pow_two_le U hU
  obtain ⟨X, hX⟩ : ∃ X, X = U.moment 3 ^ (4/3:ℝ) * U.moment 4 ^ (1/2:ℝ) * R := ⟨_, rfl⟩
  rw [← hX] at hs3 hsk
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hHSk : ladderHS (ladderKernel U (pathGraph (j + 2 + 1)))
      (Measure.pi fun _ : Fin (j + 2 + 1) => unitμ) ≤ Real.sqrt (U.moment 4 ^ j * X) :=
    (Real.le_sqrt (ladderHS_nonneg _ _) (by positivity)).mpr hsk
  have hHS3 : ladderHS (ladderKernel U (pathGraph 3)) (Measure.pi fun _ : Fin 3 => unitμ)
      ≤ Real.sqrt X := (Real.le_sqrt (ladderHS_nonneg _ _) hX0).mpr hs3
  -- `eq:grid-moment-bound` before `eq:grid-marginals`
  have hchain : U.tDensity (pathGraph (i + 2 + 1) □ pathGraph (j + 2 + 1))
      ≤ Real.sqrt (U.moment 4 ^ j * X) ^ i * (Real.sqrt X ^ j * (S ^ (8/3:ℝ) * R)) := by
    rw [e1]
    refine t1.trans ?_
    rw [e2, e3, e4]
    have hP2 := ladderPow_nonneg (μ := Measure.pi fun _ : Fin 3 => unitμ) hK3 hP3 hP3 2
    have hstep : ladderPow (ladderKernel U (pathGraph 3)) (Measure.pi fun _ : Fin 3 => unitμ)
        (ladderPhi U (pathGraph 3)) (ladderPhi U (pathGraph 3)) (j + 2)
          ≤ Real.sqrt X ^ j * (S ^ (8/3:ℝ) * R) :=
      t2.trans (mul_le_mul (pow_le_pow_left₀ (ladderHS_nonneg _ _) hHS3 j) t3 hP2
        (by positivity))
    exact mul_le_mul (pow_le_pow_left₀ (ladderHS_nonneg _ _) hHSk i) hstep
      (ladderPow_nonneg hK3 hP3 hP3 _) (by positivity)
  refine hchain.trans ?_
  -- `eq:grid-marginals`
  have hSle : S ≤ (U.moment 3 + U.moment 2 ^ (3/2:ℝ)) / 2 := by
    have h := integral_degreeMoment_rpow_le U hU (r := 2) (q := 3/2) (by norm_num) (by norm_num)
      (by norm_num)
    rw [show (2:ℝ) * (3/2) = 3 by norm_num] at h
    rw [hS]; exact h
  have hRle : R ≤ (U.moment 4 + U.moment 3 ^ (4/3:ℝ)) / 2 := by
    have h := integral_degreeMoment_rpow_le U hU (r := 3) (q := 4/3) (by norm_num) (by norm_num)
      (by norm_num)
    rw [show (3:ℝ) * (4/3) = 4 by norm_num] at h
    rw [hR]; exact h
  -- `lem:moment-log-convexity`
  have hAB : U.moment 2 ^ (3/2:ℝ) ≤ U.moment 3 := by
    have h := moment_rpow_mono U hU (b := 2) (c := 3) (by norm_num) (by norm_num)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hA0 _) h (by norm_num : (0:ℝ) ≤ 3)
    rw [← Real.rpow_mul hA0, ← Real.rpow_mul hB0] at h2
    norm_num at h2
    exact h2
  have hBC : U.moment 3 ^ (4/3:ℝ) ≤ U.moment 4 := by
    have h := moment_rpow_mono U hU (b := 3) (c := 4) (by norm_num) (by norm_num)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hB0 _) h (by norm_num : (0:ℝ) ≤ 4)
    rw [← Real.rpow_mul hB0, ← Real.rpow_mul hC0] at h2
    norm_num at h2
    exact h2
  have hABC : U.moment 3 ^ 2 ≤ U.moment 2 * U.moment 4 := by
    have h := moment_log_convexity U hU (a := 2) (b := 3) (c := 4) (by norm_num) (by norm_num)
      (by norm_num)
    norm_num at h
    have h2 := pow_le_pow_left₀ hB0 h 2
    have e : (U.moment 2 ^ (1/2:ℝ) * U.moment 4 ^ (1/2:ℝ)) ^ 2 = U.moment 2 * U.moment 4 := by
      rw [mul_pow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, Real.sq_sqrt hA0, Real.sq_sqrt hC0]
    rwa [e] at h2
  -- `lem:grid-scalar`
  have hcon : 4 * U.moment 2 + 2 * ((i:ℝ) + j + 2) * U.moment 3
      + ((i:ℝ) + 1) * ((j:ℝ) + 1) * U.moment 4 ≤ ((i:ℝ) + 3) * ((j:ℝ) + 3) := by
    push_cast at hmom
    linarith
  have hscalar := grid_scalar (i := i) (j := j) hA0 hB0 hAB hBC hABC hcon
  refine le_trans ?_ hscalar
  -- monotonicity in `S` and `R`
  have hR' : 0 ≤ (U.moment 4 + U.moment 3 ^ (4/3:ℝ)) / 2 := hR0.trans hRle
  have hXle : X ≤ U.moment 3 ^ (4/3:ℝ) * U.moment 4 ^ (1/2:ℝ) *
      ((U.moment 4 + U.moment 3 ^ (4/3:ℝ)) / 2) := by
    rw [hX]; exact mul_le_mul_of_nonneg_left hRle (by positivity)
  have hS83 : S ^ (8/3:ℝ) ≤ ((U.moment 3 + U.moment 2 ^ (3/2:ℝ)) / 2) ^ (8/3:ℝ) :=
    Real.rpow_le_rpow hS0 hSle (by norm_num)
  refine mul_le_mul ?_ (mul_le_mul ?_ (mul_le_mul hS83 hRle hR0 (by positivity)) (by positivity)
    (by positivity)) (by positivity) (by positivity)
  · exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hXle (by positivity))) i
  · exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hXle) j

end UpperTailPhaseBoundaries.Families
