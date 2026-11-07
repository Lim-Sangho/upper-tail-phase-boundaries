import UpperTailPhaseBoundaries.Preliminaries.Kernel

/-!
# The log-odds scale

`logOdds z = log(z/(1-z))` is an increasing bijection from `(0,1)` onto `ℝ`, with inverse the
logistic function `sigmoid t = 1/(1+e^{-t})`.  The derivative of `J_p` is
`J_p'(z) = ℓ(z) - ℓ(p)`.
-/

namespace UpperTailPhaseBoundaries

open Real

/-- The log-odds `ℓ(z) = log(z/(1-z))`. -/
noncomputable def logOdds (z : ℝ) : ℝ := Real.log (z / (1 - z))

/-- The logistic function, the inverse of `ℓ`. -/
noncomputable def sigmoid (t : ℝ) : ℝ := 1 / (1 + Real.exp (-t))

theorem sigmoid_mem_Ioo (t : ℝ) : sigmoid t ∈ Set.Ioo (0:ℝ) 1 := by
  have h := Real.exp_pos (-t)
  refine ⟨by unfold sigmoid; positivity, ?_⟩
  unfold sigmoid
  rw [div_lt_one (by positivity)]
  linarith

theorem logOdds_sigmoid (t : ℝ) : logOdds (sigmoid t) = t := by
  have h := Real.exp_pos (-t)
  have hne : (1 + Real.exp (-t)) ≠ 0 := by positivity
  have h1 : 1 - sigmoid t = Real.exp (-t) / (1 + Real.exp (-t)) := by
    unfold sigmoid; field_simp; ring
  unfold logOdds
  rw [h1, sigmoid, div_div_div_cancel_right₀ hne, one_div, Real.log_inv, Real.log_exp, neg_neg]

theorem sigmoid_logOdds {z : ℝ} (hz0 : 0 < z) (hz1 : z < 1) : sigmoid (logOdds z) = z := by
  have h1 : 0 < 1 - z := by linarith
  unfold sigmoid logOdds
  rw [← Real.log_inv, Real.exp_log (by positivity), inv_div]
  field_simp
  ring

theorem strictMonoOn_logOdds : StrictMonoOn logOdds (Set.Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  unfold logOdds
  have ha1 : 0 < 1 - a := by linarith [ha.2]
  have hb1 : 0 < 1 - b := by linarith [hb.2]
  apply Real.log_lt_log (div_pos ha.1 ha1)
  rw [div_lt_div_iff₀ ha1 hb1]
  nlinarith [ha.1, hb.1]

theorem strictMono_sigmoid : StrictMono sigmoid := by
  intro a b hab
  unfold sigmoid
  apply one_div_lt_one_div_of_lt (by positivity)
  have := Real.exp_lt_exp.mpr (neg_lt_neg hab)
  linarith

end UpperTailPhaseBoundaries
