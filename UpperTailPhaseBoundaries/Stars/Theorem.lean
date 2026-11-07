import UpperTailPhaseBoundaries.Stars.Main
import UpperTailPhaseBoundaries.Stars.Support.LargeStar

/-!
# The theorem on stars (`thm:stars`)

Assembles `thm:stars` from the results of `sec:stars`: the closed form of the local boundary
(`star_local`), the failure of the degree-moment inequality (`stars_fail_degree_moment`), the
equality of the two boundaries for `k ∈ {2,3,4}` (`Stars.star_two_strict`, `star_strict`), and the
gap for `k ≥ 15` near `r_k` (`Stars.stars_large`, `lem:large-star-expansion`).  It lives in its own
file because part (d) needs `Stars/Support/LargeStar.lean`, which itself imports `Stars/Main.lean`.
-/

namespace UpperTailPhaseBoundaries

open MeasureTheory
open scoped ENNReal

/-- **`thm:stars`.**  Let `k ≥ 2` and `H = K_{1,k}`.
(a) The local boundary is given by `eq:star-kstar` (`star_local`).
(b) `K_{1,k}` does not satisfy the degree-moment inequality.
(c) If `k ∈ {2,3,4}`, then `κ_H(r) = κ*_H(r)` for every `r ∈ (0,1)` and `W ≡ r` is the unique
minimizer at `p = p_H(r)`.
(d) If `k ≥ 15`, there is `η_k > 0` such that `κ_H(r) < κ*_H(r)` for every
`r ∈ (r_k - η_k, r_k)`, and for each such `r` there is a minimizer `W` at `p = p_H(r)` with
`e(W) < r`, in addition to `W ≡ r`. -/
theorem stars {k : ℕ} (hk : 2 ≤ k) [DecidableRel (starGraph k).Adj] :
    (∀ r : ℝ, 0 < r → r < 1 → kappaStar (starGraph k) r = 2 * k * r ^ (k - 1) * starLambda k r) ∧
      ¬ DegreeMomentInequality (starGraph k) ∧
      (k ≤ 4 → ∀ r : ℝ, 0 < r → r < 1 →
        kappaH (starGraph k) r = ENNReal.ofReal (kappaStar (starGraph k) r) ∧
        ∀ W : Graphon, IsMinimizer (starGraph k) (pH (starGraph k) r) r W → W.IsConst r) ∧
      (15 ≤ k → ∃ η : ℝ, 0 < η ∧ ∀ r ∈ Set.Ioo (rk k - η) (rk k),
        kappaH (starGraph k) r < ENNReal.ofReal (kappaStar (starGraph k) r) ∧
        ∃ W : Graphon, IsMinimizer (starGraph k) (pH (starGraph k) r) r W ∧
          W.edgeDensity < r) := by
  have hΔ : 2 ≤ (starGraph k).maxDegree := Stars.two_le_maxDegree hk
  have hm : 1 ≤ (starGraph k).edgeFinset.card := by rw [Stars.card_edgeFinset_star]; omega
  refine ⟨fun r hr0 hr1 => (star_local hk hr0 hr1).1, stars_fail_degree_moment hk, ?_, ?_⟩
  · -- (c) `k ∈ {2,3,4}`
    intro hk4 r hr0 hr1
    have hstrict : StrictTarget (starGraph k) r := by
      have hcases : k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hcases with rfl | rfl | rfl
      · exact Stars.star_two_strict hr0 hr1
      · exact star_strict (Or.inl rfl) hr0 hr1
      · exact star_strict (Or.inr rfl) hr0 hr1
    have hκ0 : 0 < kappaStar (starGraph k) r := (kappaStar_pos _ hΔ hr0 hr1).2.1
    have hge : ENNReal.ofReal (kappaStar (starGraph k) r) ≤ kappaH (starGraph k) r := by
      unfold kappaH
      refine le_iInf₂ fun W hW => ENNReal.ofReal_le_ofReal ?_
      obtain ⟨hWf, hWe⟩ := hW
      rw [le_div_iff₀ (by linarith)]
      exact (hstrict W hWf hWe).le
    have hle := (local_boundary (starGraph k) hΔ hr0 hr1).2.1
    have hkeq : kappaH (starGraph k) r = ENNReal.ofReal (kappaStar (starGraph k) r) :=
      le_antisymm hle hge
    refine ⟨hkeq, ?_⟩
    intro W hWmin
    by_contra hWc
    have hpH_lt : pH (starGraph k) r < r := ((kappa_positive _ hm hr0 hr1).2 hΔ).2
    have hpH_pos : 0 < pH (starGraph k) r := by
      unfold pH
      rw [if_neg (by rw [hkeq]; exact ENNReal.ofReal_ne_top)]
      exact (sigmoid_mem_Ioo _).1
    obtain ⟨-, hc⟩ := (phase_characterization (starGraph k) hm hpH_pos hpH_lt hr1).2.2 rfl
    obtain ⟨he, hratio⟩ := hc W hWmin hWc
    have hre : 0 < r - W.edgeDensity := by linarith
    have hratio' : W.Ip r / (r - W.edgeDensity) = kappaStar (starGraph k) r := by
      rw [hkeq] at hratio
      exact (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (Ip_nonneg W hr0 hr1) hre.le)
        hκ0.le).mp hratio
    have hIp : W.Ip r = kappaStar (starGraph k) r * (r - W.edgeDensity) := by
      rw [← hratio', div_mul_cancel₀ _ hre.ne']
    exact absurd hIp (hstrict W hWmin.1 he).ne'
  · -- (d) `k ≥ 15`: the expansion `lem:large-star-expansion` of `app:large-stars`
    exact fun h15 => Stars.stars_large h15

end UpperTailPhaseBoundaries
