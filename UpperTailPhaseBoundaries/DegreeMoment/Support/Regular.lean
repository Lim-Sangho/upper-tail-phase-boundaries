import UpperTailPhaseBoundaries.DegreeMoment.Support.DegreePolynomial

/-!
# Regular graphs (`sec:regular-graphs`)

* `maxDegree_of_regular`, `minDegree_of_regular` — `Δ(H) = δ(H) = d`;
* `DHr_of_regular` — `D_{H,r}(u) = (2/d) r^{1-d} C_d(u,r)`;
* `Jp'_eq_logOdds_sub` — `J_p'(r) = ℓ(r) - ℓ(p)`;
* `exists_supporting_line_iff` — the supporting-line condition for `x ↦ J_p(x^{1/d})` at
  `x = r^d`, rewritten in the variable `u = x^{1/d}`.
-/

namespace UpperTailPhaseBoundaries

open Set

variable {V : Type*} [Fintype V]

/-- `Δ(H) = d` for a `d`-regular graph with a vertex. -/
theorem maxDegree_of_regular (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty V] {d : ℕ}
    (hreg : ∀ v, H.degree v = d) : H.maxDegree = d := by
  obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
  rw [hv, hreg]

/-- `δ(H) = d` for a `d`-regular graph with a vertex. -/
theorem minDegree_of_regular (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty V] {d : ℕ}
    (hreg : ∀ v, H.degree v = d) : H.minDegree = d := by
  obtain ⟨v, hv⟩ := H.exists_minimal_degree_vertex
  rw [hv, hreg]

/-- **`D_{H,r}(u) = (2/d) r^{1-d} C_d(u,r)`** for a `d`-regular graph with `d ≥ 1`. -/
theorem DHr_of_regular [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj] [Nonempty V]
    {d : ℕ} (hd : 1 ≤ d) (hreg : ∀ v, H.degree v = d) (r u : ℝ) :
    DHr H r u = 2 / d * r ^ (1 - (d : ℤ)) * tangentRemainder d u r := by
  have hhand : (Fintype.card V : ℝ) * d = 2 * H.edgeFinset.card := by
    exact_mod_cast regular_handshake H hreg
  have hN : (0:ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hm : (0:ℝ) < H.edgeFinset.card := by nlinarith
  unfold DHr
  simp only [hreg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp
  linear_combination (r ^ (1 - (d : ℤ)) * tangentRemainder d u r) * hhand

/-- **`J_p'(r) = ℓ(r) - ℓ(p)`** for `p, r ∈ (0,1)`. -/
theorem Jp'_eq_logOdds_sub {p r : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hr0 : 0 < r) (hr1 : r < 1) :
    Jp' p r = logOdds r - logOdds p := by
  have h1p : 0 < 1 - p := by linarith
  have h1r : 0 < 1 - r := by linarith
  unfold Jp' logOdds
  rw [← Real.log_div (by positivity) (by positivity)]
  congr 1
  field_simp

/-- The supporting-line condition for `x ↦ J_p(x^{1/d})` on `[0,1]`, rewritten in the variable
`u = x^{1/d} ∈ [0,1]`. -/
theorem exists_supporting_line_iff {d : ℕ} (hd : 1 ≤ d) {p r : ℝ} :
    (∃ a : ℝ, ∀ x ∈ Icc (0:ℝ) 1, Jp p r + a * (x - r ^ d) ≤ Jp p (x ^ (1 / (d : ℝ)))) ↔
      ∃ a : ℝ, ∀ u ∈ Icc (0:ℝ) 1, Jp p r + a * (u ^ d - r ^ d) ≤ Jp p u := by
  have hd0 : d ≠ 0 := by omega
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a, fun u hu => ?_⟩
    have h := ha (u ^ d) ⟨pow_nonneg hu.1 d, pow_le_one₀ hu.1 hu.2⟩
    rwa [one_div, Real.pow_rpow_inv_natCast hu.1 hd0] at h
  · rintro ⟨a, ha⟩
    refine ⟨a, fun x hx => ?_⟩
    have hmem : x ^ (1 / (d : ℝ)) ∈ Icc (0:ℝ) 1 :=
      ⟨Real.rpow_nonneg hx.1 _, Real.rpow_le_one hx.1 hx.2 (by positivity)⟩
    have h := ha _ hmem
    rwa [one_div, Real.rpow_inv_natCast_pow hx.1 hd0, ← one_div] at h

end UpperTailPhaseBoundaries
