import UpperTailPhaseBoundaries.LocalBoundary.Defs

/-!
# Scalar estimates for the local boundary

* `tangentRemainder_succ` — the recurrence `C_{d+1}(u,r) = u C_d(u,r) + d r^{d-1}(u-r)²`;
* `tangentRemainder_nonneg`, `tangentRemainder_le`, `tangentRemainder_pos` — `0 ≤ C_d ≤ d²(u-r)²`
  on `[0,1]`, with strict positivity for `d ≥ 2`, `u ≠ r`;
* `DHr_nonneg`, `DHr_le`, `DHr_pos`, `DHr_self` — the corresponding facts for `D_{H,r}`;
* `Jp_le_sq_div` — the `χ²` bound `J_r(z) ≤ (z-r)²/(r(1-r))`;
* `kappaStar_le`, `kappaStar_mul_DHr_le` — `κ*_H(r) ≤ 2J_r(u)/D_{H,r}(u)` and
  `κ*_H(r) D_{H,r}(z) ≤ 2J_r(z)` on `[0,1]`.
-/

namespace UpperTailPhaseBoundaries

open Real

variable {V : Type*} [Fintype V]

/-! ### The tangent-line remainder -/

/-- The recurrence `C_{d+1}(u,r) = u C_d(u,r) + d r^{d-1} (u-r)²`. -/
theorem tangentRemainder_succ (d : ℕ) (u r : ℝ) :
    tangentRemainder (d + 1) u r = u * tangentRemainder d u r + d * r ^ (d - 1) * (u - r) ^ 2 := by
  unfold tangentRemainder
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    push_cast
    ring

/-- `C_d(r,r) = 0`. -/
@[simp] theorem tangentRemainder_self (d : ℕ) (r : ℝ) : tangentRemainder d r r = 0 := by
  unfold tangentRemainder; ring

/-- `C_d(u,r) ≥ 0` for `u, r ≥ 0`. -/
theorem tangentRemainder_nonneg (d : ℕ) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 ≤ r) :
    0 ≤ tangentRemainder d u r := by
  induction d with
  | zero => simp [tangentRemainder]
  | succ d ih =>
    rw [tangentRemainder_succ]
    have : 0 ≤ (d : ℝ) * r ^ (d - 1) * (u - r) ^ 2 := by positivity
    nlinarith [mul_nonneg hu ih]

/-- `C_d(u,r) ≤ d² (u-r)²` for `u, r ∈ [0,1]`. -/
theorem tangentRemainder_le (d : ℕ) {u r : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) : tangentRemainder d u r ≤ (d : ℝ) ^ 2 * (u - r) ^ 2 := by
  induction d with
  | zero => simp [tangentRemainder]
  | succ d ih =>
    rw [tangentRemainder_succ]
    have hC := tangentRemainder_nonneg d hu0 hr0
    have hrp : r ^ (d - 1) ≤ 1 := pow_le_one₀ hr0 hr1
    have hsq : 0 ≤ (u - r) ^ 2 := sq_nonneg _
    have hd : (0:ℝ) ≤ d := Nat.cast_nonneg d
    have h1 : u * tangentRemainder d u r ≤ tangentRemainder d u r := by nlinarith
    have h2 : (d : ℝ) * r ^ (d - 1) * (u - r) ^ 2 ≤ d * (u - r) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hrp hd
      nlinarith
    push_cast
    nlinarith

/-- `C_d(u,r) > 0` for `d ≥ 2`, `u ≥ 0`, `r > 0`, `u ≠ r`. -/
theorem tangentRemainder_pos {d : ℕ} (hd : 2 ≤ d) {u r : ℝ} (hu : 0 ≤ u) (hr : 0 < r)
    (hne : u ≠ r) : 0 < tangentRemainder d u r := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  rw [tangentRemainder_succ]
  have hk : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hsq : 0 < (u - r) ^ 2 := by
    have : u - r ≠ 0 := sub_ne_zero.mpr hne
    positivity
  have h1 := mul_nonneg hu (tangentRemainder_nonneg k hu hr.le)
  have h2 : 0 < (k : ℝ) * r ^ (k - 1) * (u - r) ^ 2 := by positivity
  linarith

/-! ### `D_{H,r}` -/

/-- A graph with a vertex of positive degree has an edge. -/
theorem edgeFinset_card_pos (H : SimpleGraph V) [DecidableRel H.Adj] (hΔ : 1 ≤ H.maxDegree) :
    1 ≤ H.edgeFinset.card := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : H.maxDegree = 0 := by
      unfold SimpleGraph.maxDegree
      simp [Finset.univ_eq_empty]
    omega
  obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
  have h2 := H.sum_degrees_eq_twice_card_edges
  have : 1 ≤ ∑ w, H.degree w :=
    le_trans (by omega) (Finset.single_le_sum (fun w _ => Nat.zero_le (H.degree w))
      (Finset.mem_univ v))
  omega

/-- `D_{H,r}(u) ≥ 0` for `u ≥ 0`, `r > 0`. -/
theorem DHr_nonneg (H : SimpleGraph V) [DecidableRel H.Adj] {r u : ℝ} (hr : 0 < r)
    (hu : 0 ≤ u) : 0 ≤ DHr H r u := by
  unfold DHr
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun v _ => ?_)
  exact mul_nonneg (zpow_nonneg hr.le _) (tangentRemainder_nonneg _ hu hr.le)

/-- `D_{H,r}(r) = 0`. -/
@[simp] theorem DHr_self (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ) : DHr H r r = 0 := by
  simp [DHr]

/-- The quadratic constant `K_{H,r} = (1/m) ∑_v r^{1-d_v} d_v²` bounding `D_{H,r}`. -/
noncomputable def DHrConst (H : SimpleGraph V) [DecidableRel H.Adj] (r : ℝ) : ℝ :=
  (1 / (H.edgeFinset.card : ℝ)) * ∑ v, r ^ (1 - (H.degree v : ℤ)) * ((H.degree v : ℕ) : ℝ) ^ 2

/-- `D_{H,r}(u) ≤ K_{H,r} (u-r)²` on `[0,1]`. -/
theorem DHr_le (H : SimpleGraph V) [DecidableRel H.Adj] {r u : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) : DHr H r u ≤ DHrConst H r * (u - r) ^ 2 := by
  unfold DHr DHrConst
  rw [mul_assoc, Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun v _ => ?_) (by positivity)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (tangentRemainder_le _ hu0 hu1 hr0.le hr1)
    (zpow_nonneg hr0.le _)

/-- `K_{H,r} > 0` when `H` has a vertex of degree at least `1`. -/
theorem DHrConst_pos (H : SimpleGraph V) [DecidableRel H.Adj] (hΔ : 1 ≤ H.maxDegree) {r : ℝ}
    (hr : 0 < r) : 0 < DHrConst H r := by
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : H.maxDegree = 0 := by
      unfold SimpleGraph.maxDegree
      simp [Finset.univ_eq_empty]
    omega
  obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
  have hm : 0 < H.edgeFinset.card := by
    have h2 := H.sum_degrees_eq_twice_card_edges
    have : 1 ≤ ∑ w, H.degree w :=
      le_trans (by omega) (Finset.single_le_sum (fun w _ => Nat.zero_le (H.degree w))
        (Finset.mem_univ v))
    omega
  unfold DHrConst
  refine mul_pos (by positivity) ?_
  refine Finset.sum_pos' (fun w _ => by positivity) ⟨v, Finset.mem_univ v, ?_⟩
  have : (0:ℝ) < ((H.degree v : ℕ) : ℝ) := by exact_mod_cast (show 0 < H.degree v by omega)
  positivity

/-- `D_{H,r}(u) > 0` for `Δ(H) ≥ 2`, `u ≥ 0`, `u ≠ r`. -/
theorem DHr_pos (H : SimpleGraph V) [DecidableRel H.Adj] (hΔ : 2 ≤ H.maxDegree) {r u : ℝ}
    (hr : 0 < r) (hu : 0 ≤ u) (hne : u ≠ r) : 0 < DHr H r u := by
  have hne' : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : H.maxDegree = 0 := by
      unfold SimpleGraph.maxDegree
      simp [Finset.univ_eq_empty]
    omega
  obtain ⟨v, hv⟩ := H.exists_maximal_degree_vertex
  have hm : 0 < H.edgeFinset.card := by
    have h2 := H.sum_degrees_eq_twice_card_edges
    have : 2 ≤ ∑ w, H.degree w :=
      le_trans (by omega) (Finset.single_le_sum (fun w _ => Nat.zero_le (H.degree w))
        (Finset.mem_univ v))
    omega
  unfold DHr
  refine mul_pos (by positivity) ?_
  refine Finset.sum_pos' (fun w _ => mul_nonneg (zpow_nonneg hr.le _)
    (tangentRemainder_nonneg _ hu hr.le)) ⟨v, Finset.mem_univ v, ?_⟩
  exact mul_pos (zpow_pos hr _) (tangentRemainder_pos (by omega) hu hr hne)

/-! ### Two bounds on `J_r` -/

private theorem hasDerivAt_two_sq' (x : ℝ) :
    HasDerivAt (fun u : ℝ => 2 * u ^ 2) (4 * x) x := by
  have hsq : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h := hsq.const_mul (2 : ℝ)
  have hv : (2 : ℝ) * (2 * x) = 4 * x := by ring
  rw [hv] at h
  exact h

/-- `u ↦ J_p(u) - 2u²` is convex on `[0,1]`. -/
private theorem convexOn_Jp_sub_two_sq' {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun u : ℝ => Jp p u - 2 * u ^ 2) := by
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1)
    (f' := fun u : ℝ => Jp' p u - 4 * u) (f'' := fun u : ℝ => Jp'' u - 4)
    ((continuousOn_Jp_Icc hp0 hp1).sub (by fun_prop)) ?_ ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    exact ((hasDerivAt_Jp hp0 hp1 hx.1 hx.2).sub (hasDerivAt_two_sq' x)).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h4 : HasDerivAt (fun u : ℝ => 4 * u) 4 x := by
      simpa using (hasDerivAt_id x).const_mul (4 : ℝ)
    exact ((hasDerivAt_Jp' hp0 hp1 hx.1 hx.2).sub h4).hasDerivWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have hpos : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
    have : 4 ≤ Jp'' x := by
      rw [Jp'', le_div_iff₀ hpos]
      nlinarith [sq_nonneg (2 * x - 1)]
    linarith

/-- `x log(x/c) ≤ x(x/c - 1)` for `x ≥ 0`, `c > 0`. -/
private theorem mul_log_div_le {x c : ℝ} (hx : 0 ≤ x) (hc : 0 < c) :
    x * Real.log (x / c) ≤ x * (x / c - 1) := by
  rcases eq_or_lt_of_le hx with h | h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity)) hx

/-- **The `χ²` bound**: `J_r(z) ≤ (z-r)²/(r(1-r))` for `z ∈ [0,1]`. -/
theorem Jp_le_sq_div {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    Jp r z ≤ (z - r) ^ 2 / (r * (1 - r)) := by
  have h1r : 0 < 1 - r := by linarith
  have hA := mul_log_div_le hz0 hr0
  have hB := mul_log_div_le (show 0 ≤ 1 - z by linarith) h1r
  have heq : z * (z / r - 1) + (1 - z) * ((1 - z) / (1 - r) - 1) = (z - r) ^ 2 / (r * (1 - r)) := by
    field_simp
    ring
  unfold Jp
  linarith

/-! ### `κ*_H(r)` -/

/-- `κ*_H(r) ≤ 2J_r(u)/D_{H,r}(u)` for `u ∈ [0,1] ∖ {r}`, given the image is bounded below. -/
theorem kappaStar_le (H : SimpleGraph V) [DecidableRel H.Adj] {r u : ℝ}
    (hbdd : BddBelow ((fun u => 2 * Jp r u / DHr H r u) '' (Set.Icc (0:ℝ) 1 \ {r})))
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hne : u ≠ r) :
    kappaStar H r ≤ 2 * Jp r u / DHr H r u :=
  csInf_le hbdd ⟨u, ⟨hu, hne⟩, rfl⟩

/-- `κ*_H(r) D_{H,r}(z) ≤ 2J_r(z)` for `z ∈ [0,1]`, when `Δ(H) ≥ 2` and the image is bounded
below. -/
theorem kappaStar_mul_DHr_le (H : SimpleGraph V) [DecidableRel H.Adj] (hΔ : 2 ≤ H.maxDegree)
    {r z : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hbdd : BddBelow ((fun u => 2 * Jp r u / DHr H r u) '' (Set.Icc (0:ℝ) 1 \ {r})))
    (hz : z ∈ Set.Icc (0:ℝ) 1) :
    kappaStar H r * DHr H r z ≤ 2 * Jp r z := by
  rcases eq_or_ne z r with rfl | hne
  · simp [Jp_self hr0 hr1]
  · have hD := DHr_pos H hΔ hr0 hz.1 hne
    have h := kappaStar_le H hbdd hz hne
    rwa [le_div_iff₀ hD] at h

end UpperTailPhaseBoundaries
