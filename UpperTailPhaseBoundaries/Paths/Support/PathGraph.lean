import UpperTailPhaseBoundaries.DegreeMoment.Main

/-!
# Combinatorics of the path `P_k = SimpleGraph.pathGraph k` (`sec:paths`)

`P_k` has `k - 1` edges, two vertices of degree one (the endpoints `0` and `k-1`) and `k - 2`
vertices of degree two, so `Δ(P_k) = 2` for `k ≥ 3`.  This file records these facts and the
resulting closed form `eq:path-DH` for `D_{P_k,r}`.
-/

namespace UpperTailPhaseBoundaries.Paths

open UpperTailPhaseBoundaries MeasureTheory

/-- The map `i ↦ {i, i+1}` from `Fin L` to the edges of `P_{L+1}` is injective. -/
theorem consecutivePair_injective (L : ℕ) :
    Function.Injective (fun i : Fin L => s(i.castSucc, i.succ)) := by
  intro i j h
  simp only [Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ] at h
  omega

/-- The edges of `P_{L+1}` are exactly the `L` consecutive pairs `{i, i+1}`. -/
theorem edgeFinset_pathGraph (L : ℕ) [DecidableRel (SimpleGraph.pathGraph (L + 1)).Adj] :
    (SimpleGraph.pathGraph (L + 1)).edgeFinset
      = Finset.image (fun i : Fin L => s(i.castSucc, i.succ)) Finset.univ := by
  classical
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    have ha : a.val < L + 1 := a.isLt
    have hb : b.val < L + 1 := b.isLt
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, SimpleGraph.pathGraph_adj,
      Finset.mem_image, Finset.mem_univ, true_and, Sym2.eq_iff, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ]
    constructor
    · rintro (h | h)
      · exact ⟨⟨a.val, by omega⟩, Or.inl ⟨rfl, h⟩⟩
      · exact ⟨⟨b.val, by omega⟩, Or.inr ⟨rfl, h⟩⟩
    · rintro ⟨i, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩ <;> omega

/-- **The degree sequence of `P_k`**: the two endpoints have degree one, all other vertices
have degree two. -/
theorem degree_pathGraph {k : ℕ} (hk : 2 ≤ k) [DecidableRel (SimpleGraph.pathGraph k).Adj]
    (v : Fin k) :
    (SimpleGraph.pathGraph k).degree v = if v.val = 0 ∨ v.val = k - 1 then 1 else 2 := by
  classical
  have hv : v.val < k := v.isLt
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases h0 : v.val = 0
  · have hset : (SimpleGraph.pathGraph k).neighborFinset v = {(⟨1, by omega⟩ : Fin k)} := by
      ext w
      have hw : w.val < k := w.isLt
      simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
        Fin.ext_iff]
      omega
    rw [hset, Finset.card_singleton, if_pos (Or.inl h0)]
  · by_cases h1 : v.val = k - 1
    · have hset : (SimpleGraph.pathGraph k).neighborFinset v = {(⟨k - 2, by omega⟩ : Fin k)} := by
        ext w
        have hw : w.val < k := w.isLt
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hset, Finset.card_singleton, if_pos (Or.inr h1)]
    · have hset : (SimpleGraph.pathGraph k).neighborFinset v
          = {(⟨v.val - 1, by omega⟩ : Fin k), (⟨v.val + 1, by omega⟩ : Fin k)} := by
        ext w
        have hw : w.val < k := w.isLt
        simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
          Finset.mem_singleton, Fin.ext_iff]
        omega
      have hne : (⟨v.val - 1, by omega⟩ : Fin k) ≠ (⟨v.val + 1, by omega⟩ : Fin k) := by
        simp only [ne_eq, Fin.ext_iff]
        omega
      rw [hset, Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne),
        Finset.card_singleton, if_neg (by tauto)]

/-- **`P_k` has `k - 1` edges.** -/
theorem card_edgeFinset_pathGraph {k : ℕ} (hk : 1 ≤ k)
    [DecidableRel (SimpleGraph.pathGraph k).Adj] :
    (SimpleGraph.pathGraph k).edgeFinset.card = k - 1 := by
  classical
  obtain ⟨L, rfl⟩ : ∃ L, k = L + 1 := ⟨k - 1, by omega⟩
  rw [edgeFinset_pathGraph L, Finset.card_image_of_injective _ (consecutivePair_injective L),
    Finset.card_univ, Fintype.card_fin]
  omega

/-- **`Δ(P_k) = 2` for `k ≥ 3`.** -/
theorem maxDegree_pathGraph {k : ℕ} (hk : 3 ≤ k)
    [DecidableRel (SimpleGraph.pathGraph k).Adj] :
    (SimpleGraph.pathGraph k).maxDegree = 2 := by
  have hk2 : 2 ≤ k := by omega
  refine le_antisymm (SimpleGraph.maxDegree_le_of_forall_degree_le _ 2 fun v => ?_) ?_
  · rw [degree_pathGraph hk2 v]
    split <;> omega
  · have hdeg : (SimpleGraph.pathGraph k).degree (⟨1, by omega⟩ : Fin k) = 2 := by
      rw [degree_pathGraph hk2]
      exact if_neg (by simp; omega)
    calc (2 : ℕ) = (SimpleGraph.pathGraph k).degree (⟨1, by omega⟩ : Fin k) := hdeg.symm
      _ ≤ (SimpleGraph.pathGraph k).maxDegree := SimpleGraph.degree_le_maxDegree _ _

/-- Exactly the two endpoints of `P_k` satisfy the "degree one" condition. -/
theorem card_filter_endpoints {k : ℕ} (hk : 2 ≤ k) :
    ((Finset.univ : Finset (Fin k)).filter (fun v => v.val = 0 ∨ v.val = k - 1)).card = 2 := by
  classical
  have hset : ((Finset.univ : Finset (Fin k)).filter (fun v => v.val = 0 ∨ v.val = k - 1))
      = {(⟨0, by omega⟩ : Fin k), (⟨k - 1, by omega⟩ : Fin k)} := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Fin.ext_iff]
  have hne : (⟨0, by omega⟩ : Fin k) ≠ (⟨k - 1, by omega⟩ : Fin k) := by
    simp only [ne_eq, Fin.ext_iff]
    omega
  rw [hset, Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr hne), Finset.card_singleton]

/-- Summing a function of the degree over the vertices of `P_k`. -/
theorem sum_comp_degree_pathGraph {k : ℕ} (hk : 2 ≤ k)
    [DecidableRel (SimpleGraph.pathGraph k).Adj] (f : ℕ → ℝ) :
    ∑ v : Fin k, f ((SimpleGraph.pathGraph k).degree v) = 2 * f 1 + ((k : ℝ) - 2) * f 2 := by
  classical
  have hstep : ∀ v : Fin k, f ((SimpleGraph.pathGraph k).degree v)
      = if v.val = 0 ∨ v.val = k - 1 then f 1 else f 2 := by
    intro v
    rw [degree_pathGraph hk v]
    exact apply_ite f _ 1 2
  have h2 : ((Finset.univ : Finset (Fin k)).filter (fun v => v.val = 0 ∨ v.val = k - 1)).card = 2 :=
    card_filter_endpoints hk
  have hrest : ((Finset.univ : Finset (Fin k)).filter
      (fun v => ¬ (v.val = 0 ∨ v.val = k - 1))).card = k - 2 := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin k)))
      (p := fun v : Fin k => v.val = 0 ∨ v.val = k - 1)
    rw [h2, Finset.card_univ, Fintype.card_fin] at this
    omega
  rw [Finset.sum_congr rfl (fun v _ => hstep v), Finset.sum_ite, Finset.sum_const,
    Finset.sum_const, h2, hrest, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.cast_sub hk, Nat.cast_ofNat]

/-- `C_1(u,r) = 0`: the tangent remainder of a degree-one vertex vanishes. -/
theorem tangentRemainder_one (u r : ℝ) : tangentRemainder 1 u r = 0 := by
  simp [tangentRemainder]

/-- `C_2(u,r) = (u-r)²`. -/
theorem tangentRemainder_two (u r : ℝ) : tangentRemainder 2 u r = (u - r) ^ 2 := by
  simp only [tangentRemainder]
  norm_num
  ring

/-- **`eq:path-DH`.**  `D_{P_k,r}(u) = (k-2)(u-r)²/((k-1)r)`. -/
theorem DHr_pathGraph {k : ℕ} (hk : 3 ≤ k) [DecidableRel (SimpleGraph.pathGraph k).Adj]
    {r : ℝ} (hr0 : 0 < r) (u : ℝ) :
    DHr (SimpleGraph.pathGraph k) r u = ((k : ℝ) - 2) / (((k : ℝ) - 1) * r) * (u - r) ^ 2 := by
  have hk2 : 2 ≤ k := by omega
  have hk1 : 1 ≤ k := by omega
  have hrne : r ≠ 0 := ne_of_gt hr0
  have hcard : ((SimpleGraph.pathGraph k).edgeFinset.card : ℝ) = (k : ℝ) - 1 := by
    rw [card_edgeFinset_pathGraph hk1, Nat.cast_sub hk1, Nat.cast_one]
  have hk1R : ((k : ℝ) - 1) ≠ 0 := by
    have : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hsum := sum_comp_degree_pathGraph (k := k) hk2
    (fun d => r ^ (1 - (d : ℤ)) * tangentRemainder d u r)
  have hf1 : r ^ (1 - ((1 : ℕ) : ℤ)) * tangentRemainder 1 u r = 0 := by
    rw [tangentRemainder_one, mul_zero]
  have hf2 : r ^ (1 - ((2 : ℕ) : ℤ)) * tangentRemainder 2 u r = (u - r) ^ 2 / r := by
    rw [tangentRemainder_two]
    norm_num
    ring
  rw [DHr, hsum, hf1, hf2, hcard]
  field_simp
  ring

end UpperTailPhaseBoundaries.Paths
