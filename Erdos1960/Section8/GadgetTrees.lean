module

public import Erdos1960.Section2.TreeTuples

/-! # Section 8: trees with an edge between two branching points

The trees which consist of an edge `u v` and of four branches, two of them at `u` and two at `v`,
each of them with `b` to `5b/4` points. Such a tree is determined, up to a bounded number of
possibilities, by its four branches with a point in each of them; this gives a lower bound for the
number of such trees on labelled points. -/

@[expose] public section

namespace Erdos1960

open Finset

/-- The parts of a tree with an edge between two branching points: `4` and `5` stand for the points
`u` and `v`, `0` and `1` for the branches at `u`, and `2` and `3` for the branches at `v`. Two parts
are joined by an edge when they form one of the pairs `45`, `40`, `41`, `52`, `53`. -/
def PartsJoined (i j : Fin 6) : Prop :=
  s(i, j) ∈ ({s(4, 5), s(4, 0), s(4, 1), s(5, 2), s(5, 3)} : Finset (Sym2 (Fin 6)))

instance : DecidableRel PartsJoined := fun _ _ => by unfold PartsJoined; infer_instance

theorem PartsJoined.symm {i j : Fin 6} (h : PartsJoined i j) : PartsJoined j i := by
  revert i j; decide

theorem PartsJoined.ne {i j : Fin 6} (h : PartsJoined i j) : i ≠ j := by
  revert i j; decide

/-- The graph `T` consists of the graph `F`, whose components are the parts `c = i` with a point
`x i` in each of them, and of the edges between the points `x i` and `x j` of the pairs of parts
that are joined. The parts `4` and `5` are single points, and the others have `b` to `5b/4`
points. -/
structure IsGadgetWith (b : ℕ) {V : Type*} (T F : SimpleGraph V) (c : V → Fin 6)
    (x : Fin 6 → V) : Prop where
  part_point : ∀ i, c (x i) = i
  part_adj : ∀ {u v}, F.Adj u v → c u = c v
  reachable : ∀ v, F.Reachable (x (c v)) v
  adj_iff : ∀ u v, T.Adj u v ↔ F.Adj u v ∨ ∃ i j, PartsJoined i j ∧ u = x i ∧ v = x j
  endpoint : ∀ {v}, c v = 4 ∨ c v = 5 → v = x (c v)
  le_ncard : ∀ i, i ≠ 4 → i ≠ 5 → b ≤ {v | c v = i}.ncard
  ncard_le : ∀ i, i ≠ 4 → i ≠ 5 → 4 * {v | c v = i}.ncard ≤ 5 * b

/-- A tree which consists of an edge and of four branches with `b` to `5b/4` points, two of them at
each endpoint of the edge. -/
def IsGadget (b : ℕ) {V : Type} (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∃ F c x, IsGadgetWith b T F c x

/-- The property is preserved by isomorphisms. -/
theorem IsGadget.iso {b : ℕ} {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (h : IsGadget b G) : IsGadget b H := by
  obtain ⟨hT, F, c, x, h⟩ := h
  refine ⟨φ.isTree_iff.1 hT, F.comap φ.symm, c ∘ φ.symm, φ ∘ x, ?_⟩
  have hc : ∀ i, {v | (c ∘ φ.symm) v = i}.ncard = {v | c v = i}.ncard := by
    intro i
    rw [← Set.ncard_image_of_injective _ φ.injective]
    congr 1
    ext v
    simp only [Function.comp_apply, Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun h => ⟨φ.symm v, h, φ.apply_symm_apply v⟩, by rintro ⟨w, hw, rfl⟩; simpa using hw⟩
  refine ⟨fun i => by simp [h.part_point], fun {u v} huv => h.part_adj huv, fun v => ?_,
    fun u v => ?_, fun {v} hv => ?_, fun i h4 h5 => ?_, fun i h4 h5 => ?_⟩
  · let ψ : F →g F.comap φ.symm := ⟨φ, fun {a b} hab => by simpa using hab⟩
    have := (h.reachable (φ.symm v)).map ψ
    simpa [ψ] using this
  · rw [← φ.symm.map_adj_iff, h.adj_iff]
    refine or_congr Iff.rfl (exists₂_congr fun i j => and_congr_right fun _ => ?_)
    simp only [Function.comp_apply]
    exact and_congr (φ.symm_apply_eq) (φ.symm_apply_eq)
  · have := h.endpoint hv
    exact (φ.symm_apply_eq).1 this
  · rw [hc]; exact h.le_ncard i h4 h5
  · rw [hc]; exact h.ncard_le i h4 h5

namespace IsGadgetWith

variable {b : ℕ} {V : Type*} {T F F' : SimpleGraph V} {c c' : V → Fin 6} {x x' : Fin 6 → V}

/-- Points that are joined in `F` belong to the same part. -/
theorem part_eq (h : IsGadgetWith b T F c x) {u v : V} (huv : F.Reachable u v) : c u = c v := by
  obtain ⟨p⟩ := huv
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (h.part_adj hadj).trans ih

/-- The points `x i` determine the parts. -/
theorem eq_of_point_eq (h : IsGadgetWith b T F c x) (h' : IsGadgetWith b T F' c' x) :
    F = F' ∧ c = c' := by
  have key : ∀ {F₁ F₂ : SimpleGraph V} {c₁ c₂ : V → Fin 6}, IsGadgetWith b T F₁ c₁ x →
      IsGadgetWith b T F₂ c₂ x → F₁ ≤ F₂ := by
    intro F₁ F₂ c₁ c₂ h₁ h₂ u v huv
    rcases (h₂.adj_iff u v).1 ((h₁.adj_iff u v).2 (Or.inl huv)) with h3 | ⟨i, j, hij, rfl, rfl⟩
    · exact h3
    · have := h₁.part_adj huv
      rw [h₁.part_point, h₁.part_point] at this
      exact absurd this (hij.ne)
  have hF : F = F' := le_antisymm (key h h') (key h' h)
  refine ⟨hF, funext fun v => ?_⟩
  have h1 := h'.part_eq (hF ▸ h.reachable v)
  rw [h'.part_point] at h1
  exact h1

/-- The parts of `T` without the point `e`, for `e = 4` and `e = 5`. -/
private def side (e i : Fin 6) : Fin 3 :=
  if e = 4 then (if i = 0 then 0 else if i = 1 then 1 else 2)
  else (if i = 2 then 0 else if i = 3 then 1 else 2)

private theorem side_eq {e i j : Fin 6} (he : e = 4 ∨ e = 5) (hij : PartsJoined i j) (hi : i ≠ e)
    (hj : j ≠ e) : side e i = side e j := by
  revert e i j; decide

variable [Fintype V]

private theorem card_part_mem (c : V → Fin 6) (A : Finset (Fin 6)) :
    #{v | c v ∈ A} = ∑ i ∈ A, {v | c v = i}.ncard := by
  classical
  rw [card_eq_sum_card_fiberwise (f := c) (t := A) (by intro v hv; simpa using hv)]
  refine sum_congr rfl fun i hi => ?_
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and, Set.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hi, h⟩⟩

omit [Fintype V] in
/-- The parts `4` and `5` are single points. -/
theorem ncard_endpoint (h : IsGadgetWith b T F c x) {e : Fin 6} (he : e = 4 ∨ e = 5) :
    {v | c v = e}.ncard = 1 := by
  rw [Set.ncard_eq_one]
  refine ⟨x e, Set.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩⟩
  · have hv : c v = e := hv
    have := h.endpoint (v := v) (hv ▸ he)
    rwa [hv] at this
  · rw [hv]; exact h.part_point e

/-- The endpoints of the edge are determined: only they divide the tree into parts that are all
smaller than three branches. -/
theorem part_endpoint (hb : 1 ≤ b) (h : IsGadgetWith b T F c x) (h' : IsGadgetWith b T F' c' x')
    {e : Fin 6} (he : e = 4 ∨ e = 5) : c (x' e) = 4 ∨ c (x' e) = 5 := by
  classical
  by_contra hne
  push Not at hne
  obtain ⟨i, hi⟩ : ∃ i, i = c (x' e) := ⟨_, rfl⟩
  rw [← hi] at hne
  -- the parts of `T` without `x' e`
  have hside : ∀ {u v}, T.Adj u v → u ≠ x' e → v ≠ x' e → side e (c' u) = side e (c' v) := by
    intro u v huv hu hv
    rcases (h'.adj_iff u v).1 huv with h1 | ⟨j, j', hj, rfl, rfl⟩
    · rw [h'.part_adj h1]
    · rw [h'.part_point, h'.part_point]
      exact side_eq he hj (fun h => hu (h ▸ rfl)) fun h => hv (h ▸ rfl)
  have hne' : ∀ {v}, c v ≠ i → v ≠ x' e := fun hv h => hv (h ▸ hi.symm)
  have h1 : ∀ v, c v ≠ i → side e (c' (x (c v))) = side e (c' v) := by
    intro v hv
    have hw : ∀ {u w}, F.Walk u w → c u ≠ i → side e (c' u) = side e (c' w) := by
      intro u w p
      induction p with
      | nil => exact fun _ => rfl
      | cons hadj _ ih =>
        intro hu
        have hu' := h.part_adj hadj ▸ hu
        exact (hside ((h.adj_iff _ _).2 (Or.inl hadj)) (hne' hu) (hne' hu')).trans (ih hu')
    obtain ⟨p⟩ := h.reachable v
    exact hw p (by rwa [h.part_point])
  have h2 : ∀ {j j'}, PartsJoined j j' → j ≠ i → j' ≠ i →
      side e (c' (x j)) = side e (c' (x j')) := fun {j j'} hj h3 h4 =>
    hside ((h.adj_iff _ _).2 (Or.inr ⟨j, j', hj, rfl, rfl⟩)) (hne' (by rwa [h.part_point]))
      (hne' (by rwa [h.part_point]))
  have h45 : side e (c' (x 4)) = side e (c' (x 5)) := h2 (by decide) hne.1.symm hne.2.symm
  have h3 : ∀ j, j ≠ i → side e (c' (x j)) = side e (c' (x 4)) := by
    intro j hj
    fin_cases j
    · exact h2 (by decide) hj hne.1.symm
    · exact h2 (by decide) hj hne.1.symm
    · exact (h2 (by decide) hj hne.2.symm).trans h45.symm
    · exact (h2 (by decide) hj hne.2.symm).trans h45.symm
    · rfl
    · exact h45.symm
  -- the other parts have too many points
  set m := side e (c' (x 4))
  have h4 : #{v | c v ∈ univ.erase i} ≤ #{v | c' v ∈ univ.filter fun j => side e j = m} := by
    refine card_le_card fun v hv => ?_
    simp only [mem_filter, mem_univ, true_and, mem_erase, and_true] at hv ⊢
    exact (h1 v hv).symm.trans (h3 _ hv)
  rw [card_part_mem, card_part_mem] at h4
  have h5 := fun i h4 h5 => h.le_ncard i h4 h5
  have h6 := fun i h4 h5 => h'.ncard_le i h4 h5
  have h7 := h.ncard_endpoint (Or.inl rfl)
  have h8 := h.ncard_endpoint (Or.inr rfl)
  have h9 := h'.ncard_endpoint (Or.inl rfl)
  have h10 := h'.ncard_endpoint (Or.inr rfl)
  have a0 := h5 0 (by decide) (by decide)
  have a1 := h5 1 (by decide) (by decide)
  have a2 := h5 2 (by decide) (by decide)
  have a3 := h5 3 (by decide) (by decide)
  have b0 := h6 0 (by decide) (by decide)
  have b1 := h6 1 (by decide) (by decide)
  have b2 := h6 2 (by decide) (by decide)
  have b3 := h6 3 (by decide) (by decide)
  have h11 : 3 * b + 2 ≤ ∑ j ∈ univ.erase i, {v | c v = j}.ncard := by
    have := add_sum_erase univ (fun j => {v | c v = j}.ncard) (mem_univ i)
    simp only [Fin.sum_univ_six] at this
    obtain h | h | h | h : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
      clear * - hne
      revert i; decide
    all_goals rw [h] at this ⊢; omega
  have h12 : 4 * ∑ j ∈ univ.filter (fun j => side e j = m), {v | c' v = j}.ncard ≤
      10 * b + 8 := by
    generalize m = m'
    rw [sum_filter]
    simp only [Fin.sum_univ_six]
    clear * - he b0 b1 b2 b3 h9 h10
    rcases he with rfl | rfl <;> fin_cases m' <;> simp [side] <;> omega
  omega

/-- The points `x' i` of another division of the same tree are among the points `x i`. -/
theorem point_mem (hb : 1 ≤ b) (h : IsGadgetWith b T F c x) (h' : IsGadgetWith b T F' c' x')
    (i : Fin 6) : ∃ j, x' i = x j := by
  have h1 : ∀ {e}, e = 4 ∨ e = 5 → x' e = x (c (x' e)) := fun he =>
    h.endpoint (h.part_endpoint hb h' he)
  by_cases hi : i = 4 ∨ i = 5
  · exact ⟨_, h1 hi⟩
  · obtain ⟨e, he, hie⟩ : ∃ e, (e = 4 ∨ e = 5) ∧ PartsJoined i e := by
      revert i; decide
    have h2 : T.Adj (x' i) (x' e) := (h'.adj_iff _ _).2 (Or.inr ⟨i, e, hie, rfl, rfl⟩)
    rcases (h.adj_iff _ _).1 h2 with h3 | ⟨j, j', -, h4, -⟩
    · have h4 := h.part_adj h3
      have h5 := h.endpoint (v := x' i) (h4 ▸ h.part_endpoint hb h' he)
      rw [h4, ← h1 he] at h5
      exact absurd h5 h3.ne
    · exact ⟨j, h4⟩

end IsGadgetWith

/-- Such a tree has `4b + 2` to `5b + 2` points. -/
theorem IsGadget.card_le {b : ℕ} {V : Type} [Fintype V] {T : SimpleGraph V} (h : IsGadget b T) :
    4 * b + 2 ≤ Fintype.card V ∧ 4 * Fintype.card V ≤ 20 * b + 8 := by
  classical
  obtain ⟨-, F, c, x, h⟩ := h
  have h1 : Fintype.card V = ∑ i, {v | c v = i}.ncard := by
    calc Fintype.card V = #(univ : Finset V) := card_univ.symm
      _ = ∑ i, #{v | c v = i} := card_eq_sum_card_fiberwise fun _ _ => mem_coe.2 (mem_univ _)
      _ = _ := sum_congr rfl fun i _ => by
          rw [Set.ncard_eq_toFinset_card']; congr 1; ext v; simp
  rw [Fin.sum_univ_six] at h1
  have h2 := h.le_ncard
  have h3 := h.ncard_le
  have h4 := h.ncard_endpoint (Or.inl rfl)
  have h5 := h.ncard_endpoint (Or.inr rfl)
  have a0 := h2 0 (by decide) (by decide)
  have a1 := h2 1 (by decide) (by decide)
  have a2 := h2 2 (by decide) (by decide)
  have a3 := h2 3 (by decide) (by decide)
  have b0 := h3 0 (by decide) (by decide)
  have b1 := h3 1 (by decide) (by decide)
  have b2 := h3 2 (by decide) (by decide)
  have b3 := h3 3 (by decide) (by decide)
  omega

end Erdos1960
