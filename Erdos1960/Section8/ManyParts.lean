module

public import Erdos1960.Defs
public import Erdos1960.Section8.Supply

/-! # Section 8: the parts of a cycle from isolated trees

A graph with sufficiently many isolated trees of order at least `2`, at least `b` and at least `q`
contains the parts of a cycle with crossing diagonals in different trees. -/

@[expose] public section

namespace Erdos1960

open Finset

/-- Some elements of a finite set outside of a smaller set. -/
private theorem exists_embedding_sdiff {α ι : Type*} [DecidableEq α] [Fintype ι] {T U : Finset α}
    (h : Fintype.card ι + #U ≤ #T) : ∃ f : ι ↪ α, ∀ i, f i ∈ T ∧ f i ∉ U := by
  have h1 : Fintype.card ι ≤ Fintype.card (T \ U : Finset α) := by
    rw [Fintype.card_coe]
    have := le_card_sdiff U T
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le h1
  exact ⟨f.trans (Function.Embedding.subtype _), fun i => mem_sdiff.1 (f i).2⟩

/-- A component with at least two points contains an edge. -/
private theorem exists_adj_of_two_le {n : ℕ} {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent)
    (h : 2 ≤ C.supp.ncard) : ∃ w : Fin 2 → Fin n, G.Adj (w 0) (w 1) ∧
      ∀ σ, G.connectedComponentMk (w σ) = C := by
  obtain ⟨u, hu, v, hv, huv⟩ := (Set.one_lt_ncard (Set.toFinite _)).1 h
  have hr : G.Reachable u v := SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
  obtain ⟨p⟩ := hr
  cases p with
  | nil => exact absurd rfl huv
  | cons hadj _ =>
    refine ⟨![u, _], hadj, fun σ => ?_⟩
    fin_cases σ
    · exact hu
    · exact (SimpleGraph.ConnectedComponent.sound hadj.reachable).symm.trans hu

/-- Some points of a component. -/
private theorem exists_points {n b : ℕ} {G : SimpleGraph (Fin n)} (C : G.ConnectedComponent)
    (h : b ≤ C.supp.ncard) : ∃ f : Fin b → Fin n, Function.Injective f ∧
      ∀ x, G.connectedComponentMk (f x) = C := by
  classical
  obtain ⟨f⟩ : Nonempty (Fin b ↪ C.supp) := Function.Embedding.nonempty_of_card_le (by
    rwa [Fintype.card_fin, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card'])
  exact ⟨fun x => (f x).1, fun x y h => f.injective (Subtype.ext h), fun x => (f x).2⟩

/-- **The parts of the cycle.** They are taken from different isolated trees. -/
theorem nonempty_supply {n d g m b q : ℕ} {G : SimpleGraph (Fin n)}
    (h2 : d * g ^ 4 + (4 * d * m + 2 * d) ≤ treeCountFrom 2 G)
    (hb : 4 * d * m + 2 * d ≤ treeCountFrom b G) (hq : 2 * d ≤ treeCountFrom q G) :
    Nonempty (Supply G d g m b q) := by
  classical
  let T : ℕ → Finset G.ConnectedComponent := fun h =>
    {C : G.ConnectedComponent | h ≤ C.supp.ncard ∧ (G.induce C.supp).IsTree}.toFinset
  have hT : ∀ {h C}, C ∈ T h → h ≤ C.supp.ncard := fun hC => (Set.mem_toFinset.1 hC).1
  have hTc : ∀ h, treeCountFrom h G = #(T h) := fun h => by
    rw [treeCountFrom, Set.ncard_eq_toFinset_card']
  rw [hTc] at h2 hb hq
  obtain ⟨f₃, hf₃⟩ := exists_embedding_sdiff (ι := Fin (2 * d)) (T := T q) (U := ∅) (by simpa)
  let U₃ : Finset G.ConnectedComponent := univ.image f₃
  have hU₃ : #U₃ = 2 * d := by
    rw [card_image_of_injective _ f₃.injective, card_univ, Fintype.card_fin]
  obtain ⟨f₂, hf₂⟩ := exists_embedding_sdiff (ι := Fin (2 * d) × Fin 2 × Fin m) (T := T b)
    (U := U₃) (by
      rw [hU₃]
      simp only [Fintype.card_prod, Fintype.card_fin]
      calc _ = 4 * d * m + 2 * d := by ring
        _ ≤ _ := hb)
  let U₂ : Finset G.ConnectedComponent := univ.image f₂
  have hU₂ : #U₂ = 4 * d * m := by
    rw [card_image_of_injective _ f₂.injective, card_univ]
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  obtain ⟨f₁, hf₁⟩ := exists_embedding_sdiff (ι := Fin d × (Fin 2 × Fin 2 → Fin g)) (T := T 2)
    (U := U₂ ∪ U₃) (by
      have h1 := card_union_le U₂ U₃
      have h3 : Fintype.card (Fin d × (Fin 2 × Fin 2 → Fin g)) = d * g ^ 4 := by
        simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
      omega)
  choose w hw hw' using fun p => exists_adj_of_two_le (f₁ p) (hT (hf₁ p).1)
  choose F hF hF' using fun p => exists_points (f₂ p) (hT (hf₂ p).1)
  choose Q hQ hQ' using fun i => exists_points (f₃ i) (hT (hf₃ i).1)
  refine ⟨{
    w := fun j t => w (j, t)
    F := fun i c k => F (i, c, k)
    Q := Q
    comp := Sum.elim f₁ (Sum.elim f₂ f₃)
    adj := fun j t => hw (j, t)
    comp_injective := ?_
    comp_w := fun j t σ => hw' (j, t) σ
    comp_F := fun i c k x => hF' (i, c, k) x
    comp_Q := hQ'
    F_injective := fun i c k => hF (i, c, k)
    Q_injective := hQ }⟩
  have h13 : ∀ p i, f₁ p ≠ f₃ i := fun p i h =>
    (hf₁ p).2 (mem_union_right _ (h ▸ mem_image_of_mem _ (mem_univ i)))
  have h12 : ∀ p i, f₁ p ≠ f₂ i := fun p i h =>
    (hf₁ p).2 (mem_union_left _ (h ▸ mem_image_of_mem _ (mem_univ i)))
  have h23 : ∀ p i, f₂ p ≠ f₃ i := fun p i h =>
    (hf₂ p).2 (h ▸ mem_image_of_mem _ (mem_univ i))
  refine f₁.injective.sumElim (f₂.injective.sumElim f₃.injective h23) ?_
  rintro p (i | i)
  · exact h12 p i
  · exact h13 p i

end Erdos1960
