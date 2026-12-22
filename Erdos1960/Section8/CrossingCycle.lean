module

public import Erdos1960.Section8.Links
public import Erdos1960.Section8.LongPaths
public import Erdos1960.Section8.ManyParts

/-! # Section 8: the probability of a cycle with crossing diagonals

The bound of the probability that `Γ_{n,N}` contains no cycle with exactly `d` diagonals, any two of
which cross, for given numbers of points and of edges. There are three groups of edges: the first
`N₁` edges, which provide the parts of the cycle; `5 s` new edges, which join them; and the other
edges, which do not join two points of the cycle. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N d g m b q : ℕ}

/-- The graph contains a cycle of order at most `L` with `d` crossing diagonals. -/
def HasCrossingCycle (d L : ℕ) {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (g : SimpleGraph.cycleGraph k →g G) (i : Fin (2 * d) → Fin k),
    k ≤ L ∧ IsCrossingCycle d g i

/-- When the parts of the cycle are present, `5 s` new edges join them to a cycle, except with a
small probability. -/
theorem Supply.probNew_not_hasCrossingCycle_le [NeZero d] {G : SimpleGraph (Fin n)}
    (P : Supply G d g m b q) (hG : G ∈ graphs n N) {s l : ℕ} (hg : 0 < g)
    (hs : N + 5 * s ≤ n.choose 2) (hl : ∀ u v, G.dist u v ≤ l) :
    probNew (5 * s) G (fun S => ¬ HasCrossingCycle d (2 * d * 4 * (l + 1))
        (G ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))))) ≤
      4 * (d * g ^ 4 * Real.exp (-(s * (g * (m * b)) / n.choose 2))) +
        4 * d * Real.exp (-(s * (b * q) / n.choose 2)) +
        ((g : ℝ) ^ 4) ^ d * (m * b * b * q) ^ (4 * d) * (8 * d * (l + 1)) ^ 2 *
          (((5 * s : ℕ) : ℝ) / (n.choose 2 - N)) ^ (8 * d + 1) := by
  have h1 := P.probNew_links_le (s := s) hg (by rw [card_newPairs hG]; omega)
  have h2 := P.probNew_extra_le hG hs l
  refine le_trans ?_ (add_le_add h1 h2)
  refine le_trans (probNew_mono (C := fun S => ∃ x ∈ (univ : Finset (Fin 2)), ![
    ¬ ∃ κ : Choice d g m b q, (∀ i c, s(P.a κ i, P.x κ i c) ∈ S) ∧
      ∀ i c, s(P.y κ i c, P.z κ i c) ∈ S,
    ∃ κ : Choice d g m b q,
      (∀ k, s(P.stop κ k, P.start κ (k + 1)) ∈ S) ∧ ∃ k r k' r', r ≤ l ∧ r' ≤ l ∧
        s(geodesic G (P.start κ k) (P.stop κ k) r, geodesic G (P.start κ k') (P.stop κ k') r') ∈ S ∧
          ∀ k'', s(geodesic G (P.start κ k) (P.stop κ k) r,
            geodesic G (P.start κ k') (P.stop κ k') r') ≠
              s(P.stop κ k'', P.start κ (k'' + 1))] x) ?_)
    ((probNew_exists_le _ _ _ _).trans (le_of_eq (Fin.sum_univ_two _)))
  intro S _ _ hS
  by_contra hne
  obtain ⟨κ, h5, h6⟩ : ∃ κ : Choice d g m b q, (∀ i c, s(P.a κ i, P.x κ i c) ∈ S) ∧
      ∀ i c, s(P.y κ i c, P.z κ i c) ∈ S := by
    by_contra h
    exact hne ⟨0, mem_univ _, h⟩
  have h7 : ∀ k, s(P.stop κ k, P.start κ (k + 1)) ∈ (S : Set (Sym2 (Fin n))) :=
    P.link_mem h5 h6
  refine hS (P.exists_isCrossingCycle κ S hl h7 fun k r k' r' hr hr' h => ?_)
  by_contra hno
  push Not at hno
  exact hne ⟨1, mem_univ _, κ, h7, k, r, k', r', hr, hr', h, hno⟩

/-- The bound of the probability that there is no cycle with crossing diagonals after `N₁ + 5 s`
edges. -/
theorem prob_not_hasCrossingCycle_le [NeZero d] {N₁ s l : ℕ} (hg : 0 < g)
    (hs : N₁ + 5 * s ≤ n.choose 2) :
    prob n (N₁ + 5 * s) (fun G => ¬ HasCrossingCycle d (2 * d * 4 * (l + 1)) G) ≤
      prob n N₁ (fun G => ¬ (Nonempty (Supply G d g m b q) ∧ ∀ u v, G.dist u v ≤ l)) +
        (4 * (d * g ^ 4 * Real.exp (-(s * (g * (m * b)) / n.choose 2))) +
          4 * d * Real.exp (-(s * (b * q) / n.choose 2)) +
          ((g : ℝ) ^ 4) ^ d * (m * b * b * q) ^ (4 * d) * (8 * d * (l + 1)) ^ 2 *
            (((5 * s : ℕ) : ℝ) / (n.choose 2 - N₁)) ^ (8 * d + 1)) := by
  classical
  set ε := (4 * (d * g ^ 4 * Real.exp (-(s * (g * (m * b)) / n.choose 2))) +
    4 * d * Real.exp (-(s * (b * q) / n.choose 2)) +
    ((g : ℝ) ^ 4) ^ d * (m * b * b * q) ^ (4 * d) * (8 * d * (l + 1)) ^ 2 *
      (((5 * s : ℕ) : ℝ) / (n.choose 2 - N₁)) ^ (8 * d + 1)) with hε
  have hN₁ : N₁ ≤ n.choose 2 := (Nat.le_add_right _ _).trans hs
  have hε0 : 0 ≤ ε := by
    have : (0 : ℝ) ≤ n.choose 2 - N₁ := sub_nonneg.2 (by exact_mod_cast hN₁)
    positivity
  rw [← process hs, probOrder_two_steps (Nat.le_add_right _ _) hs
    (fun _ H => ¬ HasCrossingCycle d (2 * d * 4 * (l + 1)) H), prob_eq_mean,
    ← mean_const hN₁ ε, ← mean_add, Nat.add_sub_cancel_left]
  refine mean_mono fun G hG => ?_
  by_cases h : Nonempty (Supply G d g m b q) ∧ ∀ u v, G.dist u v ≤ l
  · obtain ⟨⟨P⟩, hl⟩ := h
    rw [ite_eq_right (not_not.2 ⟨⟨P⟩, hl⟩), zero_add]
    exact P.probNew_not_hasCrossingCycle_le hG hg hs hl
  · rw [ite_eq_left h]
    exact (probNew_le_one _ _ _).trans (le_add_of_nonneg_right hε0)

/-- A cycle with crossing diagonals keeps this property when no new edge joins two of its points. -/
theorem IsCrossingCycle.sup {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {g : SimpleGraph.cycleGraph k →g G} {i : Fin (2 * d) → Fin k} (h : IsCrossingCycle d g i)
    (S : Set (Sym2 V)) (hS : ∀ a b, s(g a, g b) ∉ S) :
    IsCrossingCycle d ((SimpleGraph.Hom.ofLE
      (le_sup_left : G ≤ G ⊔ SimpleGraph.fromEdgeSet S)).comp g) i := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun a b hab => ?_⟩
  rw [← h.2.2.2.2 a b hab]
  change (G ⊔ SimpleGraph.fromEdgeSet S).Adj (g a) (g b) ↔ _
  rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj]
  exact ⟨fun h => h.resolve_right fun h' => hS a b h'.1, Or.inl⟩

/-- The bound of the probability that there is no cycle with crossing diagonals after more edges:
the later edges do not join two points of a cycle of order at most `L`, except with a small
probability. -/
theorem prob_not_hasCrossingCycle_le_of_le {N₂ L : ℕ} (h : N₂ ≤ N) (hN : N ≤ n.choose 2) :
    prob n N (fun G => ¬ HasCrossingCycle d L G) ≤
      prob n N₂ (fun G => ¬ HasCrossingCycle d L G) +
        (L : ℝ) ^ 2 * (((N - N₂ : ℕ) : ℝ) / (n.choose 2 - N₂)) := by
  classical
  have hN₂ : N₂ ≤ n.choose 2 := h.trans hN
  set σ := ((N - N₂ : ℕ) : ℝ) / (n.choose 2 - N₂) with hσ
  have hσ0 : 0 ≤ σ := div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast hN₂))
  rw [← process hN, probOrder_two_steps h hN (fun _ H => ¬ HasCrossingCycle d L H), prob_eq_mean,
    ← mean_const hN₂ ((L : ℝ) ^ 2 * σ), ← mean_add]
  refine mean_mono fun G hG => ?_
  by_cases hc : HasCrossingCycle d L G
  · rw [ite_eq_right (not_not.2 hc), zero_add]
    obtain ⟨k, g, i, hk, hc⟩ := hc
    calc _ ≤ probNew (N - N₂) G (fun S => ∃ p ∈ (univ : Finset (Fin k × Fin k)),
          {s(g p.1, g p.2)} ⊆ S) := by
          refine probNew_mono fun S _ _ hS => ?_
          by_contra hne
          push Not at hne
          refine hS ⟨k, _, i, hk, hc.sup S fun a b hab => hne (a, b) (mem_univ _) ?_⟩
          exact singleton_subset_iff.2 (mem_coe.1 hab)
      _ ≤ ∑ p : Fin k × Fin k, probNew (N - N₂) G (fun S => {s(g p.1, g p.2)} ⊆ S) :=
          probNew_exists_le _ _ _ _
      _ ≤ ∑ _p : Fin k × Fin k, σ := by
          refine sum_le_sum fun p _ => ?_
          have := probNew_subset_le hG (s := N - N₂) (by omega) {s(g p.1, g p.2)}
          rwa [card_singleton, pow_one] at this
      _ = (k : ℝ) ^ 2 * σ := by
          rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin]
          push_cast; ring
      _ ≤ (L : ℝ) ^ 2 * σ := by gcongr
  · rw [ite_eq_left hc]
    exact (probNew_le_one _ _ _).trans (le_add_of_nonneg_right (by positivity))

end Erdos1960
