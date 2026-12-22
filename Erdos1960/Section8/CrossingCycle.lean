module

public import Erdos1960.Model.Evolution
public import Erdos1960.Section8.CyclicOrder

/-! # Section 8: a cycle with crossing diagonals and later edges

A cycle of order at most `L` with exactly `d` crossing diagonals keeps this property while no new
edge joins two of its points. The probability that some later edge does so is at most `L² s / m`,
when `s` edges are added to a graph with `m` missing edges. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N d : ℕ}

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
