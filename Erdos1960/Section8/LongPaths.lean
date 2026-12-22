module

public import Erdos1960.Model.Prob
public import Erdos1960.Section8.JoinedPaths

/-! # Section 8: long shortest paths

The mean number of the paths with `l` edges is at most `n (n N / binom(n, 2))^l`. It is small for
`N < n/2` when `l` is large against `n / (n - 2N)`. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- The probability that two points of `Γ_{n,N}` have a finite distance greater than `l` is at most
the mean number of the paths with `l` edges. -/
theorem prob_lt_dist_le (h : N ≤ n.choose 2) (l : ℕ) :
    prob n N (fun G => ∃ u v, l < G.dist u v) ≤
      (n : ℝ) ^ (l + 1) * ((N : ℝ) / n.choose 2) ^ l := by
  classical
  let E : (Fin (l + 1) → Fin n) → Finset (Sym2 (Fin n)) := fun f =>
    univ.image fun i : Fin l => s(f i.castSucc, f i.succ)
  have hE : ∀ f, Function.Injective f → #(E f) = l ∧ E f ⊆ pairs n := by
    intro f hf
    constructor
    · rw [card_image_of_injective, card_univ, Fintype.card_fin]
      intro i j hij
      rcases Sym2.eq_iff.1 hij with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective l (hf h1)
      · have h1 := congrArg Fin.val (hf h1)
        have h2 := congrArg Fin.val (hf h2)
        simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
        omega
    · intro e he
      obtain ⟨i, -, rfl⟩ := mem_image.1 he
      rw [mem_pairs, Sym2.mk_isDiag_iff]
      exact fun h => absurd (congrArg Fin.val (hf h)) (by simp)
  calc prob n N (fun G => ∃ u v, l < G.dist u v)
      ≤ prob n N (fun G => ∃ f ∈ (univ : Finset (Fin (l + 1) → Fin n)).filter Function.Injective,
          (E f : Set (Sym2 (Fin n))) ⊆ G.edgeSet) := by
        refine prob_mono fun G _ => ?_
        rintro ⟨u, v, huv⟩
        have hr : G.Reachable u v := SimpleGraph.Reachable.of_dist_ne_zero (by omega)
        refine ⟨fun i => geodesic G u v i.val, mem_filter.2 ⟨mem_univ _, ?_⟩, ?_⟩
        · intro i j hij
          have h1 := congrArg (G.dist u) hij
          simp only at h1
          rw [dist_geodesic hr (by omega), dist_geodesic hr (by omega)] at h1
          exact Fin.ext h1
        · intro e he
          obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 he)
          exact (geodesic_adj hr (by simp only [Fin.val_castSucc]; omega)
            (by simp only [Fin.val_succ]; omega)).2 (Or.inl (by simp))
    _ ≤ ∑ f ∈ (univ : Finset (Fin (l + 1) → Fin n)).filter Function.Injective,
          prob n N (fun G => (E f : Set (Sym2 (Fin n))) ⊆ G.edgeSet) := prob_exists_le _ _
    _ ≤ ∑ _f ∈ (univ : Finset (Fin (l + 1) → Fin n)).filter Function.Injective,
          ((N : ℝ) / n.choose 2) ^ l := by
        refine sum_le_sum fun f hf => ?_
        obtain ⟨h1, h2⟩ := hE f (mem_filter.1 hf).2
        exact (prob_subset_le h2 h).trans (by rw [h1])
    _ ≤ (n : ℝ) ^ (l + 1) * ((N : ℝ) / n.choose 2) ^ l := by
        rw [sum_const, nsmul_eq_mul]
        gcongr
        refine (Nat.cast_le.2 (card_filter_le _ _)).trans (le_of_eq ?_)
        rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        push_cast; ring

end Erdos1960
