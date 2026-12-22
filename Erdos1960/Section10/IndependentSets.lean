module

public import Erdos1960.Model.Prob
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 10: independent sets of points and colourings

A colouring of `n` points by `h` colours has a class of at least `n/h` points. When `h = n/k` and no
`k + 1` points are independent, all the classes have `k` points, so that there are at least `n/k`
sets of `k` independent points. The bound of the mean number of the complete subgraphs of order `k`,
applied to the complementary graph, shows that this event is rare near the complete graph. -/

@[expose] public section

namespace Erdos1960.Remarks

open Finset

variable {n N k h : ℕ}

/-- When the points can be coloured by `h` colours, one of the classes has at least `n / h`
points. -/
theorem exists_indepSet_card_ge {G : SimpleGraph (Fin n)} (hh : 0 < h) (hG : G.Colorable h) :
    ∃ s : Finset (Fin n), G.IsIndepSet s ∧ (n : ℝ) / h ≤ s.card := by
  classical
  obtain ⟨C⟩ := hG
  have := Fin.pos_iff_nonempty.1 hh
  have h1 : ∑ c : Fin h, (n : ℝ) / h ≤ ∑ c : Fin h, (#{v | C v = c} : ℝ) := by
    rw [← Nat.cast_sum, ← card_eq_sum_card_fiberwise (f := C) (t := univ) fun _ _ => mem_univ _]
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, card_univ, Fintype.card_fin]
    exact (mul_div_cancel₀ _ (by exact_mod_cast hh.ne')).le
  obtain ⟨c, -, hc⟩ := exists_le_of_sum_le univ_nonempty h1
  refine ⟨_, ?_, hc⟩
  have h2 := C.isIndepSet_colorClass c
  convert h2 using 1
  ext v
  simp [SimpleGraph.Coloring.colorClass]

/-- When the points can be coloured by `h = n/k` colours and no `k + 1` points are independent, each
class has `k` points, and there are at least `n/k` sets of `k` independent points. -/
theorem card_isNIndepSet_ge {G : SimpleGraph (Fin n)} (hk : 0 < k) (hG : G.Colorable h)
    (hh : (h : ℝ) = n / k) (hno : ¬ ∃ s, G.IsNIndepSet (k + 1) s) :
    (n : ℝ) / k ≤ {s : Finset (Fin n) | G.IsNIndepSet k s}.ncard := by
  classical
  obtain ⟨C⟩ := hG
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hhk : h * k = n := by
    rw [eq_div_iff hk'.ne'] at hh
    exact_mod_cast hh
  set F : Fin h → Finset (Fin n) := fun c => {v | C v = c} with hF
  have hind : ∀ c, G.IsIndepSet (F c : Set (Fin n)) := fun c => by
    have h2 := C.isIndepSet_colorClass c
    convert h2 using 1
    ext v
    simp [F, SimpleGraph.Coloring.colorClass]
  have hle : ∀ c, #(F c) ≤ k := by
    intro c
    by_contra hlt
    obtain ⟨s, hs, hsk⟩ := exists_subset_card_eq (not_le.1 hlt : k + 1 ≤ #(F c))
    exact hno ⟨s, (hind c).mono (by exact_mod_cast hs), hsk⟩
  have hsum : ∑ c, #(F c) = n := by
    rw [← card_eq_sum_card_fiberwise (f := C) (t := univ) fun _ _ => mem_univ _, card_univ,
      Fintype.card_fin]
  have heq : ∀ c, #(F c) = k := by
    have h1 : ∑ c, #(F c) = ∑ _c : Fin h, k := by
      rw [hsum, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hhk]
    exact fun c => (sum_eq_sum_iff_of_le fun c _ => hle c).1 h1 c (mem_univ c)
  have hinj : Function.Injective F := by
    intro c c' hcc
    obtain ⟨v, hv⟩ := card_pos.1 (hk.trans_eq (heq c).symm)
    have hv' : v ∈ F c' := hcc ▸ hv
    exact (mem_filter.1 hv).2.symm.trans (mem_filter.1 hv').2
  have hcard : h ≤ {s : Finset (Fin n) | G.IsNIndepSet k s}.ncard := by
    have h1 : ((univ.image F : Finset _) : Set (Finset (Fin n))) ⊆
        {s : Finset (Fin n) | G.IsNIndepSet k s} := by
      intro s hs
      obtain ⟨c, -, rfl⟩ := mem_image.1 (mem_coe.1 hs)
      exact ⟨hind c, heq c⟩
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    rwa [Set.ncard_coe_finset, card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at h2
  rw [← hh]
  exact_mod_cast hcard

/-- The mean number of the complete subgraphs of order `k` is at most
`n^k (N / binom(n, 2))^{k(k-1)/2}`. -/
theorem mean_ncard_isNClique_le (h : N ≤ n.choose 2) :
    mean n N (fun G => ({s : Finset (Fin n) | G.IsNClique k s}.ncard : ℝ)) ≤
      (n : ℝ) ^ k * ((N : ℝ) / n.choose 2) ^ k.choose 2 := by
  classical
  have h1 := mean_card (n := n) (N := N) (powersetCard k univ)
    fun (s : Finset (Fin n)) G => G.IsClique (s : Set (Fin n))
  have h2 : mean n N (fun G => ({s : Finset (Fin n) | G.IsNClique k s}.ncard : ℝ)) =
      ∑ s ∈ powersetCard k (univ : Finset (Fin n)),
        prob n N fun G => G.IsClique (s : Set (Fin n)) := by
    refine Eq.trans (mean_congr fun G _ => ?_) h1
    rw [← Set.ncard_coe_finset]
    congr 2
    ext s
    simp [SimpleGraph.isNClique_iff, and_comm]
  rw [h2]
  have h3 : ∀ s ∈ powersetCard k (univ : Finset (Fin n)),
      prob n N (fun G => G.IsClique (s : Set (Fin n))) ≤
        ((N : ℝ) / n.choose 2) ^ k.choose 2 := by
    intro s hs
    have hsk := (mem_powersetCard.1 hs).2
    set f := s.orderEmbOfFin hsk with hf
    set S : Finset (Sym2 (Fin n)) := (pairs k).image (Sym2.map f) with hS
    have hSc : #S = k.choose 2 := by
      rw [hS, card_image_of_injective _ (Sym2.map.injective f.injective), card_pairs]
    have hSp : S ⊆ pairs n := by
      intro e he
      obtain ⟨e', he', rfl⟩ := mem_image.1 he
      rw [mem_pairs] at he' ⊢
      rwa [Sym2.isDiag_map f.injective]
    rw [← hSc]
    refine (prob_mono fun G _ hG => ?_).trans (prob_subset_le hSp h)
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 (mem_coe.1 he)
    induction e' with
    | _ a b =>
      rw [mem_pairs, Sym2.mk_isDiag_iff] at he'
      exact hG (s.orderEmbOfFin_mem hsk a) (s.orderEmbOfFin_mem hsk b) (f.injective.ne he')
  refine (sum_le_card_nsmul _ _ _ h3).trans ?_
  rw [card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.choose_le_pow n k) (by positivity)

end Erdos1960.Remarks
