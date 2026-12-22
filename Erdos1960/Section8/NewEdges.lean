module

public import Erdos1960.Model.Evolution

/-! # Section 8: new edges in several stages

When the graph after some steps is known, the next edges are a random set of the pairs that are not
yet edges. If this set is chosen in two stages, the second stage meets given sets of pairs, which
may depend on the first stage, when these sets are large. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- A pair of different points is new when it is not an edge. -/
theorem mem_newPairs {G : SimpleGraph (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ newPairs G ↔ ¬ e.IsDiag ∧ e ∉ G.edgeSet := by
  classical
  rw [newPairs, mem_filter, mem_pairs]

/-- The probability of an event for the next `s` edges, as a quotient of two numbers of sets. -/
theorem probNew_eq (s : ℕ) (G : SimpleGraph (Fin n)) (B : Finset (Sym2 (Fin n)) → Prop)
    [DecidablePred B] : probNew s G B =
      (#{S ∈ (newPairs G).powersetCard s | B S} : ℝ) / (#(newPairs G)).choose s := by
  rw [probNew, card_powersetCard]
  congr!

/-- The probability of the opposite event, for the next `s` edges. -/
theorem probNew_not {s : ℕ} {G : SimpleGraph (Fin n)} (hs : s ≤ #(newPairs G))
    (B : Finset (Sym2 (Fin n)) → Prop) : probNew s G (fun S => ¬ B S) = 1 - probNew s G B := by
  classical
  have h : (0 : ℝ) < #((newPairs G).powersetCard s) := by
    rw [card_powersetCard]; exact_mod_cast Nat.choose_pos hs
  rw [probNew, probNew, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq h.ne']
  have := card_filter_add_card_filter_not (s := (newPairs G).powersetCard s) B
  rw [add_comm]
  exact_mod_cast by convert this

/-! ### Pairs between two sets of points -/

/-- The pairs with one point in `A` and the other one in `B`. -/
def between (A B : Finset (Fin n)) : Finset (Sym2 (Fin n)) :=
  (A ×ˢ B).image fun p => s(p.1, p.2)

/-- The elements of `between A B`. -/
theorem mem_between {A B : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ between A B ↔ ∃ a ∈ A, ∃ b ∈ B, s(a, b) = e := by
  simp [between, and_assoc]

/-- There are `|A| |B|` pairs between two disjoint sets `A` and `B`. -/
theorem card_between {A B : Finset (Fin n)} (h : Disjoint A B) : #(between A B) = #A * #B := by
  rw [between, card_image_of_injOn, card_product]
  rintro ⟨a, b⟩ hab ⟨a', b'⟩ hab' he
  simp only [coe_product, Set.mem_prod, mem_coe] at hab hab'
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exact absurd hab.1 (fun ha => disjoint_left.1 h ha ((show a = b' from h1) ▸ hab'.2))

/-! ### Two stages -/

/-- The pairs that are not yet edges after the new edges `S`. -/
theorem newPairs_sup {G : SimpleGraph (Fin n)} (S : Finset (Sym2 (Fin n))) :
    newPairs (G ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n)))) = newPairs G \ S := by
  classical
  ext e
  rw [mem_sdiff, mem_newPairs, mem_newPairs, SimpleGraph.edgeSet_sup,
    SimpleGraph.edgeSet_fromEdgeSet]
  simp only [Set.mem_union, Set.mem_sdiff, mem_coe, Sym2.mem_diagSet]
  tauto

open Classical in
/-- A set of `s + s'` pairs is chosen in two stages: first `s` pairs and then `s'` other pairs. -/
theorem card_powersetCard_add_mul {α : Type*} (A : Finset α) (s s' : ℕ)
    (D : Finset α → Prop) :
    #{T ∈ A.powersetCard (s + s') | D T} * (s + s').choose s =
      ∑ S ∈ A.powersetCard s, #{S' ∈ (A \ S).powersetCard s' | D (S ∪ S')} := by
  rw [← card_sigma, ← smul_eq_mul, ← sum_const]
  have h1 : ∑ T ∈ {T ∈ A.powersetCard (s + s') | D T}, (s + s').choose s =
      ∑ T ∈ {T ∈ A.powersetCard (s + s') | D T}, #(T.powersetCard s) :=
    sum_congr rfl fun T hT => by
      rw [card_powersetCard, (mem_powersetCard.1 (mem_filter.1 hT).1).2]
  rw [h1, ← card_sigma]
  refine card_nbij' (fun p => ⟨p.2, p.1 \ p.2⟩) (fun p => ⟨p.1 ∪ p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨T, S⟩ h
    simp only [mem_coe, mem_sigma, mem_filter, mem_powersetCard] at h ⊢
    obtain ⟨⟨⟨hT, hTc⟩, hD⟩, hS, hSc⟩ := h
    refine ⟨⟨hS.trans hT, hSc⟩, ⟨sdiff_subset_sdiff hT le_rfl, ?_⟩, ?_⟩
    · rw [card_sdiff_of_subset hS]; omega
    · rwa [union_sdiff_of_subset hS]
  · rintro ⟨S, S'⟩ h
    simp only [mem_coe, mem_sigma, mem_filter, mem_powersetCard] at h ⊢
    obtain ⟨⟨hS, hSc⟩, ⟨hS', hSc'⟩, hD⟩ := h
    have hd : Disjoint S S' := disjoint_left.2 fun e he he' => (mem_sdiff.1 (hS' he')).2 he
    exact ⟨⟨⟨union_subset hS (hS'.trans sdiff_subset), by rw [card_union_of_disjoint hd]; omega⟩,
      hD⟩, subset_union_left, hSc⟩
  · rintro ⟨T, S⟩ h
    simp only [mem_coe, mem_sigma, mem_filter, mem_powersetCard] at h
    simp only [union_sdiff_of_subset h.2.1]
  · rintro ⟨S, S'⟩ h
    simp only [mem_coe, mem_sigma, mem_filter, mem_powersetCard] at h
    have hd : Disjoint S S' := disjoint_left.2 fun e he he' => (mem_sdiff.1 (h.2.1.1 he')).2 he
    simp only [union_sdiff_cancel_left hd]

/-- **New edges in two stages.** Suppose that, whenever the first `s` new edges have the property
`P`, there are at most `K` sets of at least `ϱ` pairs such that `Q` holds as soon as the new edges
meet each of them. Then `Q` fails after `s + s'` new edges with a probability which is at most the
probability that `P` fails after `s` new edges, and `K e^{-s' ϱ / binom(n, 2)}`. -/
theorem probNew_add_le {G : SimpleGraph (Fin n)} {s s' : ℕ} (h : s + s' ≤ #(newPairs G))
    {P Q : Finset (Sym2 (Fin n)) → Prop} {K ϱ : ℝ}
    (H : ∀ S ⊆ newPairs G, #S = s → P S → ∃ 𝓡 : Finset (Finset (Sym2 (Fin n))), (#𝓡 : ℝ) ≤ K ∧
      (∀ R ∈ 𝓡, R ⊆ newPairs G ∧ ϱ ≤ #R) ∧ ∀ S' ⊆ newPairs G, S ⊆ S' →
        (∀ R ∈ 𝓡, ¬ Disjoint S' R) → Q S') (hK : 0 ≤ K) :
    probNew (s + s') G (fun S => ¬ Q S) ≤
      probNew s G (fun S => ¬ P S) + K * Real.exp (-(s' * ϱ / n.choose 2)) := by
  classical
  set A := newPairs G with hA
  set q := K * Real.exp (-(s' * ϱ / n.choose 2)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hs : s ≤ #A := by omega
  -- the second stage, for each choice of the first one
  have h2 : ∀ S ∈ A.powersetCard s, (#{S' ∈ (A \ S).powersetCard s' | ¬ Q (S ∪ S')} : ℝ) ≤
      ((if ¬ P S then 1 else 0) + q) * ((#A - s).choose s' : ℕ) := by
    intro S hS
    obtain ⟨hSA, hSc⟩ := mem_powersetCard.1 hS
    have hc : #((A \ S).powersetCard s') = (#A - s).choose s' := by
      rw [card_powersetCard, card_sdiff_of_subset hSA, hSc]
    have hpos : (0 : ℝ) < ((#A - s).choose s' : ℕ) := by
      exact_mod_cast Nat.choose_pos (by omega)
    by_cases hP : P S
    · obtain ⟨𝓡, h𝓡, h𝓡', hQ⟩ := H S hSA hSc hP
      set G' := G ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))) with hG'
      have hnew : newPairs G' = A \ S := newPairs_sup S
      have h3 : probNew s' G' (fun S' => ¬ Q (S ∪ S')) ≤ q := by
        calc probNew s' G' (fun S' => ¬ Q (S ∪ S'))
            ≤ probNew s' G' (fun S' => ∃ R ∈ 𝓡, Disjoint (S ∪ S') R) := by
              refine probNew_mono fun S' _ hS' hnQ => ?_
              by_contra hne
              push Not at hne
              rw [hnew] at hS'
              exact hnQ (hQ _ (union_subset hSA (hS'.trans sdiff_subset)) subset_union_left hne)
          _ ≤ ∑ R ∈ 𝓡, probNew s' G' (fun S' => Disjoint (S ∪ S') R) :=
              probNew_exists_le _ _ _ _
          _ ≤ ∑ _R ∈ 𝓡, Real.exp (-(s' * ϱ / n.choose 2)) := by
              refine sum_le_sum fun R hR => ?_
              obtain ⟨hRA, hRc⟩ := h𝓡' R hR
              by_cases hd : Disjoint S R
              · have hRn : R ⊆ newPairs G' := by
                  rw [hnew]
                  exact fun e he => mem_sdiff.2 ⟨hRA he, fun he' => disjoint_left.1 hd he' he⟩
                refine (probNew_mono fun S' _ _ hS' =>
                  (disjoint_union_left.1 hS').2).trans ((probNew_disjoint_le hRn s').trans ?_)
                gcongr
              · refine le_trans (le_of_eq ?_) (Real.exp_nonneg _)
                have : ∀ S' : Finset (Sym2 (Fin n)), ¬ Disjoint (S ∪ S') R := fun S' h =>
                  hd (disjoint_union_left.1 h).1
                simp [probNew, this]
          _ ≤ q := by
              rw [sum_const, nsmul_eq_mul, hq]
              gcongr
      rw [probNew_eq, hnew, ← card_powersetCard, hc, div_le_iff₀ hpos] at h3
      simpa only [hP, not_true_eq_false, ite_false, zero_add] using h3
    · simp only [hP, not_false_eq_true, ite_true]
      rw [← hc]
      have : (#{S' ∈ (A \ S).powersetCard s' | ¬ Q (S ∪ S')} : ℝ) ≤
        #((A \ S).powersetCard s') := by exact_mod_cast card_filter_le _ _
      nlinarith [(Nat.cast_nonneg #((A \ S).powersetCard s') : (0 : ℝ) ≤ _)]
  have h3 : ((#{T ∈ A.powersetCard (s + s') | ¬ Q T} : ℝ)) * ((s + s').choose s : ℕ) ≤
      (#{S ∈ A.powersetCard s | ¬ P S} + q * (#A).choose s) * ((#A - s).choose s' : ℕ) := by
    have := card_powersetCard_add_mul A s s' fun T => ¬ Q T
    calc ((#{T ∈ A.powersetCard (s + s') | ¬ Q T} : ℝ)) * ((s + s').choose s : ℕ)
        = ∑ S ∈ A.powersetCard s, (#{S' ∈ (A \ S).powersetCard s' | ¬ Q (S ∪ S')} : ℝ) := by
          exact_mod_cast by convert this
      _ ≤ ∑ S ∈ A.powersetCard s, ((if ¬ P S then 1 else 0) + q) * ((#A - s).choose s' : ℕ) :=
          sum_le_sum h2
      _ = _ := by
          rw [← sum_mul, sum_add_distrib, sum_boole, sum_const, card_powersetCard, nsmul_eq_mul]
          ring
  have h4 : (#A).choose (s + s') * (s + s').choose s = (#A).choose s * (#A - s).choose s' := by
    have := Nat.choose_mul (n := #A) (k := s + s') (s := s) (Nat.le_add_right _ _)
    rwa [Nat.add_sub_cancel_left] at this
  have h5 : (0 : ℝ) < (#A).choose (s + s') := by exact_mod_cast Nat.choose_pos h
  have h6 : (0 : ℝ) < (#A).choose s := by exact_mod_cast Nat.choose_pos hs
  have h7 : (0 : ℝ) < (s + s').choose s := by exact_mod_cast Nat.choose_pos (Nat.le_add_right _ _)
  rw [probNew_eq, probNew_eq, ← hA, div_add' _ _ _ h6.ne', div_le_div_iff₀ h5 h6]
  have h4' : ((#A).choose (s + s') : ℝ) * (s + s').choose s =
      (#A).choose s * (#A - s).choose s' := by exact_mod_cast h4
  refine le_of_mul_le_mul_right ?_ h7
  calc (#{T ∈ A.powersetCard (s + s') | ¬ Q T} : ℝ) * (#A).choose s * (s + s').choose s
      = (#{T ∈ A.powersetCard (s + s') | ¬ Q T} : ℝ) * (s + s').choose s * (#A).choose s := by ring
    _ ≤ (#{S ∈ A.powersetCard s | ¬ P S} + q * (#A).choose s) * ((#A - s).choose s' : ℕ) *
        (#A).choose s := by gcongr
    _ = (#{S ∈ A.powersetCard s | ¬ P S} + q * (#A).choose s) *
        ((#A).choose s * (#A - s).choose s') := by ring
    _ = _ := by rw [← h4']; ring

end Erdos1960
