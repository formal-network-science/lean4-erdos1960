module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Card

/-! # Graphs that can be drawn on one side of a line

The points of a graph are put on a line in such an order that no two edges `ab` and `cd` interleave:
`a < c < b < d` does not occur. The edges can then be drawn on one side of the line without
crossings.

* `SimpleGraph.Connected.exists_parent`: the edges of a connected graph with at most as many edges
  as points are of the form `{x, f x}`, for a map `f` of the points.
* `SimpleGraph.exists_not_interleave`: the points of a finite set with a map `f` can be numbered so
  that no two pairs `{x, f x}` interleave.
-/

@[expose] public section

variable {V : Type*}

namespace SimpleGraph

/-- The edges of a tree are of the form `{x, f x}`, where `f x` is the next point on the path from
`x` to a given point `r`, and `f r = r`. -/
theorem IsTree.exists_parent {G : SimpleGraph V} (h : G.IsTree) (r : V) :
    ∃ f : V → V, f r = r ∧ ∀ u v, G.Adj u v → v = f u ∨ u = f v := by
  classical
  choose p hp hp' using fun x => h.existsUnique_path x r
  refine ⟨fun x => (p x).snd, ?_, fun u v huv => ?_⟩
  · change (p r).snd = r
    rw [← hp' r Walk.nil Walk.IsPath.nil]; simp
  · by_cases hu : u ∈ (p v).support
    · right
      have h1 : (p v).takeUntil u hu = Walk.cons huv.symm Walk.nil :=
        (h.existsUnique_path v u).unique ((hp v).takeUntil hu) (by simp [huv.ne'])
      have h2 := Walk.snd_takeUntil huv.ne (p v) hu
      rw [h1] at h2
      simpa using h2
    · left
      have := hp' u (Walk.cons huv (p v)) ((Walk.cons_isPath_iff _ _).2 ⟨hp v, hu⟩)
      change v = (p u).snd
      rw [← this]; simp

/-- The edges of a connected graph with at most as many edges as points are of the form `{x, f x}`,
for a map `f` of the points: a spanning tree is directed to an end of the edge that it lacks, if
there is one, and this end to the other. -/
theorem Connected.exists_parent [Finite V] {G : SimpleGraph V} (h : G.Connected)
    (hE : G.edgeSet.ncard ≤ Nat.card V) : ∃ f : V → V, ∀ u v, G.Adj u v → v = f u ∨ u = f v := by
  classical
  obtain ⟨T, hTG, hT⟩ := h.exists_isTree_le
  have hcard := hT.ncard_edgeSet_add_one
  have hsub : T.edgeSet ⊆ G.edgeSet := edgeSet_mono hTG
  have hdiff : (G.edgeSet \ T.edgeSet).ncard ≤ 1 := by
    rw [Set.ncard_sdiff hsub (Set.toFinite _)]; omega
  have hrs : ∃ r s, ∀ u v, G.Adj u v → T.Adj u v ∨ s(u, v) = s(r, s) := by
    by_cases hne : (G.edgeSet \ T.edgeSet).Nonempty
    · obtain ⟨e, he⟩ := hne
      induction e using Sym2.ind with | _ r s =>
      refine ⟨r, s, fun u v huv => ?_⟩
      by_cases hTuv : T.Adj u v
      · exact Or.inl hTuv
      · exact Or.inr ((Set.ncard_le_one (Set.toFinite _)).1 hdiff _ ⟨huv, hTuv⟩ _ he)
    · obtain ⟨r⟩ := h.nonempty
      refine ⟨r, r, fun u v huv => Or.inl ?_⟩
      by_contra hTuv
      exact hne ⟨s(u, v), huv, hTuv⟩
  obtain ⟨r, s, hrs⟩ := hrs
  obtain ⟨f, hfr, hf⟩ := hT.exists_parent r
  refine ⟨Function.update f r s, fun u v huv => ?_⟩
  rcases hrs u v huv with hT' | he
  · have hne := hT'.ne
    rcases hf u v hT' with h' | h'
    · left
      rw [Function.update_of_ne (fun hu => hne ?_), h']
      rw [h', hu, hfr]
    · right
      rw [Function.update_of_ne (fun hu => hne ?_), h']
      rw [h', hu, hfr]
  · rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The pairs `{a, b}` and `{c, d}` interleave in the numbering `q`. -/
def Interleave (q : V → ℤ) (a b c d : V) : Prop :=
  q a < q c ∧ q c < q b ∧ q b < q d

/-- The points of a finite set that a map `f` maps to itself can be numbered so that no two pairs
`{x, f x}` interleave.

A point `v` that is not a value of `f` gets a number next to the one of `f v`. If every point of the
set is a value of `f`, then `f` permutes the set; a point `v` with `f a = v ≠ f v` is removed, `f v`
becomes the value at `a`, and `v` gets a number next to the one of `a`, on the side that depends on
the place of the point that `f` maps to `a`. -/
theorem exists_not_interleave [Finite V] : ∀ (S : Finset V) (f : V → V), (∀ x ∈ S, f x ∈ S) →
    ∃ q : V → ℤ, Set.InjOn q S ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, (b = f a ∨ a = f b) →
      (d = f c ∨ c = f d) → ¬ Interleave q a b c d := by
  classical
  intro S
  induction S using Finset.strongInduction with | _ S ih =>
  intro f hf
  by_cases hsurj : ∀ v ∈ S, ∃ x ∈ S, f x = v
  · by_cases hfix : ∀ v ∈ S, f v = v
    · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin V
      refine ⟨fun v => (e v : ℕ), fun a _ b _ hab => ?_, fun a ha b hb c _ d _ hab _ h => ?_⟩
      · exact e.injective (Fin.ext (Int.ofNat_injective hab))
      · have : a = b := by
          rcases hab with h | h
          exacts [(h.trans (hfix a ha)).symm, h.trans (hfix b hb)]
        subst this
        exact absurd (h.1.trans h.2.1) (lt_irrefl _)
    · push Not at hfix
      obtain ⟨v, hv, hfv⟩ := hfix
      have hinj : ∀ x ∈ S, ∀ y ∈ S, f x = f y → x = y := fun x hx y hy h =>
        Finset.injOn_of_surjOn_of_card_le f hf (fun v hv => hsurj v hv) le_rfl hx hy h
      obtain ⟨a₀, ha₀, hfa₀⟩ := hsurj v hv
      obtain ⟨a₁, ha₁, hfa₁⟩ := hsurj a₀ ha₀
      have ha₀v : a₀ ≠ v := fun h => hfv (by rw [← h, hfa₀, h])
      let g : V → V := fun x => if x = a₀ then f v else f x
      obtain ⟨q, hq, hcr⟩ := ih (S.erase v) (Finset.erase_ssubset hv) g fun x hx => by
        have hx' := Finset.mem_erase.1 hx
        simp only [g]
        split_ifs with h
        · exact Finset.mem_erase.2 ⟨hfv, hf v hv⟩
        · refine Finset.mem_erase.2 ⟨fun h' => h (hinj x hx'.2 a₀ ha₀ (h'.trans hfa₀.symm)),
            hf x hx'.2⟩
      simp only [Finset.mem_erase] at hcr
      -- The pairs `{x, f x}`.
      have hE : ∀ a ∈ S, ∀ b ∈ S, (b = f a ∨ a = f b) → (a = v ∧ (b = f v ∨ b = a₀)) ∨
          (b = v ∧ (a = f v ∨ a = a₀)) ∨ (a ≠ v ∧ b ≠ v ∧ (b = g a ∨ a = g b) ∧
            (a = a₀ → b = a₁) ∧ (b = a₀ → a = a₁)) := by
        intro a ha b hb hab
        simp only [g]
        by_cases hav : a = v
        · grind
        · by_cases hbv : b = v
          · grind
          · grind
      -- The numbers of `a₀`, `f v` and `a₁` decide on which side of `a₀` the point `v` is put.
      obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧
          ((q a₀ < q (f v) → (δ = -1 ↔ q a₀ < q a₁ ∧ q a₁ < q (f v))) ∧
            (q (f v) < q a₀ → (δ = 1 ↔ q (f v) < q a₁ ∧ q a₁ < q a₀))) := by
        by_cases h1 : q a₀ < q (f v)
        · by_cases h2 : q a₀ < q a₁ ∧ q a₁ < q (f v)
          · exact ⟨-1, Or.inr rfl, by omega⟩
          · exact ⟨1, Or.inl rfl, by omega⟩
        · by_cases h2 : q (f v) < q a₁ ∧ q a₁ < q a₀
          · exact ⟨1, Or.inl rfl, by omega⟩
          · exact ⟨-1, Or.inr rfl, by omega⟩
      let q' : V → ℤ := fun x => if x = v then 3 * q a₀ + δ else 3 * q x
      have hqv : q' v = 3 * q a₀ + δ := by simp [q']
      have hqne : ∀ x, x ≠ v → q' x = 3 * q x := fun x hx => by simp [q', hx]
      have hq₀ : ∀ x ∈ S, x ≠ v → x ≠ a₀ → q x ≠ q a₀ := fun x hx hxv hx₀ h =>
        hx₀ (hq (by simp_all) (by simp_all) h)
      have hg₀ : f v = g a₀ := by simp [g]
      refine ⟨q', ?_, ?_⟩
      · intro a ha b hb hab
        simp only [q'] at hab
        split_ifs at hab with h1 h2 h2
        · rw [h1, h2]
        · omega
        · omega
        · exact hq (by simp_all) (by simp_all) (by omega)
      · intro a ha b hb c hc d hd hab hcd ⟨h1, h2, h3⟩
        have hbS := hf v hv
        have h₀ := hqne a₀ ha₀v
        have hv₀ := hqne (f v) hfv
        -- A pair `{c, d}` without `v` and the pair `{v, f v}`.
        have key : ∀ c ∈ S, ∀ d ∈ S, c ≠ v → d ≠ v → (d = g c ∨ c = g d) → (c = a₀ → d = a₁) →
            (d = a₀ → c = a₁) → ¬ Interleave q' v (f v) c d ∧ ¬ Interleave q' (f v) v c d ∧
              ¬ Interleave q' c d v (f v) ∧ ¬ Interleave q' c d (f v) v := by
          intro c hc d hd hcv hdv hcd hc₁ hd₁
          have i1 := hcr a₀ ⟨ha₀v, ha₀⟩ (f v) ⟨hfv, hbS⟩ c ⟨hcv, hc⟩ d ⟨hdv, hd⟩ (Or.inl hg₀) hcd
          have i2 := hcr (f v) ⟨hfv, hbS⟩ a₀ ⟨ha₀v, ha₀⟩ c ⟨hcv, hc⟩ d ⟨hdv, hd⟩ (Or.inr hg₀) hcd
          have i3 := hcr c ⟨hcv, hc⟩ d ⟨hdv, hd⟩ a₀ ⟨ha₀v, ha₀⟩ (f v) ⟨hfv, hbS⟩ hcd (Or.inl hg₀)
          have i4 := hcr c ⟨hcv, hc⟩ d ⟨hdv, hd⟩ (f v) ⟨hfv, hbS⟩ a₀ ⟨ha₀v, ha₀⟩ hcd (Or.inr hg₀)
          have hc₂ := hq₀ c hc hcv
          have hd₂ := hq₀ d hd hdv
          simp only [Interleave, hqv, hqne c hcv, hqne d hdv, hv₀] at i1 i2 i3 i4 ⊢
          by_cases hc₀ : c = a₀
          · have := hc₁ hc₀
            subst hc₀ this
            omega
          · by_cases hd₀ : d = a₀
            · have := hd₁ hd₀
              subst hd₀ this
              omega
            · have := hc₂ hc₀
              have := hd₂ hd₀
              omega
        -- No number lies between those of `v` and `a₀`.
        have hnear : ∀ x ∈ S, x ≠ v → ¬ (q' v < q' x ∧ q' x < q' a₀) ∧
            ¬ (q' a₀ < q' x ∧ q' x < q' v) := by
          intro x _ hxv
          rw [hqne x hxv]
          omega
        rcases hE a ha b hb hab with ⟨hav, hb'⟩ | ⟨hbv, ha'⟩ | ⟨hav, hbv, hab', ha₂, hb₂⟩
        · have hcv : c ≠ v := by rintro rfl; rw [hav] at h1; omega
          have hdv : d ≠ v := by rintro rfl; rw [hav] at h1; omega
          rw [hav] at h1
          rcases hb' with rfl | rfl
          · rcases hE c hc d hd hcd with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, hcd', hc₂, hd₂⟩
            exacts [hcv h, hdv h, (key c hc d hd hcv hdv hcd' hc₂ hd₂).1 ⟨h1, h2, h3⟩]
          · exact (hnear c hc hcv).1 ⟨h1, h2⟩
        · have hcv : c ≠ v := by rintro rfl; rw [hbv] at h2; omega
          have hdv : d ≠ v := by rintro rfl; rw [hbv] at h3; omega
          rw [hbv] at h2 h3
          rcases ha' with rfl | rfl
          · rcases hE c hc d hd hcd with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, hcd', hc₂, hd₂⟩
            exacts [hcv h, hdv h, (key c hc d hd hcv hdv hcd' hc₂ hd₂).2.1 ⟨h1, h2, h3⟩]
          · exact (hnear c hc hcv).2 ⟨h1, h2⟩
        · rcases hE c hc d hd hcd with ⟨hcv, hd'⟩ | ⟨hdv, hc'⟩ | ⟨hcv, hdv, hcd', -, -⟩
          · rw [hcv] at h1 h2
            rcases hd' with rfl | rfl
            · exact (key a ha b hb hav hbv hab' ha₂ hb₂).2.2.1 ⟨h1, h2, h3⟩
            · exact (hnear b hb hbv).1 ⟨h2, h3⟩
          · rw [hdv] at h3
            rcases hc' with rfl | rfl
            · exact (key a ha b hb hav hbv hab' ha₂ hb₂).2.2.2 ⟨h1, h2, h3⟩
            · exact (hnear b hb hbv).2 ⟨h2, h3⟩
          · rw [hqne a hav, hqne c hcv] at h1
            rw [hqne b hbv, hqne c hcv] at h2
            rw [hqne b hbv, hqne d hdv] at h3
            exact hcr a ⟨hav, ha⟩ b ⟨hbv, hb⟩ c ⟨hcv, hc⟩ d ⟨hdv, hd⟩ hab' hcd'
              ⟨by omega, by omega, by omega⟩
  · push Not at hsurj
    obtain ⟨v, hv, hvf⟩ := hsurj
    obtain ⟨q, hq, hcr⟩ := ih (S.erase v) (Finset.erase_ssubset hv) f fun x hx =>
      Finset.mem_erase.2 ⟨hvf x (Finset.mem_of_mem_erase hx), hf x (Finset.mem_of_mem_erase hx)⟩
    simp only [Finset.mem_erase] at hcr
    let q' : V → ℤ := fun x => if x = v then 3 * q (f v) + 1 else 3 * q x
    have hqv : q' v = 3 * q (f v) + 1 := by simp [q']
    have hqne : ∀ x, x ≠ v → q' x = 3 * q x := fun x hx => by simp [q', hx]
    have hu := hqne (f v) (hvf v hv)
    refine ⟨q', ?_, ?_⟩
    · intro a ha b hb hab
      simp only [q'] at hab
      split_ifs at hab with h1 h2 h2
      · rw [h1, h2]
      · omega
      · omega
      · exact hq (by simp_all) (by simp_all) (by omega)
    · intro a ha b hb c hc d hd hab hcd ⟨h1, h2, h3⟩
      have hE : ∀ x ∈ S, ∀ y ∈ S, (y = f x ∨ x = f y) → x = v → y = f v := by grind
      by_cases hav : a = v
      · have := hE a ha b hb hab hav
        subst hav this
        by_cases hcv : c = a
        · rw [hcv] at h1; omega
        · rw [hqne c hcv] at h1 h2; omega
      by_cases hbv : b = v
      · have := hE b hb a ha hab.symm hbv
        subst hbv this
        by_cases hcv : c = b
        · rw [hcv] at h2; omega
        · rw [hqne c hcv] at h1 h2; omega
      by_cases hcv : c = v
      · have := hE c hc d hd hcd hcv
        subst hcv this
        rw [hqne b hbv] at h2 h3; omega
      by_cases hdv : d = v
      · have := hE d hd c hc hcd.symm hdv
        subst hdv this
        rw [hqne b hbv] at h2 h3; omega
      rw [hqne a hav, hqne c hcv] at h1
      rw [hqne b hbv, hqne c hcv] at h2
      rw [hqne b hbv, hqne d hdv] at h3
      exact hcr a ⟨hav, ha⟩ b ⟨hbv, hb⟩ c ⟨hcv, hc⟩ d ⟨hdv, hd⟩ hab hcd
        ⟨by omega, by omega, by omega⟩

end SimpleGraph
