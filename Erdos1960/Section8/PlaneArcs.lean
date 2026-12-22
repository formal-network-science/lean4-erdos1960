module

public import ContinuumTheory.Plane.JordanCurve
public import ContinuumTheory.Plane.Sphere.CrossCut

/-! # Section 8: the saturated even graph of type `(3, 3)` and the Jordan curve theorem

There are no points `a 0, a 1, a 2` and `b 0, b 1, b 2` in the plane, with nine arcs that join every
`a i` with every `b j` and that meet only in common end points. Six of the arcs form a closed curve
through `a 0, b 0, a 1, b 1, a 2, b 2`, in this order. By the Jordan curve theorem its complement
has two components, so two of the other three arcs lie in one of them. By the theorem on theta
curves the first of the two arcs separates, in this component, the end points of the second one. -/

@[expose] public section

open Set Topology

namespace Erdos1960

section Space

variable {X : Type*} [MetricSpace X]

/-- An arc without its end points is connected, and its closure contains them. -/
theorem _root_.IsArc.exists_isPreconnected_diff {L : Set X} {p q : X} (h : IsArc L p q) :
    IsPreconnected (L \ {p, q}) ∧ p ∈ closure (L \ {p, q}) ∧ q ∈ closure (L \ {p, q}) := by
  obtain ⟨γ, hγ, rfl⟩ := h
  have hI : range γ \ {p, q} = γ '' Ioo 0 1 := by
    ext x
    constructor
    · rintro ⟨⟨t, rfl⟩, hx⟩
      refine ⟨t, ⟨unitInterval.pos_iff_ne_zero.2 fun h => hx ?_,
        unitInterval.lt_one_iff_ne_one.2 fun h => hx ?_⟩, rfl⟩
      · exact Or.inl (by rw [h, γ.source])
      · exact Or.inr (by rw [mem_singleton_iff, h, γ.target])
    · rintro ⟨t, ht, rfl⟩
      refine ⟨mem_range_self t, ?_⟩
      rintro (h | h)
      · exact ht.1.ne' (hγ.injective (h.trans γ.source.symm))
      · exact ht.2.ne (hγ.injective ((mem_singleton_iff.1 h).trans γ.target.symm))
  have hcl : closure (Ioo (0 : unitInterval) 1) = Icc 0 1 := closure_Ioo zero_ne_one
  rw [hI]
  refine ⟨isPreconnected_Ioo.image _ γ.continuous.continuousOn, ?_, ?_⟩
  · refine image_closure_subset_closure_image γ.continuous ⟨0, ?_, γ.source⟩
    rw [hcl]; simp
  · refine image_closure_subset_closure_image γ.continuous ⟨1, ?_, γ.target⟩
    rw [hcl]; simp

open Janiszewski

variable [CompactSpace X] [LocallyConnectedSpace X]

/-- Two disjoint cross-cuts of a Jordan domain do not cross: the end points of the second one do not
lie on the two arcs of the frontier between the end points of the first one. -/
theorem not_crossing (hX : IsJaniszewskiSpace X) {D L A₁ A₂ L' : Set X} {p q r s : X}
    (hD : IsJordanDomain D) (h : IsCut D L A₁ A₂ p q) (hL' : IsArc L' r s)
    (hL'D : L' \ {r, s} ⊆ D) (hd : Disjoint L L') (hr : r ∈ A₁) (hs : s ∈ A₂) : False := by
  obtain ⟨D₁, D₂, hS⟩ := h.exists_isSplit hX hD
  obtain ⟨hc, hrc, hsc⟩ := hL'.exists_isPreconnected_diff
  have hsub : L' \ {r, s} ⊆ D₁ ∪ D₂ := by
    rw [hS.union_eq]
    exact fun x hx => ⟨hL'D hx, fun hxL => Set.disjoint_left.1 hd hxL hx.1⟩
  have hpL := h.isArc.left_mem
  have hqL := h.isArc.right_mem
  have hrL : r ∉ L := fun h => Set.disjoint_left.1 hd h hL'.left_mem
  have hsL : s ∉ L := fun h => Set.disjoint_left.1 hd h hL'.right_mem
  have hrD : r ∉ D := fun h' => hD.notMem_frontier h' (h.union_eq ▸ Or.inl hr)
  have hsD : s ∉ D := fun h' => hD.notMem_frontier h' (h.union_eq ▸ Or.inr hs)
  have h12 : ∀ x, x ∈ A₁ → x ∈ A₂ → x ∈ L := fun x h1 h2 => by
    rcases (h.inter_eq ▸ ⟨h1, h2⟩ : x ∈ ({p, q} : Set X)) with rfl | rfl
    exacts [hpL, hqL]
  have hD₁ : D₁ ⊆ D := fun x hx => ((hS.union_eq ▸ Or.inl hx : x ∈ D \ L)).1
  have hD₂ : D₂ ⊆ D := fun x hx => ((hS.union_eq ▸ Or.inr hx : x ∈ D \ L)).1
  rcases hc.subset_or_subset hS.left.isOpen hS.right.isOpen hS.disjoint hsub with hin | hin
  · have := closure_mono hin hsc
    rw [closure_eq_self_union_frontier, hS.frontier_left] at this
    rcases this with h' | h' | h'
    exacts [hsD (hD₁ h'), hsL h', hsL (h12 s h' hs)]
  · have := closure_mono hin hrc
    rw [closure_eq_self_union_frontier, hS.frontier_right] at this
    rcases this with h' | h' | h'
    exacts [hrD (hD₂ h'), hrL h', hrL (h12 r hr h')]

/-- Nine arcs `C i j` from `a i` to `b j` that meet only in common end points. -/
structure IsNineArcs (C : Fin 3 → Fin 3 → Set X) (a b : Fin 3 → X) : Prop where
  isArc : ∀ i j, IsArc (C i j) (a i) (b j)
  eq_of_mem : ∀ i j i' j', (i, j) ≠ (i', j') → ∀ x ∈ C i j, x ∈ C i' j' →
    (i = i' ∧ x = a i) ∨ (j = j' ∧ x = b j)

/-- The closed curve through `a 0, b 0, a 1, b 1, a 2, b 2`. -/
def hexagon (C : Fin 3 → Fin 3 → Set X) : Set X :=
  C 0 0 ∪ C 1 0 ∪ C 1 1 ∪ (C 0 2 ∪ C 2 2 ∪ C 2 1)

omit [MetricSpace X] [CompactSpace X] [LocallyConnectedSpace X] in
/-- The closed curve does not depend on the point that is numbered first. -/
theorem hexagon_shift (C : Fin 3 → Fin 3 → Set X) :
    hexagon (fun i j => C (i + 1) (j + 1)) = hexagon C := by
  have h2 : (2 : Fin 3) + 1 = 0 := rfl
  have h1 : (1 : Fin 3) + 1 = 2 := rfl
  simp only [hexagon, zero_add, h1, h2]
  ext x
  simp only [mem_union]
  tauto

namespace IsNineArcs

variable {C : Fin 3 → Fin 3 → Set X} {a b : Fin 3 → X}

omit [CompactSpace X] [LocallyConnectedSpace X] in
/-- The two arcs of the closed curve between `a 0` and `b 1`. -/
theorem arcs (h : IsNineArcs C a b) :
    IsArc (C 0 0 ∪ C 1 0 ∪ C 1 1) (a 0) (b 1) ∧ IsArc (C 0 2 ∪ C 2 2 ∪ C 2 1) (a 0) (b 1) ∧
      (C 0 0 ∪ C 1 0 ∪ C 1 1) ∩ (C 0 2 ∪ C 2 2 ∪ C 2 1) = {a 0, b 1} := by
  have hl := fun i j => (h.isArc i j).left_mem
  have hr := fun i j => (h.isArc i j).right_mem
  have he := h.eq_of_mem
  refine ⟨((h.isArc 0 0).union (h.isArc 1 0).symm ?_).union (h.isArc 1 1) ?_,
    ((h.isArc 0 2).union (h.isArc 2 2).symm ?_).union (h.isArc 2 1) ?_, ?_⟩
  all_goals
    refine Subset.antisymm (fun x hx => ?_) ?_
  · have := he 0 0 1 0 (by decide) x hx.1 hx.2
    simpa using this
  · rintro x rfl; exact ⟨hr 0 0, hr 1 0⟩
  · rcases hx with ⟨hx | hx, hx'⟩
    · simpa using he 0 0 1 1 (by decide) x hx hx'
    · simpa using he 1 0 1 1 (by decide) x hx hx'
  · rintro x rfl; exact ⟨Or.inr (hl 1 0), hl 1 1⟩
  · simpa using he 0 2 2 2 (by decide) x hx.1 hx.2
  · rintro x rfl; exact ⟨hr 0 2, hr 2 2⟩
  · rcases hx with ⟨hx | hx, hx'⟩
    · simpa using he 0 2 2 1 (by decide) x hx hx'
    · simpa using he 2 2 2 1 (by decide) x hx hx'
  · rintro x rfl; exact ⟨Or.inr (hl 2 2), hl 2 1⟩
  · rcases hx with ⟨(hx | hx) | hx, (hx' | hx') | hx'⟩
    · exact Or.inl (by simpa using he 0 0 0 2 (by decide) x hx hx')
    · simpa using he 0 0 2 2 (by decide) x hx hx'
    · simpa using he 0 0 2 1 (by decide) x hx hx'
    · simpa using he 1 0 0 2 (by decide) x hx hx'
    · simpa using he 1 0 2 2 (by decide) x hx hx'
    · simpa using he 1 0 2 1 (by decide) x hx hx'
    · simpa using he 1 1 0 2 (by decide) x hx hx'
    · simpa using he 1 1 2 2 (by decide) x hx hx'
    · exact Or.inr (by simpa using he 1 1 2 1 (by decide) x hx hx')
  · rintro x (rfl | rfl)
    exacts [⟨Or.inl (Or.inl (hl 0 0)), Or.inl (Or.inl (hl 0 2))⟩,
      ⟨Or.inr (hr 1 1), Or.inr (hr 2 1)⟩]

omit [CompactSpace X] [LocallyConnectedSpace X] in
/-- Six of the nine arcs form a simple closed curve. -/
theorem isSimpleClosedCurve (h : IsNineArcs C a b) : IsSimpleClosedCurve (hexagon C) :=
  ⟨_, _, _, _, h.arcs.1, h.arcs.2.1, h.arcs.2.2, rfl⟩

omit [CompactSpace X] [LocallyConnectedSpace X] in
/-- The same arcs, with the points numbered from the next one. -/
theorem shift (h : IsNineArcs C a b) :
    IsNineArcs (fun i j => C (i + 1) (j + 1)) (fun i => a (i + 1)) fun j => b (j + 1) where
  isArc i j := h.isArc _ _
  eq_of_mem i j i' j' hne x hx hx' := by
    have := h.eq_of_mem (i + 1) (j + 1) (i' + 1) (j' + 1) (by simpa using hne) x hx hx'
    simpa using this

omit [CompactSpace X] [LocallyConnectedSpace X] in
/-- The arc from `a 0` to `b 1` lies outside the closed curve, but for its end points. -/
theorem notMem_hexagon (h : IsNineArcs C a b) {x : X} (hx : x ∈ C 0 1 \ {a 0, b 1}) :
    x ∉ hexagon C := by
  have he := fun i j hne => h.eq_of_mem 0 1 i j hne x hx.1
  have h1 : x ≠ a 0 := fun h => hx.2 (Or.inl h)
  have h2 : x ≠ b 1 := fun h => hx.2 (Or.inr h)
  rintro (((h' | h') | h') | (h' | h') | h')
  · simpa [h1] using he 0 0 (by decide) h'
  · simpa using he 1 0 (by decide) h'
  · simpa [h2] using he 1 1 (by decide) h'
  · simpa [h1] using he 0 2 (by decide) h'
  · simpa using he 2 2 (by decide) h'
  · simpa [h2] using he 2 1 (by decide) h'

/-- The arc from `a 0` to `b 1` and the arc from `a 1` to `b 2` do not lie in the same component of
the complement of the closed curve. -/
theorem not_subset (hX : IsJaniszewskiSpace X) (h : IsNineArcs C a b) {D : Set X}
    (hD : IsJordanDomain D) (hf : frontier D = hexagon C) (h1 : C 0 1 \ {a 0, b 1} ⊆ D)
    (h2 : C 1 2 \ {a 1, b 2} ⊆ D) : False := by
  refine not_crossing hX hD ⟨h.arcs.1, h.arcs.2.1, h.arcs.2.2, hf.symm, h.isArc 0 1, h1⟩
    (h.isArc 1 2) h2 (Set.disjoint_left.2 fun x hx hx' => ?_)
    (Or.inr (h.isArc 1 1).left_mem) (Or.inl (Or.inl (h.isArc 0 2).right_mem))
  simpa using h.eq_of_mem 0 1 1 2 (by decide) x hx hx'

/-- In a space with the two theorems of Janiszewski there are no nine such arcs. -/
theorem elim (hX : IsJaniszewskiSpace X) (h : IsNineArcs C a b) : False := by
  obtain ⟨D₁, D₂, hD₁, hD₂, hd, hU, hf₁, hf₂⟩ := h.isSimpleClosedCurve.exists_compl_eq_union hX
  have side : ∀ {C : Fin 3 → Fin 3 → Set X} {a b : Fin 3 → X}, IsNineArcs C a b →
      D₁ ∪ D₂ = (hexagon C)ᶜ → C 0 1 \ {a 0, b 1} ⊆ D₁ ∨ C 0 1 \ {a 0, b 1} ⊆ D₂ :=
    fun h hU => (h.isArc 0 1).exists_isPreconnected_diff.1.subset_or_subset hD₁.isOpen hD₂.isOpen hd
      (hU ▸ fun x hx => h.notMem_hexagon hx)
  have hs1 := hexagon_shift C
  have hs2 := hexagon_shift fun i j => C (i + 1) (j + 1)
  have hs3 := hexagon_shift fun i j => C (i + 1 + 1) (j + 1 + 1)
  have key : ∀ {C : Fin 3 → Fin 3 → Set X} {a b : Fin 3 → X}, IsNineArcs C a b →
      hexagon C = frontier D₁ → hexagon C = frontier D₂ →
      (C 0 1 \ {a 0, b 1} ⊆ D₁ → C 1 2 \ {a 1, b 2} ⊆ D₁ → False) ∧
      (C 0 1 \ {a 0, b 1} ⊆ D₂ → C 1 2 \ {a 1, b 2} ⊆ D₂ → False) :=
    fun h h1 h2 => ⟨h.not_subset hX hD₁ h1.symm, h.not_subset hX hD₂ h2.symm⟩
  have s0 := side h hU
  have s1 := side h.shift (by rw [hs1, hU])
  have s2 := side h.shift.shift (by rw [hs2, hs1, hU])
  have k0 := key h hf₁.symm hf₂.symm
  have k1 := key h.shift (by rw [hs1, hf₁]) (by rw [hs1, hf₂])
  have k2 := key h.shift.shift (by rw [hs2, hs1, hf₁]) (by rw [hs2, hs1, hf₂])
  have e1 : (1 : Fin 3) + 1 = 2 := rfl
  have e2 : (2 : Fin 3) + 1 = 0 := rfl
  simp only [zero_add, e1, e2] at s1 s2 k1 k2
  tauto

end IsNineArcs

end Space

/-- **Section 8** (`s8:nonplanar`), the topological part. There are no nine arcs in the plane that
join every one of three points `a i` with every one of three points `b j` and that meet only in
common end points. -/
theorem not_isNineArcs_complex {C : Fin 3 → Fin 3 → Set ℂ} {a b : Fin 3 → ℂ} :
    ¬ IsNineArcs C a b := by
  intro h
  let c : ℂ → OnePoint ℂ := (↑)
  have hc : IsOpenEmbedding c := OnePoint.isOpenEmbedding_coe
  have hX := isJaniszewskiSpace_onePoint_complex
  have := hX.metrizable
  have := hX.locallyConnected
  let := TopologicalSpace.metrizableSpaceMetric (OnePoint ℂ)
  refine IsNineArcs.elim (C := fun i j => c '' C i j) (a := c ∘ a) (b := c ∘ b) hX
    ⟨fun i j => ?_, ?_⟩
  · exact Janiszewski.isArc_image (h.isArc i j) hc.continuous.continuousOn hc.injective.injOn
  · rintro i j i' j' hne _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    obtain rfl := hc.injective hxy
    exact (h.eq_of_mem i j i' j' hne y hx hy).imp (And.imp_right (congrArg c))
      (And.imp_right (congrArg c))

end Erdos1960
