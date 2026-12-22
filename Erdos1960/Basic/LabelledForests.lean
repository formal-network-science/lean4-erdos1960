module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Nat.Choose.Sum

/-! # Labelled forests with given roots

The number of the forests on `n` labelled points in which `ℓ` given points lie in different
components and every component contains one of them is `ℓ n^{n - ℓ - 1}`.

A forest with the set of roots `S` is the same thing as a function that assigns to every other point
its parent, such that the iterates lead to a root
(`SimpleGraph.isRootedForest_iff_exists_parentGraph`). These functions are counted by induction
(`Function.card_isRooted_mul`): the points whose parent is a root are the roots of the forest that
is left when the given roots are removed.

`SimpleGraph.bijOn_sup_isRootedForest` describes the connected graphs that arise from a connected
graph on the points of `S` by adding a forest rooted at `S`. -/

@[expose] public section

namespace Function

open Finset

universe u

/-- A function `f : α → α ⊕ β` is *rooted* when some height decreases along `f`: every sequence
`a, f a, f (f a), …` leaves `α`, and ends in a root, an element of `β`. -/
def IsRooted {α β : Type*} (f : α → α ⊕ β) : Prop :=
  ∃ h : α → ℕ, ∀ a a', f a = Sum.inl a' → h a' < h a

/-- The recursion for `b (a + b)^{a - 1}`, multiplied by `a`: the derivative of the binomial
theorem. -/
private theorem sum_card_mul_pow (α : Type*) [Fintype α] (b : ℕ) (hα : 0 < Fintype.card α) :
    ∑ S : Finset α, b ^ #S * (#S * Fintype.card α ^ (Fintype.card α - #S)) =
      Fintype.card α * (b * (Fintype.card α + b) ^ (Fintype.card α - 1)) := by
  classical
  rw [← Finset.powerset_univ,
    Finset.sum_powerset_apply_card (fun s => b ^ s * (s * Fintype.card α ^ (Fintype.card α - s)))]
  rw [Finset.card_univ]
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card α = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hα).symm⟩
  rw [hm, Finset.sum_range_succ']
  simp only [zero_mul, mul_zero, add_zero, Nat.add_sub_cancel, smul_eq_mul]
  rw [add_comm (m + 1) b, add_pow, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have h1 := Nat.add_one_mul_choose_eq m i
  have h2 : m + 1 - (i + 1) = m - i := by omega
  rw [h2, pow_succ]
  push_cast
  calc (m + 1).choose (i + 1) * (b ^ i * b * ((i + 1) * (m + 1) ^ (m - i)))
      = ((m + 1).choose (i + 1) * (i + 1)) * (b ^ i * b * (m + 1) ^ (m - i)) := by ring
    _ = _ := by rw [← h1]; ring

/-- A rooted function for which `S` is the set of the points sent to a root consists of a function
from `S` to the roots and a rooted function on the other points, with the roots `S`. -/
private theorem card_isRooted_fiber {α β : Type*} [Finite α] [Finite β] (S : Finset α) :
    Nat.card {f : α → α ⊕ β // IsRooted f ∧ ∀ a, a ∈ S ↔ (f a).isRight} =
      Nat.card β ^ #S *
        Nat.card {g : {a // a ∉ S} → {a // a ∉ S} ⊕ {a // a ∈ S} // IsRooted g} := by
  classical
  let val : {a // a ∉ S} ⊕ {a // a ∈ S} → α := Sum.elim Subtype.val Subtype.val
  let Φ : ({a // a ∈ S} → β) × ({a // a ∉ S} → {a // a ∉ S} ⊕ {a // a ∈ S}) → α → α ⊕ β :=
    fun q a => if h : a ∈ S then Sum.inr (q.1 ⟨a, h⟩) else Sum.inl (val (q.2 ⟨a, h⟩))
  have hval : Injective val := by
    rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;>
      simp only [val, Sum.elim_inl, Sum.elim_inr] at h <;> subst h
    exacts [rfl, absurd hb ha, absurd ha hb, rfl]
  have hval' : ∀ a : α, ∃ x, val x = a := fun a => by
    by_cases h : a ∈ S
    · exact ⟨Sum.inr ⟨a, h⟩, rfl⟩
    · exact ⟨Sum.inl ⟨a, h⟩, rfl⟩
  have hΦ : ∀ q, IsRooted q.2 → IsRooted (Φ q) := by
    rintro ⟨φ, g⟩ ⟨h, hh⟩
    refine ⟨fun a => if ha : a ∈ S then 0 else h ⟨a, ha⟩ + 1, fun a a' haa' => ?_⟩
    by_cases ha : a ∈ S
    · simp [Φ, ha] at haa'
    · simp only [Φ, ha, dite_false, Sum.inl.injEq] at haa' ⊢
      by_cases ha' : a' ∈ S
      · simp [ha']
      · have : g ⟨a, ha⟩ = Sum.inl ⟨a', ha'⟩ := hval haa'
        simpa [ha'] using hh _ _ this
  have hΦ' : ∀ q, IsRooted (Φ q) → IsRooted q.2 := by
    rintro ⟨φ, g⟩ ⟨h, hh⟩
    refine ⟨fun a => h a, fun a a' haa' => hh a a' ?_⟩
    have haa'' : g a = Sum.inl a' := haa'
    simp [Φ, a.2, haa'', val]
  have hΦS : ∀ q a, a ∈ S ↔ (Φ q a).isRight := by
    intro q a
    by_cases ha : a ∈ S <;> simp [Φ, ha]
  have hinj : Injective Φ := by
    rintro ⟨φ, g⟩ ⟨φ', g'⟩ h
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · simpa [Φ, a.2] using congrFun h a
    · simpa [Φ, a.2, hval.eq_iff] using congrFun h a
  have hsurj : ∀ f : α → α ⊕ β, (∀ a, a ∈ S ↔ (f a).isRight) → ∃ q, Φ q = f := by
    intro f hf
    have h1 : ∀ a : {a // a ∈ S}, ∃ b, f a = Sum.inr b := fun a =>
      Sum.isRight_iff.1 ((hf a).1 a.2)
    have h2 : ∀ a : {a // a ∉ S}, ∃ x, f a = Sum.inl (val x) := fun a => by
      have : (f a).isRight = false := by
        have := (hf a).not.1 a.2
        simpa using this
      obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 (Sum.isRight_eq_false.1 this)
      obtain ⟨x, hx⟩ := hval' y
      exact ⟨x, by rw [hy, hx]⟩
    choose φ hφ using h1
    choose g hg using h2
    refine ⟨(φ, g), funext fun a => ?_⟩
    by_cases ha : a ∈ S
    · simp [Φ, ha, hφ ⟨a, ha⟩]
    · simp [Φ, ha, hg ⟨a, ha⟩]
  have h3 : Nat.card ({a // a ∈ S} → β) = Nat.card β ^ #S := by
    rw [Nat.card_fun]; simp
  rw [← h3, ← Nat.card_prod]
  refine (Nat.card_eq_of_bijective (fun q : ({a // a ∈ S} → β) ×
    {g : {a // a ∉ S} → {a // a ∉ S} ⊕ {a // a ∈ S} // IsRooted g} =>
      (⟨Φ (q.1, q.2.1), hΦ _ q.2.2, hΦS _⟩ :
        {f : α → α ⊕ β // IsRooted f ∧ ∀ a, a ∈ S ↔ (f a).isRight})) ⟨?_, ?_⟩).symm
  · rintro ⟨φ, g, hg⟩ ⟨φ', g', hg'⟩ h
    have := hinj (congrArg Subtype.val h)
    simp only [Prod.mk.injEq] at this ⊢
    exact ⟨this.1, Subtype.ext this.2⟩
  · rintro ⟨f, hf, hfS⟩
    obtain ⟨q, rfl⟩ := hsurj f hfS
    exact ⟨(q.1, ⟨q.2, hΦ' q hf⟩), rfl⟩

/-- The number of the rooted functions `α → α ⊕ β`, that is of the forests on `α ⊕ β` with the set
of roots `β`: with `a` and `b` for the numbers of elements it is `b (a + b)^{a - 1}`, here
multiplied by `a + b`. The proof is by induction on `a`: the points `S` that `f` sends to a root
become the roots of the restriction of `f` to the other points. -/
theorem card_isRooted_mul (α β : Type u) [Finite α] [Finite β] :
    Nat.card {f : α → α ⊕ β // IsRooted f} * (Nat.card α + Nat.card β) =
      Nat.card β * (Nat.card α + Nat.card β) ^ Nat.card α := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  induction hn : Nat.card α using Nat.strong_induction_on generalizing α β with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · have : IsEmpty α := Finite.card_eq_zero_iff.1 hn
    have h1 : Nat.card {f : α → α ⊕ β // IsRooted f} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun f g => Subtype.ext (funext fun a => isEmptyElim a)⟩,
        ⟨⟨fun a => isEmptyElim a, fun _ => 0, fun a => isEmptyElim a⟩⟩⟩
    rw [h1, one_mul, zero_add, pow_zero, mul_one]
  · have hcard : Fintype.card α = n := by rw [← hn, Nat.card_eq_fintype_card]
    -- the functions sorted by the set of the points sent to a root
    have hsum : Nat.card {f : α → α ⊕ β // IsRooted f} =
        ∑ S : Finset α, Nat.card {f : α → α ⊕ β // IsRooted f ∧ ∀ a, a ∈ S ↔ (f a).isRight} := by
      rw [← Nat.card_sigma]
      refine Nat.card_congr ⟨fun f => ⟨univ.filter fun a => (f.1 a).isRight, f.1, f.2, by simp⟩,
        fun x => ⟨x.2.1, x.2.2.1⟩, fun f => rfl, ?_⟩
      rintro ⟨S, f, hf, hS⟩
      obtain rfl : (univ.filter fun a => (f a).isRight) = S := by ext a; simp [hS a]
      rfl
    have hterm : ∀ S : Finset α,
        Nat.card {f : α → α ⊕ β // IsRooted f ∧ ∀ a, a ∈ S ↔ (f a).isRight} * n =
          Nat.card β ^ #S * (#S * n ^ (n - #S)) := by
      intro S
      rw [card_isRooted_fiber, mul_assoc]
      congr 1
      have hS : Nat.card {a // a ∈ S} = #S := by simp
      have hS' : Nat.card {a // a ∉ S} = n - #S := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, hcard]; simp
      have hle : #S ≤ n := hcard ▸ Finset.card_le_univ S
      rcases S.eq_empty_or_nonempty with rfl | hne
      · have hz : Nat.card {g : {a // a ∉ (∅ : Finset α)} →
            {a // a ∉ (∅ : Finset α)} ⊕ {a // a ∈ (∅ : Finset α)} // IsRooted g} = 0 := by
          rw [Finite.card_eq_zero_iff]
          refine ⟨fun ⟨g, h, hg⟩ => ?_⟩
          have : Nonempty {a // a ∉ (∅ : Finset α)} := by
            rw [← Finite.card_pos_iff, hS']; simpa using hpos
          obtain ⟨a, ha⟩ := Finite.exists_min h
          rcases hga : g a with a' | a'
          · exact absurd (hg a a' hga) (not_lt.2 (ha a'))
          · exact Finset.notMem_empty _ a'.2
        rw [hz]; simp
      · have := ih (n - #S) (by have := hne.card_pos; omega) {a // a ∉ S} {a // a ∈ S}
          inferInstance inferInstance hS'
        rwa [hS, Nat.sub_add_cancel hle] at this
    have key : Nat.card {f : α → α ⊕ β // IsRooted f} * n =
        n * (Nat.card β * (n + Nat.card β) ^ (n - 1)) := by
      rw [hsum, Finset.sum_mul, Finset.sum_congr rfl fun S _ => hterm S]
      have := sum_card_mul_pow α (Nat.card β) (hcard ▸ hpos)
      rwa [hcard] at this
    have key' := Nat.eq_of_mul_eq_mul_left hpos ((mul_comm _ _).trans key)
    rw [key', mul_assoc, ← pow_succ, Nat.sub_add_cancel hpos]

end Function

namespace SimpleGraph

variable {V : Type*}

/-- `F` is a forest rooted at `S`: it has no cycle, and every component of `F` contains exactly one
point of `S`. -/
structure IsRootedForest (F : SimpleGraph V) (S : Set V) : Prop where
  /-- A rooted forest has no cycle. -/
  isAcyclic : F.IsAcyclic
  /-- Every point is joined to exactly one root. -/
  existsUnique_reachable : ∀ v, ∃! s, s ∈ S ∧ F.Reachable v s

/-- `f` assigns to every point outside `S` its parent when some height decreases along `f`. -/
def IsParentFun (S : Set V) (f : {v // v ∉ S} → V) : Prop :=
  ∃ h : V → ℕ, ∀ v, h (f v) < h v

/-- The graph that joins every point outside `S` to its parent. -/
def parentGraph (S : Set V) (f : {v // v ∉ S} → V) : SimpleGraph V :=
  fromEdgeSet (Set.range fun v : {v // v ∉ S} => s(v.1, f v))

section Parent

variable {S : Set V} {f g : {v // v ∉ S} → V}

/-- Different points have different edges to their parents. -/
theorem IsParentFun.edge_injective (hf : IsParentFun S f) :
    Function.Injective fun v : {v // v ∉ S} => s(v.1, f v) := by
  obtain ⟨h, hh⟩ := hf
  intro v w hvw
  rcases Sym2.eq_iff.1 hvw with ⟨h1, -⟩ | ⟨h1, h2⟩
  · exact Subtype.ext h1
  · have h3 := hh v
    have h4 := hh w
    rw [h2] at h3
    rw [← h1] at h4
    exact absurd h3 h4.not_gt

/-- The edges of the graph of a parent function. -/
theorem IsParentFun.edgeSet_parentGraph (hf : IsParentFun S f) :
    (parentGraph S f).edgeSet = Set.range fun v : {v // v ∉ S} => s(v.1, f v) := by
  rw [parentGraph, edgeSet_fromEdgeSet, sdiff_eq_left, Set.disjoint_left]
  rintro _ ⟨v, rfl⟩ hv
  obtain ⟨h, hh⟩ := hf
  have : v.1 = f v := by simpa using hv
  have h1 := hh v
  rw [← this] at h1
  exact lt_irrefl _ h1

/-- Every point outside `S` is adjacent to its parent. -/
theorem IsParentFun.adj (hf : IsParentFun S f) (v : {v // v ∉ S}) :
    (parentGraph S f).Adj v (f v) := by
  rw [← mem_edgeSet, hf.edgeSet_parentGraph]
  exact ⟨v, rfl⟩

/-- The parents are determined by the graph. -/
theorem IsParentFun.eq_of_parentGraph_eq (hf : IsParentFun S f) (hg : IsParentFun S g)
    (hfg : parentGraph S f = parentGraph S g) : f = g := by
  have hE := congrArg edgeSet hfg
  rw [hf.edgeSet_parentGraph, hg.edgeSet_parentGraph] at hE
  obtain ⟨h, hh⟩ := hf
  have key : ∀ n, ∀ v : {v // v ∉ S}, h v = n → f v = g v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro v hv
    obtain ⟨w, hw⟩ : s(v.1, f v) ∈ Set.range fun v : {v // v ∉ S} => s(v.1, g v) :=
      hE ▸ ⟨v, rfl⟩
    rcases Sym2.eq_iff.1 hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [← h2, Subtype.ext h1]
    · have h3 : f w = g w := ih _ (by rw [← hv, h1]; exact hh v) w rfl
      have h4 := hh w
      have h5 := hh v
      rw [h3, h2, h1] at h4
      exact absurd h4 h5.not_gt
  exact funext fun v => key _ v rfl

/-- The iterated parents lead to a point of `S`. -/
theorem IsParentFun.exists_reachable (hf : IsParentFun S f) (v : V) :
    ∃ s ∈ S, (parentGraph S f).Reachable v s := by
  have hf' := hf
  obtain ⟨h, hh⟩ := hf
  induction hn : h v using Nat.strong_induction_on generalizing v with
  | _ n ih =>
  by_cases hv : v ∈ S
  · exact ⟨v, hv, .rfl⟩
  · obtain ⟨s, hs, hr⟩ := ih _ (hn ▸ hh ⟨v, hv⟩) (f ⟨v, hv⟩) rfl
    exact ⟨s, hs, (hf'.adj ⟨v, hv⟩).reachable.trans hr⟩

variable [Finite V]

/-- The graph of a parent function has one edge for every point outside `S`. -/
theorem IsParentFun.ncard_edgeSet_add (hf : IsParentFun S f) :
    (parentGraph S f).edgeSet.ncard + S.ncard = Nat.card V := by
  rw [hf.edgeSet_parentGraph, ← Set.image_univ, Set.ncard_image_of_injective _ hf.edge_injective,
    Set.ncard_univ, add_comm]
  exact Set.ncard_add_ncard_compl S

end Parent

section Forest

variable {F : SimpleGraph V} {S : Set V}

/-- A graph in which every point is joined to a point of `S` contains the graph of a function that
assigns to every point outside `S` a parent. -/
theorem exists_isParentFun_le (hF : ∀ v, ∃ s ∈ S, F.Reachable v s) :
    ∃ f, IsParentFun S f ∧ parentGraph S f ≤ F := by
  classical
  have hex : ∀ v, ∃ n, ∃ s ∈ S, ∃ p : F.Walk v s, p.length = n := fun v => by
    obtain ⟨s, hs, ⟨p⟩⟩ := hF v
    exact ⟨_, s, hs, p, rfl⟩
  have hstep : ∀ v : {v // v ∉ S}, ∃ w, F.Adj v w ∧ Nat.find (hex w) < Nat.find (hex v) := by
    rintro ⟨v, hv⟩
    obtain ⟨s, hs, p, hp⟩ := Nat.find_spec (hex v)
    cases p with
    | nil => exact absurd hs hv
    | @cons _ w _ hvw q =>
      refine ⟨w, hvw, ?_⟩
      rw [← hp, Walk.length_cons, Nat.lt_succ_iff]
      exact Nat.find_min' _ ⟨s, hs, q, rfl⟩
  choose f hf1 hf2 using hstep
  refine ⟨f, ⟨fun v => Nat.find (hex v), hf2⟩, ?_⟩
  rw [parentGraph, fromEdgeSet_le]
  rintro _ ⟨⟨v, rfl⟩, -⟩
  exact hf1 v

variable [Finite V]

/-- A graph in which every point is joined to a point of `S` has at least as many edges as there are
points outside `S`. -/
theorem card_le_ncard_edgeSet_add (hF : ∀ v, ∃ s ∈ S, F.Reachable v s) :
    Nat.card V ≤ F.edgeSet.ncard + S.ncard := by
  obtain ⟨f, hf, hle⟩ := exists_isParentFun_le hF
  rw [← hf.ncard_edgeSet_add]
  gcongr
  exact Set.toFinite _

/-- A forest rooted at `S` has as many edges as there are points outside `S`. -/
theorem IsRootedForest.ncard_edgeSet_add (hF : F.IsRootedForest S) :
    F.edgeSet.ncard + S.ncard = Nat.card V := by
  rw [← hF.isAcyclic.ncard_edgeSet_add_card_connectedComponent]
  congr 1
  rw [← Nat.card_coe_set_eq]
  refine Nat.card_eq_of_bijective (fun s : S => F.connectedComponentMk s) ⟨?_, ?_⟩
  · intro s t hst
    obtain ⟨r, -, hr⟩ := hF.existsUnique_reachable s
    exact Subtype.ext ((hr _ ⟨s.2, .rfl⟩).trans
      (hr _ ⟨t.2, ConnectedComponent.exact hst⟩).symm)
  · intro c
    induction c using ConnectedComponent.ind with
    | _ v =>
    obtain ⟨s, ⟨hs, hr⟩, -⟩ := hF.existsUnique_reachable v
    exact ⟨⟨s, hs⟩, ConnectedComponent.sound hr.symm⟩

/-- A graph is a forest rooted at `S` if and only if every point is joined to a point of `S` and
the numbers of the edges and of the roots add up to the number of the points. -/
theorem isRootedForest_iff :
    F.IsRootedForest S ↔
      (∀ v, ∃ s ∈ S, F.Reachable v s) ∧ F.edgeSet.ncard + S.ncard = Nat.card V := by
  refine ⟨fun hF => ⟨fun v => (hF.existsUnique_reachable v).exists, hF.ncard_edgeSet_add⟩,
    fun ⟨hF, hcard⟩ => ?_⟩
  -- a spanning forest of `F` has at least as many edges as `F`
  have hac : F.IsAcyclic := by
    obtain ⟨F', hle, hac, hr⟩ := F.exists_isAcyclic_reachable_eq_le
    have h1 : Nat.card V ≤ F'.edgeSet.ncard + S.ncard :=
      card_le_ncard_edgeSet_add fun v => by rw [hr]; exact hF v
    have h2 : F'.edgeSet = F.edgeSet :=
      Set.eq_of_subset_of_ncard_le (edgeSet_mono hle) (by omega) (Set.toFinite _)
    rwa [← edgeSet_injective h2]
  refine ⟨hac, fun v => ?_⟩
  -- as many components as roots
  have hcomp : Nat.card F.ConnectedComponent = S.ncard := by
    have := hac.ncard_edgeSet_add_card_connectedComponent
    omega
  have hsurj : Function.Surjective fun s : S => F.connectedComponentMk s := by
    intro c
    induction c using ConnectedComponent.ind with
    | _ v =>
    obtain ⟨s, hs, hr⟩ := hF v
    exact ⟨⟨s, hs⟩, ConnectedComponent.sound hr.symm⟩
  have hinj : Function.Injective fun s : S => F.connectedComponentMk s :=
    (hsurj.bijective_of_nat_card_le (by rw [hcomp, Nat.card_coe_set_eq])).1
  obtain ⟨s, hs, hr⟩ := hF v
  refine ⟨s, ⟨hs, hr⟩, fun t ht => ?_⟩
  exact congrArg Subtype.val (@hinj ⟨t, ht.1⟩ ⟨s, hs⟩
    (ConnectedComponent.sound (ht.2.symm.trans hr)))

/-- The forests rooted at `S` are the graphs of the parent functions. -/
theorem isRootedForest_iff_exists_parentGraph :
    F.IsRootedForest S ↔ ∃ f, IsParentFun S f ∧ parentGraph S f = F := by
  rw [isRootedForest_iff]
  constructor
  · rintro ⟨hF, hcard⟩
    obtain ⟨f, hf, hle⟩ := exists_isParentFun_le hF
    refine ⟨f, hf, edgeSet_injective ?_⟩
    refine Set.eq_of_subset_of_ncard_le (edgeSet_mono hle) ?_ (Set.toFinite _)
    have := hf.ncard_edgeSet_add
    omega
  · rintro ⟨f, hf, rfl⟩
    exact ⟨hf.exists_reachable, hf.ncard_edgeSet_add⟩

/-- **The number of labelled forests with given roots.** On `n` labelled points there are
`ℓ n^{n - ℓ - 1}` graphs without a cycle in which `ℓ` given points are in different components and
every component contains one of them; here the equation is multiplied by `n`. The proof is by
induction: the neighbours of the roots are the roots of the forest that is left when the given
roots are removed. -/
theorem ncard_isRootedForest_mul (S : Set V) :
    {F : SimpleGraph V | F.IsRootedForest S}.ncard * Nat.card V =
      S.ncard * Nat.card V ^ (Nat.card V - S.ncard) := by
  classical
  let e : {v // v ∉ S} ⊕ {v // ¬ v ∉ S} ≃ V := Equiv.sumCompl (· ∉ S)
  have hα : Nat.card {v // v ∉ S} = Nat.card V - S.ncard := by
    have := Set.ncard_add_ncard_compl S
    have h2 : Nat.card {v // v ∉ S} = Sᶜ.ncard := rfl
    omega
  have hβ : Nat.card {v // ¬ v ∉ S} = S.ncard := by simp [Set.ncard]
  have hV : Nat.card {v // v ∉ S} + Nat.card {v // ¬ v ∉ S} = Nat.card V := by
    rw [← Nat.card_sum]; exact Nat.card_congr e
  have h1 : {F : SimpleGraph V | F.IsRootedForest S}.ncard =
      Nat.card {f : {v // v ∉ S} → V // IsParentFun S f} := by
    rw [← Nat.card_coe_set_eq]
    refine (Nat.card_eq_of_bijective (fun f : {f : {v // v ∉ S} → V // IsParentFun S f} =>
      (⟨parentGraph S f.1, isRootedForest_iff_exists_parentGraph.2 ⟨f.1, f.2, rfl⟩⟩ :
        {F : SimpleGraph V | F.IsRootedForest S})) ⟨?_, ?_⟩).symm
    · intro f g hfg
      exact Subtype.ext (f.2.eq_of_parentGraph_eq g.2 (congrArg Subtype.val hfg))
    · rintro ⟨F, hF⟩
      obtain ⟨f, hf, rfl⟩ := isRootedForest_iff_exists_parentGraph.1 hF
      exact ⟨⟨f, hf⟩, rfl⟩
  have h2 : Nat.card {f : {v // v ∉ S} → V // IsParentFun S f} =
      Nat.card {f : {v // v ∉ S} → {v // v ∉ S} ⊕ {v // ¬ v ∉ S} // Function.IsRooted f} := by
    refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) e.symm) fun f => ?_)
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨fun v => h v, fun a a' haa' => ?_⟩
      have h3 : f a = a' := by
        have := congrArg e haa'
        simpa [e] using this
      have h4 := hh a
      rwa [h3] at h4
    · rintro ⟨h, hh⟩
      refine ⟨fun v => if hv : v ∉ S then h ⟨v, hv⟩ + 1 else 0, fun a => ?_⟩
      by_cases hfa : f a ∉ S
      · have h3 := hh a ⟨f a, hfa⟩ (by
          apply e.injective
          simp [e])
        simpa [hfa, a.2] using h3
      · simp [hfa, a.2]
  have := Function.card_isRooted_mul {v // v ∉ S} {v // ¬ v ∉ S}
  rwa [hV, hα, hβ, ← h2, ← h1] at this

/-- The number of labelled forests with given roots: `ℓ n^{n - ℓ - 1}` for `ℓ < n`. -/
theorem ncard_isRootedForest (hS : S.ncard < Nat.card V) :
    {F : SimpleGraph V | F.IsRootedForest S}.ncard =
      S.ncard * Nat.card V ^ (Nat.card V - S.ncard - 1) := by
  refine Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt hS) ?_
  rw [ncard_isRootedForest_mul, mul_assoc, ← pow_succ]
  congr 2
  omega

end Forest

section Union

variable [Finite V] {K : SimpleGraph V} {S : Set V}

/-- Let `K` be a graph whose edges join points of `S` and in which any two points of `S` are joined.
The connected graphs that contain `K` and have as many further edges as there are points outside `S`
are the unions of `K` and a forest rooted at `S`. -/
theorem bijOn_sup_isRootedForest (hS : S.Nonempty) (hK : ∀ u v, K.Adj u v → u ∈ S)
    (hKr : ∀ u ∈ S, ∀ v ∈ S, K.Reachable u v) :
    Set.BijOn (fun F => K ⊔ F) {F : SimpleGraph V | F.IsRootedForest S}
      {H | K ≤ H ∧ H.Connected ∧ H.edgeSet.ncard + S.ncard = K.edgeSet.ncard + Nat.card V} := by
  have hdisj : ∀ F : SimpleGraph V, F.IsRootedForest S → Disjoint K F := by
    intro F hF
    rw [disjoint_left]
    intro u v hu hv
    obtain ⟨r, -, hr⟩ := hF.existsUnique_reachable u
    exact hu.ne ((hr u ⟨hK _ _ hu, .rfl⟩).trans (hr v ⟨hK _ _ hu.symm, hv.reachable⟩).symm)
  refine ⟨fun F hF => ⟨le_sup_left, ?_, ?_⟩, fun F hF F' hF' h => ?_, fun H ⟨hKH, hH, hcard⟩ => ?_⟩
  · obtain ⟨s, hs⟩ := hS
    have : Nonempty V := ⟨s⟩
    refine ⟨fun u v => ?_⟩
    obtain ⟨a, ⟨ha, hua⟩, -⟩ := hF.existsUnique_reachable u
    obtain ⟨b, ⟨hb, hvb⟩, -⟩ := hF.existsUnique_reachable v
    exact ((hua.mono le_sup_right).trans ((hKr a ha b hb).mono le_sup_left)).trans
      (hvb.mono le_sup_right).symm
  · have h1 := hF.ncard_edgeSet_add
    rw [edgeSet_sup, Set.ncard_union_eq (disjoint_edgeSet.2 (hdisj F hF)) (Set.toFinite _)
      (Set.toFinite _)]
    omega
  · have h1 : (K ⊔ F) \ K = F := by rw [sup_sdiff_left_self]; exact (hdisj F hF).symm.sdiff_eq_left
    have h2 : (K ⊔ F') \ K = F' := by
      rw [sup_sdiff_left_self]; exact (hdisj F' hF').symm.sdiff_eq_left
    rw [← h1, ← h2]
    exact congrArg (· \ K) h
  · refine ⟨H \ K, isRootedForest_iff.2 ⟨fun v => ?_, ?_⟩, sup_sdiff_cancel_right hKH⟩
    · obtain ⟨s, hs⟩ := hS
      obtain ⟨p⟩ := hH v s
      induction p with
      | nil => exact ⟨_, hs, .rfl⟩
      | @cons a b c hab p ih =>
        by_cases ha : a ∈ S
        · exact ⟨a, ha, .rfl⟩
        · obtain ⟨t, ht, hbt⟩ := ih hs
          refine ⟨t, ht, Adj.reachable ?_ |>.trans hbt⟩
          exact ⟨hab, fun h => ha (hK _ _ h)⟩
    · rw [edgeSet_sdiff, Set.ncard_sdiff (edgeSet_mono hKH) (Set.toFinite _)]
      have := Set.ncard_le_ncard (edgeSet_mono hKH) (Set.toFinite _)
      omega

/-- The number of the graphs that arise from a connected graph `K` on the points of `S` by adding a
forest rooted at `S`, multiplied by the number of points. -/
theorem ncard_connected_ge_mul (hS : S.Nonempty) (hK : ∀ u v, K.Adj u v → u ∈ S)
    (hKr : ∀ u ∈ S, ∀ v ∈ S, K.Reachable u v) :
    {H | K ≤ H ∧ H.Connected ∧
        H.edgeSet.ncard + S.ncard = K.edgeSet.ncard + Nat.card V}.ncard * Nat.card V =
      S.ncard * Nat.card V ^ (Nat.card V - S.ncard) := by
  rw [← (bijOn_sup_isRootedForest hS hK hKr).image_eq,
    (bijOn_sup_isRootedForest hS hK hKr).injOn.ncard_image, ncard_isRootedForest_mul]

end Union

end SimpleGraph
