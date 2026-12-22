module

public import Erdos1960.External.Dirac.TopologicalK4
public import Erdos1960.Section8.DiagonalCount
public import Mathlib.Tactic.FinCases

/-! # Section 10: a cycle with two crossing diagonals

The endpoints of two crossing diagonals of a cycle are four points of which any two are joined by an
arc of the cycle or by a diagonal, and these paths have no other common points: a topological
complete graph of order `4`. -/

@[expose] public section

namespace Erdos1960.Remarks

open SimpleGraph Diagonal

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- The arc of a cycle from a point to a later one. -/
theorem exists_arc (x y : Fin k) (hxy : x ≤ y) :
    ∃ w : (cycleGraph k).Walk x y, w.IsPath ∧ ∀ z ∈ w.support, x ≤ z ∧ z ≤ y := by
  obtain ⟨m, hm⟩ : ∃ m, y.val = x.val + m := ⟨y.val - x.val, by rw [Fin.le_def] at hxy; omega⟩
  induction m generalizing y with
  | zero =>
    obtain rfl : x = y := Fin.ext (by omega)
    exact ⟨Walk.nil, Walk.IsPath.nil, fun z hz => by simp at hz; subst hz; exact ⟨le_rfl, le_rfl⟩⟩
  | succ m ih =>
    let y' : Fin k := ⟨x.val + m, by omega⟩
    obtain ⟨w, hw, hw'⟩ := ih y' (by rw [Fin.le_def]; simp [y']) rfl
    have hadj : (cycleGraph k).Adj y' y :=
      (cycleGraph_adj_of_succ (x := y) (y := y') (by simp only [y']; omega)).symm
    have hlt : y' < y := by rw [Fin.lt_def]; simp only [y']; omega
    refine ⟨w.concat hadj, hw.concat (fun h => ?_) hadj, fun z hz => ?_⟩
    · exact absurd (hw' y h).2 (not_le.2 hlt)
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | rfl
      · exact ⟨(hw' z hz).1, (hw' z hz).2.trans hlt.le⟩
      · exact ⟨hxy, le_rfl⟩

/-- The arc of a cycle between two points that passes through the first and the last point. -/
theorem exists_outer_arc (hk : 2 ≤ k) (x y : Fin k) (hxy : x < y) :
    ∃ w : (cycleGraph k).Walk x y, w.IsPath ∧ ∀ z ∈ w.support, z ≤ x ∨ y ≤ z := by
  let a : Fin k := ⟨0, by omega⟩
  let b : Fin k := ⟨k - 1, by omega⟩
  obtain ⟨p, hp, hp'⟩ := exists_arc a x (by rw [Fin.le_def]; simp [a])
  obtain ⟨q, hq, hq'⟩ := exists_arc y b (by rw [Fin.le_def]; simp only [b]; omega)
  have hadj : (cycleGraph k).Adj a b := cycleGraph_adj_of_last hk rfl (by simp only [b]; omega)
  have ha : a ∉ q.reverse.support := by
    rw [Walk.support_reverse, List.mem_reverse]
    intro h
    have := (hq' a h).1
    rw [Fin.le_def] at this
    rw [Fin.lt_def] at hxy
    simp only [a] at this
    omega
  refine ⟨p.reverse.append (Walk.cons hadj q.reverse), ?_, fun z hz => ?_⟩
  · rw [Walk.isPath_append]
    refine ⟨hp.reverse, by simpa using hq.reverse, fun z hz hz' => ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hz
    rw [Walk.support_cons, List.tail_cons, Walk.support_reverse, List.mem_reverse] at hz'
    exact absurd ((hq' z hz').1.trans (hp' z hz).2) (not_le.2 hxy)
  · rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons, Walk.support_reverse,
      List.mem_reverse, Walk.support_reverse, List.mem_reverse] at hz
    rcases hz with hz | rfl | hz
    · exact Or.inl (hp' z hz).2
    · exact Or.inl (hp' _ p.start_mem_support).2
    · exact Or.inr (hq' z hz).1

/-- A cycle with two crossing diagonals contains a topological complete graph of order `4`. -/
theorem containsTopologicalComplete_of_crossing (g : cycleGraph k →g G)
    (hg : Function.Injective g) (i : Fin 4 → Fin k) (hi : StrictMono i)
    (h02 : G.Adj (g (i 0)) (g (i 2))) (h13 : G.Adj (g (i 1)) (g (i 3))) :
    G.ContainsTopologicalComplete 4 := by
  classical
  have i01 : i 0 < i 1 := hi (by decide)
  have i12 : i 1 < i 2 := hi (by decide)
  have i23 : i 2 < i 3 := hi (by decide)
  -- the points of the cycle that each path uses
  let S : Fin 4 → Fin 4 → Set (Fin k) := fun a b =>
    if a = 0 ∧ b = 3 then {z | z ≤ i 0 ∨ i 3 ≤ z}
    else if a.val + 1 = b.val then {z | i a ≤ z ∧ z ≤ i b} else {z | z = i a ∨ z = i b}
  have hmap : ∀ {x y : Fin k} (w : (cycleGraph k).Walk x y), w.IsPath → ∀ T : Set (Fin k),
      (∀ z ∈ w.support, z ∈ T) → ∃ w' : G.Walk (g x) (g y), w'.IsPath ∧
        ∀ v ∈ w'.support, ∃ z ∈ T, g z = v := by
    intro x y w hw T hT
    refine ⟨w.map g, hw.map hg, fun v hv => ?_⟩
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨z, hz, rfl⟩ := hv
    exact ⟨z, hT z hz, rfl⟩
  have hedge : ∀ a b : Fin 4, G.Adj (g (i a)) (g (i b)) → ∃ w' : G.Walk (g (i a)) (g (i b)),
      w'.IsPath ∧ ∀ v ∈ w'.support, ∃ z ∈ {z | z = i a ∨ z = i b}, g z = v := by
    intro a b hab
    refine ⟨hab.toWalk, by simpa using hab.ne, fun v hv => ?_⟩
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hv
    rcases hv with rfl | rfl
    · exact ⟨i a, Or.inl rfl, rfl⟩
    · exact ⟨i b, Or.inr rfl, rfl⟩
  have hw : ∀ a b : Fin 4, ∃ w : G.Walk (g (i a)) (g (i b)), a < b →
      w.IsPath ∧ ∀ v ∈ w.support, ∃ z ∈ S a b, g z = v := by
    intro a b
    by_cases hab : a < b
    swap
    · obtain ⟨w⟩ := (preconnected_cycleGraph (n := k) (i a) (i b)).map g
      exact ⟨w, fun h => absurd h hab⟩
    have hk2 : 2 ≤ k := by have := (i 1).isLt; rw [Fin.lt_def] at i01; omega
    have harc : ∀ x y : Fin 4, i x < i y → ∃ w' : G.Walk (g (i x)) (g (i y)), w'.IsPath ∧
        ∀ v ∈ w'.support, ∃ z ∈ {z | i x ≤ z ∧ z ≤ i y}, g z = v := by
      intro x y hxy
      obtain ⟨w, hw, hw'⟩ := exists_arc (i x) (i y) hxy.le
      exact hmap w hw _ hw'
    have hout : ∃ w' : G.Walk (g (i 0)) (g (i 3)), w'.IsPath ∧
        ∀ v ∈ w'.support, ∃ z ∈ {z | z ≤ i 0 ∨ i 3 ≤ z}, g z = v := by
      obtain ⟨w, hw, hw'⟩ := exists_outer_arc hk2 (i 0) (i 3) (i01.trans (i12.trans i23))
      exact hmap w hw _ hw'
    have : ∃ w : G.Walk (g (i a)) (g (i b)), w.IsPath ∧ ∀ v ∈ w.support, ∃ z ∈ S a b, g z = v := by
      fin_cases a <;> fin_cases b <;> simp at hab
      · exact harc 0 1 i01
      · exact hedge 0 2 h02
      · exact hout
      · exact harc 1 2 i12
      · exact hedge 1 3 h13
      · exact harc 2 3 i23
    obtain ⟨w, hw⟩ := this
    exact ⟨w, fun _ => hw⟩
  choose p hp using hw
  rw [Fin.lt_def] at i01 i12 i23
  have hpairs : ∀ a b : Fin 4, a < b → (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by decide
  have hfour : ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide
  have s01 : ∀ z, z ∈ S 0 1 → (i 0).val ≤ z.val ∧ z.val ≤ (i 1).val := fun z h => by
    simpa [S] using h
  have s02 : ∀ z, z ∈ S 0 2 → z.val = (i 0).val ∨ z.val = (i 2).val := fun z h => by
    have h' : z = i 0 ∨ z = i 2 := by simpa [S] using h
    exact h'.imp (congrArg Fin.val) (congrArg Fin.val)
  have s03 : ∀ z, z ∈ S 0 3 → z.val ≤ (i 0).val ∨ (i 3).val ≤ z.val := fun z h => by
    simpa [S] using h
  have s12 : ∀ z, z ∈ S 1 2 → (i 1).val ≤ z.val ∧ z.val ≤ (i 2).val := fun z h => by
    simpa [S] using h
  have s13 : ∀ z, z ∈ S 1 3 → z.val = (i 1).val ∨ z.val = (i 3).val := fun z h => by
    have h' : z = i 1 ∨ z = i 3 := by simpa [S] using h
    exact h'.imp (congrArg Fin.val) (congrArg Fin.val)
  have s23 : ∀ z, z ∈ S 2 3 → (i 2).val ≤ z.val ∧ z.val ≤ (i 3).val := fun z h => by
    simpa [S] using h
  refine ⟨⟨fun a => g (i a), fun a b h => hi.injective (hg h)⟩, p, fun a b hab => (hp a b hab).1,
    fun a b l hab hl => ?_, fun a b a' b' hab hab' hne v hv hv' => ?_⟩
  · obtain ⟨z, hz, h⟩ := (hp a b hab).2 _ hl
    obtain rfl := hg h
    have hl4 := hfour l
    rcases hpairs a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩
    · have := s01 _ hz
      rcases hl4 with rfl | rfl | rfl | rfl <;> first | decide | omega
    · have := s02 _ hz
      rcases hl4 with rfl | rfl | rfl | rfl <;> first | decide | omega
    · have := s03 _ hz
      rcases hl4 with rfl | rfl | rfl | rfl <;> first | decide | omega
    · have := s12 _ hz
      rcases hl4 with rfl | rfl | rfl | rfl <;> first | decide | omega
    · have := s13 _ hz
      rcases hl4 with rfl | rfl | rfl | rfl <;> first | decide | omega
    · have := s23 _ hz
      rcases hl4 with rfl | rfl | rfl | rfl <;> first | decide | omega
  · obtain ⟨z, hz, rfl⟩ := (hp a b hab).2 _ hv
    obtain ⟨z', hz', h⟩ := (hp a' b' hab').2 _ hv'
    obtain rfl := hg h
    have key : z'.val = (i 0).val ∨ z'.val = (i 1).val ∨ z'.val = (i 2).val ∨
        z'.val = (i 3).val := by
      rcases hpairs a b hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ <;>
      rcases hpairs a' b' hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      first
      | exact absurd rfl hne
      | (have h1 := s01 z'; have h2 := s02 z'; have h3 := s03 z'; have h4 := s12 z'
         have h5 := s13 z'; have h6 := s23 z'
         simp only [hz, hz', true_implies] at h1 h2 h3 h4 h5 h6
         omega)
    rcases key with h | h | h | h
    exacts [⟨0, congrArg g (Fin.ext h).symm⟩, ⟨1, congrArg g (Fin.ext h).symm⟩,
      ⟨2, congrArg g (Fin.ext h).symm⟩, ⟨3, congrArg g (Fin.ext h).symm⟩]

end Erdos1960.Remarks
