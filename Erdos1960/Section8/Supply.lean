module

public import Erdos1960.Section8.JoinedPaths
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases

/-! # Section 8: the parts of a cycle with crossing diagonals

The parts of the cycle are taken from different components of a graph: single edges `u v`, which
become the diagonals, sets of points of components of middle size, and sets of points of large
components. The cycle passes through `u_1, …, u_d, v_1, …, v_d` in this order. Between two of these
points it passes through a component of middle size, a large component, and another component of
middle size, and new edges lead from each of them to the next one. -/

@[expose] public section

namespace Erdos1960

/-- The map `g` of the cycle of order `k` into the graph `G` is a cycle of `G` with exactly `d`
diagonals, which join the points `i 0, …, i (d - 1)` to the points `i d, …, i (2d - 1)` that follow
them, in the same order. -/
def IsCrossingCycle {V : Type*} (d : ℕ) {G : SimpleGraph V} {k : ℕ}
    (g : SimpleGraph.cycleGraph k →g G) (i : Fin (2 * d) → Fin k) : Prop :=
  3 ≤ k ∧ Function.Injective g ∧ StrictMono i ∧
    (∀ j : Fin d, ¬ (SimpleGraph.cycleGraph k).Adj (i ⟨j, by omega⟩) (i ⟨d + j, by omega⟩)) ∧
    ∀ a b : Fin k, a < b →
      (G.Adj (g a) (g b) ↔ (SimpleGraph.cycleGraph k).Adj a b ∨
        ∃ j : Fin d, a = i ⟨j, by omega⟩ ∧ b = i ⟨d + j, by omega⟩)

/-- The parts of a cycle with `d` crossing diagonals, in different components of `G`:
`g ^ 4` edges for each of the diagonals; for each of the `2 d` endpoints of the diagonals and each
of the two directions, `m` components with `b` points in each of them; and `2 d` components with `q`
points in each of them. -/
structure Supply {n : ℕ} (G : SimpleGraph (Fin n)) (d g m b q : ℕ) where
  /-- The endpoints of the edge `t` for the diagonal `j`. -/
  w : Fin d → (Fin 2 × Fin 2 → Fin g) → Fin 2 → Fin n
  /-- The points of the component `k` for the endpoint `i` and the direction `c`. -/
  F : Fin (2 * d) → Fin 2 → Fin m → Fin b → Fin n
  /-- The points of the large component `i`. -/
  Q : Fin (2 * d) → Fin q → Fin n
  /-- The component of each part. -/
  comp : (Fin d × (Fin 2 × Fin 2 → Fin g)) ⊕ (Fin (2 * d) × Fin 2 × Fin m) ⊕ Fin (2 * d) →
    G.ConnectedComponent
  adj : ∀ j t, G.Adj (w j t 0) (w j t 1)
  comp_injective : Function.Injective comp
  comp_w : ∀ j t σ, G.connectedComponentMk (w j t σ) = comp (.inl (j, t))
  comp_F : ∀ i c k x, G.connectedComponentMk (F i c k x) = comp (.inr (.inl (i, c, k)))
  comp_Q : ∀ i x, G.connectedComponentMk (Q i x) = comp (.inr (.inr i))
  F_injective : ∀ i c k, Function.Injective (F i c k)
  Q_injective : ∀ i, Function.Injective (Q i)

/-- A choice of the parts of the cycle: an edge for each diagonal; and, for each endpoint and each
direction, a component of middle size, two of its points, and a point of a large component. -/
abbrev Choice (d g m b q : ℕ) : Type :=
  (Fin d → (Fin 2 × Fin 2 → Fin g)) × (Fin (2 * d) × Fin 2 → Fin m × Fin b × Fin b × Fin q)

namespace Supply

variable {n d g m b q : ℕ} {G : SimpleGraph (Fin n)} (P : Supply G d g m b q)

/-- The large component to which the direction `c` of the endpoint `i` leads. -/
def target [NeZero d] (i : Fin (2 * d)) (c : Fin 2) : Fin (2 * d) := if c = 0 then i else i - 1

/-- The endpoint `i` of a diagonal: the points `u_1, …, u_d, v_1, …, v_d`. -/
def a (κ : Choice d g m b q) (i : Fin (2 * d)) : Fin n := P.w i.modNat (κ.1 i.modNat) i.divNat

/-- The point of the component of middle size that is joined to the endpoint. -/
def x (κ : Choice d g m b q) (i : Fin (2 * d)) (c : Fin 2) : Fin n :=
  P.F i c (κ.2 (i, c)).1 (κ.2 (i, c)).2.1

/-- The point of the component of middle size that is joined to the large component. -/
def y (κ : Choice d g m b q) (i : Fin (2 * d)) (c : Fin 2) : Fin n :=
  P.F i c (κ.2 (i, c)).1 (κ.2 (i, c)).2.2.1

variable [NeZero d]

/-- The point of the large component that is joined to the component of middle size. -/
def z (κ : Choice d g m b q) (i : Fin (2 * d)) (c : Fin 2) : Fin n :=
  P.Q (target i c) (κ.2 (i, c)).2.2.2

/-- The first point of the path `k` of the cycle. The paths `4 i, …, 4 i + 3` are the endpoint `i`
and the three paths between the endpoints `i` and `i + 1`. -/
def start (κ : Choice d g m b q) (k : Fin (2 * d * 4)) : Fin n :=
  ![P.a κ k.divNat, P.x κ k.divNat 0, P.z κ k.divNat 0, P.y κ (k.divNat + 1) 1] k.modNat

/-- The last point of the path `k` of the cycle. -/
def stop (κ : Choice d g m b q) (k : Fin (2 * d * 4)) : Fin n :=
  ![P.a κ k.divNat, P.y κ k.divNat 0, P.z κ (k.divNat + 1) 1, P.x κ (k.divNat + 1) 1] k.modNat

/-- The part to which the path `k` of the cycle belongs. -/
def part (κ : Choice d g m b q) (k : Fin (2 * d * 4)) :
    (Fin d × (Fin 2 × Fin 2 → Fin g)) ⊕ (Fin (2 * d) × Fin 2 × Fin m) ⊕ Fin (2 * d) :=
  ![.inl (k.divNat.modNat, κ.1 k.divNat.modNat), .inr (.inl (k.divNat, 0, (κ.2 (k.divNat, 0)).1)),
    .inr (.inr k.divNat), .inr (.inl (k.divNat + 1, 1, (κ.2 (k.divNat + 1, 1)).1))] k.modNat

/-- The component of the first point of the path `k`. -/
theorem comp_start (κ : Choice d g m b q) (k : Fin (2 * d * 4)) :
    G.connectedComponentMk (P.start κ k) = P.comp (part κ k) := by
  unfold start part
  generalize k.modNat = c
  fin_cases c
  · exact P.comp_w _ _ _
  · exact P.comp_F _ _ _ _
  · exact P.comp_Q _ _
  · exact P.comp_F _ _ _ _

/-- The component of the last point of the path `k`. -/
theorem comp_stop (κ : Choice d g m b q) (k : Fin (2 * d * 4)) :
    G.connectedComponentMk (P.stop κ k) = P.comp (part κ k) := by
  unfold stop part
  generalize k.modNat = c
  fin_cases c
  · exact P.comp_w _ _ _
  · exact P.comp_F _ _ _ _
  · refine (P.comp_Q _ _).trans ?_
    simp [target]
  · exact P.comp_F _ _ _ _

/-- The paths `k` and `k'` are the two endpoints of a diagonal. -/
def IsDiagonal (k k' : Fin (2 * d * 4)) : Prop :=
  k.modNat = 0 ∧ k'.modNat = 0 ∧ k.divNat.modNat = k'.divNat.modNat ∧
    k.divNat.divNat ≠ k'.divNat.divNat

omit [NeZero d] in
/-- A number below `a b` is given by its quotient and its remainder. -/
theorem ext_divNat {a b : ℕ} {k k' : Fin (a * b)} (h : k.divNat = k'.divNat)
    (h' : k.modNat = k'.modNat) : k = k' := by
  exact finProdFinEquiv.symm.injective (Prod.ext h h')

/-- Two paths in the same component are the endpoints of a diagonal. -/
theorem part_eq {κ : Choice d g m b q} {k k' : Fin (2 * d * 4)} (h : part κ k = part κ k')
    (hk : k ≠ k') : IsDiagonal k k' := by
  have key : k.divNat = k'.divNat → k.modNat ≠ k'.modNat := fun h1 h2 => hk (ext_divNat h1 h2)
  have key' : k.divNat.modNat = k'.divNat.modNat → k.divNat.divNat = k'.divNat.divNat →
    k.divNat = k'.divNat := fun h1 h2 => ext_divNat h2 h1
  unfold part at h
  unfold IsDiagonal
  revert h key
  generalize k.modNat = c
  generalize k'.modNat = c'
  fin_cases c <;> fin_cases c' <;> simp_all
  exact fun h1 h2 h3 => h2 (key' h1 h3)

omit [NeZero d] in
private theorem val_divNat {a b : ℕ} (k : Fin (a * b)) : k.divNat.val = k.val / b := rfl

omit [NeZero d] in
private theorem val_modNat {a b : ℕ} (k : Fin (a * b)) : k.modNat.val = k.val % b := rfl

private theorem val_succ {M : ℕ} [NeZero M] (k : Fin M) :
    (k + 1).val = if k.val + 1 < M then k.val + 1 else 0 := by
  have := k.2
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show k.val + 1 = M by omega, Nat.mod_self]

/-- The kind of the next path. -/
theorem modNat_succ (k : Fin (2 * d * 4)) : (k + 1).modNat = k.modNat + 1 := by
  refine Fin.ext ?_
  have h1 := k.2
  rw [val_modNat, val_succ, Fin.val_add, val_modNat]
  split_ifs with h
  · simp
  · have : k.val + 1 = 2 * d * 4 := by omega
    simp only [Fin.val_one]
    omega

/-- The position of the next path. -/
theorem divNat_succ (k : Fin (2 * d * 4)) :
    (k + 1).divNat = if k.modNat = 3 then k.divNat + 1 else k.divNat := by
  refine Fin.ext ?_
  have h1 := k.2
  have h2 : k.modNat = 3 ↔ k.val % 4 = 3 := by rw [Fin.ext_iff, val_modNat]; rfl
  rw [val_divNat, val_succ, apply_ite Fin.val, val_succ, val_divNat, if_congr h2 rfl rfl]
  split_ifs <;> omega

/-- The new edges between the parts, in the cyclic order of the paths. -/
theorem link_mem {κ : Choice d g m b q} {S : Set (Sym2 (Fin n))}
    (h1 : ∀ i c, s(P.a κ i, P.x κ i c) ∈ S) (h2 : ∀ i c, s(P.y κ i c, P.z κ i c) ∈ S)
    (k : Fin (2 * d * 4)) : s(P.stop κ k, P.start κ (k + 1)) ∈ S := by
  unfold stop start
  rw [modNat_succ, divNat_succ]
  generalize k.modNat = c
  fin_cases c
  · exact h1 _ 0
  · exact h2 _ 0
  · exact Sym2.eq_swap ▸ h2 (k.divNat + 1) 1
  · exact Sym2.eq_swap ▸ h1 (k.divNat + 1) 1

/-- **A cycle with crossing diagonals.** The parts of the choice `κ` are joined by the new edges `S`
in cyclic order, and `S` contains no other pair of points of the shortest paths in these parts. Then
the graph with the new edges contains a cycle with `d` crossing diagonals. -/
theorem exists_isCrossingCycle (κ : Choice d g m b q) (S : Set (Sym2 (Fin n))) {l : ℕ}
    (hl : ∀ u v, G.dist u v ≤ l) (h5 : ∀ k, s(P.stop κ k, P.start κ (k + 1)) ∈ S)
    (h6 : ∀ k r k' r', r ≤ l → r' ≤ l →
      s(geodesic G (P.start κ k) (P.stop κ k) r, geodesic G (P.start κ k') (P.stop κ k') r') ∈ S →
        ∃ k'', s(geodesic G (P.start κ k) (P.stop κ k) r,
          geodesic G (P.start κ k') (P.stop κ k') r') = s(P.stop κ k'', P.start κ (k'' + 1))) :
    ∃ (K : ℕ) (g : SimpleGraph.cycleGraph K →g G ⊔ SimpleGraph.fromEdgeSet S)
      (i : Fin (2 * d) → Fin K), K ≤ 2 * d * 4 * (l + 1) ∧ IsCrossingCycle d g i := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have h1 : ∀ k, G.Reachable (P.start κ k) (P.stop κ k) := fun k =>
    SimpleGraph.ConnectedComponent.exact ((P.comp_start κ k).trans (P.comp_stop κ k).symm)
  have h2 : ∀ k k', k ≠ k' → G.Reachable (P.start κ k) (P.start κ k') → IsDiagonal k k' := by
    intro k k' hk h
    have h := SimpleGraph.ConnectedComponent.sound h
    rw [comp_start, comp_start] at h
    exact part_eq (P.comp_injective h) hk
  have h3 : ∀ k k' : Fin (2 * d * 4), IsDiagonal k k' → G.Adj (P.start κ k) (P.start κ k') ∧
      P.start κ k = P.stop κ k ∧ P.start κ k' = P.stop κ k' := by
    rintro k k' ⟨h7, h8, h9, h10⟩
    have hs : ∀ k : Fin (2 * d * 4), k.modNat = 0 → P.start κ k = P.a κ k.divNat ∧
        P.stop κ k = P.a κ k.divNat := fun k hk => by
      unfold start stop
      rw [hk]
      exact ⟨rfl, rfl⟩
    rw [(hs k h7).1, (hs k h7).2, (hs k' h8).1, (hs k' h8).2]
    refine ⟨?_, rfl, rfl⟩
    unfold a
    rw [h9]
    have h11 := P.adj k'.divNat.modNat (κ.1 k'.divNat.modNat)
    revert h10
    generalize k.divNat.divNat = σ
    generalize k'.divNat.divNat = σ'
    intro h10
    fin_cases σ <;> fin_cases σ'
    · exact absurd rfl h10
    · exact h11
    · exact h11.symm
    · exact absurd rfl h10
  have h4 : ∀ k k' : Fin (2 * d * 4), IsDiagonal k k' → k' ≠ k + 1 ∧ k ≠ k' + 1 := by
    rintro k k' ⟨h7, h8, -, -⟩
    constructor
    · rintro rfl
      rw [modNat_succ, h7] at h8
      exact absurd h8 (by decide)
    · rintro rfl
      rw [modNat_succ, h8] at h7
      exact absurd h7 (by decide)
  obtain ⟨f, pos, hf, hpos, hch, hadj⟩ := exists_cycle_of_new_edges (G := G) (by omega)
    (P.start κ) (P.stop κ) IsDiagonal S h1 h2 h3 h4 h5
    fun k r k' r' hr hr' => h6 k r k' r' (hr.trans (hl _ _)) (hr'.trans (hl _ _))
  -- the paths of the endpoints of the diagonals
  let v : Fin (2 * d) → Fin (2 * d * 4) := fun t => finProdFinEquiv (t, 0)
  have hv1 : ∀ t, (v t).divNat = t := fun t =>
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (t, (0 : Fin 4)))
  have hv2 : ∀ t, (v t).modNat = 0 := fun t =>
    congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (t, (0 : Fin 4)))
  have hvm : StrictMono v := fun t t' ht => by
    rw [Fin.lt_def] at ht ⊢
    simp only [v, finProdFinEquiv_apply_val, Fin.val_zero]
    omega
  have hdiag : ∀ j : Fin d, IsDiagonal (v ⟨j, by omega⟩) (v ⟨d + j, by omega⟩) := by
    intro j
    refine ⟨hv2 _, hv2 _, ?_, ?_⟩
    · rw [hv1, hv1]
      refine Fin.ext ?_
      rw [val_modNat, val_modNat]
      simp
    · rw [hv1, hv1]
      intro h
      have h := congrArg Fin.val h
      rw [val_divNat, val_divNat] at h
      have hj := j.2
      simp only [Nat.div_eq_of_lt hj, Nat.add_div_left _ hd] at h
      omega
  refine ⟨_, f, fun t => pos (v t), ?_, ?_, hf, hpos.comp hvm, fun j => hch _ _ (hdiag j), ?_⟩
  · calc ∑ k, (G.dist (P.start κ k) (P.stop κ k) + 1)
        ≤ ∑ _k : Fin (2 * d * 4), (l + 1) :=
          Finset.sum_le_sum fun k _ => Nat.add_le_add_right (hl _ _) 1
      _ = 2 * d * 4 * (l + 1) := by simp
  · calc 3 ≤ 2 * d * 4 := by omega
      _ = ∑ _k : Fin (2 * d * 4), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => Nat.le_add_left _ _
  · intro s t hst
    rw [hadj]
    refine or_congr Iff.rfl ⟨?_, ?_⟩
    · rintro ⟨k, k', rfl, rfl, h7, h8, h9, h10⟩
      have hkk := Fin.lt_def.1 (hpos.lt_iff_lt.1 hst)
      have h7' := congrArg Fin.val h7
      have h8' := congrArg Fin.val h8
      have h9' : k.divNat.val % d = k'.divNat.val % d := congrArg Fin.val h9
      have h10' : k.divNat.val / d ≠ k'.divNat.val / d := fun h => h10 (Fin.ext h)
      rw [val_modNat] at h7' h8'
      have h11 : k.divNat.val < k'.divNat.val := by
        rw [val_divNat, val_divNat]
        simp only [Fin.val_zero] at h7' h8'
        omega
      have h12 := k.divNat.2
      have h13 := k'.divNat.2
      have h14 := Nat.div_add_mod k.divNat.val d
      have h15 := Nat.div_add_mod k'.divNat.val d
      have h16 := Nat.mod_lt k.divNat.val hd
      have h17 : k.divNat.val / d < 2 := by rw [Nat.div_lt_iff_lt_mul hd]; exact h12
      have h18 : k'.divNat.val / d < 2 := by rw [Nat.div_lt_iff_lt_mul hd]; exact h13
      have h19 := Nat.div_le_div_right (c := d) h11.le
      have h20 : k.divNat.val / d = 0 ∧ k'.divNat.val / d = 1 := by
        revert h10' h17 h18 h19
        generalize k.divNat.val / d = A
        generalize k'.divNat.val / d = B
        omega
      rw [h20.1] at h14
      rw [h20.2] at h15
      refine ⟨⟨k.divNat.val, by omega⟩, congrArg pos ?_, congrArg pos ?_⟩
      · exact ext_divNat (hv1 _).symm (h7.trans (hv2 _).symm)
      · refine ext_divNat (Eq.trans (Fin.ext ?_) (hv1 _).symm) (h8.trans (hv2 _).symm)
        simp only
        omega
    · rintro ⟨j, rfl, rfl⟩
      exact ⟨_, _, rfl, rfl, hdiag j⟩

end Supply

end Erdos1960
