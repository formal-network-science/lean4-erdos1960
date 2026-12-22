module

public import Erdos1960.Section8.JoinedPaths
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Tactic.FinCases

/-! # Section 8: the points of a cycle with crossing diagonals

The cycle passes through `u_1, …, u_d, v_1, …, v_d` in this order, where `u_j v_j` are edges of a
graph `H`. Between two of these points it passes through three parts of `H`: a part joined to the
first point, a large part, and a part joined to the second point. Edges that do not belong to `H`
lead from each part to the next one. -/

@[expose] public section

namespace Erdos1960

/-- The points in which a cycle with `d` crossing diagonals enters and leaves the parts of a graph:
the endpoints `a i` of the diagonals, in the order `u_1, …, u_d, v_1, …, v_d`; for each endpoint
`a i` and each of the two directions `c`, the points `x i c` and `y i c` of the part next to it; and
the point `z i c` of the large part that follows. -/
structure CyclePoints (d : ℕ) (V : Type*) where
  /-- The endpoints of the diagonals. -/
  a : Fin (2 * d) → V
  /-- The points that are joined to the endpoints. -/
  x : Fin (2 * d) → Fin 2 → V
  /-- The points that are joined to the large parts. -/
  y : Fin (2 * d) → Fin 2 → V
  /-- The points of the large parts. -/
  z : Fin (2 * d) → Fin 2 → V

namespace CyclePoints

variable {d : ℕ} {V : Type*} (P : CyclePoints d V)

/-- A number below `a b` is given by its quotient and its remainder. -/
theorem ext_divNat {a b : ℕ} {k k' : Fin (a * b)} (h : k.divNat = k'.divNat)
    (h' : k.modNat = k'.modNat) : k = k' := by
  exact finProdFinEquiv.symm.injective (Prod.ext h h')

private theorem val_divNat {a b : ℕ} (k : Fin (a * b)) : k.divNat.val = k.val / b := rfl

private theorem val_modNat {a b : ℕ} (k : Fin (a * b)) : k.modNat.val = k.val % b := rfl

private theorem val_succ {M : ℕ} [NeZero M] (k : Fin M) :
    (k + 1).val = if k.val + 1 < M then k.val + 1 else 0 := by
  have := k.2
  rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show k.val + 1 = M by omega, Nat.mod_self]

variable [NeZero d]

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

/-- The large part to which the direction `c` of the endpoint `i` leads: the part `i` is passed
between the endpoints `i` and `i + 1`. -/
def target (i : Fin (2 * d)) (c : Fin 2) : Fin (2 * d) := if c = 0 then i else i - 1

/-- The first point of the path `k` of the cycle. The paths `4 i, …, 4 i + 3` are the endpoint `i`
and the three paths between the endpoints `i` and `i + 1`. -/
def start (k : Fin (2 * d * 4)) : V :=
  ![P.a k.divNat, P.x k.divNat 0, P.z k.divNat 0, P.y (k.divNat + 1) 1] k.modNat

/-- The last point of the path `k` of the cycle. -/
def stop (k : Fin (2 * d * 4)) : V :=
  ![P.a k.divNat, P.y k.divNat 0, P.z (k.divNat + 1) 1, P.x (k.divNat + 1) 1] k.modNat

/-- The part to which the path `k` of the cycle belongs: an edge for a diagonal, a part next to an
endpoint, or a large part. -/
def part (k : Fin (2 * d * 4)) : Fin d ⊕ (Fin (2 * d) × Fin 2) ⊕ Fin (2 * d) :=
  ![.inl k.divNat.modNat, .inr (.inl (k.divNat, 0)), .inr (.inr k.divNat),
    .inr (.inl (k.divNat + 1, 1))] k.modNat

/-- The paths `k` and `k'` are the two endpoints of a diagonal. -/
def IsDiagonal (k k' : Fin (2 * d * 4)) : Prop :=
  k.modNat = 0 ∧ k'.modNat = 0 ∧ k.divNat.modNat = k'.divNat.modNat ∧
    k.divNat.divNat ≠ k'.divNat.divNat

/-- Two paths in the same part are the endpoints of a diagonal. -/
theorem part_eq {k k' : Fin (2 * d * 4)} (h : part k = part k')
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

/-- The edges between the parts, in the cyclic order of the paths. -/
theorem link_mem {S : Set (Sym2 V)} (h1 : ∀ i c, s(P.a i, P.x i c) ∈ S)
    (h2 : ∀ i c, s(P.y i c, P.z i c) ∈ S) (k : Fin (2 * d * 4)) :
    s(P.stop k, P.start (k + 1)) ∈ S := by
  unfold stop start
  rw [modNat_succ, divNat_succ]
  generalize k.modNat = c
  fin_cases c
  · exact h1 _ 0
  · exact h2 _ 0
  · exact Sym2.eq_swap ▸ h2 (k.divNat + 1) 1
  · exact Sym2.eq_swap ▸ h1 (k.divNat + 1) 1

/-- The edge from the endpoint `i` in the direction `c` is one of the edges between the parts. -/
theorem exists_link_x (i : Fin (2 * d)) (c : Fin 2) :
    ∃ k, s(P.a i, P.x i c) = s(P.stop k, P.start (k + 1)) := by
  fin_cases c
  · refine ⟨finProdFinEquiv (i, 0), ?_⟩
    unfold stop start
    rw [modNat_succ, divNat_succ]
    have h1 : (finProdFinEquiv (i, (0 : Fin 4))).divNat = i :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, (0 : Fin 4)))
    have h2 : (finProdFinEquiv (i, (0 : Fin 4))).modNat = 0 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, (0 : Fin 4)))
    rw [h1, h2]
    rfl
  · refine ⟨finProdFinEquiv (i - 1, 3), ?_⟩
    unfold stop start
    rw [modNat_succ, divNat_succ]
    have h1 : (finProdFinEquiv (i - 1, (3 : Fin 4))).divNat = i - 1 :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i - 1, (3 : Fin 4)))
    have h2 : (finProdFinEquiv (i - 1, (3 : Fin 4))).modNat = 3 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i - 1, (3 : Fin 4)))
    rw [h1, h2, ite_eq_left rfl, sub_add_cancel]
    exact Sym2.eq_swap

/-- The edge from the part next to the endpoint `i`, in the direction `c`, to the large part is one
of the edges between the parts. -/
theorem exists_link_y (i : Fin (2 * d)) (c : Fin 2) :
    ∃ k, s(P.y i c, P.z i c) = s(P.stop k, P.start (k + 1)) := by
  fin_cases c
  · refine ⟨finProdFinEquiv (i, 1), ?_⟩
    unfold stop start
    rw [modNat_succ, divNat_succ]
    have h1 : (finProdFinEquiv (i, (1 : Fin 4))).divNat = i :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, (1 : Fin 4)))
    have h2 : (finProdFinEquiv (i, (1 : Fin 4))).modNat = 1 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, (1 : Fin 4)))
    rw [h1, h2]
    rfl
  · refine ⟨finProdFinEquiv (i - 1, 2), ?_⟩
    unfold stop start
    rw [modNat_succ, divNat_succ]
    have h1 : (finProdFinEquiv (i - 1, (2 : Fin 4))).divNat = i - 1 :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i - 1, (2 : Fin 4)))
    have h2 : (finProdFinEquiv (i - 1, (2 : Fin 4))).modNat = 2 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i - 1, (2 : Fin 4)))
    rw [h1, h2, ite_eq_right (by decide), sub_add_cancel]
    exact Sym2.eq_swap

/-- **A cycle with crossing diagonals.** The parts of the graph `H` are joined by the edges `S` in
cyclic order, and `S` contains no other pair of points of the shortest paths in these parts. Then
the graph with the edges `S` contains a cycle with `d` crossing diagonals. -/
theorem exists_isCrossingCycle {H : SimpleGraph V} (S : Set (Sym2 V)) {l : ℕ}
    (hadj : ∀ i i' : Fin (2 * d), i.modNat = i'.modNat → i ≠ i' → H.Adj (P.a i) (P.a i'))
    (h1 : ∀ k, H.Reachable (P.start k) (P.stop k)) (hl : ∀ k, H.dist (P.start k) (P.stop k) ≤ l)
    (hpart : ∀ k k', H.Reachable (P.start k) (P.start k') → part k = part k')
    (h5 : ∀ k, s(P.stop k, P.start (k + 1)) ∈ S)
    (h6 : ∀ k r k' r', r ≤ l → r' ≤ l →
      s(geodesic H (P.start k) (P.stop k) r, geodesic H (P.start k') (P.stop k') r') ∈ S →
        ∃ k'', s(geodesic H (P.start k) (P.stop k) r,
          geodesic H (P.start k') (P.stop k') r') = s(P.stop k'', P.start (k'' + 1))) :
    HasCrossingCycle d (2 * d * 4 * (l + 1)) (H ⊔ SimpleGraph.fromEdgeSet S) := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have h2 : ∀ k k', k ≠ k' → H.Reachable (P.start k) (P.start k') → IsDiagonal k k' :=
    fun k k' hk h => part_eq (hpart k k' h) hk
  have h3 : ∀ k k' : Fin (2 * d * 4), IsDiagonal k k' → H.Adj (P.start k) (P.start k') ∧
      P.start k = P.stop k ∧ P.start k' = P.stop k' := by
    rintro k k' ⟨h7, h8, h9, h10⟩
    have hs : ∀ k : Fin (2 * d * 4), k.modNat = 0 → P.start k = P.a k.divNat ∧
        P.stop k = P.a k.divNat := fun k hk => by
      unfold start stop
      rw [hk]
      exact ⟨rfl, rfl⟩
    rw [(hs k h7).1, (hs k h7).2, (hs k' h8).1, (hs k' h8).2]
    exact ⟨hadj _ _ h9 fun h => h10 (h ▸ rfl), rfl, rfl⟩
  have h4 : ∀ k k' : Fin (2 * d * 4), IsDiagonal k k' → k' ≠ k + 1 ∧ k ≠ k' + 1 := by
    rintro k k' ⟨h7, h8, -, -⟩
    constructor
    · rintro rfl
      rw [modNat_succ, h7] at h8
      exact absurd h8 (by decide)
    · rintro rfl
      rw [modNat_succ, h8] at h7
      exact absurd h7 (by decide)
  obtain ⟨f, pos, hf, hpos, hch, hall⟩ := exists_cycle_of_new_edges (G := H) (by omega)
    P.start P.stop IsDiagonal S h1 h2 h3 h4 h5
    fun k r k' r' hr hr' => h6 k r k' r' (hr.trans (hl _)) (hr'.trans (hl _))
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
  · calc ∑ k, (H.dist (P.start k) (P.stop k) + 1)
        ≤ ∑ _k : Fin (2 * d * 4), (l + 1) :=
          Finset.sum_le_sum fun k _ => Nat.add_le_add_right (hl _) 1
      _ = 2 * d * 4 * (l + 1) := by simp
  · calc 3 ≤ 2 * d * 4 := by omega
      _ = ∑ _k : Fin (2 * d * 4), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun k _ => Nat.le_add_left _ _
  · intro s t hst
    rw [hall]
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

end CyclePoints

end Erdos1960
