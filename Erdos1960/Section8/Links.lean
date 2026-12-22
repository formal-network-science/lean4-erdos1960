module

public import Erdos1960.Section8.NewEdges
public import Erdos1960.Section8.Supply

/-! # Section 8: new edges between the parts of a cycle

When the parts of a cycle with crossing diagonals are present in the graph, the new edges join them
in cyclic order with a probability close to `1`, if there are enough of them. If they are not too
many, no other new edge joins two points of the cycle, again with a probability close to `1`. -/

@[expose] public section

namespace Erdos1960

open Finset

namespace Supply

variable {n d g m b q : ℕ} {G : SimpleGraph (Fin n)} (P : Supply G d g m b q)

/-! ### The links are present -/

/-- The points of the components of middle size for the endpoint `i` and the direction `c`. -/
def middlePoints (i : Fin (2 * d)) (c : Fin 2) : Finset (Fin n) :=
  univ.image fun kx : Fin m × Fin b => P.F i c kx.1 kx.2

/-- There are `m b` such points. -/
theorem card_middlePoints (i : Fin (2 * d)) (c : Fin 2) : #(P.middlePoints i c) = m * b := by
  rw [middlePoints, card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  rintro ⟨k, x⟩ ⟨k', x'⟩ h
  have h : P.F i c k x = P.F i c k' x' := h
  have h1 := congrArg G.connectedComponentMk h
  rw [P.comp_F, P.comp_F] at h1
  obtain rfl : k = k' := by simpa using P.comp_injective h1
  rw [P.F_injective i c k h]

/-- Pairs of points of different components are not yet edges. -/
theorem between_subset_newPairs {A B : Finset (Fin n)}
    (h : ∀ u ∈ A, ∀ v ∈ B, G.connectedComponentMk u ≠ G.connectedComponentMk v) :
    between A B ⊆ newPairs G := by
  intro e he
  obtain ⟨u, hu, v, hv, rfl⟩ := mem_between.1 he
  rw [mem_newPairs, Sym2.mk_isDiag_iff, SimpleGraph.mem_edgeSet]
  refine ⟨?_, fun hadj => h u hu v hv (SimpleGraph.ConnectedComponent.sound hadj.reachable)⟩
  rintro rfl
  exact h u hu u hv rfl

/-- The points `u` and `v` of the edges for each diagonal are joined to the components of middle
size, for the endpoints and directions `r` of the set `R`: for each index `t` there is an edge `t'`
which agrees with `t` outside of `R` and has these links. -/
private def Stage (R : Finset (Fin 2 × Fin 2)) (S : Finset (Sym2 (Fin n))) : Prop :=
  ∀ (j : Fin d) (t : Fin 2 × Fin 2 → Fin g), ∃ t' : Fin 2 × Fin 2 → Fin g,
    (∀ r ∉ R, t' r = t r) ∧ ∀ r ∈ R, ∃ (k : Fin m) (x : Fin b),
      s(P.w j t' r.1, P.F (finProdFinEquiv (r.1, j)) r.2 k x) ∈ S

/-- Each stage of `s` new edges provides one more link. -/
private theorem probNew_stage_le {s : ℕ} (R : Finset (Fin 2 × Fin 2))
    (hs : #R * s ≤ #(newPairs G)) :
    probNew (#R * s) G (fun S => ¬ P.Stage R S) ≤
      #R * (d * g ^ 4 * Real.exp (-(s * (g * (m * b)) / n.choose 2))) := by
  classical
  induction R using Finset.induction_on with
  | empty =>
    have : ∀ S, P.Stage ∅ S := fun S j t => ⟨t, fun _ _ => rfl, by simp⟩
    rw [probNew_eq]
    simp [this]
  | insert r₀ R hr₀ ih =>
    rw [card_insert_of_notMem hr₀, Nat.add_mul, one_mul] at hs ⊢
    have ih := ih (by omega)
    refine (probNew_add_le (P := P.Stage R) (K := d * g ^ 4) (ϱ := g * (m * b)) hs ?_
      (by positivity)).trans ?_
    · intro S _ _ hS
      choose t' ht' ht'' using hS
      let A : Fin d × (Fin 2 × Fin 2 → Fin g) → Finset (Fin n) := fun p =>
        univ.image fun a : Fin g => P.w p.1 (t' p.1 (Function.update p.2 r₀ a)) r₀.1
      let B : Fin d × (Fin 2 × Fin 2 → Fin g) → Finset (Fin n) := fun p =>
        P.middlePoints (finProdFinEquiv (r₀.1, p.1)) r₀.2
      have hAB : ∀ p, ∀ u ∈ A p, ∀ v ∈ B p,
          G.connectedComponentMk u ≠ G.connectedComponentMk v := by
        intro p u hu v hv
        obtain ⟨a, -, rfl⟩ := mem_image.1 hu
        obtain ⟨kx, -, rfl⟩ := mem_image.1 hv
        rw [P.comp_w, P.comp_F]
        exact fun h => by simpa using P.comp_injective h
      have hA : ∀ p, #(A p) = g := by
        intro p
        rw [card_image_of_injective, card_univ, Fintype.card_fin]
        intro a a' h
        have h : P.w p.1 (t' p.1 (Function.update p.2 r₀ a)) r₀.1 =
          P.w p.1 (t' p.1 (Function.update p.2 r₀ a')) r₀.1 := h
        have h1 := congrArg G.connectedComponentMk h
        rw [P.comp_w, P.comp_w] at h1
        have h2 : t' p.1 (Function.update p.2 r₀ a) = t' p.1 (Function.update p.2 r₀ a') := by
          simpa using P.comp_injective h1
        have h3 := congrFun h2 r₀
        rwa [ht' _ _ _ hr₀, ht' _ _ _ hr₀, Function.update_self, Function.update_self] at h3
      refine ⟨univ.image fun p => between (A p) (B p), ?_, ?_, ?_⟩
      · refine (Nat.cast_le.2 card_image_le).trans (le_of_eq ?_)
        rw [card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin]
        push_cast; ring
      · intro E hE
        obtain ⟨p, -, rfl⟩ := mem_image.1 hE
        refine ⟨between_subset_newPairs (hAB p), le_of_eq ?_⟩
        rw [card_between (disjoint_left.2 fun u hu hu' => hAB p u hu u hu' rfl), hA,
          card_middlePoints]
        push_cast; ring
      · intro S' _ hSS' hmeet j t
        obtain ⟨e, he, he'⟩ := not_disjoint_iff.1 (hmeet _ (mem_image_of_mem _ (mem_univ (j, t))))
        obtain ⟨u, hu, v, hv, rfl⟩ := mem_between.1 he'
        obtain ⟨a, -, rfl⟩ := mem_image.1 hu
        obtain ⟨kx, -, rfl⟩ := mem_image.1 hv
        refine ⟨t' j (Function.update t r₀ a), fun r hr => ?_, fun r hr => ?_⟩
        · rw [mem_insert, not_or] at hr
          rw [ht' _ _ _ hr.2, Function.update_of_ne hr.1]
        · rcases mem_insert.1 hr with rfl | hr
          · exact ⟨kx.1, kx.2, he⟩
          · obtain ⟨k, x, h⟩ := ht'' j (Function.update t r₀ a) r hr
            exact ⟨k, x, hSS' h⟩
    · push_cast
      linarith

variable [NeZero d]

/-- **The links are present.** After five times `s` new edges the parts of the cycle are joined in
cyclic order, for some choice of them, except with a small probability. -/
theorem probNew_links_le {s : ℕ} (hg : 0 < g) (hs : 5 * s ≤ #(newPairs G)) :
    probNew (5 * s) G (fun S => ¬ ∃ κ : Choice d g m b q, (∀ i c, s(P.a κ i, P.x κ i c) ∈ S) ∧
      ∀ i c, s(P.y κ i c, P.z κ i c) ∈ S) ≤
      4 * (d * g ^ 4 * Real.exp (-(s * (g * (m * b)) / n.choose 2))) +
        4 * d * Real.exp (-(s * (b * q) / n.choose 2)) := by
  classical
  have hcard : #(univ : Finset (Fin 2 × Fin 2)) = 4 := by simp
  have h4 := P.probNew_stage_le (s := s) univ (by rw [hcard]; omega)
  rw [hcard] at h4
  rw [show 5 * s = 4 * s + s by ring] at hs ⊢
  refine (probNew_add_le (P := P.Stage univ) (K := 4 * d) (ϱ := b * q) hs ?_
    (by positivity)).trans (add_le_add_left (by exact_mod_cast h4) _)
  intro S _ _ hS
  choose t ht using fun j => (hS j fun _ => ⟨0, hg⟩).imp fun _ h => h.2
  have ht' : ∀ (i : Fin (2 * d)) (c : Fin 2), ∃ (k : Fin m) (x : Fin b),
      s(P.w i.modNat (t i.modNat) i.divNat, P.F i c k x) ∈ S := by
    intro i c
    have h := ht i.modNat (i.divNat, c) (mem_univ _)
    rwa [show finProdFinEquiv (i.divNat, i.modNat) = i from finProdFinEquiv.apply_symm_apply i]
      at h
  choose k x hkx using ht'
  let A : Fin (2 * d) × Fin 2 → Finset (Fin n) := fun p => univ.image (P.F p.1 p.2 (k p.1 p.2))
  let B : Fin (2 * d) × Fin 2 → Finset (Fin n) := fun p => univ.image (P.Q (target p.1 p.2))
  have hAB : ∀ p, ∀ u ∈ A p, ∀ v ∈ B p,
      G.connectedComponentMk u ≠ G.connectedComponentMk v := by
    intro p u hu v hv
    obtain ⟨a, -, rfl⟩ := mem_image.1 hu
    obtain ⟨a', -, rfl⟩ := mem_image.1 hv
    rw [P.comp_Q, P.comp_F]
    exact fun h => by simpa using P.comp_injective h
  refine ⟨univ.image fun p => between (A p) (B p), ?_, ?_, ?_⟩
  · refine (Nat.cast_le.2 card_image_le).trans (le_of_eq ?_)
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring
  · intro E hE
    obtain ⟨p, -, rfl⟩ := mem_image.1 hE
    refine ⟨between_subset_newPairs (hAB p), le_of_eq ?_⟩
    rw [card_between (disjoint_left.2 fun u hu hu' => hAB p u hu u hu' rfl),
      card_image_of_injective _ (P.F_injective _ _ _), card_image_of_injective _ (P.Q_injective _),
      card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
    push_cast; ring
  · intro S' _ hSS' hmeet
    have hyz : ∀ (i : Fin (2 * d)) (c : Fin 2), ∃ (y : Fin b) (z : Fin q),
        s(P.F i c (k i c) y, P.Q (target i c) z) ∈ S' := by
      intro i c
      obtain ⟨e, he, he'⟩ := not_disjoint_iff.1 (hmeet _ (mem_image_of_mem _ (mem_univ (i, c))))
      obtain ⟨u, hu, v, hv, rfl⟩ := mem_between.1 he'
      obtain ⟨y, -, rfl⟩ := mem_image.1 hu
      obtain ⟨z, -, rfl⟩ := mem_image.1 hv
      exact ⟨y, z, he⟩
    choose y z hyz using hyz
    exact ⟨(t, fun p => (k p.1 p.2, x p.1 p.2, y p.1 p.2, z p.1 p.2)),
      fun i c => hSS' (hkx i c), hyz⟩

/-! ### No other new edge joins two points of the cycle -/

omit [NeZero d] in
private theorem card_choice : (Fintype.card (Choice d g m b q) : ℝ) =
    ((g : ℝ) ^ 4) ^ d * (m * b * b * q) ^ (4 * d) := by
  simp only [Choice, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  push_cast
  ring

/-- Two paths in the same component are of the same kind. -/
theorem modNat_eq_of_part_eq {κ : Choice d g m b q} {k k' : Fin (2 * d * 4)}
    (h : part κ k = part κ k') : k.modNat = k'.modNat := by
  by_cases hk : k = k'
  · rw [hk]
  · have := part_eq h hk
    rw [this.1, this.2.1]

/-- The links of the cycle are different pairs. -/
theorem link_injective (κ : Choice d g m b q) :
    Function.Injective fun k => s(P.stop κ k, P.start κ (k + 1)) := by
  intro k k' h
  have key : ∀ {u v}, u = v → G.connectedComponentMk u = G.connectedComponentMk v :=
    fun h => congrArg _ h
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1 := key h1
    have h2 := key h2
    rw [comp_stop, comp_stop] at h1
    rw [comp_start, comp_start] at h2
    by_contra hk
    have h3 := part_eq (P.comp_injective h1) hk
    have h4 := part_eq (P.comp_injective h2) fun h => hk (add_right_cancel h)
    have h5 := h4.1
    rw [modNat_succ, h3.1] at h5
    exact absurd h5 (by decide)
  · have h1 := key h1
    have h2 := key h2
    rw [comp_stop, comp_start] at h1 h2
    have h3 := modNat_eq_of_part_eq (P.comp_injective h1)
    have h4 := modNat_eq_of_part_eq (P.comp_injective h2)
    rw [modNat_succ] at h3 h4
    rw [← h4] at h3
    have h5 : ∀ c : Fin 4, c ≠ c + 1 + 1 := by decide
    exact absurd h3 (h5 _)

/-- **No other new edge joins two points of the cycle.** For no choice of the parts all links are
among `s` new edges together with another pair of points of the cycle, except with a small
probability. -/
theorem probNew_extra_le {N s : ℕ} (hG : G ∈ graphs n N) (hs : N + s ≤ n.choose 2) (l : ℕ) :
    probNew s G (fun S => ∃ κ : Choice d g m b q,
      (∀ k, s(P.stop κ k, P.start κ (k + 1)) ∈ S) ∧ ∃ k r k' r', r ≤ l ∧ r' ≤ l ∧
        s(geodesic G (P.start κ k) (P.stop κ k) r, geodesic G (P.start κ k') (P.stop κ k') r') ∈ S ∧
          ∀ k'', s(geodesic G (P.start κ k) (P.stop κ k) r,
            geodesic G (P.start κ k') (P.stop κ k') r') ≠ s(P.stop κ k'', P.start κ (k'' + 1))) ≤
      ((g : ℝ) ^ 4) ^ d * (m * b * b * q) ^ (4 * d) * (8 * d * (l + 1)) ^ 2 *
        ((s : ℝ) / (n.choose 2 - N)) ^ (8 * d + 1) := by
  classical
  let I := Choice d g m b q × (Fin (2 * d * 4) × Fin (l + 1)) × (Fin (2 * d * 4) × Fin (l + 1))
  let f : I → Sym2 (Fin n) := fun p =>
    s(geodesic G (P.start p.1 p.2.1.1) (P.stop p.1 p.2.1.1) p.2.1.2,
      geodesic G (P.start p.1 p.2.2.1) (P.stop p.1 p.2.2.1) p.2.2.2)
  let L : I → Finset (Sym2 (Fin n)) := fun p =>
    univ.image fun k => s(P.stop p.1 k, P.start p.1 (k + 1))
  have hL : ∀ p, #(L p) = 8 * d := by
    intro p
    rw [card_image_of_injective _ (P.link_injective p.1), card_univ, Fintype.card_fin]
    ring
  have hσ : 0 ≤ (s : ℝ) / (n.choose 2 - N) := by
    refine div_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 ?_)
    exact_mod_cast (Nat.le_add_right N s).trans hs
  calc _ ≤ probNew s G (fun S => ∃ p ∈ (univ : Finset I), f p ∉ L p ∧ insert (f p) (L p) ⊆ S) := by
        refine probNew_mono fun S _ _ => ?_
        rintro ⟨κ, h1, k, r, k', r', hr, hr', h2, h3⟩
        refine ⟨(κ, (k, ⟨r, by omega⟩), (k', ⟨r', by omega⟩)), mem_univ _, fun h => ?_, ?_⟩
        · obtain ⟨k'', -, h⟩ := mem_image.1 h
          exact h3 k'' h.symm
        · refine insert_subset h2 fun e he => ?_
          obtain ⟨k'', -, rfl⟩ := mem_image.1 he
          exact h1 k''
    _ ≤ ∑ p : I, probNew s G (fun S => f p ∉ L p ∧ insert (f p) (L p) ⊆ S) :=
        probNew_exists_le _ _ _ _
    _ ≤ ∑ _p : I, ((s : ℝ) / (n.choose 2 - N)) ^ (8 * d + 1) := by
        refine sum_le_sum fun p _ => ?_
        by_cases hp : f p ∈ L p
        · refine le_trans (le_of_eq ?_) (pow_nonneg hσ _)
          rw [probNew_eq]
          simp [hp]
        · refine (probNew_mono fun S _ _ h => h.2).trans
            ((probNew_subset_le hG hs (insert (f p) (L p))).trans (le_of_eq ?_))
          rw [card_insert_of_notMem hp, hL]
    _ = _ := by
        rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, card_choice]
        simp only [Fintype.card_prod, Fintype.card_fin]
        push_cast
        ring

end Supply

end Erdos1960
