module

public import Erdos1960.Section8.LargeParts

/-! # Section 8: no further new edge joins two points of the cycle

The large parts of the cycle depend on the new edges between points of the same family. When these
are known, the other new edges are still chosen at random; so for no choice of the edges between the
branches and the large parts does a further new edge join two points of the cycle, except with a
small probability. -/

@[expose] public section

namespace Erdos1960

open Finset

/-- The sets of `s` elements of `A` whose elements in `W` are given and which contain a given set of
`r` other elements: their proportion is at most `(s / |A \ W|)^r`. -/
private theorem card_filter_inter_eq_le {α : Type*} [DecidableEq α] {A W I R : Finset α}
    (hW : W ⊆ A) (hI : I ⊆ W) {s : ℕ} (hs : s ≤ #(A \ W)) :
    (#{S ∈ A.powersetCard s | S ∩ W = I ∧ R ⊆ S \ W} : ℝ) ≤
      ((s : ℝ) / #(A \ W)) ^ #R * #{S ∈ A.powersetCard s | S ∩ W = I} := by
  set t := s - #I with ht
  rcases Finset.eq_empty_or_nonempty {S ∈ A.powersetCard s | S ∩ W = I ∧ R ⊆ S \ W}
    with h0 | ⟨S₀, h0⟩
  · rw [h0, card_empty, Nat.cast_zero]; positivity
  obtain ⟨hS₀, hS₀I, hRS₀⟩ := mem_filter.1 h0
  obtain ⟨hS₀A, hS₀s⟩ := mem_powersetCard.1 hS₀
  have hcard : ∀ S : Finset α, #S = s → S ∩ W = I → #(S \ W) = t := fun S hS hSI => by
    have := card_sdiff_add_card_inter S W
    rw [hSI, hS] at this
    omega
  have hIs : #I ≤ s := by rw [← hS₀I, ← hS₀s]; exact card_le_card inter_subset_left
  have hRV : R ⊆ A \ W := hRS₀.trans (sdiff_subset_sdiff hS₀A le_rfl)
  have hRt : #R ≤ t := (card_le_card hRS₀).trans (hcard S₀ hS₀s hS₀I).le
  have h1 : #{S ∈ A.powersetCard s | S ∩ W = I ∧ R ⊆ S \ W} ≤
      #{T ∈ (A \ W).powersetCard t | R ⊆ T} := by
    refine card_le_card_of_injOn (fun S => S \ W) (fun S hS => ?_) fun S hS S' hS' h => ?_
    · obtain ⟨hS, hSI, hR⟩ := mem_filter.1 (mem_coe.1 hS)
      obtain ⟨hSA, hSs⟩ := mem_powersetCard.1 hS
      exact mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨sdiff_subset_sdiff hSA le_rfl,
        hcard S hSs hSI⟩, hR⟩)
    · obtain ⟨-, hSI, -⟩ := mem_filter.1 (mem_coe.1 hS)
      obtain ⟨-, hSI', -⟩ := mem_filter.1 (mem_coe.1 hS')
      have h : S \ W = S' \ W := h
      rw [← sdiff_union_inter S W, ← sdiff_union_inter S' W, h, hSI, hSI']
  have h2 : (#(A \ W)).choose t ≤ #{S ∈ A.powersetCard s | S ∩ W = I} := by
    rw [← card_powersetCard]
    refine card_le_card_of_injOn (fun T => T ∪ I) (fun T hT => ?_) fun T hT T' hT' h => ?_
    · obtain ⟨hT, hTt⟩ := mem_powersetCard.1 (mem_coe.1 hT)
      have hd : Disjoint T I := disjoint_left.2 fun e he he' => (mem_sdiff.1 (hT he)).2 (hI he')
      refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨union_subset (hT.trans sdiff_subset)
        (hI.trans hW), ?_⟩, ?_⟩)
      · rw [card_union_of_disjoint hd, hTt]; omega
      · have hTW : T ∩ W = ∅ := disjoint_iff_inter_eq_empty.1
          (disjoint_left.2 fun e he he' => (mem_sdiff.1 (hT he)).2 he')
        rw [union_inter_distrib_right, hTW, empty_union, inter_eq_left.2 hI]
    · have hd : ∀ T ∈ (A \ W).powersetCard t, Disjoint T I := fun T hT =>
        disjoint_left.2 fun e he he' => (mem_sdiff.1 ((mem_powersetCard.1 hT).1 he)).2 (hI he')
      have h : T ∪ I = T' ∪ I := h
      rw [← union_sdiff_cancel_right (hd T (mem_coe.1 hT)), h,
        union_sdiff_cancel_right (hd T' (mem_coe.1 hT'))]
  have hpos : (0 : ℝ) < (#(A \ W)).choose t := by exact_mod_cast Nat.choose_pos (by omega)
  have h3 : (((#(A \ W) - #R).choose (t - #R) : ℕ) : ℝ) / (#(A \ W)).choose t ≤
      ((t : ℝ) / #(A \ W)) ^ #R := choose_sub_div_choose_le (by omega) hRt
  rw [div_le_iff₀ hpos] at h3
  calc (#{S ∈ A.powersetCard s | S ∩ W = I ∧ R ⊆ S \ W} : ℝ)
      ≤ (((#(A \ W) - #R).choose (t - #R) : ℕ) : ℝ) := by
        rw [← card_filter_powersetCard_subset R (A \ W) t hRV hRt]
        exact_mod_cast h1
    _ ≤ ((t : ℝ) / #(A \ W)) ^ #R * (#(A \ W)).choose t := h3
    _ ≤ ((s : ℝ) / #(A \ W)) ^ #R * #{S ∈ A.powersetCard s | S ∩ W = I} := by
        gcongr
        exact Nat.sub_le _ _

/-- **New edges outside of a given set of pairs.** To each possible set `I` of the new edges in `W`
belong at most `K` sets of `r` pairs. The probability that one of the sets that belong to the actual
new edges in `W` consists of new edges outside of `W` is at most `K (s / m)^r`, where `m` is the
number of the pairs outside of `W` that are not joined by an edge. -/
theorem probNew_exists_subset_le {n : ℕ} {G : SimpleGraph (Fin n)} {W : Finset (Sym2 (Fin n))}
    [DecidableEq (Sym2 (Fin n))] (hW : W ⊆ newPairs G) {s r : ℕ} (hs : s ≤ #(newPairs G \ W))
    (𝓡 : Finset (Sym2 (Fin n)) → Finset (Finset (Sym2 (Fin n)))) {K : ℝ}
    (hK : ∀ I, (#(𝓡 I) : ℝ) ≤ K) (hr : ∀ I, ∀ R ∈ 𝓡 I, #R = r) :
    probNew s G (fun S => ∃ R ∈ 𝓡 (S ∩ W), R ⊆ S \ W) ≤
      K * ((s : ℝ) / #(newPairs G \ W)) ^ r := by
  classical
  set A := newPairs G with hA
  set σ := ((s : ℝ) / #(A \ W)) ^ r with hσ
  have hσ0 : 0 ≤ σ := by positivity
  have hsA : s ≤ #A := hs.trans (card_le_card sdiff_subset)
  have hpos : (0 : ℝ) < (#A).choose s := by exact_mod_cast Nat.choose_pos hsA
  rw [probNew_eq, ← hA, div_le_iff₀ hpos]
  have h1 : ((#A).choose s : ℝ) =
      ∑ I ∈ W.powerset, (#{S ∈ A.powersetCard s | S ∩ W = I} : ℝ) := by
    rw [← card_powersetCard, card_eq_sum_card_fiberwise (f := fun S => S ∩ W) (t := W.powerset)
      fun S _ => mem_coe.2 (mem_powerset.2 inter_subset_right)]
    push_cast
    rfl
  have h2 : (#{S ∈ A.powersetCard s | ∃ R ∈ 𝓡 (S ∩ W), R ⊆ S \ W} : ℝ) =
      ∑ I ∈ W.powerset,
        (#{S ∈ A.powersetCard s | S ∩ W = I ∧ ∃ R ∈ 𝓡 I, R ⊆ S \ W} : ℝ) := by
    rw [card_eq_sum_card_fiberwise (f := fun S => S ∩ W) (t := W.powerset)
      fun S _ => mem_coe.2 (mem_powerset.2 inter_subset_right)]
    push_cast
    refine sum_congr rfl fun I _ => ?_
    congr 2
    ext S
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hS, h⟩, rfl⟩; exact ⟨hS, rfl, h⟩
    · rintro ⟨hS, rfl, h⟩; exact ⟨⟨hS, h⟩, rfl⟩
  rw [h1, h2, mul_sum]
  refine sum_le_sum fun I hI => ?_
  calc (#{S ∈ A.powersetCard s | S ∩ W = I ∧ ∃ R ∈ 𝓡 I, R ⊆ S \ W} : ℝ)
      ≤ #((𝓡 I).biUnion fun R => {S ∈ A.powersetCard s | S ∩ W = I ∧ R ⊆ S \ W}) := by
        refine Nat.cast_le.2 (card_le_card fun S hS => ?_)
        obtain ⟨hS, hSI, R, hR, h⟩ := mem_filter.1 hS
        exact mem_biUnion.2 ⟨R, hR, mem_filter.2 ⟨hS, hSI, h⟩⟩
    _ ≤ ∑ R ∈ 𝓡 I, (#{S ∈ A.powersetCard s | S ∩ W = I ∧ R ⊆ S \ W} : ℝ) := by
        exact_mod_cast card_biUnion_le
    _ ≤ ∑ _R ∈ 𝓡 I, σ * #{S ∈ A.powersetCard s | S ∩ W = I} := by
        refine sum_le_sum fun R hR => ?_
        rw [hσ, ← hr I R hR]
        exact card_filter_inter_eq_le hW (mem_powerset.1 hI) hs
    _ = #(𝓡 I) * (σ * #{S ∈ A.powersetCard s | S ∩ W = I}) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ K * (σ * #{S ∈ A.powersetCard s | S ∩ W = I}) := by gcongr; exact hK I
    _ = _ := by ring

private theorem probNew_or_le {n : ℕ} (s : ℕ) (G : SimpleGraph (Fin n))
    (A B : Finset (Sym2 (Fin n)) → Prop) :
    probNew s G (fun S => A S ∨ B S) ≤ probNew s G A + probNew s G B := by
  classical
  rw [probNew_eq, probNew_eq, probNew_eq, ← add_div, filter_or]
  gcongr
  exact_mod_cast card_union_le _ _

namespace CycleParts

variable {n d M b q : ℕ} {G : SimpleGraph (Fin n)} (P : CycleParts G d M b q) [NeZero d]

/-- The choices of the points `y i c` of the branches and `z i c` of the families. -/
private abbrev Links (P : CycleParts G d M b q) : Type :=
  ((p : Fin (2 * d) × Fin 2) → P.B p.1 p.2) ×
    ((p : Fin (2 * d) × Fin 2) → P.family (CyclePoints.target p.1 p.2))

private theorem card_links_le : Fintype.card P.Links ≤ (b * (M * q)) ^ (4 * d) := by
  have h : #(univ : Finset (Fin (2 * d) × Fin 2)) = 4 * d := by
    rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; ring
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi, mul_pow]
  simp only [Fintype.card_coe, P.card_B, prod_const, h]
  refine Nat.mul_le_mul_left _ ?_
  calc ∏ p : Fin (2 * d) × Fin 2, #(P.family (CyclePoints.target p.1 p.2))
      ≤ ∏ _p : Fin (2 * d) × Fin 2, M * q := prod_le_prod fun p _ => P.card_family_le _
    _ = _ := by rw [prod_const, h]

/-- **No further new edge joins two points of the cycle.** For no choice of the edges from the
branches to the families all of them are among `s` new edges together with a further new edge that
joins two points of the shortest paths in the parts and is not in a family, except with a small
probability. -/
theorem probNew_extraEdge_le [DecidableEq (Sym2 (Fin n))] {s : ℕ}
    (hs : s ≤ #(newPairs G \ P.inside)) (l : ℕ) :
    probNew s G (fun S => ∃ y z : Fin (2 * d) → Fin 2 → Fin n, (∀ i c, y i c ∈ P.B i c) ∧
      (∀ i c, z i c ∈ P.family (CyclePoints.target i c)) ∧ (∀ i c, s(y i c, z i c) ∈ S) ∧
      ∃ k r k' r', r ≤ l ∧ r' ≤ l ∧
        s(geodesic (P.joined (S ∩ P.inside)) ((P.points y z).start k)
            ((P.points y z).stop k) r,
          geodesic (P.joined (S ∩ P.inside)) ((P.points y z).start k')
            ((P.points y z).stop k') r') ∈ S \ P.inside ∧
        ∀ i c, s(geodesic (P.joined (S ∩ P.inside)) ((P.points y z).start k)
            ((P.points y z).stop k) r,
          geodesic (P.joined (S ∩ P.inside)) ((P.points y z).start k')
            ((P.points y z).stop k') r') ≠ s(y i c, z i c)) ≤
      (b * (M * q) : ℝ) ^ (4 * d) * (8 * d * (l + 1)) ^ 2 *
        ((s : ℝ) / #(newPairs G \ P.inside)) ^ (4 * d + 1) := by
  classical
  let J := P.Links × (Fin (2 * d * 4) × Fin (l + 1)) × (Fin (2 * d * 4) × Fin (l + 1))
  let Q : P.Links → CyclePoints d (Fin n) := fun κ =>
    P.points (fun i c => (κ.1 (i, c)).1) fun i c => (κ.2 (i, c)).1
  let f : Finset (Sym2 (Fin n)) → J → Sym2 (Fin n) := fun I p =>
    s(geodesic (P.joined I) ((Q p.1).start p.2.1.1) ((Q p.1).stop p.2.1.1) p.2.1.2,
      geodesic (P.joined I) ((Q p.1).start p.2.2.1) ((Q p.1).stop p.2.2.1) p.2.2.2)
  let L : P.Links → Finset (Sym2 (Fin n)) := fun κ =>
    univ.image fun p : Fin (2 * d) × Fin 2 => s((κ.1 p).1, (κ.2 p).1)
  let 𝓡 : Finset (Sym2 (Fin n)) → Finset (Finset (Sym2 (Fin n))) := fun I =>
    ({p : J | f I p ∉ L p.1} : Finset J).image fun p => insert (f I p) (L p.1)
  -- the edges from the branches to the families are different, and none of them is in a family
  have hBT : ∀ {i c i'} {v : Fin n}, v ∈ P.B i c → v ∉ P.family i' := fun hv hv' => by
    obtain ⟨k, hk⟩ := P.mem_family.1 hv'
    simpa using P.comp_injective ((P.comp_B _ _ _ hv).symm.trans (P.comp_T _ k _ hk))
  have hL : ∀ κ, #(L κ) = 4 * d := by
    intro κ
    rw [card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    · ring
    · intro p p' h
      rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
      · have h2 := P.comp_B _ _ _ (κ.1 p).2
        rw [h1, P.comp_B _ _ _ (κ.1 p').2] at h2
        simpa using (P.comp_injective h2).symm
      · exact absurd (h1 ▸ (κ.2 p').2) (hBT (κ.1 p).2)
  have hLout : ∀ κ, ∀ e ∈ L κ, e ∉ P.inside := by
    intro κ e he hin
    obtain ⟨p, -, rfl⟩ := mem_image.1 he
    obtain ⟨-, i, hi⟩ := P.mem_inside.1 hin
    exact hBT (κ.1 p).2 (hi _ (by simp))
  refine (probNew_mono (C := fun S => ∃ R ∈ 𝓡 (S ∩ P.inside), R ⊆ S \ P.inside)
    fun S _ _ => ?_).trans
      (probNew_exists_subset_le P.inside_subset hs 𝓡 (fun I => ?_) fun I R hR => ?_)
  · rintro ⟨y, z, hy, hz, hyz, k, r, k', r', hr, hr', h1, h2⟩
    let κ : P.Links := (fun p => ⟨y p.1 p.2, hy _ _⟩, fun p => ⟨z p.1 p.2, hz _ _⟩)
    let p : J := (κ, (k, ⟨r, by omega⟩), (k', ⟨r', by omega⟩))
    have h3 : ∀ e ∈ L κ, e ∈ S := by
      intro e he
      obtain ⟨p, -, rfl⟩ := mem_image.1 he
      exact hyz _ _
    refine ⟨insert (f (S ∩ P.inside) p) (L κ), mem_image.2 ⟨p, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩,
      insert_subset h1 fun e he => mem_sdiff.2 ⟨h3 e he, hLout κ e he⟩⟩
    intro h
    obtain ⟨p', -, h⟩ := mem_image.1 h
    exact h2 _ _ h.symm
  · refine (Nat.cast_le.2 (card_image_le.trans (card_filter_le _ _))).trans ?_
    have h5 : Fintype.card ((Fin (2 * d * 4) × Fin (l + 1)) × (Fin (2 * d * 4) × Fin (l + 1))) =
        (8 * d * (l + 1)) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin]; ring
    rw [card_univ, Fintype.card_prod, h5]
    have h1 : (Fintype.card P.Links : ℝ) ≤ (b * (M * q) : ℝ) ^ (4 * d) := by
      exact_mod_cast P.card_links_le
    push_cast
    gcongr
  · obtain ⟨p, hp, rfl⟩ := mem_image.1 hR
    rw [card_insert_of_notMem (mem_filter.1 hp).2, hL]

/-- When the parts of the cycle are present, `s + s'` new edges complete them to a cycle with
crossing diagonals, except with a small probability. -/
theorem probNew_not_hasCrossingCycle_le {N s s' l m : ℕ} (hG : G ∈ graphs n N) (hM : 1 ≤ M)
    (hl : ∀ u v, P.H.dist u v ≤ l) (hm : 2 * d * (M * q) ^ 2 + N + m ≤ n.choose 2)
    (hs : s + s' ≤ m) :
    probNew (s + s') G (fun S => ¬ HasCrossingCycle d (2 * d * 4 * (M * (l + 1) + 1))
        (G ⊔ SimpleGraph.fromEdgeSet (S : Set (Sym2 (Fin n))))) ≤
      2 * d * 2 ^ M * Real.exp (-(s * ((M * q : ℝ) ^ 2 / 16) / n.choose 2)) +
        4 * d * Real.exp (-(s' * (b * (M / 2 * q)) / n.choose 2)) +
        (b * (M * q) : ℝ) ^ (4 * d) * (8 * d * (M * (l + 1) + 1)) ^ 2 *
          (((s + s' : ℕ) : ℝ) / m) ^ (4 * d + 1) := by
  classical
  have hnew := card_newPairs hG
  have hout : m ≤ #(newPairs G \ P.inside) := by
    rw [card_sdiff_of_subset P.inside_subset, hnew]
    have := P.card_inside_le
    omega
  have hs' : s + s' ≤ #(newPairs G \ P.inside) := hs.trans hout
  have h1 := P.probNew_not_hasLinks_le hM (s := s) (s' := s') (by omega)
  have h2 := (P.probNew_extraEdge_le hs' (M * (l + 1))).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (show ((s + s' : ℕ) : ℝ) / #(newPairs G \ P.inside) ≤
      ((s + s' : ℕ) : ℝ) / m by
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [show s + s' = 0 by omega]; simp
        · have : (0 : ℝ) < m := by exact_mod_cast hm0
          gcongr) _) (by positivity))
  refine le_trans ?_ (add_le_add h1 (h2.trans (le_of_eq (by push_cast; ring))))
  refine le_trans (probNew_mono fun S _ hS hno => ?_) (probNew_or_le _ _ _ _)
  by_contra hne
  push Not at hne
  obtain ⟨⟨y, z, hy, hz, hyz, hreach⟩, hextra⟩ := hne
  exact hno (P.hasCrossingCycle hl hM hy hz hyz hreach fun k r k' r' hr hr' h =>
    hextra y z hy hz hyz k r k' r' hr hr' h)

end CycleParts

end Erdos1960
