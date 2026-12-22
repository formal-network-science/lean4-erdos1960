module

public import Erdos1960.Basic.LabelledForests
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Basic.Real.Basic

/-! # Labelled trees

Cayley's formula, and the number of the trees on `n` labelled points in which two given points are
joined by a path through a given number of further points. Both follow from the number of labelled
forests with given roots. -/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Finite V]

/-- A tree is a forest rooted at any one of its points. -/
theorem isRootedForest_singleton_iff {T : SimpleGraph V} (v : V) :
    T.IsRootedForest {v} ↔ T.IsTree := by
  have : Nonempty V := ⟨v⟩
  rw [isRootedForest_iff, isTree_iff_connected_and_card, Set.ncard_singleton,
    Nat.card_coe_set_eq]
  refine and_congr_left fun _ => ⟨fun h => ?_, fun h w => ⟨v, rfl, h w v⟩⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨_, rfl, ha⟩ := h a
  obtain ⟨_, rfl, hb⟩ := h b
  exact ha.trans hb.symm

/-- **Cayley's formula**, multiplied by `n`: there are `n^{n-2}` trees on `n` labelled points. -/
theorem ncard_isTree_mul [Nonempty V] :
    {T : SimpleGraph V | T.IsTree}.ncard * Nat.card V = Nat.card V ^ (Nat.card V - 1) := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simp_rw [← isRootedForest_singleton_iff v]
  rw [ncard_isRootedForest_mul, Set.ncard_singleton, one_mul]

/-- **Cayley's formula**: there are `n^{n-2}` trees on `n` labelled points. -/
theorem ncard_isTree [Nonempty V] :
    {T : SimpleGraph V | T.IsTree}.ncard = Nat.card V ^ (Nat.card V - 2) := by
  have hpos : 0 < Nat.card V := Nat.card_pos
  refine Nat.eq_of_mul_eq_mul_right hpos ?_
  rw [ncard_isTree_mul]
  rcases Nat.lt_or_ge 1 (Nat.card V) with h | h
  · rw [← pow_succ]
    congr 1
    omega
  · have : Nat.card V = 1 := by omega
    simp [this]

section Path

/-- The points `p 0, …, p d`, each adjacent to the next, form a walk. -/
private theorem exists_walk_getVert {W : Type*} {G : SimpleGraph W} (d : ℕ) (p : ℕ → W)
    (hp : ∀ i < d, G.Adj (p i) (p (i + 1))) :
    ∃ w : G.Walk (p 0) (p d), w.length = d ∧ ∀ i ≤ d, w.getVert i = p i := by
  induction d generalizing p with
  | zero => exact ⟨.nil, rfl, fun i hi => by obtain rfl := Nat.le_zero.1 hi; rfl⟩
  | succ d ih =>
    obtain ⟨w, hw, hwp⟩ := ih (fun i => p (i + 1)) fun i hi => hp (i + 1) (by omega)
    refine ⟨.cons (hp 0 (by omega)) w, by rw [Walk.length_cons, hw], fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i => rw [Walk.getVert_cons_succ]; exact hwp i (by omega)

omit [Finite V] in
/-- The embeddings of the path with `m + 2` points into `V` with given ends are the choices of the
`m` inner points in order. -/
private theorem card_embedding_ends {u v : V} (huv : u ≠ v) [Finite V] (m : ℕ) :
    Nat.card {p : Fin (m + 2) ↪ V // p 0 = u ∧ p (Fin.last _) = v} =
      (Nat.card V - 2).descFactorial m := by
  classical
  have := Fintype.ofFinite V
  have h1 : Nat.card (Fin m ↪ {w // w ∉ ({u, v} : Finset V)}) =
      (Nat.card V - 2).descFactorial m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq, Fintype.card_fin,
      Fintype.card_subtype_compl, Nat.card_eq_fintype_card, Fintype.card_coe,
      Finset.card_pair huv]
  rw [← h1]
  refine Nat.card_eq_of_bijective (fun p => ⟨fun i => ⟨p.1 i.castSucc.succ, ?_⟩, ?_⟩) ⟨?_, ?_⟩
  · have h2 : p.1 i.castSucc.succ ≠ u := fun h =>
      Fin.succ_ne_zero _ (p.1.injective (h.trans p.2.1.symm))
    have h3 : p.1 i.castSucc.succ ≠ v := fun h => by
      have h4 := p.1.injective (h.trans p.2.2.symm)
      rw [Fin.succ_castSucc] at h4
      exact (Fin.castSucc_lt_last _).ne h4
    simp [h2, h3]
  · intro i j hij
    have := p.1.injective (congrArg Subtype.val hij)
    simpa using this
  · intro p q hpq
    refine Subtype.ext (Function.Embedding.ext fun i => ?_)
    refine Fin.cases (p.2.1.trans q.2.1.symm) (fun i => ?_) i
    refine Fin.lastCases (p.2.2.trans q.2.2.symm) (fun i => ?_) i
    exact congrArg Subtype.val (DFunLike.congr_fun hpq i)
  · intro q
    have hq : ∀ i, (q i : V) ≠ u ∧ (q i : V) ≠ v := fun i => by simpa using (q i).2
    let f : Fin (m + 2) → V := Fin.cons u (Fin.snoc (fun i => (q i : V)) v)
    have hf0 : f 0 = u := rfl
    have hfl : f (Fin.last _) = v := by
      simp only [f, ← Fin.succ_last, Fin.cons_succ, Fin.snoc_last]
    have hfi : ∀ i : Fin m, f i.castSucc.succ = q i := fun i => by
      simp only [f, Fin.cons_succ, Fin.snoc_castSucc]
    have hf : Function.Injective f := by
      simp only [f]
      rw [Fin.cons_injective_iff, Fin.snoc_injective_iff]
      refine ⟨?_, fun i j hij => q.injective (Subtype.ext hij), ?_⟩
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last] at hi; exact huv hi.symm
        | cast i => rw [Fin.snoc_castSucc] at hi; exact (hq i).1 hi
      · rintro ⟨i, hi⟩
        exact (hq i).2 hi
    exact ⟨⟨⟨f, hf⟩, hf0, hfl⟩, Function.Embedding.ext fun i => Subtype.ext (hfi i)⟩

/-- **The number of labelled trees with two given points at a given distance**, multiplied by the
number `n` of the points: `m` inner points of the path are chosen in order, and the path is
completed to a tree by a forest rooted at its `m + 2` points. -/
theorem ncard_isTree_dist_mul {u v : V} (huv : u ≠ v) (m : ℕ) :
    {T : SimpleGraph V | T.IsTree ∧ T.dist u v = m + 1}.ncard * Nat.card V =
      (Nat.card V - 2).descFactorial m *
        ((m + 2) * Nat.card V ^ (Nat.card V - (m + 2))) := by
  classical
  have := Fintype.ofFinite V
  let P := {p : Fin (m + 2) ↪ V // p 0 = u ∧ p (Fin.last _) = v}
  let K : P → SimpleGraph V := fun p => (pathGraph (m + 2)).map p.1
  let A : P → Set (SimpleGraph V) := fun p => {H | K p ≤ H ∧ H.Connected ∧
    H.edgeSet.ncard + (Set.range p.1).ncard = (K p).edgeSet.ncard + Nat.card V}
  have hrange : ∀ p : P, (Set.range p.1).ncard = m + 2 := fun p => by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ p.1.injective, Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_fin]
  have hKe : ∀ p : P, (K p).edgeSet.ncard = m + 1 := fun p => by
    rw [edgeSet_map, Set.ncard_image_of_injective _ (Function.Embedding.injective _)]
    have h : (pathGraph (m + 2)).edgeSet.ncard + 1 = Nat.card (Fin (m + 2)) :=
      (isTree_pathGraph_add_one (m + 1)).ncard_edgeSet_add_one
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at h
    omega
  have hA : ∀ p : P, (A p).ncard * Nat.card V =
      (m + 2) * Nat.card V ^ (Nat.card V - (m + 2)) := fun p => by
    have := ncard_connected_ge_mul (K := K p) (S := Set.range p.1) ⟨_, ⟨0, rfl⟩⟩ ?_ ?_
    · exact this.trans (by rw [hrange])
    · rintro a b ⟨-, a', b', -, rfl, rfl⟩
      exact ⟨a', rfl⟩
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
      exact (preconnected_pathGraph _ a b).map (Embedding.map p.1 _).toHom
  -- the walk through the points of the path
  have hwalk : ∀ (p : P) (H : SimpleGraph V), K p ≤ H →
      ∃ w : H.Walk u v, w.IsPath ∧ w.length = m + 1 ∧ ∀ i : Fin (m + 2), w.getVert i = p.1 i := by
    intro p H hH
    have hadj : ∀ i < m + 1,
        H.Adj (p.1 (Fin.ofNat (m + 2) i)) (p.1 (Fin.ofNat (m + 2) (i + 1))) := by
      intro i hi
      refine hH (map_adj_apply.2 (pathGraph_adj.2 (.inl ?_)))
      simp [Nat.mod_eq_of_lt (show i < m + 2 by omega),
        Nat.mod_eq_of_lt (show i + 1 < m + 2 by omega)]
    obtain ⟨w, hw, hwp⟩ := exists_walk_getVert (G := H) (m + 1)
      (fun i => p.1 (Fin.ofNat (m + 2) i)) hadj
    have h0 : p.1 (Fin.ofNat (m + 2) 0) = u := p.2.1
    have h1 : p.1 (Fin.ofNat (m + 2) (m + 1)) = v := by
      refine Eq.trans ?_ p.2.2; congr 1; ext; simp
    have h2 : ∀ i : Fin (m + 2), w.getVert i = p.1 i := fun i => by
      rw [hwp i (by omega)]; congr 1; ext; simp
    refine ⟨w.copy h0 h1, ?_, by simpa using hw, fun i => by simpa using h2 i⟩
    rw [Walk.isPath_copy, ← Walk.IsPath.getVert_injOn_iff]
    intro i hi j hj hij
    have hi' : i ≤ w.length := hi
    have hj' : j ≤ w.length := hj
    rw [hw] at hi' hj'
    have h3 := h2 ⟨i, by omega⟩
    have h4 := h2 ⟨j, by omega⟩
    simp only at h3 h4
    rw [h3, h4] at hij
    exact congrArg Fin.val (p.1.injective hij)
  have hbij : Nat.card (Σ p : P, A p) =
      {T : SimpleGraph V | T.IsTree ∧ T.dist u v = m + 1}.ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_eq_of_bijective (fun x => ⟨x.2.1, ?_⟩) ⟨?_, ?_⟩
    · obtain ⟨p, H, hKH, hH, hcard⟩ := x
      rw [hrange, hKe] at hcard
      have hT : H.IsTree := isTree_iff_connected_and_card.2
        ⟨hH, by rw [Nat.card_coe_set_eq]; omega⟩
      obtain ⟨w, hw, hwl, -⟩ := hwalk p H hKH
      obtain ⟨q, hq, hql⟩ := hH.exists_path_of_dist u v
      exact ⟨hT, by rw [← hql, ← hwl, (hT.existsUnique_path u v).unique hw hq]⟩
    · rintro ⟨p, H, hKH, hH, hcard⟩ ⟨p', H', hKH', hH', hcard'⟩ h
      obtain rfl : H = H' := congrArg Subtype.val h
      rw [hrange, hKe] at hcard
      have hT : H.IsTree := isTree_iff_connected_and_card.2
        ⟨hH, by rw [Nat.card_coe_set_eq]; omega⟩
      obtain ⟨w, hw, -, hwp⟩ := hwalk p H hKH
      obtain ⟨w', hw', -, hwp'⟩ := hwalk p' H hKH'
      obtain rfl := (hT.existsUnique_path u v).unique hw hw'
      obtain rfl : p = p' := Subtype.ext (Function.Embedding.ext fun i => by rw [← hwp, ← hwp'])
      rfl
    · rintro ⟨T, hT, hd⟩
      obtain ⟨q, hq, hql⟩ := hT.connected.exists_path_of_dist u v
      rw [hd] at hql
      have hinj := (Walk.IsPath.getVert_injOn_iff q).2 hq
      let p : P := ⟨⟨fun i => q.getVert i, fun i j hij => Fin.ext (hinj
        (show i.1 ≤ q.length by omega) (show j.1 ≤ q.length by omega) hij)⟩,
        q.getVert_zero, by
          change q.getVert (m + 1) = v
          rw [← hql, q.getVert_length]⟩
      refine ⟨⟨p, T, ?_, hT.connected, ?_⟩, rfl⟩
      · rintro _ _ ⟨-, a, b, hab, rfl, rfl⟩
        rw [pathGraph_adj] at hab
        have ha := a.2
        have hb := b.2
        change T.Adj (q.getVert a) (q.getVert b)
        rcases hab with hab | hab
        · rw [← hab]; exact q.adj_getVert_succ (by omega)
        · rw [← hab]; exact (q.adj_getVert_succ (by omega)).symm
      · rw [hrange, hKe]
        have := hT.ncard_edgeSet_add_one
        omega
  rw [← hbij, Nat.card_sigma, Finset.sum_mul]
  simp_rw [Nat.card_coe_set_eq, hA]
  rw [Finset.sum_const, smul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card,
    card_embedding_ends huv m]

/-- The number of labelled trees with `n` points in which two given points are at the distance
`ℓ - 1`, that is joined by a path through `ℓ - 2` further points, is
`(n - 2) (n - 3) ⋯ (n - ℓ + 1) ℓ n^{n - ℓ - 1}`. -/
theorem ncard_isTree_dist {u v : V} (huv : u ≠ v) {l : ℕ} (hl : 2 ≤ l) :
    ({T : SimpleGraph V | T.IsTree ∧ T.dist u v = l - 1}.ncard : ℝ) =
      (Nat.card V - 2).descFactorial (l - 2) * (l * (Nat.card V : ℝ) ^ (Nat.card V - l)) /
        Nat.card V := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  have hV : Nat.card V ≠ 0 := Nat.card_ne_zero.2 ⟨⟨u⟩, inferInstance⟩
  rw [eq_div_iff (Nat.cast_ne_zero.2 hV)]
  exact_mod_cast ncard_isTree_dist_mul huv m

/-- The number of the trees on `t` labelled points in which two given points are joined by a path
with `l` points, multiplied by `t`. -/
theorem ncard_isTree_fin_dist_mul {t l : ℕ} (hl : 2 ≤ l) {u v : Fin t} (huv : u ≠ v) :
    {T : SimpleGraph (Fin t) | T.IsTree ∧ T.dist u v = l - 1}.ncard * t =
      (t - 2).descFactorial (l - 2) * (l * t ^ (t - l)) := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
  simpa using ncard_isTree_dist_mul huv m

end Path

end SimpleGraph
