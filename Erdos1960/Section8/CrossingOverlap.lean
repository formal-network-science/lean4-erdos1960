module

public import Erdos1960.Section8.CrossingTriples
public import Erdos1960.Section8.CycleRuns
public import Erdos1960.Section8.CycleWeights

/-! # Section 8: the common edges of two cycles with crossing diagonals

Let `E` be the set of the edges of a cycle of order `k` on `n` points and of three crossing
diagonals. A second cycle with three crossing diagonals is placed in all possible ways. The mean of
`q ^ s`, where `s` is the number of the common edges, exceeds `1` by at most a small quantity,
when `q ≤ ρ n` with `ρ < 1` and the end points of the diagonals of the second cycle cut it into long
arcs: either such an arc is contained in the first graph, or the common edges that are not steps of
the second cycle, at most four, join at least one run more than their number. -/

@[expose] public section

namespace Erdos1960.CrossingCount

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-! ### The edges of a cycle with diagonals -/

/-- The edges of the cycle through the points `f 0, f 1, …` and the images of the diagonals `D`. -/
noncomputable def shapeEdges {k : ℕ} [NeZero k] (f : Fin k → α) (D : Finset (Sym2 (Fin k))) :
    Finset (Sym2 α) :=
  (cycleEdges id ∪ D).image (Sym2.map f)

omit [Fintype α] in
theorem mem_shapeEdges {k : ℕ} [NeZero k] {f : Fin k → α} {i : Fin 6 → Fin k} {e : Sym2 α} :
    e ∈ shapeEdges f (crossingTriple i) ↔ (∃ j, s(f j, f (j + 1)) = e) ∨
      ∃ l : Fin 3, s(f (i (Fin.castAdd 3 l)), f (i (Fin.natAdd 3 l))) = e := by
  have h : ∀ e, e ∈ crossingTriple i ↔
      ∃ l : Fin 3, s(i (Fin.castAdd 3 l), i (Fin.natAdd 3 l)) = e := by
    intro e
    simp only [crossingTriple, mem_insert, mem_singleton, Fin.exists_fin_succ, Fin.exists_fin_zero,
      or_false]
    constructor <;> rintro (rfl | rfl | rfl)
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl,
      Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  rw [shapeEdges, mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    rcases mem_union.1 he with he | he
    · obtain ⟨j, rfl⟩ := mem_cycleEdges.1 he
      exact Or.inl ⟨j, rfl⟩
    · obtain ⟨l, rfl⟩ := (h e).1 he
      exact Or.inr ⟨l, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨l, rfl⟩)
    · exact ⟨_, mem_union_left _ (edge_mem_cycleEdges id j), rfl⟩
    · exact ⟨_, mem_union_right _ ((h _).2 ⟨l, rfl⟩), rfl⟩

omit [Fintype α] in
/-- The end points of the edges are points of the cycle. -/
theorem mem_image_of_mem_shapeEdges {k : ℕ} [NeZero k] {f : Fin k → α} {i : Fin 6 → Fin k}
    {u v : α} (h : s(u, v) ∈ shapeEdges f (crossingTriple i)) : u ∈ univ.image f := by
  rcases mem_shapeEdges.1 h with ⟨j, hj⟩ | ⟨l, hl⟩
  · rcases Sym2.eq_iff.1 hj with ⟨h1, -⟩ | ⟨-, h1⟩ <;> rw [← h1] <;> simp
  · rcases Sym2.eq_iff.1 hl with ⟨h1, -⟩ | ⟨-, h1⟩ <;> rw [← h1] <;> simp

/-- Every point belongs to at most two edges, and to at most three when it is an end point of a
diagonal. -/
theorem degree_shapeEdges_le {k : ℕ} [NeZero k] {f : Fin k → α} (hf : Function.Injective f)
    {i : Fin 6 → Fin k} (hi : Function.Injective i) (v : α) :
    #{y | s(v, y) ∈ shapeEdges f (crossingTriple i)} ≤
      2 + if v ∈ univ.image (f ∘ i) then 1 else 0 := by
  have hl1 : ∀ l : Fin 3, Fin.castAdd 3 l + 3 = Fin.natAdd 3 l := by decide
  have hl2 : ∀ l : Fin 3, Fin.natAdd 3 l + 3 = Fin.castAdd 3 l := by decide
  by_cases hv : v ∈ univ.image f
  · obtain ⟨u, -, rfl⟩ := mem_image.1 hv
    have h1 : ({y | s(f u, y) ∈ shapeEdges f (crossingTriple i)} : Finset α) ⊆
        {f (u + 1), f (u - 1)} ∪
          ({l : Fin 6 | i l = u} : Finset (Fin 6)).image fun l => f (i (l + 3)) := by
      intro y hy
      rcases mem_shapeEdges.1 (mem_filter.1 hy).2 with ⟨j, hj⟩ | ⟨l, hl⟩
      · refine mem_union_left _ ?_
        rcases Sym2.eq_iff.1 hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← h2, hf h1]; simp
        · rw [← h1, ← hf h2]; simp
      · refine mem_union_right _ (mem_image.2 ?_)
        rcases Sym2.eq_iff.1 hl with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · refine ⟨Fin.castAdd 3 l, mem_filter.2 ⟨mem_univ _, hf h1⟩, ?_⟩
          rw [← h2]
          exact congrArg (f ∘ i) (hl1 l)
        · refine ⟨Fin.natAdd 3 l, mem_filter.2 ⟨mem_univ _, hf h2⟩, ?_⟩
          rw [← h1]
          exact congrArg (f ∘ i) (hl2 l)
    refine (card_le_card h1).trans ((card_union_le _ _).trans (add_le_add card_le_two ?_))
    refine card_image_le.trans ?_
    split_ifs with h2
    · refine card_le_one.2 fun a ha b hb => hi ?_
      rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
    · refine le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun l _ hl => h2 ?_))
      exact mem_image.2 ⟨l, mem_univ _, congrArg f hl⟩
  · refine (Nat.le_zero.2 (card_eq_zero.2 (filter_eq_empty_iff.2 fun y _ hy => ?_))).trans
      (Nat.zero_le _)
    exact hv (mem_image_of_mem_shapeEdges hy)

omit [Fintype α] in
/-- The number of the edges of a cycle with diagonals that are in `E`, by the steps from each point
to the next one, the diagonals, and the edge from the last point to the first one. -/
theorem card_inter_shapeEdges_le (E : Finset (Sym2 α)) {m : ℕ} (x : Fin (m + 1) → α)
    (i : Fin 6 → Fin (m + 1)) :
    #(E ∩ shapeEdges x (crossingTriple i)) ≤
      #{t : Fin m | s(x t.castSucc, x t.succ) ∈ E} +
        (#{l : Fin 3 | s(x (i (Fin.castAdd 3 l)), x (i (Fin.natAdd 3 l))) ∈ E} +
          if s(x (Fin.last m), x 0) ∈ E then 1 else 0) := by
  have h : E ∩ shapeEdges x (crossingTriple i) ⊆
      ({t : Fin m | s(x t.castSucc, x t.succ) ∈ E} : Finset (Fin m)).image
          (fun t => s(x t.castSucc, x t.succ)) ∪
        (({l : Fin 3 | s(x (i (Fin.castAdd 3 l)), x (i (Fin.natAdd 3 l))) ∈ E} :
            Finset (Fin 3)).image (fun l => s(x (i (Fin.castAdd 3 l)), x (i (Fin.natAdd 3 l)))) ∪
          if s(x (Fin.last m), x 0) ∈ E then {s(x (Fin.last m), x 0)} else ∅) := by
    intro e he
    obtain ⟨heE, he⟩ := mem_inter.1 he
    rcases mem_shapeEdges.1 he with ⟨j, rfl⟩ | ⟨l, rfl⟩
    · induction j using Fin.lastCases with
      | last =>
        rw [Fin.last_add_one] at heE ⊢
        exact mem_union_right _ (mem_union_right _ (by simp [heE]))
      | cast t =>
        rw [Fin.coeSucc_eq_succ] at heE ⊢
        exact mem_union_left _ (mem_image.2 ⟨t, mem_filter.2 ⟨mem_univ _, heE⟩, rfl⟩)
    · exact mem_union_right _ (mem_union_left _
        (mem_image.2 ⟨l, mem_filter.2 ⟨mem_univ _, heE⟩, rfl⟩))
  refine (card_le_card h).trans ((card_union_le _ _).trans (add_le_add card_image_le
    ((card_union_le _ _).trans (add_le_add card_image_le ?_))))
  split_ifs <;> simp

/-! ### The bound for one position of the second cycle -/

/-- The weight of the sequence `x`, when the positions in `B` are the first points of runs and the
steps to the positions in `F` are common. -/
noncomputable def seqWeight (E : Finset (Sym2 α)) (V : Finset α) (q : ℝ) (B F : Finset ℕ) {m : ℕ}
    (x : Fin (m + 1) → α) : ℝ :=
  (if 0 ∈ B then (if x 0 ∈ V then 1 else 0) else 1) *
    ∏ t : Fin m, stepWeight E V q B F (t + 1) (x t.castSucc) (x t.succ)

omit [Fintype α] in
theorem seqWeight_nonneg {E : Finset (Sym2 α)} {V : Finset α} {q : ℝ} (hq : 0 ≤ q)
    (B F : Finset ℕ) {m : ℕ} (x : Fin (m + 1) → α) : 0 ≤ seqWeight E V q B F x :=
  mul_nonneg (by split_ifs <;> norm_num) (prod_nonneg fun _ _ => stepWeight_nonneg hq _ _ _)

/-- The positions that follow the steps of the arcs of the cycle. -/
def arcSteps {m : ℕ} (i : Fin 6 → Fin (m + 1)) : Option (Fin 5) → Finset ℕ
  | some l => Ioc (i l.castSucc : ℕ) (i l.succ)
  | none => Ioc 0 (i 0 : ℕ) ∪ Ioc (i 5 : ℕ) m

omit [Fintype α] in
/-- The weight `q ^ s` of a position of the second cycle, where `s` is the number of the common
edges, is at most the sum of `1`, of weights with one more run than common edges outside the steps,
and of weights with an arc whose steps are common. -/
theorem pow_card_inter_le {E : Finset (Sym2 α)} {V : Finset α} {q : ℝ}
    (hEV : ∀ u v, s(u, v) ∈ E → u ∈ V) (hq : 1 ≤ q) {m : ℕ} (x : Fin (m + 1) → α)
    {i : Fin 6 → Fin (m + 1)} (hi : StrictMono i) :
    q ^ #(E ∩ shapeEdges x (crossingTriple i)) ≤
      1 + ∑ j ∈ range 5, ∑ B ∈ (range (m + 1)).powersetCard (j + 1), q ^ j * seqWeight E V q B ∅ x +
        ∑ l, q ^ 4 * seqWeight E V q ∅ (arcSteps i l) x := by
  classical
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  -- the points, numbered by the natural numbers
  let X : ℕ → α := fun t => x (Fin.ofNat (m + 1) t)
  have hX : ∀ a : Fin (m + 1), X a = x a := fun a =>
    congrArg x (Fin.ext (Nat.mod_eq_of_lt a.isLt))
  let h : ℕ → Prop := fun r => s(X r, X (r + 1)) ∈ E
  let U : ℕ → Prop := fun r => X r ∈ V
  have hh : ∀ t : Fin m, h t ↔ s(x t.castSucc, x t.succ) ∈ E := fun t => by
    have h1 := hX t.castSucc
    have h2 := hX t.succ
    rw [Fin.val_castSucc] at h1
    rw [Fin.val_succ] at h2
    simp only [h, h1, h2]
  have hU : ∀ a : Fin (m + 1), U a ↔ x a ∈ V := fun a => by simp only [U, hX a]
  have hEV' : ∀ u v, s(u, v) ∈ E → v ∈ V := fun u v huv => hEV v u (by rwa [Sym2.eq_swap])
  set a := #{t : Fin m | s(x t.castSucc, x t.succ) ∈ E} with ha
  set e : Fin 3 → Prop := fun l => s(x (i (Fin.castAdd 3 l)), x (i (Fin.natAdd 3 l))) ∈ E with he
  set e₀ : Prop := s(x (Fin.last m), x 0) ∈ E with he₀
  set b := #{l | e l} + (if e₀ then 1 else 0) with hb
  have hb4 : b ≤ 4 := by
    have h1 : #{l | e l} ≤ 3 := (card_filter_le _ _).trans (by simp)
    rw [hb]; split_ifs <;> omega
  have hle : q ^ #(E ∩ shapeEdges x (crossingTriple i)) ≤ q ^ b * q ^ a := by
    rw [← pow_add]
    refine pow_le_pow_right₀ hq ((card_inter_shapeEdges_le E x i).trans (le_of_eq ?_))
    rw [ha, hb, add_comm (_ + _) #_]
  have hqa : q ^ a = ∏ t : Fin m, if s(x t.castSucc, x t.succ) ∈ E then q else 1 := by
    rw [prod_ite, prod_const, prod_const_one, mul_one]
  have hs1 : ∀ B : Finset ℕ, ∀ F, 0 ≤ seqWeight E V q B F x := fun B F => seqWeight_nonneg hq0 B F x
  have hS1 : 0 ≤ ∑ j ∈ range 5, ∑ B ∈ (range (m + 1)).powersetCard (j + 1),
      q ^ j * seqWeight E V q B ∅ x :=
    sum_nonneg fun j _ => sum_nonneg fun B _ => mul_nonneg (by positivity) (hs1 _ _)
  have hS2 : 0 ≤ ∑ l, q ^ 4 * seqWeight E V q ∅ (arcSteps i l) x :=
    sum_nonneg fun l _ => mul_nonneg (by positivity) (hs1 _ _)
  by_cases harc : ∃ l, ∀ t : Fin m, (t : ℕ) + 1 ∈ arcSteps i l → h t
  · -- the steps of an arc are common
    obtain ⟨l, hl⟩ := harc
    have h1 : seqWeight E V q ∅ (arcSteps i l) x = q ^ a := by
      rw [seqWeight, ite_eq_right (notMem_empty 0), one_mul, hqa]
      refine prod_congr rfl fun t _ => ?_
      rw [stepWeight, ite_eq_right (notMem_empty _)]
      split_ifs with h1 h2
      · rfl
      · exact absurd ((hh t).1 (hl t h2)) h1
      · rfl
    have h2 := single_le_sum (f := fun l => q ^ 4 * seqWeight E V q ∅ (arcSteps i l) x)
      (fun l _ => mul_nonneg (by positivity) (hs1 _ _)) (mem_univ l)
    simp only [h1] at h2
    have h3 : q ^ b * q ^ a ≤ q ^ 4 * q ^ a := by gcongr
    linarith
  push Not at harc
  by_cases hne : (∃ r < m, h r) ∨ e₀ ∨ ∃ l, e l
  · -- there are more runs than common edges outside the steps
    have h1 : ∀ r < m, h r → U r := fun r _ hr => hEV _ _ hr
    have h2 := exists_starts (U := U) (h := h) (m := m) (i := fun l => (i l : ℕ)) (e₀ := e₀)
      (e := e) h1 (fun a b hab => hi hab) (Nat.lt_succ_iff.1 (i 5).isLt) ?_ ?_ ?_ ?_ hne
    · obtain ⟨T, hT, hTs⟩ := h2
      have h3 : seqWeight E V q T ∅ x = q ^ a := by
        rw [seqWeight, hqa]
        have h4 : (if 0 ∈ T then (if x 0 ∈ V then (1 : ℝ) else 0) else 1) = 1 := by
          split_ifs with h4 h5
          · rfl
          · exact absurd ((hU 0).1 (hTs 0 h4).2.1) h5
          · rfl
        rw [h4, one_mul]
        refine prod_congr rfl fun t _ => ?_
        rw [stepWeight]
        by_cases h5 : (t : ℕ) + 1 ∈ T
        · obtain ⟨-, h6, h7⟩ := hTs _ h5
          have h8 := (hU t.succ).1 (by rwa [Fin.val_succ])
          rw [ite_eq_left h5, ite_eq_left h8, ite_eq_right fun h9 => h7 t rfl ((hh t).2 h9)]
        · rw [ite_eq_right h5, ite_eq_right (notMem_empty ((t : ℕ) + 1))]
      have h4 : T ∈ (range (m + 1)).powersetCard (b + 1) := by
        rw [mem_powersetCard]
        refine ⟨fun s hs => mem_range.2 (Nat.lt_succ_of_le (hTs s hs).1), ?_⟩
        rw [hT, hb]
        congr!
      have h5 := single_le_sum (f := fun B => q ^ b * seqWeight E V q B ∅ x)
        (fun B _ => mul_nonneg (by positivity) (hs1 _ _)) h4
      have h6 := single_le_sum (f := fun j => ∑ B ∈ (range (m + 1)).powersetCard (j + 1),
        q ^ j * seqWeight E V q B ∅ x)
        (fun j _ => sum_nonneg fun B _ => mul_nonneg (by positivity) (hs1 _ _))
        (mem_range.2 (Nat.lt_succ_of_le hb4))
      simp only [h3] at h5 h6
      linarith
    · intro l
      obtain ⟨t, ht, hht⟩ := harc (some l)
      simp only [arcSteps, mem_Ioc] at ht
      exact ⟨t, by omega, by omega, hht⟩
    · obtain ⟨t, ht, hht⟩ := harc none
      simp only [arcSteps, mem_union, mem_Ioc] at ht
      exact ⟨t, by have := t.isLt; omega, hht⟩
    · intro h3
      exact ⟨(hU 0).2 (hEV' _ _ h3), by
        have := (hU (Fin.last m)).2 (hEV _ _ h3); rwa [Fin.val_last] at this⟩
    · intro l h3
      exact ⟨(hU _).2 (hEV _ _ h3), (hU _).2 (hEV' _ _ h3)⟩
  · -- there is no common edge
    push Not at hne
    obtain ⟨h1, h2, h3⟩ := hne
    have ha0 : a = 0 := by
      rw [ha, card_eq_zero, filter_eq_empty_iff]
      exact fun t _ ht => h1 t t.isLt ((hh t).2 ht)
    have hb0 : b = 0 := by
      rw [hb, ite_eq_right h2, add_zero, card_eq_zero, filter_eq_empty_iff]
      exact fun l _ => h3 l
    rw [ha0, hb0, pow_zero, one_mul] at hle
    linarith

/-! ### The sum over all positions -/

/-- The sum of `q ^ s` over all positions of the second cycle, where `s` is the number of the common
edges with the set `E`. -/
theorem sum_pow_card_inter_le {E : Finset (Sym2 α)} {V R : Finset α} {q ρ C : ℝ}
    (hEV : ∀ u v, s(u, v) ∈ E → u ∈ V)
    (hdeg : ∀ v, #{y | s(v, y) ∈ E} ≤ 2 + if v ∈ R then 1 else 0) (hR : #R ≤ 6) (hρ : ρ < 1)
    (hρ0 : 0 ≤ ρ) (hq : 1 ≤ q) (hqρ : q ≤ ρ * Fintype.card α) (hC : C = 1 / (1 - ρ)) {m g : ℕ}
    {i : Fin 6 → Fin (m + 1)} (hi : IsSpread g i) :
    ∑ x : Fin (m + 1) ↪ α, q ^ #(E ∩ shapeEdges x (crossingTriple i)) ≤
      (Fintype.card α).descFactorial (m + 1) +
        64 * (Fintype.card α + 2 * C * #V) ^ (m + 1) *
          (∑ j ∈ range 5, (m + 1).choose (j + 1) * q ^ j *
            (2 * C * #V / Fintype.card α) ^ (j + 1) + 6 * q ^ 4 * ρ ^ (g - 1)) := by
  classical
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  have hC1 : 1 ≤ C := by rw [hC, le_div_iff₀ (by linarith)]; linarith
  set ν : ℝ := (Fintype.card α : ℝ) with hν
  have hν0 : 0 < ν := by
    rcases (Nat.cast_nonneg (Fintype.card α) : (0 : ℝ) ≤ _).eq_or_lt with h | h
    · rw [← hν] at h; rw [← h] at hqρ; linarith
    · exact h
  set a : ℝ := 2 * C * #V with ha
  have ha0 : 0 ≤ a := by positivity
  have hR' : (2 : ℝ) ^ #R ≤ 64 := by
    calc (2 : ℝ) ^ #R ≤ 2 ^ 6 := pow_le_pow_right₀ one_le_two hR
      _ = 64 := by norm_num
  -- the sums of the weights
  have hB : ∀ B ⊆ range (m + 1), ∑ x : Fin (m + 1) ↪ α, seqWeight E V q B ∅ x ≤
      64 * (ν + a) ^ (m + 1) * (a / ν) ^ #B := by
    intro B hB
    refine (sum_stepWeight_le hEV hdeg hρ hq0 hqρ hC hρ0 (notMem_empty 0) m).trans ?_
    calc _ ≤ 2 ^ #R * ∏ t ∈ range (m + 1), ((ν + a) * if t ∈ B then a / ν else 1) := by
          refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun t _ => ?_) fun t _ => ?_)
            (by positivity)
          · unfold stepFactor; split_ifs <;> positivity
          · unfold stepFactor
            split_ifs with h1 h2
            · rw [← ha, add_mul, mul_div_cancel₀ _ hν0.ne']
              exact le_add_of_nonneg_right (by positivity)
            · exact absurd h2 (notMem_empty _)
            · rw [mul_one]
      _ = 2 ^ #R * ((ν + a) ^ (m + 1) * (a / ν) ^ #B) := by
          rw [prod_mul_distrib, prod_const, card_range, prod_ite_mem, inter_eq_right.2 hB,
            prod_const]
      _ ≤ 64 * ((ν + a) ^ (m + 1) * (a / ν) ^ #B) := by gcongr
      _ = _ := by ring
  have hF : ∀ F ⊆ range (m + 1), 0 ∉ F → g - 1 ≤ #F →
      ∑ x : Fin (m + 1) ↪ α, seqWeight E V q ∅ F x ≤ 64 * (ν + a) ^ (m + 1) * ρ ^ (g - 1) := by
    intro F hF h0 hFg
    refine (sum_stepWeight_le hEV hdeg hρ hq0 hqρ hC hρ0 h0 m).trans ?_
    calc _ ≤ 2 ^ #R * ∏ t ∈ range (m + 1), ((ν + a) * if t ∈ F then ρ else 1) := by
          refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun t _ => ?_) fun t _ => ?_)
            (by positivity)
          · unfold stepFactor; split_ifs <;> positivity
          · unfold stepFactor
            split_ifs with h1 h2 h3
            · exact absurd h1 (notMem_empty _)
            · exact absurd h1 (notMem_empty _)
            · calc q ≤ ρ * ν := hqρ
                _ ≤ (ν + a) * ρ := by nlinarith
            · rw [mul_one]
      _ = 2 ^ #R * ((ν + a) ^ (m + 1) * ρ ^ #F) := by
          rw [prod_mul_distrib, prod_const, card_range, prod_ite_mem, inter_eq_right.2 hF,
            prod_const]
      _ ≤ 64 * ((ν + a) ^ (m + 1) * ρ ^ (g - 1)) := by
          exact mul_le_mul hR' (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ.le hFg)
            (by positivity)) (by positivity) (by positivity)
      _ = _ := by ring
  have harc : ∀ l, arcSteps i l ⊆ range (m + 1) ∧ 0 ∉ arcSteps i l ∧ g - 1 ≤ #(arcSteps i l) := by
    intro l
    cases l with
    | some l =>
      have h1 := (i l.succ).isLt
      have h2 := hi.arc l
      refine ⟨fun t ht => ?_, by simp [arcSteps], ?_⟩
      · simp only [arcSteps, mem_Ioc] at ht
        exact mem_range.2 (by omega)
      · rw [arcSteps, Nat.card_Ioc]; omega
    | none =>
      have h1 := (i 0).isLt
      have h2 := (i 5).isLt
      have h3 := hi.last
      have h4 : (i 0 : ℕ) < i 5 := hi.strictMono (by decide)
      refine ⟨fun t ht => ?_, by simp [arcSteps], ?_⟩
      · simp only [arcSteps, mem_union, mem_Ioc] at ht
        exact mem_range.2 (by omega)
      · rw [arcSteps, card_union_of_disjoint, Nat.card_Ioc, Nat.card_Ioc]
        · omega
        · rw [disjoint_left]
          intro t ht ht'
          rw [mem_Ioc] at ht ht'
          omega
  calc _ ≤ ∑ x : Fin (m + 1) ↪ α, (1 + ∑ j ∈ range 5, ∑ B ∈ (range (m + 1)).powersetCard (j + 1),
        q ^ j * seqWeight E V q B ∅ x + ∑ l, q ^ 4 * seqWeight E V q ∅ (arcSteps i l) x) :=
        sum_le_sum fun x _ => pow_card_inter_le hEV hq x hi.strictMono
    _ = (Fintype.card α).descFactorial (m + 1) +
        ∑ j ∈ range 5, ∑ B ∈ (range (m + 1)).powersetCard (j + 1),
          q ^ j * ∑ x : Fin (m + 1) ↪ α, seqWeight E V q B ∅ x +
        ∑ l, q ^ 4 * ∑ x : Fin (m + 1) ↪ α, seqWeight E V q ∅ (arcSteps i l) x := by
        have h1 : ∑ x : Fin (m + 1) ↪ α, ∑ j ∈ range 5, ∑ B ∈ (range (m + 1)).powersetCard (j + 1),
            q ^ j * seqWeight E V q B ∅ x = ∑ j ∈ range 5, ∑ B ∈ (range (m + 1)).powersetCard
              (j + 1), q ^ j * ∑ x : Fin (m + 1) ↪ α, seqWeight E V q B ∅ x := by
          rw [sum_comm]
          refine sum_congr rfl fun j _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun B _ => (mul_sum _ _ _).symm
        have h2 : ∑ x : Fin (m + 1) ↪ α, ∑ l, q ^ 4 * seqWeight E V q ∅ (arcSteps i l) x =
            ∑ l, q ^ 4 * ∑ x : Fin (m + 1) ↪ α, seqWeight E V q ∅ (arcSteps i l) x := by
          rw [sum_comm]
          exact sum_congr rfl fun l _ => (mul_sum _ _ _).symm
        rw [sum_add_distrib, sum_add_distrib, h1, h2, sum_const, card_univ,
          Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ ≤ (Fintype.card α).descFactorial (m + 1) +
        ∑ j ∈ range 5, ∑ B ∈ (range (m + 1)).powersetCard (j + 1),
          q ^ j * (64 * (ν + a) ^ (m + 1) * (a / ν) ^ (j + 1)) +
        ∑ _l : Option (Fin 5), q ^ 4 * (64 * (ν + a) ^ (m + 1) * ρ ^ (g - 1)) := by
        gcongr with j hj B hBm l hl
        · obtain ⟨h1, h2⟩ := mem_powersetCard.1 hBm
          rw [← h2]
          exact hB B h1
        · exact hF _ (harc l).1 (harc l).2.1 (harc l).2.2
    _ = _ := by
        rw [sum_const, card_univ, Fintype.card_option, Fintype.card_fin, nsmul_eq_mul, mul_add,
          ← add_assoc, mul_sum]
        congr 1
        · congr 1
          refine sum_congr rfl fun j _ => ?_
          rw [sum_const, card_powersetCard, card_range, nsmul_eq_mul]
          ring
        · push_cast; ring

/-- The sum of `q ^ s` over all positions of a cycle with three crossing diagonals and long arcs,
where `s` is the number of the edges that it has in common with a given cycle with three crossing
diagonals. -/
theorem sum_pow_card_shape_inter_le {k g g' : ℕ} [NeZero k] {D D' : Finset (Sym2 (Fin k))}
    (hD : D ∈ longTriples k g') (hD' : D' ∈ longTriples k g) (f : Fin k ↪ α) {q ρ C : ℝ}
    (hρ : ρ < 1) (hρ0 : 0 ≤ ρ) (hq : 1 ≤ q) (hqρ : q ≤ ρ * Fintype.card α)
    (hC : C = 1 / (1 - ρ)) :
    ∑ x : Fin k ↪ α, q ^ #(shapeEdges f D ∩ shapeEdges x D') ≤
      (Fintype.card α).descFactorial k + 64 * (Fintype.card α + 2 * C * k) ^ k *
        (∑ j ∈ range 5, k.choose (j + 1) * q ^ j * (2 * C * k / Fintype.card α) ^ (j + 1) +
          6 * q ^ 4 * ρ ^ (g - 1)) := by
  obtain ⟨i, hi, rfl⟩ := mem_longTriples.1 hD
  obtain ⟨i', hi', rfl⟩ := mem_longTriples.1 hD'
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by have := NeZero.pos k; omega⟩
  have hR : #(univ.image (f ∘ i)) ≤ 6 := card_image_le.trans (by simp)
  have hV : #(univ.image f) = m + 1 := by
    rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]
  have h := sum_pow_card_inter_le (E := shapeEdges f (crossingTriple i)) (V := univ.image f)
    (R := univ.image (f ∘ i)) (fun u v h => mem_image_of_mem_shapeEdges h)
    (degree_shapeEdges_le f.injective hi.strictMono.injective) hR hρ hρ0 hq hqρ hC hi'
  rw [hV] at h
  convert h using 3

end Erdos1960.CrossingCount
