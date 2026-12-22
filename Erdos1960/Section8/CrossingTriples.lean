module

public import Erdos1960.Model.CycleEdges
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Order.Fin.Finset
public import Mathlib.Tactic.FinCases

/-! # Section 8: the triples of diagonals of a cycle

Among the triples of diagonals of a cycle of order `k` there are `binom(k, 6)`, about one out of
`15`, such that each of the three diagonals separates the end points of the two others. Most of
these triples have the further property that their end points cut the cycle into long arcs. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

/-! ### Crossing triples -/

/-- The three diagonals that join each of six points of a cycle to the third one after it. -/
def crossingTriple {k : ℕ} (i : Fin 6 → Fin k) : Finset (Sym2 (Fin k)) :=
  {s(i 0, i 3), s(i 1, i 4), s(i 2, i 5)}

/-- The end points of the three diagonals are the six points. -/
theorem exists_mem_crossingTriple {k : ℕ} {i : Fin 6 → Fin k} {v : Fin k} :
    (∃ e ∈ crossingTriple i, v ∈ e) ↔ v ∈ Set.range i := by
  constructor
  · rintro ⟨e, he, hv⟩
    simp only [crossingTriple, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hv with rfl | rfl <;>
      exact Set.mem_range_self _
  · rintro ⟨j, rfl⟩
    simp only [crossingTriple, mem_insert, mem_singleton, exists_eq_or_imp, exists_eq_left,
      Sym2.mem_iff]
    fin_cases j <;> simp

/-- The six end points, in increasing order, are the only ones that give the triple. -/
theorem crossingTriple_injOn (k : ℕ) :
    Set.InjOn (crossingTriple (k := k)) {i | StrictMono i} := by
  intro i hi j hj hij
  have h : Set.range i = Set.range j := Set.ext fun v => by
    rw [← exists_mem_crossingTriple, ← exists_mem_crossingTriple, hij]
  exact (StrictMono.range_inj_of_wellFoundedLT hi hj).1 h

/-- **Section 8** (`s8:triples`). The number of triples of diagonals of a cycle of order `k` which
have the mentioned property is `binom(k, 6)`. -/
theorem ncard_crossing_triples (k : ℕ) :
    {D : Finset (Sym2 (Fin k)) | ∃ i : Fin 6 → Fin k, StrictMono i ∧
      D = {s(i 0, i 3), s(i 1, i 4), s(i 2, i 5)}}.ncard = k.choose 6 := by
  classical
  have hset : {D : Finset (Sym2 (Fin k)) | ∃ i : Fin 6 → Fin k, StrictMono i ∧
      D = {s(i 0, i 3), s(i 1, i 4), s(i 2, i 5)}} =
      crossingTriple '' {i : Fin 6 → Fin k | StrictMono i} := by
    ext D
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  rw [hset, (crossingTriple_injOn k).ncard_image]
  -- the increasing sequences of six points are the sets of six points
  have hbij : Function.Bijective fun i : {i : Fin 6 → Fin k | StrictMono i} =>
      (⟨univ.image i.1, by
        rw [card_image_of_injective _ i.2.injective, card_univ, Fintype.card_fin]⟩ :
          {s : Finset (Fin k) // s.card = 6}) := by
    constructor
    · intro i j hij
      refine Subtype.ext ((StrictMono.range_inj_of_wellFoundedLT i.2 j.2).1 ?_)
      have := congrArg (fun s : Finset (Fin k) => (s : Set (Fin k))) (congrArg Subtype.val hij)
      simpa using this
    · rintro ⟨s, hs⟩
      refine ⟨⟨s.orderEmbOfFin hs, (s.orderEmbOfFin hs).strictMono⟩, Subtype.ext ?_⟩
      exact coe_injective (by simp)
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card,
    Fintype.card_finset_len, Fintype.card_fin]

/-- The quotient of `binom(k, 6)` and the number `binom(k(k-3)/2, 3)` of all triples of diagonals of
a cycle of order `k` tends to `1/15`. -/
theorem tendsto_choose_div_choose_diagonals :
    Tendsto (fun k : ℕ => (k.choose 6 : ℝ) / (k * (k - 3) / 2).choose 3) atTop (𝓝 (1 / 15)) := by
  have hdiag : Tendsto (fun k : ℕ => k * (k - 3) / 2) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_sub_atTop_nat 3)
    filter_upwards [eventually_ge_atTop 3] with k hk
    rw [Nat.le_div_iff_mul_le two_pos, mul_comm]
    exact Nat.mul_le_mul_right _ (by omega)
  have h1 := isEquivalent_choose 6
  have h2 := (isEquivalent_choose 3).comp_tendsto hdiag
  have h3 := h1.div h2
  refine h3.symm.tendsto_nhds ?_
  have h4 : Tendsto (fun k : ℕ => 1 / 15 * ((k : ℝ) / (k + (-3))) ^ 3) atTop (𝓝 (1 / 15)) := by
    have := ((tendsto_natCast_div_add_atTop (-3 : ℝ)).pow 3).const_mul (1 / 15)
    rwa [one_pow, mul_one] at this
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 3] with k hk
  have hk' : (3 : ℝ) < k := by exact_mod_cast hk
  have heven : 2 ∣ k * (k - 3) := by
    rcases Nat.even_or_odd k with h | h
    · exact h.two_dvd.mul_right _
    · exact (Nat.Odd.sub_odd h (by decide)).two_dvd.mul_left _
  have hcast : ((k * (k - 3) / 2 : ℕ) : ℝ) = k * (k - 3) / 2 := by
    rw [Nat.cast_div heven two_ne_zero, Nat.cast_mul, Nat.cast_sub hk.le]
    norm_num
  have h5 : (k : ℝ) - 3 ≠ 0 := by linarith
  have h6 : (k : ℝ) ≠ 0 := by linarith
  simp only [Pi.div_apply, Function.comp_apply, hcast, Nat.factorial]
  rw [← sub_eq_add_neg]
  push_cast
  field_simp
  norm_num

/-- **Section 8** (`s8:triples:ratio`). For large values of `k` approximately one out of `15`
choices of the `3` diagonals has the mentioned property. -/
theorem tendsto_crossing_ratio :
    Tendsto (fun k : ℕ => ({D : Finset (Sym2 (Fin k)) | ∃ i : Fin 6 → Fin k, StrictMono i ∧
      D = {s(i 0, i 3), s(i 1, i 4), s(i 2, i 5)}}.ncard : ℝ) / (k * (k - 3) / 2).choose 3) atTop
      (𝓝 (1 / 15)) := by
  simpa only [ncard_crossing_triples] using tendsto_choose_div_choose_diagonals

/-! ### All triples, and those with long arcs -/

namespace CrossingCount

/-- The triples of diagonals of the cycle through the points `0, …, k - 1` in this order. -/
noncomputable def diagonalTriples (k : ℕ) [NeZero k] : Finset (Finset (Sym2 (Fin k))) :=
  (pairs k \ cycleEdges id).powersetCard 3

/-- A cycle of order `k` has `k (k - 3) / 2` diagonals. -/
theorem card_diagonalTriples {k : ℕ} [NeZero k] (hk : 3 ≤ k) :
    #(diagonalTriples k) = (k * (k - 3) / 2).choose 3 := by
  rw [diagonalTriples, card_powersetCard, card_sdiff_of_subset
    (cycleEdges_subset_pairs hk Function.injective_id), card_pairs,
    card_cycleEdges hk Function.injective_id]
  congr 1
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  have h : 2 ∣ (m + 3) * m := by
    rcases Nat.even_or_odd m with h | h
    · exact Dvd.dvd.mul_left h.two_dvd _
    · exact Dvd.dvd.mul_right (h.add_odd (by decide)).two_dvd _
  rw [Nat.choose_two_right, show m + 3 - 1 = m + 2 by omega, show m + 3 - 3 = m by omega]
  have h4 : (m + 3) * (m + 2) = (m + 3) * m + 2 * (m + 3) := by ring
  omega

/-- The six points cut the cycle of order `k` into arcs with at least `g` edges. -/
structure IsSpread (g : ℕ) {k : ℕ} (i : Fin 6 → Fin k) : Prop where
  /-- The points are in increasing order. -/
  strictMono : StrictMono i
  /-- The arcs between consecutive points. -/
  arc : ∀ l : Fin 5, (i l.castSucc : ℕ) + g ≤ i l.succ
  /-- The arc from the last point to the first one. -/
  last : (i 5 : ℕ) + g ≤ i 0 + k

open Classical in
/-- The crossing triples of diagonals whose end points cut the cycle into arcs with at least `g`
edges. -/
noncomputable def longTriples (k g : ℕ) : Finset (Finset (Sym2 (Fin k))) :=
  {D | ∃ i, IsSpread g i ∧ D = crossingTriple i}

theorem mem_longTriples {k g : ℕ} {D : Finset (Sym2 (Fin k))} :
    D ∈ longTriples k g ↔ ∃ i, IsSpread g i ∧ D = crossingTriple i := by
  simp [longTriples]

/-- There are at most `binom(k, 6)` crossing triples with long arcs, the number of all crossing
triples. -/
theorem card_longTriples_le (k g : ℕ) : #(longTriples k g) ≤ k.choose 6 := by
  rw [← ncard_crossing_triples, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun D hD => ?_) (Set.toFinite _)
  obtain ⟨i, hi, h⟩ := mem_longTriples.1 (mem_coe.1 hD)
  exact ⟨i, hi.strictMono, h⟩

/-- There are at least `binom(k - 6 g, 6)` crossing triples with long arcs: every crossing triple of
a cycle of order `k - 6 g` gives one, when `g` points are inserted into each arc. -/
theorem choose_le_card_longTriples (k g : ℕ) : (k - 6 * g).choose 6 ≤ #(longTriples k g) := by
  classical
  rw [← ncard_crossing_triples, ← Set.ncard_coe_finset]
  -- the six points in the longer cycle
  let σ : (Fin 6 → Fin (k - 6 * g)) → Fin 6 → Fin k := fun i l =>
    ⟨i l + g * l, by
      have h1 := (i l).isLt
      have h2 : g * (l : ℕ) ≤ g * 5 := Nat.mul_le_mul_left _ (by omega)
      omega⟩
  have hσ : ∀ i, StrictMono i → IsSpread g (σ i) := by
    intro i hi
    refine ⟨fun a b hab => ?_, fun l => ?_, ?_⟩
    · have h1 : (i a : ℕ) < i b := hi hab
      have h2 : g * (a : ℕ) ≤ g * b := Nat.mul_le_mul_left _ (le_of_lt hab)
      change (i a : ℕ) + g * a < i b + g * b
      omega
    · have h1 : (i l.castSucc : ℕ) < i l.succ := hi (Fin.castSucc_lt_succ)
      change (i l.castSucc : ℕ) + g * (l.castSucc : ℕ) + g ≤ i l.succ + g * (l.succ : ℕ)
      rw [Fin.val_castSucc, Fin.val_succ, Nat.mul_add]
      omega
    · have h1 := (i 5).isLt
      change (i 5 : ℕ) + g * 5 + g ≤ i 0 + g * 0 + k
      omega
  have hσi : Function.Injective σ := fun i j hij => funext fun l => Fin.ext <| by
    have : (i l : ℕ) + g * l = j l + g * l := congrArg Fin.val (congrFun hij l)
    omega
  have hset : {D : Finset (Sym2 (Fin (k - 6 * g))) | ∃ i : Fin 6 → Fin (k - 6 * g),
      StrictMono i ∧ D = {s(i 0, i 3), s(i 1, i 4), s(i 2, i 5)}} =
      crossingTriple '' {i | StrictMono i} := by
    ext D
    exact ⟨fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩, fun ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
  have hinj : Set.InjOn (fun i => crossingTriple (σ i)) {i | StrictMono i} := fun i hi j hj h =>
    hσi (crossingTriple_injOn k (hσ i hi).strictMono (hσ j hj).strictMono h)
  rw [hset]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [← hinj.ncard_image]
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro _ ⟨i, hi, rfl⟩
  exact mem_coe.2 (mem_longTriples.2 ⟨_, hσ i hi, rfl⟩)

/-- For cycles of the order `g ^ 2`, the lower bound `binom(k - 6 g, 6)` for the number of the
crossing triples with arcs of at least `g` edges is still approximately one out of `15` of the
number of all triples of diagonals. -/
theorem tendsto_long_ratio :
    Tendsto (fun g : ℕ => ((g ^ 2 - 6 * g).choose 6 : ℝ) / (g ^ 2 * (g ^ 2 - 3) / 2).choose 3)
      atTop (𝓝 (1 / 15)) := by
  have hsq : Tendsto (fun g : ℕ => g ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have hsub : Tendsto (fun g : ℕ => g ^ 2 - 6 * g) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ tendsto_id
    filter_upwards [eventually_ge_atTop 7] with g hg
    have : 7 * g ≤ g ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hg
    simp only [id]
    omega
  have h1 := tendsto_choose_div_choose_diagonals.comp hsq
  have h2 : Tendsto (fun g : ℕ => ((g ^ 2 - 6 * g).choose 6 : ℝ) / (g ^ 2).choose 6) atTop
      (𝓝 1) := by
    have h3 := ((isEquivalent_choose 6).comp_tendsto hsub).div
      ((isEquivalent_choose 6).comp_tendsto hsq)
    refine h3.symm.tendsto_nhds ?_
    have h4 : Tendsto (fun g : ℕ => (1 - 6 * (1 / (g : ℝ))) ^ 6) atTop (𝓝 1) := by
      have := ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 6).const_sub 1
      simpa using this.pow 6
    refine h4.congr' ?_
    filter_upwards [eventually_ge_atTop 7] with g hg
    have hg0 : (g : ℝ) ≠ 0 := by
      have : (7 : ℝ) ≤ g := by exact_mod_cast hg
      linarith
    have h5 : 6 * g ≤ g ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    simp only [Pi.div_apply, Function.comp_apply]
    rw [Nat.cast_sub h5]
    push_cast
    field_simp
  have h6 := h2.mul h1
  rw [one_mul] at h6
  refine h6.congr' ?_
  filter_upwards [eventually_ge_atTop 7] with g hg
  have h7 : ((g ^ 2).choose 6 : ℝ) ≠ 0 := by
    have : 6 ≤ g ^ 2 := by nlinarith
    exact_mod_cast (Nat.choose_pos this).ne'
  simp only [Function.comp_apply]
  field_simp

end CrossingCount

end Erdos1960
