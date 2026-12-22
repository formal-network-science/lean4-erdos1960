module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Fin.Basic
public import Mathlib.Tactic.FinCases

/-! # Section 8: the common points of two cycles with crossing diagonals

The points `0, …, m` of a cycle are visited in their order. Some of the steps are common to the
cycle and to another graph, and some of the points are points of the other graph. A run is a
longest sequence of consecutive points of the other graph that are joined by common steps. If the
end points of three crossing diagonals cut the cycle into six arcs, none of which is made only of
common steps, then there are more runs than common edges outside the steps: these edges and the runs
form a graph without cycles. -/

@[expose] public section

namespace Erdos1960.CrossingCount

open Finset

/-- The point `s` is the first point of a run: it is a common point, and the step to it is not
common. -/
def IsStart (U h : ℕ → Prop) (s : ℕ) : Prop :=
  U s ∧ ∀ r, s = r + 1 → ¬ h r

variable {U h : ℕ → Prop} {m : ℕ}

/-- Every common point belongs to a run. -/
theorem exists_isStart (hh : ∀ r < m, h r → U r) (t : ℕ) (ht : t ≤ m) (hU : U t) :
    ∃ s ≤ t, IsStart U h s ∧ ∀ r, s ≤ r → r < t → h r := by
  induction t with
  | zero => exact ⟨0, le_rfl, ⟨hU, fun r hr => by omega⟩, fun r h1 h2 => by omega⟩
  | succ t ih =>
    by_cases ht' : h t
    · obtain ⟨s, hs, hs1, hs2⟩ := ih (by omega) (hh t (by omega) ht')
      refine ⟨s, by omega, hs1, fun r h1 h2 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h3 | rfl
      exacts [hs2 r h1 h3, ht']
    · exact ⟨t + 1, le_rfl, ⟨hU, fun r hr => by rwa [← Nat.succ_injective hr]⟩,
        fun r h1 h2 => by omega⟩

open Classical in
/-- If no arc between consecutive end points of the diagonals is made only of common steps, and
there is a common edge, then there is one more run than common edges among the three diagonals and
the edge that joins the last point to the first one. Here `i 0 < … < i 5` are the end points, `e l`
says that the diagonal from `i l` to `i (l + 3)` is common, and `e₀` the same for the edge from `m`
to `0`. -/
theorem exists_starts (hh : ∀ r < m, h r → U r) {i : Fin 6 → ℕ} (hi : StrictMono i)
    (him : i 5 ≤ m) (harc : ∀ l : Fin 5, ∃ r, i l.castSucc ≤ r ∧ r < i l.succ ∧ ¬ h r)
    (harc' : ∃ r, (r < i 0 ∨ (i 5 ≤ r ∧ r < m)) ∧ ¬ h r) {e₀ : Prop} {e : Fin 3 → Prop}
    (he₀ : e₀ → U 0 ∧ U m) (he : ∀ l, e l → U (i (Fin.castAdd 3 l)) ∧ U (i (Fin.natAdd 3 l)))
    (hne : (∃ r < m, h r) ∨ e₀ ∨ ∃ l, e l) :
    ∃ T : Finset ℕ, #T = #{l | e l} + (if e₀ then 1 else 0) + 1 ∧
      ∀ s ∈ T, s ≤ m ∧ IsStart U h s := by
  -- the first point of the run of a point
  choose! st hst1 hst2 hst3 using fun t (ht : t ≤ m ∧ U t) => exists_isStart hh t ht.1 ht.2
  have hlt : ∀ r t, t ≤ m → U t → r < t → ¬ h r → r < st t := by
    intro r t ht hU hr hhr
    by_contra hle
    exact hhr (hst3 t ⟨ht, hU⟩ r (not_lt.1 hle) hr)
  have him' : ∀ l, i l ≤ m := fun l => (hi.monotone (Fin.le_last l)).trans him
  -- the runs of the end points of the diagonals are different
  have hsti : ∀ l l' : Fin 6, l < l' → U (i l) → U (i l') → st (i l) < st (i l') := by
    intro l l' hl hU hU'
    have hl5 : (l : ℕ) < 5 := by have := l'.isLt; have : (l : ℕ) < l' := hl; omega
    obtain ⟨r, h1, h2, h3⟩ := harc ⟨l, hl5⟩
    have h4 : i (Fin.succ ⟨(l : ℕ), hl5⟩) ≤ i l' :=
      hi.monotone (by rw [Fin.le_def, Fin.val_succ]; exact hl)
    exact ((hst1 _ ⟨him' l, hU⟩).trans h1).trans_lt (hlt r _ (him' l') hU' (h2.trans_le h4) h3)
  set J : Finset (Fin 3) := {l | e l} with hJ
  set K : Finset (Fin 6) := J.image (Fin.castAdd 3) ∪ J.image (Fin.natAdd 3) with hK
  have hKcard : #K = 2 * #J := by
    rw [hK, card_union_of_disjoint, card_image_of_injective _ (Fin.castAdd_injective 3 3),
      card_image_of_injective _ (Fin.natAdd_injective 3 3), Nat.two_mul]
    rw [disjoint_left]
    intro l h1 h2
    obtain ⟨a, -, rfl⟩ := mem_image.1 h1
    obtain ⟨b, -, hb⟩ := mem_image.1 h2
    have := congrArg Fin.val hb
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega
  have hKU : ∀ l ∈ K, U (i l) := by
    intro l hl
    rcases mem_union.1 hl with hl | hl <;> obtain ⟨a, ha, rfl⟩ := mem_image.1 hl
    exacts [(he a (mem_filter.1 ha).2).1, (he a (mem_filter.1 ha).2).2]
  set S : Finset ℕ := K.image fun l => st (i l) with hS
  have hScard : #S = 2 * #J := by
    rw [hS, card_image_of_injOn, hKcard]
    intro l hl l' hl' hll
    rcases lt_trichotomy l l' with h1 | h1 | h1
    · exact absurd hll (hsti l l' h1 (hKU l hl) (hKU l' hl')).ne
    · exact h1
    · exact absurd hll (hsti l' l h1 (hKU l' hl') (hKU l hl)).ne'
  have hSst : ∀ s ∈ S, s ≤ m ∧ IsStart U h s := by
    intro s hs
    obtain ⟨l, hl, rfl⟩ := mem_image.1 hs
    exact ⟨(hst1 _ ⟨him' l, hKU l hl⟩).trans (him' l), hst2 _ ⟨him' l, hKU l hl⟩⟩
  -- it suffices to find enough first points
  suffices h : ∃ T : Finset ℕ, #J + (if e₀ then 1 else 0) + 1 ≤ #T ∧
      ∀ s ∈ T, s ≤ m ∧ IsStart U h s by
    obtain ⟨T, hT, hT'⟩ := h
    obtain ⟨T', h1, h2⟩ := exists_subset_card_eq hT
    exact ⟨T', h2, fun s hs => hT' s (h1 hs)⟩
  by_cases h0 : e₀
  · simp only [h0, ite_true]
    obtain ⟨hU0, hUm⟩ := he₀ h0
    have h0s : (0 : ℕ) ≤ m ∧ IsStart U h 0 := ⟨Nat.zero_le _, hU0, fun r hr => by omega⟩
    have hms : st m ≤ m ∧ IsStart U h (st m) := ⟨hst1 m ⟨le_rfl, hUm⟩, hst2 m ⟨le_rfl, hUm⟩⟩
    obtain ⟨r, hr, hhr⟩ := harc'
    have hm0 : 0 < st m := by
      have hrm : r < m := by have := him' 0; omega
      exact (Nat.zero_le r).trans_lt (hlt r m le_rfl hUm hrm hhr)
    have hins : ∃ s₀ ∉ S, s₀ ≤ m ∧ IsStart U h s₀ := by
      rcases hr with hr | ⟨hr, hrm⟩
      · refine ⟨0, fun h1 => ?_, h0s⟩
        obtain ⟨l, hl, h2⟩ := mem_image.1 h1
        have h3 := hlt r (i l) (him' l) (hKU l hl)
          (hr.trans_le (hi.monotone (Fin.zero_le l))) hhr
        omega
      · refine ⟨st m, fun h1 => ?_, hms⟩
        obtain ⟨l, hl, h2⟩ := mem_image.1 h1
        have h3 := hlt r m le_rfl hUm hrm hhr
        have h4 := hst1 _ ⟨him' l, hKU l hl⟩
        have h5 : i l ≤ i 5 := hi.monotone (Fin.le_last l)
        omega
    rcases Nat.eq_zero_or_pos #J with hJ0 | hJ0
    · refine ⟨{0, st m}, ?_, ?_⟩
      · rw [card_pair hm0.ne, hJ0]
      · intro s hs
        rcases mem_insert.1 hs with rfl | hs
        · exact h0s
        · rw [mem_singleton.1 hs]; exact hms
    · obtain ⟨s₀, hs₀, hs₀'⟩ := hins
      refine ⟨insert s₀ S, by rw [card_insert_of_notMem hs₀]; omega, fun s hs => ?_⟩
      rcases mem_insert.1 hs with rfl | hs
      exacts [hs₀', hSst s hs]
  · simp only [h0, ite_false]
    rcases Nat.eq_zero_or_pos #J with hJ0 | hJ0
    · rcases hne with ⟨r, hr, hhr⟩ | h1 | ⟨l, hl⟩
      · have hUr := hh r hr hhr
        refine ⟨{st r}, by rw [card_singleton, hJ0], fun s hs => ?_⟩
        rw [mem_singleton.1 hs]
        exact ⟨(hst1 r ⟨hr.le, hUr⟩).trans hr.le, hst2 r ⟨hr.le, hUr⟩⟩
      · exact absurd h1 h0
      · rw [card_eq_zero] at hJ0
        have h1 : l ∈ J := by rw [hJ]; exact mem_filter.2 ⟨mem_univ l, hl⟩
        rw [hJ0] at h1
        exact absurd h1 (notMem_empty l)
    · exact ⟨S, by omega, hSst⟩

end Erdos1960.CrossingCount
