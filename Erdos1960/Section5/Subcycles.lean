module

public import Erdos1960.Section3.Copies
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # Section 5: cycles as subgraphs and as closed walks

A cycle of order `k` contained in `G` is a subgraph isomorphic with the cycle `C_k`. A point belongs
to such a subgraph if and only if a closed walk that is a cycle starts in it. -/

@[expose] public section

namespace Erdos1960

open Finset
open SimpleGraph (cycleGraph Copy)

variable {V : Type*} {G : SimpleGraph V} {k : ℕ}

/-- `H` is a cycle. -/
def IsCycleIn (H : G.Subgraph) : Prop :=
  ∃ k, 3 ≤ k ∧ Nonempty (cycleGraph k ≃g H.coe)

theorem IsCycleIn.exists_copy {H : G.Subgraph} (h : IsCycleIn H) :
    ∃ k, 3 ≤ k ∧ ∃ f : Copy (cycleGraph k) G, f.toSubgraph = H := by
  obtain ⟨k, hk, hH⟩ := h
  have : H ∈ Set.range (Copy.toSubgraph (H := cycleGraph k)) := by
    rw [Copy.range_toSubgraph]; exact hH
  exact ⟨k, hk, this⟩

theorem isCycleIn_toSubgraph (hk : 3 ≤ k) (f : Copy (cycleGraph k) G) :
    IsCycleIn f.toSubgraph := ⟨k, hk, ⟨f.isoToSubgraph⟩⟩

/-- A point belongs to a cycle if and only if some closed walk that starts in it is a cycle. -/
theorem exists_isCycle_iff {v : V} :
    (∃ p : G.Walk v v, p.IsCycle) ↔ ∃ H : G.Subgraph, IsCycleIn H ∧ v ∈ H.verts := by
  classical
  constructor
  · rintro ⟨p, hp⟩
    have key {i j : Fin p.length} (h : (j - i).val = 1) :
        G.Adj (p.getVert i) (p.getVert j) := by
      rcases Nat.lt_or_ge j i with hij | hij
      · rw [Fin.coe_sub_iff_lt.mpr (Fin.lt_def.mpr hij)] at h
        rw [show (i : ℕ) = p.length - 1 by lia, show (j : ℕ) = 0 by lia,
          SimpleGraph.Walk.getVert_zero]
        exact p.adj_penultimate hp.not_nil
      · grind [SimpleGraph.Walk.adj_getVert_succ, Fin.sub_val_of_le]
    have h3 := hp.three_le_length
    let f : Copy (cycleGraph p.length) G :=
      ⟨⟨fun i => p.getVert i, fun hij =>
        (SimpleGraph.cycleGraph_adj'.mp hij).elim (key · |>.symm) key⟩, fun i j hij => by
        have := hp.getVert_injOn'
        simp only [RelHom.coeFn_mk] at hij
        exact Fin.ext (this i.2 j.2 hij)⟩
    refine ⟨f.toSubgraph, isCycleIn_toSubgraph h3 f, ?_⟩
    refine ⟨⟨0, by omega⟩, Set.mem_univ _, ?_⟩
    exact p.getVert_zero
  · rintro ⟨H, hH, hv⟩
    obtain ⟨k, hk, f, rfl⟩ := hH.exists_copy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    obtain ⟨u, -, rfl⟩ := hv
    have hu := SimpleGraph.cycleGraph.mem_support_cycle u
    exact ⟨((SimpleGraph.cycleGraph.cycle m).rotate u hu).map f.toHom,
      (SimpleGraph.cycleGraph.isCycle_cycle.rotate hu).map f.injective⟩

end Erdos1960
