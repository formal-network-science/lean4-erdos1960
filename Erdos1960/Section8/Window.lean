module

public import Erdos1960.Model.Evolution
public import Erdos1960.Section2.Bounds
public import Erdos1960.Section8.Joined

/-! # Section 8: six joined groups of points just above `n/2`

At `N = n/2` there are, with a probability as close to `1` as we wish, six isolated trees of order at
least `δ n^{2/3}`, if `δ` is small. Among the next `ω_n n^{2/3}` edges there are, with probability
tending to `1`, edges between any two of these trees. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {N : ℕ → ℕ}

/-- If `(N(n) - n/2) / n^{2/3}` tends to infinity, then `Γ_{n,N(n)}` contains six joined groups of
points with probability tending to `1`. -/
theorem tendsto_prob_isJoined (hN : ∀ᶠ n in atTop, N n ≤ n.choose 2)
    (h : Tendsto (fun n => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop) :
    Tendsto (fun n => prob n (N n) fun G => ∃ A B : Fin 3 → Set (Fin n), IsJoined G A B) atTop
      (𝓝 1) := by
  sorry

/-- If `N(n) = n/2 + O(n^{2/3})`, the probability that `Γ_{n,N(n)}` contains six joined groups of
points has a positive lower limit. -/
theorem liminf_prob_isJoined_pos
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) :
    0 < liminf (fun n => prob n (N n) fun G => ∃ A B : Fin 3 → Set (Fin n), IsJoined G A B)
      atTop := by
  sorry

/-- A graph with six joined groups of points contains a graph with more edges than points. -/
theorem IsJoined.exists_subgraph {n : ℕ} {G : SimpleGraph (Fin n)} {A B : Fin 3 → Set (Fin n)}
    (h : IsJoined G A B) : ∃ H : G.Subgraph, H.verts.ncard < H.edgeSet.ncard := by
  sorry

end Erdos1960
