module

public import Erdos1960.Section5.Theorem5d
public import Erdos1960.Section8.Theorem8a

/-! # Section 8: planarity

If `N ~ cn`, the random graph is planar with probability tending to `1` for `c < 1/2`, and with
probability tending to `0` for `c > 1/2`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-- **Section 8** (`s8:planar`). A graph whose components are trees or contain exactly one cycle is
planar. -/
theorem isPlanar_of_components {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ C : G.ConnectedComponent, (G.induce C.supp).IsTree ∨ edgesOf C = C.supp.ncard) :
    IsPlanar G := by
  sorry

/-- `G` contains a cycle with `3` diagonals such that each of them dissects the cycle into two paths
which both contain an endpoint of each of the two others. -/
def HasCrossingDiagonals {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (f : SimpleGraph.cycleGraph k →g G) (i : Fin 6 → Fin k), 6 ≤ k ∧
    Function.Injective f ∧ StrictMono i ∧ G.Adj (f (i 0)) (f (i 3)) ∧
      G.Adj (f (i 1)) (f (i 4)) ∧ G.Adj (f (i 2)) (f (i 5))

/-- **Section 8** (`s8:nonplanar`). A graph that contains such a cycle is not planar. -/
theorem not_isPlanar_of_hasCrossingDiagonals {V : Type*} {G : SimpleGraph V}
    (h : HasCrossingDiagonals G) : ¬ IsPlanar G := by
  sorry

/-- The saturated even graph of type `(3, 3)` is not planar: it is a cycle of order `6` with its
three longest diagonals. -/
theorem not_isPlanar_completeBipartiteGraph :
    ¬ IsPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  sorry

/-- **Section 8** (`s8:triples`). The number of triples of diagonals of a cycle of order `k` which
have the mentioned property is `binom(k, 6)`. -/
theorem ncard_crossing_triples (k : ℕ) :
    {D : Finset (Sym2 (Fin k)) | ∃ i : Fin 6 → Fin k, StrictMono i ∧
      D = {s(i 0, i 3), s(i 1, i 4), s(i 2, i 5)}}.ncard = k.choose 6 := by
  sorry

/-- **Section 8** (`s8:triples:ratio`). For large values of `k` approximately one out of `15`
choices of the `3` diagonals has the mentioned property. -/
theorem tendsto_crossing_ratio :
    Tendsto (fun k : ℕ => (k.choose 6 : ℝ) / (k * (k - 3) / 2).choose 3) atTop (𝓝 (1 / 15)) := by
  sorry

/-- **Theorem 8b** (`thm:8b:planar`), first part. If `N(n) ~ cn` with `0 < c < 1/2`, the probability
that the graph `Γ_{n,N(n)}` is planar tends to `1`. -/
theorem theorem8b_planar (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 1) := by
  sorry

/-- **Theorem 8b** (`thm:8b:crossing`), the main step of the second part. -/
theorem tendsto_prob_hasCrossingDiagonals (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) HasCrossingDiagonals) atTop (𝓝 1) := by
  sorry

/-- **Theorem 8b** (`thm:8b:nonplanar`), second part. If `N(n) ~ cn` with `c > 1/2`, the probability
that the graph `Γ_{n,N(n)}` is planar tends to `0`. -/
theorem theorem8b_nonplanar (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 0) := by
  sorry

/-- **Section 8** (`s8:planar:above`). If `(N(n) - n/2) / n^{2/3}` tends to infinity, the
probability that `Γ_{n,N(n)}` is planar tends to `0`. The paper asserts it for `N(n) = n/2 + ω_n √n`
with `ω_n → ∞`, which is false: for `N = n/2 + O(n^{2/3})` the random graph is a union of trees and
of components with one cycle with a probability that does not tend to `0`. -/
theorem tendsto_prob_isPlanar_zero (hN : Admissible N)
    (h : Tendsto (fun n => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 0) := by
  sorry

/-- **Section 8** (`s8:positive`). For `N(n) = n/2 + λ√n`, and more generally for
`N(n) = n/2 + O(n^{2/3})`, the probability of `Γ_{n,N(n)}` not being planar has a positive lower
limit. -/
theorem liminf_prob_not_isPlanar_pos
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) :
    0 < liminf (fun n => prob n (N n) fun G => ¬ IsPlanar G) atTop := by
  sorry

end Erdos1960
