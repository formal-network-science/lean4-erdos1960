module

public import Erdos1960.Section5.Theorem5d
public import Erdos1960.Section8.CrossingLimit
public import Erdos1960.Section8.Drawing
public import Erdos1960.Section8.Gadgets
public import Erdos1960.Section8.Theorem8a
public import Erdos1960.Section8.Window

/-! # Section 8: planarity

If `N ~ cn`, the random graph is planar with probability tending to `1` for `c < 1/2`, and with
probability tending to `0` for `c > 1/2`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics

variable {c : ℝ} {N : ℕ → ℕ}

/-- **Section 8** (`s8:planar`). A graph whose components are trees or contain exactly one cycle is
planar. The paper calls this well known. The edges of such a graph are of the form `{x, f x}` for a
map `f` of the points; hence the points can be put on a line so that no two edges interleave, and
the edges are drawn as arcs of parabolas above the line. -/
theorem isPlanar_of_components {n : ℕ} {G : SimpleGraph (Fin n)}
    (h : ∀ C : G.ConnectedComponent, (G.induce C.supp).IsTree ∨ edgesOf C = C.supp.ncard) :
    IsPlanar G := by
  classical
  -- In each component, the edges are of the form `{x, f x}`.
  have hC : ∀ C : G.ConnectedComponent, ∃ f : C.supp → C.supp, ∀ u v,
      (G.induce C.supp).Adj u v → v = f u ∨ u = f v := by
    intro C
    have hconn : (G.induce C.supp).Connected := C.connected_toSimpleGraph
    refine hconn.exists_parent ?_
    rw [Nat.card_coe_set_eq]
    rcases h C with hT | hE
    · have := hT.ncard_edgeSet_add_one
      rw [Nat.card_coe_set_eq] at this
      omega
    · exact hE.le
  choose f hf using hC
  let g : Fin n → Fin n := fun v => f (G.connectedComponentMk v) ⟨v, rfl⟩
  have hg : ∀ u v, G.Adj u v → v = g u ∨ u = g v := by
    intro u v huv
    have hgC : ∀ (C : G.ConnectedComponent) (w : Fin n) (hw : w ∈ C.supp), g w = f C ⟨w, hw⟩ := by
      rintro C w rfl
      rfl
    have hv : v ∈ (G.connectedComponentMk u).supp :=
      SimpleGraph.ConnectedComponent.sound huv.symm.reachable
    rw [hgC _ v hv]
    exact (hf _ ⟨u, rfl⟩ ⟨v, hv⟩ huv).imp (congrArg Subtype.val) (congrArg Subtype.val)
  obtain ⟨q, hq, hcr⟩ := SimpleGraph.exists_not_interleave Finset.univ g
    fun _ _ => Finset.mem_univ _
  exact isPlanar_of_not_interleave (fun a b hab => hq (by simp) (by simp) hab)
    fun a b c d hab hcd => hcr a (by simp) b (by simp) c (by simp) d (by simp) (hg a b hab)
      (hg c d hcd)

/-- `G` contains a cycle with `3` diagonals such that each of them dissects the cycle into two paths
which both contain an endpoint of each of the two others. -/
def HasCrossingDiagonals {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ (k : ℕ) (f : SimpleGraph.cycleGraph k →g G) (i : Fin 6 → Fin k), 6 ≤ k ∧
    Function.Injective f ∧ StrictMono i ∧ G.Adj (f (i 0)) (f (i 3)) ∧
      G.Adj (f (i 1)) (f (i 4)) ∧ G.Adj (f (i 2)) (f (i 5))

/-- A graph that contains a cycle with such diagonals has six joined groups of points: the end
points of the diagonals are the first points of six paths into which the cycle is divided. -/
theorem HasCrossingDiagonals.exists_isJoined {V : Type*} {G : SimpleGraph V}
    (h : HasCrossingDiagonals G) : ∃ A B : Fin 3 → Set V, IsJoined G A B := by
  obtain ⟨k, f, i, hk, hf, hi, h03, h14, h25⟩ := h
  have hk0 : 0 < k := by omega
  -- The points of the cycle, numbered by all natural numbers.
  let g : ℕ → V := fun t => f ⟨t % k, Nat.mod_lt _ hk0⟩
  have hg : ∀ t, G.Adj (g t) (g (t + 1)) := by
    intro t
    refine f.map_adj ?_
    rw [SimpleGraph.cycleGraph_adj']
    right
    have h1 := Nat.mod_lt t hk0
    have h2 : (t + 1) % k = if t % k + 1 = k then 0 else t % k + 1 := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
      split_ifs with h
      · rw [h, Nat.mod_self]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [Fin.sub_def]
    change (k - t % k + (t + 1) % k) % k = 1
    rw [h2]
    split_ifs with h
    · rw [show k - t % k + 0 = 1 by omega, Nat.mod_eq_of_lt (by omega)]
    · rw [show k - t % k + (t % k + 1) = 1 + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hginj : ∀ a s t, a ≤ s → s < a + k → a ≤ t → t < a + k → g s = g t → s = t := by
    intro a s t hs hs' ht ht' hst
    exact Nat.mod_injOn_Ico a k (by simp [hs, hs']) (by simp [ht, ht'])
      (congrArg Fin.val (hf hst))
  have hgi : ∀ j, g (i j) = f (i j) := fun j => congrArg f (Fin.ext (Nat.mod_eq_of_lt (i j).2))
  -- The first points of the six paths, and of the path that follows the last one.
  let m : ℕ → ℕ := fun j => if h : j < 6 then i ⟨j, h⟩ else i 0 + k
  have hm : ∀ j < 6, m j < m (j + 1) := by
    intro j hj
    by_cases hj' : j + 1 < 6
    · simp only [m, hj, hj', dite_true]
      exact hi (by simp [Fin.lt_def])
    · simp only [m, hj, hj', dite_true, dite_false]
      have := (i ⟨j, hj⟩).2
      omega
  let S : ℕ → Set V := fun j => g '' Set.Icc (m j) (m (j + 1) - 1)
  have hS : ∀ j < 6, (G.induce (S j)).Connected := fun j hj =>
    SimpleGraph.connected_induce_image_Icc hg (by have := hm j hj; omega)
  have hmono : ∀ j l, j ≤ l → l ≤ 6 → m j ≤ m l := by
    intro j l hjl
    induction l, hjl using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ l _ ih => exact fun hl => (ih (by omega)).trans (hm l (by omega)).le
  have hm6 : m 6 = m 0 + k := by simp [m]
  have hdis : ∀ j < 6, ∀ l < 6, j ≠ l → Disjoint (S j) (S l) := by
    have key : ∀ j l, j < l → l < 6 → Disjoint (S j) (S l) := by
      intro j l hjl hl
      rw [Set.disjoint_left]
      rintro _ ⟨s, ⟨hs, hs'⟩, rfl⟩ ⟨t, ⟨ht, ht'⟩, hst⟩
      have h1 := hmono 0 j (by omega) (by omega)
      have h2 := hmono (j + 1) l hjl (by omega)
      have h3 := hmono (l + 1) 6 (by omega) le_rfl
      have h4 := hm j (by omega)
      have h5 := hm l hl
      have := hginj (m 0) s t (by omega) (by omega) (by omega) (by omega) hst.symm
      omega
    intro j hj l hl hjl
    rcases lt_or_gt_of_ne hjl with h | h
    exacts [key j l h hl, (key l j h hj).symm]
  have hfirst : ∀ j < 6, g (m j) ∈ S j := fun j hj =>
    ⟨m j, ⟨le_rfl, by have := hm j hj; omega⟩, rfl⟩
  have hnext : ∀ j < 5, ∃ a ∈ S j, ∃ b ∈ S (j + 1), G.Adj a b := by
    intro j hj
    refine ⟨g (m (j + 1) - 1), ⟨_, ⟨by have := hm j (by omega); omega, le_rfl⟩, rfl⟩, g (m (j + 1)),
      hfirst (j + 1) (by omega), ?_⟩
    have := hg (m (j + 1) - 1)
    rwa [Nat.sub_add_cancel (by have := hm j (by omega); omega)] at this
  have hlast : ∃ a ∈ S 5, ∃ b ∈ S 0, G.Adj a b := by
    have h5 : m 5 < m 6 := hm 5 (by omega)
    refine ⟨g (m 6 - 1), ⟨m 6 - 1, ⟨by omega, le_refl (m 6 - 1)⟩, rfl⟩, g (m 0),
      hfirst 0 (by omega), ?_⟩
    have := hg (m 6 - 1)
    rw [Nat.sub_add_cancel (by omega), hm6] at this
    rw [hm6]
    have hper : g (m 0 + k) = g (m 0) := congrArg f (Fin.ext (Nat.add_mod_right _ _))
    rwa [hper] at this
  have hdiag : ∀ j < 3, ∃ a ∈ S j, ∃ b ∈ S (j + 3), G.Adj a b := by
    intro j hj
    refine ⟨_, hfirst j (by omega), _, hfirst (j + 3) (by omega), ?_⟩
    have hgm : ∀ l (hl : l < 6), g (m l) = f (i ⟨l, hl⟩) := fun l hl => by
      simp only [m, hl, dite_true]
      exact hgi _
    rw [hgm j (by omega), hgm (j + 3) (by omega)]
    interval_cases j
    exacts [h03, h14, h25]
  have symm : ∀ {T U : Set V}, (∃ a ∈ T, ∃ b ∈ U, G.Adj a b) → ∃ a ∈ U, ∃ b ∈ T, G.Adj a b :=
    fun ⟨a, ha, b, hb, hab⟩ => ⟨b, hb, a, ha, hab.symm⟩
  refine ⟨fun j => S (2 * j), fun j => S (2 * j + 1), ⟨fun j => hS _ (by omega),
    fun j => hS _ (by omega), fun j l hjl => hdis _ (by omega) _ (by omega) (by omega),
    fun j l hjl => hdis _ (by omega) _ (by omega) (by omega),
    fun j l => hdis _ (by omega) _ (by omega) (by omega), fun j l => ?_⟩⟩
  fin_cases j <;> fin_cases l
  exacts [hnext 0 (by omega), hdiag 0 (by omega), symm hlast, symm (hnext 1 (by omega)),
    hnext 2 (by omega), hdiag 2 (by omega), symm (hdiag 1 (by omega)), symm (hnext 3 (by omega)),
    hnext 4 (by omega)]

/-- **Section 8** (`s8:nonplanar`). A graph that contains such a cycle is not planar, by the Jordan
curve theorem. -/
theorem not_isPlanar_of_hasCrossingDiagonals {V : Type*} {G : SimpleGraph V}
    (h : HasCrossingDiagonals G) : ¬ IsPlanar G := by
  obtain ⟨A, B, hAB⟩ := h.exists_isJoined
  exact hAB.not_isPlanar

/-- The saturated even graph of type `(3, 3)` is not planar: it is a cycle of order `6` with its
three longest diagonals. -/
theorem not_isPlanar_completeBipartiteGraph :
    ¬ IsPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  refine not_isPlanar_of_hasCrossingDiagonals ⟨6, ⟨![.inl 0, .inr 0, .inl 1, .inr 1, .inl 2,
    .inr 2], ?_⟩, id, le_rfl, ?_, strictMono_id, ?_, ?_, ?_⟩
  · intro a b
    fin_cases a <;> fin_cases b <;> simp +decide
  · intro a b
    fin_cases a <;> fin_cases b <;> simp +decide
  all_goals simp +decide

/-- **Theorem 8b** (`thm:8b:planar`), first part. If `N(n) ~ cn` with `0 < c < 1/2`, the probability
that the graph `Γ_{n,N(n)}` is planar tends to `1`, by Theorem 5e. -/
theorem theorem8b_planar (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (theorem5e hc hc' hN) tendsto_const_nhds
    (fun _ => prob_mono fun _ _ h => isPlanar_of_components h) fun _ => prob_le_one _

/-- If one of the counted cycles with three crossing diagonals is contained in `G`, then `G`
contains a cycle with three such diagonals. -/
theorem hasCrossingDiagonals_of_shapeCount {n k g : ℕ} [NeZero k] (hk : 6 ≤ k)
    {G : SimpleGraph (Fin n)}
    (h : CrossingCount.shapeCount (CrossingCount.longTriples k g) G ≠ 0) :
    HasCrossingDiagonals G := by
  obtain ⟨f, D, hD, hG⟩ := CrossingCount.exists_of_shapeCount_ne_zero h
  obtain ⟨i, hi, rfl⟩ := CrossingCount.mem_longTriples.1 hD
  have hadj : ∀ j : Fin k, G.Adj (f j) (f (j + 1)) := fun j =>
    hG (Finset.mem_coe.2 (CrossingCount.mem_shapeEdges.2 (Or.inl ⟨j, rfl⟩)))
  have hdiag : ∀ l : Fin 3, G.Adj (f (i (Fin.castAdd 3 l))) (f (i (Fin.natAdd 3 l))) := fun l =>
    hG (Finset.mem_coe.2 (CrossingCount.mem_shapeEdges.2 (Or.inr ⟨l, rfl⟩)))
  -- two neighbours in the cycle are consecutive points
  have hsucc : ∀ a b : Fin k, ((a - b : Fin k) : ℕ) = 1 → a = b + 1 := by
    intro a b hab
    have h1 : a - b = 1 := Fin.ext (by rw [hab, Fin.val_one', Nat.mod_eq_of_lt (by omega)])
    rw [← h1, add_comm, sub_add_cancel]
  refine ⟨k, ⟨f, ?_⟩, i, hk, f.injective, hi.strictMono, hdiag 0, hdiag 1, hdiag 2⟩
  intro a b hab
  rcases SimpleGraph.cycleGraph_adj'.1 hab with h1 | h1
  · rw [hsucc a b h1]; exact (hadj b).symm
  · rw [hsucc b a h1]; exact hadj a

/-- **Theorem 8b** (`thm:8b:crossing`), the main step of the second part. If `N(n) ~ cn` with
`c > 1/2`, the random graph contains, with probability tending to `1`, a cycle with three diagonals
such that each of them dissects the cycle into two paths which both contain an endpoint of each of
the two others.

As in the paper, the cycles with `3` diagonals are counted: the mean number of the cycles of order
`k` with three chosen diagonals tends to infinity, about one out of `15` choices of the `3`
diagonals has the mentioned property (`tendsto_crossing_ratio`), and therefore the mean number of
the cycles with this property tends to infinity (`CrossingCount.tendsto_mean_div_mean`). The
probability that there is none tends to `0` by the inequality of Chebyshev, because the second
moment of their number is asymptotically the square of the mean.

Departure from the paper: the paper derives from the limit law (8.1) of Theorem 8a that there are
cycles with `3` diagonals already for `N(n) = n/2 + ω_n √n` with `ω_n → ∞`. The law (8.1) is false:
its mean value comes from rare events, graphs with many cycles with diagonals, and the probability
that some cycle has a diagonal tends to `0` for `N(n) = n/2 + O(n^{2/3})` (`theorem8a`). Hence the
count is made here for `N(n) ~ cn`, for the cycles of an order `k ~ log⁴ n`, and for those crossing
triples whose end points cut the cycle into arcs of at least `log² n` edges, which are still about
one out of `15` of all triples (`CrossingCount.tendsto_card_longTriples_div`). When two of these
cycles, with their diagonals, have common edges, then either a whole arc is common, which is rare
because the arcs are long, or the common edges form a graph without cycles
(`CrossingCount.pow_card_inter_le`). If short arcs were allowed, the second moment would be of a
larger order than the square of the mean. -/
theorem tendsto_prob_hasCrossingDiagonals (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) HasCrossingDiagonals) atTop (𝓝 1) := by
  have h1 := (CrossingCount.tendsto_prob_shapeCount_eq_zero hc hN).const_sub 1
  rw [sub_zero] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_
    (Eventually.of_forall fun _ => prob_le_one _)
  filter_upwards [admissible_of_tendsto_div hN,
    CrossingCount.tendsto_arcLength.eventually_ge_atTop 6] with n hn hg
  rw [← prob_not hn]
  exact prob_mono fun G _ hG => hasCrossingDiagonals_of_shapeCount
    (hg.trans (CrossingCount.arcLength_le_cycleOrder n)) hG

/-- Another proof that the random graph with `N(n) ~ cn` edges, `c > 1/2`, contains a cycle with
three crossing diagonals: at a number of edges just below `n/2` there are many isolated trees, and
the later edges join parts of them to a cycle that has three crossing diagonals and no others
(`tendsto_prob_crossing_cycle`). -/
theorem tendsto_prob_hasCrossingDiagonals_of_joined_trees (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) HasCrossingDiagonals) atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (tendsto_prob_crossing_cycle hc hN (d := 3) (by omega)) tendsto_const_nhds
    (fun n => prob_mono fun G _ h => ?_) fun _ => prob_le_one _
  obtain ⟨k, g, i, -, hg, hi, -, hadj⟩ := h
  have hk : 6 ≤ k := by simpa using Fintype.card_le_of_injective i hi.injective
  exact ⟨k, g, i, hk, hg, hi,
    (hadj _ _ (hi (by decide))).2 (Or.inr ⟨0, rfl, rfl⟩),
    (hadj _ _ (hi (by decide))).2 (Or.inr ⟨1, rfl, rfl⟩),
    (hadj _ _ (hi (by decide))).2 (Or.inr ⟨2, rfl, rfl⟩)⟩

/-- If an event whose probability tends to `1` implies that the graph is not planar, the probability
that the graph is planar tends to `0`. -/
theorem tendsto_prob_isPlanar_of (hN : ∀ᶠ n in atTop, N n ≤ n.choose 2)
    {A : ∀ n, SimpleGraph (Fin n) → Prop} (hA : ∀ n G, A n G → ¬ IsPlanar G)
    (h : Tendsto (fun n => prob n (N n) (A n)) atTop (𝓝 1)) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 0) := by
  have h' : Tendsto (fun n => 1 - prob n (N n) (A n)) atTop (𝓝 0) := by
    simpa using h.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h'
    (Eventually.of_forall fun _ => prob_nonneg _) ?_
  filter_upwards [hN] with n hn
  rw [← prob_not hn]
  exact prob_mono fun G _ hG hAG => hA n G hAG hG

/-- **Theorem 8b** (`thm:8b:nonplanar`), second part. If `N(n) ~ cn` with `c > 1/2`, the probability
that the graph `Γ_{n,N(n)}` is planar tends to `0`, because the graph contains a cycle with three
diagonals any two of which cross. -/
theorem theorem8b_nonplanar (hc : 1 / 2 < c)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 0) := by
  refine tendsto_prob_isPlanar_of ?_ (fun _ _ => not_isPlanar_of_hasCrossingDiagonals)
    (tendsto_prob_hasCrossingDiagonals hc hN)
  -- The graph exists for all large `n`: `N(n) ≤ (c + 1) n ≤ binom(n, 2)`.
  filter_upwards [hN.eventually_lt_const (lt_add_one c), eventually_ge_atTop (⌈2 * (c + 1)⌉₊ + 1)]
    with n hn hn'
  have h1 : 2 * (c + 1) + 1 ≤ n := by
    have := Nat.le_ceil (2 * (c + 1))
    have : ((⌈2 * (c + 1)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn'
    push_cast at this
    linarith
  have hn0 : (0 : ℝ) < n := by linarith
  rw [div_lt_iff₀ hn0] at hn
  have h2 : (N n : ℝ) ≤ (n.choose 2 : ℕ) := by
    rw [Nat.cast_choose_two ℝ]
    nlinarith
  exact_mod_cast h2

/-- **Section 8** (`s8:planar:above`). If `(N(n) - n/2) / n^{2/3}` tends to infinity, the
probability that `Γ_{n,N(n)}` is planar tends to `0`. The paper asserts it for `N(n) = n/2 + ω_n √n`
with `ω_n → ∞`. This is false: it is known (S. Janson, D. E. Knuth, T. Łuczak and B. Pittel, "The
birth of the giant component", 1993; not proved here) that for `N(n) = n/2 + O(n^{2/3})` the graph
consists of trees and of components with exactly one cycle with a probability that does not tend to
`0`, and such a graph is planar (`isPlanar_of_components`).

Departure from the paper: the paper finds a cycle with three crossing diagonals for these numbers of
edges. But for `N(n) - n/2 = o(n^{3/4})` no cycle has a diagonal, with probability tending to `1`
(T. Łuczak, "Cycles in a random graph near the critical point", Random Structures and Algorithms 2,
1991, Theorem 5; it is not proved here in this range, and `theorem8a` proves it for
`N(n) ≤ n/2 + O(n^{2/3})`). In place of the cycle there are here six disjoint connected groups of
points, three and three, such that each of the first three is joined by an edge to each of the
others (`IsJoined`); a graph with six such groups is not planar. -/
theorem tendsto_prob_isPlanar_zero (hN : Admissible N)
    (h : Tendsto (fun n => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 0) :=
  tendsto_prob_isPlanar_of hN (fun _ _ ⟨_, _, h⟩ => h.not_isPlanar) (tendsto_prob_isJoined hN h)

/-- **Section 8** (`s8:positive`). If `N(n) ≥ n/2 - a n^{2/3}` for all large `n`, with some real
`a`, then the probability of `Γ_{n,N(n)}` not being planar has a positive lower limit. The paper
asserts it for `N(n) = n/2 + λ√n` with any real `λ`, and gives no proof.

With `⌈n/2 - a n^{2/3}⌉` edges the graph contains, with a probability that has a positive lower
limit, six disjoint connected groups of points, three and three, such that each of the first three
is joined by an edge to each of the others: they are isolated trees with a number of points of the
order `n^{2/3}`, which the last edges join (`liminf_prob_isJoined_pos`). Such a graph is not planar,
and more edges do not make it planar. -/
theorem liminf_prob_not_isPlanar_pos {a : ℝ} (hN : Admissible N)
    (ha : ∀ᶠ n : ℕ in atTop, (n : ℝ) / 2 - a * (n : ℝ) ^ (2 / 3 : ℝ) ≤ N n) :
    0 < liminf (fun n => prob n (N n) fun G => ¬ IsPlanar G) atTop := by
  -- the least number of edges
  set N' : ℕ → ℕ := fun n => ⌈(n : ℝ) / 2 - a * (n : ℝ) ^ (2 / 3 : ℝ)⌉₊ with hN'
  have h1 : (fun n => (N' n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ) := by
    have h13 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine IsBigO.of_bound (|a| + 1) ?_
    filter_upwards [h13.eventually_ge_atTop (2 * |a|), eventually_ge_atTop 1] with n h2 h3
    have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h3
    have h4 : (n : ℝ) = (n : ℝ) ^ (1 / 3 : ℝ) * (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add (by linarith)]; norm_num
    have h5 : (1 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ) := Real.one_le_rpow h3 (by norm_num)
    have h6 : 2 * |a| * (n : ℝ) ^ (2 / 3 : ℝ) ≤ n := by
      conv_rhs => rw [h4]
      gcongr
    have h7 : |a * (n : ℝ) ^ (2 / 3 : ℝ)| = |a| * (n : ℝ) ^ (2 / 3 : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 3 : ℝ))]
    have h8 := abs_le.1 h7.le
    have h9 := Nat.le_ceil ((n : ℝ) / 2 - a * (n : ℝ) ^ (2 / 3 : ℝ))
    have h10 := Nat.ceil_lt_add_one (a := (n : ℝ) / 2 - a * (n : ℝ) ^ (2 / 3 : ℝ))
      (by linarith [h8.2])
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by linarith), abs_le]
    constructor <;> simp only [hN'] <;> linarith [h8.1, h8.2]
  refine (liminf_prob_isJoined_pos h1).trans_le (liminf_le_liminf ?_ ?_ ?_)
  · filter_upwards [hN, ha] with n h2 h3
    exact (prob_mono fun G _ ⟨_, _, h⟩ => h.not_isPlanar).trans
      (prob_mono_edges (Nat.ceil_le.2 h3) h2 fun G H hGH hG hH => hG (hH.mono hGH))
  · exact isBoundedUnder_of ⟨0, fun n => prob_nonneg _⟩
  · exact (isBoundedUnder_of ⟨1, fun n => prob_le_one _⟩).isCoboundedUnder_ge

end Erdos1960
