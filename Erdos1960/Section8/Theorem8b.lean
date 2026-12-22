module

public import Erdos1960.Section5.Theorem5d
public import Erdos1960.Section8.Drawing
public import Erdos1960.Section8.Gadgets
public import Erdos1960.Section8.Theorem8a
public import Erdos1960.Section8.Window
public import Mathlib.Analysis.SpecialFunctions.Choose
public import Mathlib.Data.Nat.Choose.Cast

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

/-- **Section 8** (`s8:triples`). The number of triples of diagonals of a cycle of order `k` which
have the mentioned property is `binom(k, 6)`. -/
theorem ncard_crossing_triples (k : ℕ) :
    {D : Finset (Sym2 (Fin k)) | ∃ i : Fin 6 → Fin k, StrictMono i ∧
      D = {s(i 0, i 3), s(i 1, i 4), s(i 2, i 5)}}.ncard = k.choose 6 := by
  classical
  -- The six end points, in increasing order, are the only ones that give the triple.
  let F : (Fin 6 ↪o Fin k) → Finset (Sym2 (Fin k)) :=
    fun i => {s(i 0, i 3), s(i 1, i 4), s(i 2, i 5)}
  have hF : ∀ i v, (∃ e ∈ F i, v ∈ e) ↔ v ∈ Set.range i := by
    intro i v
    constructor
    · rintro ⟨e, he, hv⟩
      simp only [F, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hv with rfl | rfl <;>
        exact Set.mem_range_self _
    · rintro ⟨j, rfl⟩
      simp only [F, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
        Sym2.mem_iff]
      fin_cases j <;> simp
  have hinj : Function.Injective F := by
    intro i j hij
    refine OrderEmbedding.range_inj_of_wellFoundedLT.1 (Set.ext fun v => ?_)
    rw [← hF, ← hF, hij]
  have hset : {D : Finset (Sym2 (Fin k)) | ∃ i : Fin 6 → Fin k, StrictMono i ∧
      D = {s(i 0, i 3), s(i 1, i 4), s(i 2, i 5)}} = Set.range F := by
    ext D
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨OrderEmbedding.ofStrictMono i hi, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.strictMono, rfl⟩
  rw [hset, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
  have hbij : Function.Bijective fun i : Fin 6 ↪o Fin k =>
      (⟨Finset.univ.map i.toEmbedding, by simp⟩ : {s : Finset (Fin k) // s.card = 6}) := by
    constructor
    · intro i j hij
      refine OrderEmbedding.range_inj_of_wellFoundedLT.1 ?_
      have := congrArg (fun s : Finset (Fin k) => (s : Set (Fin k))) (congrArg Subtype.val hij)
      simpa using this
    · rintro ⟨s, hs⟩
      exact ⟨s.orderEmbOfFin hs, Subtype.ext (Finset.map_orderEmbOfFin_univ s hs)⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_finset_len,
    Fintype.card_fin]

/-- **Section 8** (`s8:triples:ratio`). For large values of `k` approximately one out of `15`
choices of the `3` diagonals has the mentioned property. -/
theorem tendsto_crossing_ratio :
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

/-- **Theorem 8b** (`thm:8b:planar`), first part. If `N(n) ~ cn` with `0 < c < 1/2`, the probability
that the graph `Γ_{n,N(n)}` is planar tends to `1`, by Theorem 5e. -/
theorem theorem8b_planar (hc : 0 < c) (hc' : c < 1 / 2)
    (hN : Tendsto (fun n => (N n : ℝ) / n) atTop (𝓝 c)) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 1) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le (theorem5e hc hc' hN) tendsto_const_nhds
    (fun _ => prob_mono fun _ _ h => isPlanar_of_components h) fun _ => prob_le_one _

/-- **Theorem 8b** (`thm:8b:crossing`), the main step of the second part. If `N(n) ~ cn` with
`c > 1/2`, the random graph contains, with probability tending to `1`, a cycle with three diagonals
such that each of them dissects the cycle into two paths which both contain an endpoint of each of
the two others.

Departure from the paper: the paper derives from Theorem 8a that, already for
`N(n) = n/2 + ω_n √n` with `ω_n → ∞`, there are cycles with `3` diagonals, and from the proportion
`1/15` of the triples of diagonals which have the property that some of these cycles have it. The
limit law (8.1) of Theorem 8a is false, and for `N(n) = n/2 + O(n^{2/3})` the probability that some
cycle has a diagonal tends to `0`. Here a cycle whose three diagonals have the property is
constructed in the graph with `N(n) ~ cn` edges: see `tendsto_prob_crossing_cycle`. -/
theorem tendsto_prob_hasCrossingDiagonals (hc : 1 / 2 < c)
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
with `ω_n → ∞`, which is false: for `N = n/2 + O(n^{2/3})` the random graph is a union of trees and
of components with one cycle with a probability that does not tend to `0`. -/
theorem tendsto_prob_isPlanar_zero (hN : Admissible N)
    (h : Tendsto (fun n => ((N n : ℝ) - n / 2) / (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop) :
    Tendsto (fun n => prob n (N n) IsPlanar) atTop (𝓝 0) :=
  tendsto_prob_isPlanar_of hN (fun _ _ ⟨_, _, h⟩ => h.not_isPlanar) (tendsto_prob_isJoined hN h)

/-- **Section 8** (`s8:positive`). For `N(n) = n/2 + λ√n`, and more generally for
`N(n) = n/2 + O(n^{2/3})`, the probability of `Γ_{n,N(n)}` not being planar has a positive lower
limit. -/
theorem liminf_prob_not_isPlanar_pos
    (hN : (fun n => (N n : ℝ) - n / 2) =O[atTop] fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) :
    0 < liminf (fun n => prob n (N n) fun G => ¬ IsPlanar G) atTop := by
  refine (liminf_prob_isJoined_pos hN).trans_le (liminf_le_liminf
    (Eventually.of_forall fun n => prob_mono fun G _ ⟨_, _, h⟩ => h.not_isPlanar) ?_ ?_)
  · exact isBoundedUnder_of ⟨0, fun n => prob_nonneg _⟩
  · exact (isBoundedUnder_of ⟨1, fun n => prob_le_one _⟩).isCoboundedUnder_ge

end Erdos1960
