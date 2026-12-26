module

public import Erdos1960.Section2.Lemma1
public import Erdos1960.Section3.Overlap

/-! # Section 3: the number of the subgraphs of a regular type

The factorial moments of the number of the subgraphs of `Γ_{n,N}` that are isomorphic with a
connected graph `F` in which all points have the same degree. The families of subgraphs without
common points give the moments of a Poisson distribution, and the other families do not matter in
the limit. Cycles and complete graphs are special cases. -/

@[expose] public section

namespace Erdos1960

open Filter Topology Asymptotics Finset

variable {n N k : ℕ}

/-! ### Factorial moments -/

/-- The `r`-tuples of different subgraphs of the class `𝒮`. -/
noncomputable def injectiveTuples (r : ℕ) (𝒮 : Set (⊤ : SimpleGraph (Fin n)).Subgraph) :
    Finset (Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph) :=
  (Set.toFinite {S | (∀ i, S i ∈ 𝒮) ∧ Function.Injective S}).toFinset

theorem mem_injectiveTuples {r : ℕ} {𝒮 : Set (⊤ : SimpleGraph (Fin n)).Subgraph}
    {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph} : S ∈ injectiveTuples r 𝒮 ↔
      (∀ i, S i ∈ 𝒮) ∧ Function.Injective S := by
  simp [injectiveTuples]

/-- The factorial moments of the number of the subgraphs of `Γ_{n,N}` from a class. -/
theorem mean_descFactorial_ncard_subgraphs (𝒮 : Set (⊤ : SimpleGraph (Fin n)).Subgraph) (r : ℕ) :
    mean n N (fun G => ({S ∈ 𝒮 | S.edgeSet ⊆ G.edgeSet}.ncard.descFactorial r : ℝ)) =
      ∑ S ∈ injectiveTuples r 𝒮, edgeProb n N (unionEdges univ S).ncard := by
  classical
  have h1 : ∀ G : SimpleGraph (Fin n), {S ∈ 𝒮 | S.edgeSet ⊆ G.edgeSet}.ncard.descFactorial r =
      #{S ∈ injectiveTuples r 𝒮 | ∀ i ∈ (univ : Finset (Fin r)), (S i).edgeSet ⊆ G.edgeSet} := by
    intro G
    have h2 := Fintype.card_embedding_eq (α := Fin r) (β := {S ∈ 𝒮 | S.edgeSet ⊆ G.edgeSet})
    rw [Fintype.card_fin, ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card'] at h2
    rw [← h2, ← Fintype.card_coe]
    refine Fintype.card_congr ⟨fun f => ⟨fun i => (f i).1, ?_⟩,
      fun S => ⟨fun i => ⟨S.1 i, ?_⟩, ?_⟩, fun f => rfl, fun S => rfl⟩
    · exact mem_filter.2 ⟨mem_injectiveTuples.2 ⟨fun i => (f i).2.1, fun i j hij =>
        f.injective (Subtype.ext hij)⟩, fun i _ => (f i).2.2⟩
    · have := mem_filter.1 S.2
      exact ⟨(mem_injectiveTuples.1 this.1).1 i, this.2 i (mem_univ i)⟩
    · intro i j hij
      exact (mem_injectiveTuples.1 (mem_filter.1 S.2).1).2 (congrArg Subtype.val hij)
  simp_rw [h1]
  have h2 := mean_card (n := n) (N := N) (injectiveTuples r 𝒮)
    fun S G => ∀ i ∈ (univ : Finset (Fin r)), (S i).edgeSet ⊆ G.edgeSet
  refine Eq.trans (mean_congr fun G _ => by congr!) (h2.trans ?_)
  exact sum_congr rfl fun S _ => prob_forall_edgeSet_subset univ S

/-- The edges of subgraphs without common points are different. -/
theorem ncard_unionEdges_of_disjoint {r : ℕ} {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hd : Pairwise fun i j => Disjoint (S i).verts (S j).verts) :
    (unionEdges univ S).ncard = ∑ i, (S i).edgeSet.ncard := by
  classical
  have h1 : unionEdges univ S = (univ.biUnion fun i => (S i).edgeSet.toFinset : Finset _) := by
    ext e; simp [unionEdges]
  rw [h1, Set.ncard_coe_finset, card_biUnion fun i _ j _ hij => Set.disjoint_toFinset.2 <|
    Set.disjoint_left.2 fun e he he' => ?_]
  · exact sum_congr rfl fun i _ => (Set.ncard_eq_toFinset_card' _).symm
  · induction e with
    | _ u v =>
      exact Set.disjoint_left.1 (hd hij)
        (SimpleGraph.Subgraph.mem_verts_of_mem_edge he (by simp))
        (SimpleGraph.Subgraph.mem_verts_of_mem_edge he' (Sym2.mem_mk_left u v))

/-- The number of the `r`-tuples without common points of subgraphs of one type with `k` points, of
which there are `T` on `k` labelled points. -/
theorem card_disjointTuples (P : ∀ {V : Type}, SimpleGraph V → Prop)
    (hP : ∀ {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}, (G ≃g H) → P G → P H) (r : ℕ) :
    (#(disjointTuples r {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      S.verts.ncard = k ∧ P S.coe}) : ℝ) =
      ({H : SimpleGraph (Fin k) | P H}.ncard / k.factorial : ℝ) ^ r * n.descFactorial (r * k) := by
  have h2 := ncard_disjoint_tuples (r := r) (fun _ => P) (fun _ => hP) (fun _ => k)
    (univ : Finset (Fin n))
  have h3 : #(disjointTuples r
      {S : (⊤ : SimpleGraph (Fin n)).Subgraph | S.verts.ncard = k ∧ P S.coe}) =
      {S : Fin r → (⊤ : SimpleGraph (Fin n)).Subgraph |
        (∀ i, (S i).verts ⊆ (univ : Finset (Fin n)) ∧ (S i).verts.ncard = k ∧ P (S i).coe) ∧
          Pairwise fun i j => Disjoint (S i).verts (S j).verts}.ncard := by
    rw [disjointTuples, ← Set.ncard_eq_toFinset_card]
    congr 1
    ext S
    simp
  rw [← h3] at h2
  simp only [prod_const, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at h2
  have hk : ((k.factorial : ℕ) : ℝ) ^ r ≠ 0 := by positivity
  rw [div_pow, div_mul_eq_mul_div, eq_div_iff hk]
  have h4 : ((#(disjointTuples r {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
      S.verts.ncard = k ∧ P S.coe}) * k.factorial ^ r : ℕ) : ℝ) =
      ((n.descFactorial (r * k) * {H : SimpleGraph (Fin k) | P H}.ncard ^ r : ℕ) : ℝ) :=
    congrArg _ h2
  push_cast at h4
  rw [h4]; ring

/-! ### Subgraphs isomorphic with a regular graph -/

/-- The number of the subgraphs of `G` that are isomorphic with `F`. -/
noncomputable def isoCount (F : SimpleGraph (Fin k)) (G : SimpleGraph (Fin n)) : ℕ :=
  {S : (⊤ : SimpleGraph (Fin n)).Subgraph |
    (S.verts.ncard = k ∧ Nonempty (F ≃g S.coe)) ∧ S.edgeSet ⊆ G.edgeSet}.ncard

theorem ncard_neighborSet_coe {V : Type*} {G : SimpleGraph V} (S : G.Subgraph) {v : V}
    (hv : v ∈ S.verts) : (S.coe.neighborSet ⟨v, hv⟩).ncard = (S.neighborSet v).ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  constructor
  · rintro ⟨w, h, rfl⟩
    exact h
  · intro h
    exact ⟨⟨w, S.edge_vert h.symm⟩, h, rfl⟩

theorem mem_regularSubgraphs_of_iso {F : SimpleGraph (Fin k)} (hF : F.Connected) {d : ℕ}
    (hd : ∀ v, (F.neighborSet v).ncard = d) {S : (⊤ : SimpleGraph (Fin n)).Subgraph}
    (hS : Nonempty (F ≃g S.coe)) (hk : S.verts.ncard = k) : S ∈ regularSubgraphs d k n := by
  obtain ⟨φ⟩ := hS
  refine ⟨φ.connected_iff.1 hF, fun v hv => ?_, hk.le⟩
  rw [← ncard_neighborSet_coe S hv, ← hd (φ.symm ⟨v, hv⟩), ← Nat.card_coe_set_eq,
    ← Nat.card_coe_set_eq]
  exact Nat.card_congr (φ.symm.mapNeighborSet ⟨v, hv⟩)

/-- The factorial moments of the number of the subgraphs isomorphic with a connected graph `F` with
`l` edges in which all points have the degree `d`: the families without common points, and a rest
that comes from the families of which two subgraphs have a common point. -/
theorem abs_mean_descFactorial_isoCount_sub_le {F : SimpleGraph (Fin k)} (hF : F.Connected)
    {d l : ℕ} (hd : ∀ v, (F.neighborSet v).ncard = d) (hl : F.edgeSet.ncard = l) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n N : ℕ, N ≤ n.choose 2 →
      |mean n N (fun G => ((isoCount F G).descFactorial r : ℝ)) -
        ({H : SimpleGraph (Fin k) | Nonempty (F ≃g H)}.ncard / k.factorial : ℝ) ^ r *
          n.descFactorial (r * k) * edgeProb n N (r * l)| ≤
        C * √((N : ℝ) / n.choose 2) *
          ∑ v ∈ range (r * k + 1), (n * √((N : ℝ) / n.choose 2) ^ d) ^ v := by
  classical
  obtain ⟨C, hC0, hC⟩ := sum_overlapping_le d k r
  refine ⟨C, hC0, fun n N h => ?_⟩
  set 𝒮 : Set (⊤ : SimpleGraph (Fin n)).Subgraph :=
    {S | S.verts.ncard = k ∧ Nonempty (F ≃g S.coe)} with h𝒮
  have hreg : ∀ S ∈ 𝒮, S ∈ regularSubgraphs d k n := fun S hS =>
    mem_regularSubgraphs_of_iso hF hd hS.2 hS.1
  have hE : ∀ S ∈ 𝒮, S.edgeSet.ncard = l := by
    rintro S ⟨-, ⟨φ⟩⟩
    rw [← ncard_edgeSet_coe, ← ncard_edgeSet_eq_of_iso φ, hl]
  have hsub : disjointTuples r 𝒮 ⊆ injectiveTuples r 𝒮 := by
    intro S hS
    obtain ⟨h1, h2⟩ := mem_disjointTuples.1 hS
    refine mem_injectiveTuples.2 ⟨h1, fun i j hij => ?_⟩
    by_contra hne
    obtain ⟨⟨v, hv⟩⟩ := (hreg _ (h1 i)).1.nonempty
    exact Set.disjoint_left.1 (h2 hne) hv (hij ▸ hv)
  have h1 := mean_descFactorial_ncard_subgraphs (N := N) 𝒮 r
  have h2 : ∀ S ∈ disjointTuples r 𝒮, edgeProb n N (unionEdges univ S).ncard =
      edgeProb n N (r * l) := by
    intro S hS
    obtain ⟨h1, h2⟩ := mem_disjointTuples.1 hS
    rw [ncard_unionEdges_of_disjoint h2, sum_congr rfl fun i _ => hE _ (h1 i)]
    simp
  have h3 : ∑ S ∈ disjointTuples r 𝒮, edgeProb n N (unionEdges univ S).ncard =
      ({H : SimpleGraph (Fin k) | Nonempty (F ≃g H)}.ncard / k.factorial : ℝ) ^ r *
        n.descFactorial (r * k) * edgeProb n N (r * l) := by
    rw [sum_congr rfl h2, sum_const, nsmul_eq_mul]
    congr 1
    exact card_disjointTuples (fun G => Nonempty (F ≃g G)) (fun φ ⟨ψ⟩ => ⟨ψ.trans φ⟩) r
  have h4 : mean n N (fun G => ((isoCount F G).descFactorial r : ℝ)) =
      ∑ S ∈ injectiveTuples r 𝒮, edgeProb n N (unionEdges univ S).ncard := h1
  rw [h4, ← h3, ← sum_sdiff hsub, add_sub_cancel_right, abs_of_nonneg (sum_nonneg fun S _ => by
    unfold edgeProb; split_ifs <;> positivity)]
  refine hC n N h _ fun S hS => ?_
  obtain ⟨h5, h6⟩ := mem_sdiff.1 hS
  obtain ⟨h7, h8⟩ := mem_injectiveTuples.1 h5
  refine ⟨fun i => hreg _ (h7 i), ?_⟩
  by_contra hno
  refine h6 (mem_disjointTuples.2 ⟨h7, fun i j hij => ?_⟩)
  by_contra hdis
  exact hno ⟨i, j, fun h => hij (h8 h), hdis⟩

/-- The rest in the factorial moments tends to `0` when `p = N / binom(n, 2)` tends to `0` and
`n² p^d` is bounded. -/
theorem tendsto_overlapping {N : ℕ → ℕ} (hp : Tendsto (fun n => (N n : ℝ) / n.choose 2) atTop (𝓝 0))
    {d : ℕ} {B : ℝ} (hB : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * ((N n : ℝ) / n.choose 2) ^ d ≤ B)
    (C : ℝ) (R : ℕ) :
    Tendsto (fun n : ℕ => C * √((N n : ℝ) / n.choose 2) *
      ∑ v ∈ range R, (n * √((N n : ℝ) / n.choose 2) ^ d) ^ v) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => C * √((N n : ℝ) / n.choose 2)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hp
    rw [Real.sqrt_zero] at this
    simpa using this.const_mul C
  refine h1.zero_mul_isBoundedUnder_le ?_
  refine isBoundedUnder_of_eventually_le (a := ∑ v ∈ range R, √B ^ v) ?_
  filter_upwards [hB] with n hn
  have h2 : (0 : ℝ) ≤ (N n : ℝ) / n.choose 2 := by positivity
  have h3 : (n : ℝ) * √((N n : ℝ) / n.choose 2) ^ d ≤ √B := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [mul_pow, ← pow_mul, mul_comm d 2, pow_mul, Real.sq_sqrt h2]
    exact hn
  rw [Function.comp_apply, Real.norm_of_nonneg (sum_nonneg fun v _ => by positivity)]
  exact sum_le_sum fun v _ => pow_le_pow_left₀ (by positivity) h3 v

/-- The number of the subgraphs of `Γ_{n,N}` isomorphic with a connected graph `F` in which all
points have the degree `d` has a Poisson distribution in the limit, when its mean value has a limit.
The number of edges is such that `N / binom(n, 2)` tends to `0`, and that `n² (N / binom(n, 2))^d`
is bounded. -/
theorem tendsto_prob_isoCount {F : SimpleGraph (Fin k)} (hF : F.Connected) {d l : ℕ}
    (hd : ∀ v, (F.neighborSet v).ncard = d) (hl : F.edgeSet.ncard = l) {N : ℕ → ℕ}
    (hN : Admissible N) (hinf : Tendsto N atTop atTop)
    (hp : Tendsto (fun n => (N n : ℝ) / n.choose 2) atTop (𝓝 0)) {B : ℝ}
    (hB : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 2 * ((N n : ℝ) / n.choose 2) ^ d ≤ B) {L : ℝ}
    (hL : Tendsto (fun n : ℕ => (n : ℝ) ^ k * (2 * N n / (n : ℝ) ^ 2) ^ l) atTop (𝓝 L)) {a : ℝ}
    (ha : a = {H : SimpleGraph (Fin k) | Nonempty (F ≃g H)}.ncard / k.factorial * L) (j : ℕ) :
    Tendsto (fun n => prob n (N n) fun G => isoCount F G = j) atTop
      (𝓝 (a ^ j * Real.exp (-a) / j.factorial)) := by
  refine tendsto_prob_poisson hN (fun n G => isoCount F G) (fun r _ => ?_) j
  obtain ⟨C, -, hC⟩ := abs_mean_descFactorial_isoCount_sub_le hF hd hl r
  set T : ℝ := {H : SimpleGraph (Fin k) | Nonempty (F ≃g H)}.ncard / k.factorial with hT
  -- the families without common points
  have h1 : Tendsto (fun n : ℕ => T ^ r * n.descFactorial (r * k) * edgeProb n (N n) (r * l)) atTop
      (𝓝 (a ^ r)) := by
    have h2 := (isEquivalent_descFactorial (r * k)).mul (edgeProb_isEquivalent hN hinf (r * l))
    have h3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (r * k) * (2 * N n / (n : ℝ) ^ 2) ^ (r * l)) atTop
        (𝓝 (L ^ r)) := by
      refine (hL.pow r).congr fun n => ?_
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k, mul_comm l]
    have h4 := (h2.symm.tendsto_nhds h3).const_mul (T ^ r)
    rw [← mul_pow, ← ha] at h4
    refine h4.congr fun n => ?_
    simp only [Pi.mul_apply]
    ring
  have h2 : Tendsto (fun n => mean n (N n) fun G => ((isoCount F G).descFactorial r : ℝ)) atTop
      (𝓝 (a ^ r)) := by
    have h3 : Tendsto (fun n => mean n (N n) (fun G => ((isoCount F G).descFactorial r : ℝ)) -
        T ^ r * n.descFactorial (r * k) * edgeProb n (N n) (r * l)) atTop (𝓝 0) :=
      squeeze_zero_norm' (hN.mono fun n hn => hC n (N n) hn) (tendsto_overlapping hp hB C _)
    simpa using h3.add h1
  refine (h2.div_const (r.factorial : ℝ)).congr fun n => ?_
  rw [div_eq_inv_mul, ← mean_const_mul]
  refine mean_congr fun G _ => ?_
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  have : (r.factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

end Erdos1960
