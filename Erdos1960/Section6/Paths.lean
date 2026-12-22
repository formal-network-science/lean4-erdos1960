module

public import Erdos1960.Model.Prob
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Nat.Choose.Cast

/-! # Section 6: the size of a component, by the paths

The number of points of the component of `v` is at most the number of the paths that start at `v`.
A path of length `ℓ` is contained in `Γ_{n,N}` with probability at most `(N / binom(n, 2))^ℓ`, and
at most `(n - 1)^ℓ` paths of the complete graph start at `v`: for `N < n/2` the mean number of the
points of the component is at most `∑ (2N/n)^ℓ ≤ n / (n - 2N)`. -/

@[expose] public section

namespace Erdos1960

open Finset

variable {n N : ℕ}

/-- A sum of powers of a number below `1` is at most the sum of the geometric series. -/
theorem geom_sum_le_one_div_one_sub {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (m : ℕ) :
    ∑ i ∈ range m, r ^ i ≤ 1 / (1 - r) := by
  rw [le_div_iff₀ (sub_pos.2 h1), geom_sum_mul_neg]
  linarith [pow_nonneg h0 m]

/-- The sequences of `ℓ` points that can follow `v` on a path. -/
private noncomputable def pathsFrom (v : Fin n) (l : ℕ) : Finset (Fin l → Fin n) :=
  (Set.toFinite {f | Function.Injective (Fin.cons v f : Fin (l + 1) → Fin n)}).toFinset

private theorem mem_pathsFrom {v : Fin n} {l : ℕ} {f : Fin l → Fin n} :
    f ∈ pathsFrom v l ↔ Function.Injective (Fin.cons v f : Fin (l + 1) → Fin n) := by
  simp [pathsFrom]

private theorem card_pathsFrom_le (v : Fin n) (l : ℕ) : #(pathsFrom v l) ≤ (n - 1) ^ l := by
  have h1 : pathsFrom v l ⊆ Fintype.piFinset fun _ => univ.erase v := by
    intro f hf
    rw [mem_pathsFrom] at hf
    refine Fintype.mem_piFinset.2 fun i => mem_erase.2 ⟨fun h => ?_, mem_univ _⟩
    have := hf (a₁ := i.succ) (a₂ := 0) (by simpa using h)
    exact Fin.succ_ne_zero i this
  refine (card_le_card h1).trans (le_of_eq ?_)
  rw [Fintype.card_piFinset_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

/-- The path `v, f 1, …, f l` is contained in `G`. -/
private def IsPathIn (v : Fin n) {l : ℕ} (f : Fin l → Fin n) (G : SimpleGraph (Fin n)) : Prop :=
  ∀ i : Fin l, G.Adj ((Fin.cons v f : Fin (l + 1) → Fin n) i.castSucc)
    ((Fin.cons v f : Fin (l + 1) → Fin n) i.succ)

private theorem prob_isPathIn_le (h : N ≤ n.choose 2) {v : Fin n} {l : ℕ} {f : Fin l → Fin n}
    (hf : f ∈ pathsFrom v l) : prob n N (IsPathIn v f) ≤ ((N : ℝ) / n.choose 2) ^ l := by
  classical
  rw [mem_pathsFrom] at hf
  let a : Fin (l + 1) → Fin n := Fin.cons v f
  let e : Fin l → Sym2 (Fin n) := fun i => s(a i.castSucc, a i.succ)
  have he : Function.Injective e := by
    intro i j hij
    rcases Sym2.eq_iff.1 hij with ⟨h1, -⟩ | ⟨h1, h2⟩
    · exact Fin.castSucc_injective _ (hf h1)
    · have h3 := congrArg Fin.val (hf h1)
      have h4 := congrArg Fin.val (hf h2)
      simp only [Fin.val_castSucc, Fin.val_succ] at h3 h4
      omega
  have h1 : univ.image e ⊆ pairs n := by
    intro x hx
    obtain ⟨i, -, rfl⟩ := mem_image.1 hx
    rw [mem_pairs, Sym2.mk_isDiag_iff]
    exact fun h => (Fin.castSucc_lt_succ (i := i)).ne (hf h)
  have h2 := prob_subset_le (N := N) h1 h
  rw [card_image_of_injective _ he, card_univ, Fintype.card_fin] at h2
  refine (prob_mono fun G _ hG => ?_).trans h2
  intro x hx
  rw [coe_image, coe_univ, Set.image_univ] at hx
  obtain ⟨i, rfl⟩ := hx
  exact hG i

open Classical in
/-- The number of points of a component is at most the number of the paths that start at one of its
points. -/
private theorem ncard_supp_le (G : SimpleGraph (Fin n)) (v : Fin n) :
    (G.connectedComponentMk v).supp.ncard ≤
      ∑ l ∈ range n, #{f ∈ pathsFrom v l | IsPathIn v f G} := by
  rw [← card_sigma, Set.ncard_eq_toFinset_card']
  refine (card_le_card (t := ((range n).sigma fun l => {f ∈ pathsFrom v l | IsPathIn v f G}).image
    fun p => (Fin.cons v p.2 : Fin (p.1 + 1) → Fin n) (Fin.last p.1)) ?_).trans card_image_le
  intro w hw
  rw [Set.mem_toFinset, SimpleGraph.ConnectedComponent.mem_supp_iff,
    SimpleGraph.ConnectedComponent.eq] at hw
  obtain ⟨p, hp⟩ := hw.symm.exists_isPath
  have ha : ∀ i : Fin (p.length + 1),
      (Fin.cons v (fun i : Fin p.length => p.getVert (i + 1)) : Fin (p.length + 1) → Fin n) i =
        p.getVert i := by
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp
    · simp
  refine mem_image.2 ⟨⟨p.length, fun i => p.getVert (i + 1)⟩, mem_sigma.2 ⟨?_, mem_filter.2
    ⟨mem_pathsFrom.2 ?_, ?_⟩⟩, ?_⟩
  · have := hp.length_lt
    rw [Fintype.card_fin] at this
    exact mem_range.2 this
  · intro i j hij
    rw [ha, ha] at hij
    exact Fin.ext (hp.getVert_injOn (Nat.lt_succ_iff.1 i.2) (Nat.lt_succ_iff.1 j.2) hij)
  · intro i
    rw [ha, ha]
    exact p.adj_getVert_succ i.2
  · change (Fin.cons v (fun i : Fin p.length => p.getVert (i + 1)) :
      Fin (p.length + 1) → Fin n) (Fin.last p.length) = w
    rw [ha, Fin.val_last, SimpleGraph.Walk.getVert_length]

/-- For `N < n/2` the mean value of the sum of the squares of the sizes of the components,
`∑_v |C(v)|`, is at most `n² / (n - 2N)`. -/
theorem mean_sum_componentSize_le_div (h : N ≤ n.choose 2) (h2 : 2 * N < n) :
    mean n N (fun G => ∑ v, ((G.connectedComponentMk v).supp.ncard : ℝ)) ≤
      (n : ℝ) ^ 2 / (n - 2 * N) := by
  classical
  have hn : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h3 : (2 * N : ℝ) < n := by exact_mod_cast h2
  have hr : ((n - 1 : ℕ) : ℝ) * ((N : ℝ) / n.choose 2) = 2 * N / n := by
    rcases Nat.lt_or_ge n 2 with h4 | h4
    · have : N = 0 := by omega
      simp [this]
    · have h5 : (1 : ℝ) < n := by exact_mod_cast h4
      rw [Nat.cast_choose_two, Nat.cast_sub (by omega), Nat.cast_one]
      have : (n : ℝ) - 1 ≠ 0 := by linarith
      field_simp
  have h4 : ∀ v : Fin n, mean n N (fun G => ((G.connectedComponentMk v).supp.ncard : ℝ)) ≤
      n / (n - 2 * N) := by
    intro v
    calc mean n N (fun G => ((G.connectedComponentMk v).supp.ncard : ℝ))
        ≤ mean n N (fun G => ∑ l ∈ range n, (#{f ∈ pathsFrom v l | IsPathIn v f G} : ℝ)) :=
          mean_mono fun G _ => by exact_mod_cast ncard_supp_le G v
      _ = ∑ l ∈ range n, ∑ f ∈ pathsFrom v l, prob n N (IsPathIn v f) := by
          rw [mean_sum]
          exact sum_congr rfl fun l _ => mean_card _ _
      _ ≤ ∑ l ∈ range n, (2 * N / n : ℝ) ^ l := by
          refine sum_le_sum fun l _ => ?_
          refine (sum_le_card_nsmul _ _ _ fun f hf => prob_isPathIn_le h hf).trans ?_
          rw [nsmul_eq_mul, ← hr, mul_pow]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast card_pathsFrom_le v l
      _ ≤ 1 / (1 - 2 * N / n) :=
          geom_sum_le_one_div_one_sub (by positivity) ((div_lt_one hn).2 h3) _
      _ = n / (n - 2 * N) := by
          rw [one_sub_div hn.ne', one_div_div]
  rw [mean_sum]
  refine (sum_le_card_nsmul _ _ _ fun v _ => h4 v).trans (le_of_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Erdos1960
