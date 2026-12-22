module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Positivity

/-! # Section 8: the sizes of the parts of a cycle with crossing diagonals

The middle components have about `n^{2/5}` points, a stage has about `n^{49/50}` new edges, and the
other sizes are chosen so that a stage has on the average about `4 log n` edges between two parts
which it has to join. With `u = n^{1/150}` all sizes are powers of `u`, up to powers of `log n`. -/

@[expose] public section

namespace Erdos1960

open Filter Topology

/-- The number `b` of points in a component of middle size, about `n^{2/5}`. -/
noncomputable def sizeB (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (2 / 5 : ℝ)⌉₊

/-- The number `s` of the new edges of a stage, about `n^{49/50}`. -/
noncomputable def sizeS (n : ℕ) : ℕ := ⌊(n : ℝ) ^ (49 / 50 : ℝ)⌋₊

/-- The number `q` of points in a large component, about `2 n² log n / (s b)`. -/
noncomputable def sizeQ (n : ℕ) : ℕ :=
  ⌈2 * (n : ℝ) ^ 2 * Real.log n / (sizeS n * sizeB n)⌉₊

/-- The number `m` of components of middle size for one link, about `(A / 8d) n / b^{3/2}`. -/
noncomputable def sizeM (A : ℝ) (d n : ℕ) : ℕ :=
  ⌊A * (n / (sizeB n : ℝ) ^ (3 / 2 : ℝ)) / (8 * d)⌋₊

/-- The number `g` of edges for one link, about `2 n² log n / (s m b)`. -/
noncomputable def sizeG (A : ℝ) (d n : ℕ) : ℕ :=
  ⌈2 * (n : ℝ) ^ 2 * Real.log n / (sizeS n * (sizeM A d n * sizeB n))⌉₊

/-- The bound `l` of the distances, about `2 n^{1/3} log n`. -/
noncomputable def sizeL (n : ℕ) : ℕ := ⌈2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n⌉₊

/-- The powers of `u = n^{1/150}`, which is larger than any constant and any power of `log n`. -/
theorem eventually_base (K : ℕ) (M : ℝ) : ∀ᶠ n : ℕ in atTop, ∃ u : ℝ, u = (n : ℝ) ^ (1 / 150 : ℝ) ∧
    M ≤ u ∧ 1 ≤ u ∧ 1 ≤ Real.log n ∧ Real.log n ^ K ≤ u ∧ Real.log n ≤ u ∧ (n : ℝ) = u ^ 150 ∧
      (n : ℝ) ^ (2 / 5 : ℝ) = u ^ 60 ∧ (n : ℝ) ^ (49 / 50 : ℝ) = u ^ 147 ∧
        (n : ℝ) ^ (2 / 3 : ℝ) = u ^ 100 ∧ (n : ℝ) ^ (1 / 3 : ℝ) = u ^ 50 := by
  have hcast := tendsto_natCast_atTop_atTop (R := ℝ)
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 / 150 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hcast
  have h2 : ∀ K : ℕ, ∀ᶠ n : ℕ in atTop, Real.log n ^ K ≤ (n : ℝ) ^ (1 / 150 : ℝ) := by
    intro K
    have h := (isLittleO_log_rpow_rpow_atTop (K : ℝ) (by norm_num : (0 : ℝ) < 1 / 150)).bound
      one_pos
    filter_upwards [hcast.eventually h, eventually_ge_atTop 1] with n hn hn1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    rw [one_mul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (1 / 150 : ℝ)),
      Real.rpow_natCast] at hn
    exact (le_abs_self _).trans hn
  filter_upwards [h1.eventually_ge_atTop M, h1.eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1, h2 K, h2 1] with n h3 h4 h5 h6 h7
  have hpow : ∀ (k : ℕ) (r : ℝ), (k : ℝ) / 150 = r →
      (n : ℝ) ^ r = ((n : ℝ) ^ (1 / 150 : ℝ)) ^ k := by
    intro k r hr
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n), ← hr]
    congr 1; ring
  refine ⟨_, rfl, h3, h4, h5, h6, by simpa using h7, ?_, hpow 60 _ (by norm_num),
    hpow 147 _ (by norm_num), hpow 100 _ (by norm_num), hpow 50 _ (by norm_num)⟩
  rw [← hpow 150 1 (by norm_num), Real.rpow_one]

/-- A number between `x` and `x + 1`, times `y`, for `x y = 2 z` and `y ≤ z`. -/
private theorem ceil_mul_bounds {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) :
    2 * z ≤ y * ⌈2 * z / y⌉₊ ∧ y * ⌈2 * z / y⌉₊ ≤ 3 * z := by
  have hz : 0 < z := hy.trans_le hyz
  have h1 := Nat.le_ceil (2 * z / y)
  have h2 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * z / y)).le
  constructor
  · rw [div_le_iff₀ hy] at h1
    linarith
  · calc y * ⌈2 * z / y⌉₊ ≤ y * (2 * z / y + 1) := by gcongr
      _ = 2 * z + y := by field_simp
      _ ≤ 3 * z := by linarith

/-- The bounds of the sizes `b`, `s`, `q` and `l`. -/
theorem eventually_sizes (K : ℕ) (M : ℝ) : ∀ᶠ n : ℕ in atTop, ∃ u : ℝ,
    u = (n : ℝ) ^ (1 / 150 : ℝ) ∧
    (M ≤ u ∧ 1 ≤ u ∧ 1 ≤ Real.log n ∧ Real.log n ^ K ≤ u ∧ Real.log n ≤ u ∧ (n : ℝ) = u ^ 150 ∧
      (n : ℝ) ^ (2 / 3 : ℝ) = u ^ 100) ∧
    (u ^ 60 ≤ sizeB n ∧ (sizeB n : ℝ) ≤ 2 * u ^ 60) ∧
    (u ^ 147 / 2 ≤ sizeS n ∧ (sizeS n : ℝ) ≤ u ^ 147) ∧
    (2 * ((n : ℝ) ^ 2 * Real.log n) ≤ sizeS n * sizeB n * sizeQ n ∧
      (sizeS n * sizeB n * sizeQ n : ℝ) ≤ 3 * ((n : ℝ) ^ 2 * Real.log n)) ∧
    (1 ≤ sizeQ n ∧ (sizeQ n : ℝ) ≤ 6 * u ^ 94) ∧
    (2 * u ^ 50 * Real.log n ≤ sizeL n ∧ (sizeL n + 1 : ℝ) ≤ 4 * u ^ 50 * Real.log n) := by
  filter_upwards [eventually_base K (max M 2)] with n hn
  obtain ⟨u, hun, hM, hu, hl, hlK, hlu, h150, h60, h147, h100, h50⟩ := hn
  have hu2 : 2 ≤ u := (le_max_right _ _).trans hM
  have hu0 : 0 < u := by linarith
  have hp : ∀ k, 1 ≤ u ^ k := fun k => one_le_pow₀ hu
  have hl0 : 0 < Real.log n := by linarith
  have hB1 : u ^ 60 ≤ sizeB n := by rw [← h60]; exact Nat.le_ceil _
  have hB2 : (sizeB n : ℝ) ≤ 2 * u ^ 60 := by
    have := (Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ (2 / 5 : ℝ))).le
    rw [h60] at this
    have h : (sizeB n : ℝ) ≤ u ^ 60 + 1 := by rw [sizeB, h60]; exact this
    linarith [hp 60]
  have hS2 : (sizeS n : ℝ) ≤ u ^ 147 := by
    rw [← h147]; exact Nat.floor_le (by positivity)
  have hS1 : u ^ 147 / 2 ≤ sizeS n := by
    have h := Nat.lt_floor_add_one ((n : ℝ) ^ (49 / 50 : ℝ))
    rw [h147] at h
    have h' : u ^ 147 < sizeS n + 1 := by rw [sizeS, h147]; exact h
    have h2 : 2 ≤ u ^ 147 := hu2.trans (le_self_pow₀ hu (by norm_num))
    linarith
  have hB0 : (0 : ℝ) < sizeB n := lt_of_lt_of_le (by positivity) hB1
  have hS0 : (0 : ℝ) < sizeS n := lt_of_lt_of_le (by positivity) hS1
  have hz : (sizeS n * sizeB n : ℝ) ≤ (n : ℝ) ^ 2 * Real.log n := by
    calc (sizeS n * sizeB n : ℝ) ≤ u ^ 147 * (2 * u ^ 60) := by gcongr
      _ = 2 * u ^ 207 := by ring
      _ ≤ u * u ^ 207 := by gcongr
      _ = u ^ 208 := by ring
      _ ≤ u ^ 300 := pow_le_pow_right₀ hu (by norm_num)
      _ = (n : ℝ) ^ 2 * 1 := by rw [h150]; ring
      _ ≤ (n : ℝ) ^ 2 * Real.log n := by gcongr
  have hq := ceil_mul_bounds (by positivity : (0 : ℝ) < sizeS n * sizeB n) hz
  rw [← mul_assoc 2] at hq
  have hq' : 2 * ((n : ℝ) ^ 2 * Real.log n) ≤ sizeS n * sizeB n * sizeQ n ∧
      (sizeS n * sizeB n * sizeQ n : ℝ) ≤ 3 * ((n : ℝ) ^ 2 * Real.log n) := by
    rw [sizeQ]; exact ⟨by linarith [hq.1], hq.2⟩
  have hn0 : (0 : ℝ) < n := by rw [h150]; positivity
  refine ⟨u, hun, ⟨(le_max_left _ _).trans hM, hu, hl, hlK, hlu, h150, h100⟩, ⟨hB1, hB2⟩,
    ⟨hS1, hS2⟩, hq', ⟨?_, ?_⟩, ?_, ?_⟩
  · exact Nat.one_le_ceil_iff.2 (by positivity)
  · have h1 : u ^ 207 / 2 * sizeQ n ≤ 3 * u ^ 301 := by
      calc u ^ 207 / 2 * sizeQ n = u ^ 147 / 2 * u ^ 60 * sizeQ n := by ring
        _ ≤ (sizeS n * sizeB n * sizeQ n : ℝ) := by gcongr
        _ ≤ 3 * ((n : ℝ) ^ 2 * Real.log n) := hq'.2
        _ ≤ 3 * ((n : ℝ) ^ 2 * u) := by gcongr
        _ = 3 * u ^ 301 := by rw [h150]; ring
    have h2 : 0 < u ^ 207 / 2 := by positivity
    refine le_of_mul_le_mul_left (h1.trans (le_of_eq ?_)) h2
    ring
  · rw [sizeL, h50]; exact Nat.le_ceil _
  · have h := (Nat.ceil_lt_add_one (by positivity :
      (0 : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 3 : ℝ) * Real.log n)).le
    rw [h50] at h
    have h1 : (sizeL n : ℝ) ≤ 2 * u ^ 50 * Real.log n + 1 := by rw [sizeL, h50]; exact h
    have h2 : 1 ≤ u ^ 50 * Real.log n := one_le_mul_of_one_le_of_one_le (hp 50) hl
    linarith

/-- The bounds of the sizes `m` and `g`. -/
theorem eventually_sizes' {A A' : ℝ} (hA : 0 < A) (hA' : 0 < A') {d : ℕ} (hd : 1 ≤ d) :
    ∀ᶠ n : ℕ in atTop,
      (1 ≤ sizeG A d n ∧ (d * sizeG A d n ^ 4 : ℝ) ≤ n) ∧
      (2 * ((n : ℝ) ^ 2 * Real.log n) ≤ sizeS n * (sizeG A d n * (sizeM A d n * sizeB n)) ∧
        (sizeS n * (sizeG A d n * (sizeM A d n * sizeB n)) : ℝ) ≤
          3 * ((n : ℝ) ^ 2 * Real.log n)) ∧
      (4 * d * sizeM A d n + 2 * d : ℝ) ≤ A * (n / (sizeB n : ℝ) ^ (3 / 2 : ℝ)) ∧
      (d * sizeG A d n ^ 4 + (4 * d * sizeM A d n + 2 * d) : ℝ) ≤ A' * n := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  set c : ℝ := A / (48 * d) with hc
  have hc0 : 0 < c := by positivity
  filter_upwards [eventually_sizes 1 (max (max (1 / c) (A / d)) (max (6 / c) (max d
    ((1 + A + 2 * d) / A')))), eventually_ge_atTop 1] with n hsizes hn
  obtain ⟨u, -, ⟨hM, hu, hl, -, hlu, h150, -⟩, ⟨hB1, hB2⟩, ⟨hS1, hS2⟩, -, -, -⟩ := hsizes
  have hM1 : 1 / c ≤ u := ((le_max_left _ _).trans (le_max_left _ _)).trans hM
  have hM2 : A / d ≤ u := ((le_max_right _ _).trans (le_max_left _ _)).trans hM
  have hM3 : 6 / c ≤ u := ((le_max_left _ _).trans (le_max_right _ _)).trans hM
  have hM4 : (d : ℝ) ≤ u :=
    (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have hM5 : (1 + A + 2 * d) / A' ≤ u :=
    (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hM
  have hu0 : 0 < u := by linarith
  have hp : ∀ k, 1 ≤ u ^ k := fun k => one_le_pow₀ hu
  have hl0 : 0 < Real.log n := by linarith
  have hB0 : (0 : ℝ) < sizeB n := lt_of_lt_of_le (by positivity) hB1
  have hS0 : (0 : ℝ) < sizeS n := lt_of_lt_of_le (by positivity) hS1
  -- `u^90 ≤ b^{3/2} ≤ 3 u^90`
  have hrp : (u ^ 60) ^ (3 / 2 : ℝ) = u ^ 90 := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hu0.le]; norm_num
  have hb1 : u ^ 90 ≤ (sizeB n : ℝ) ^ (3 / 2 : ℝ) := by
    rw [← hrp]; exact Real.rpow_le_rpow (by positivity) hB1 (by norm_num)
  have hb2 : (sizeB n : ℝ) ^ (3 / 2 : ℝ) ≤ 3 * u ^ 90 := by
    refine (Real.rpow_le_rpow hB0.le hB2 (by norm_num)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), hrp]
    gcongr
    have h1 : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    nlinarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (3 / 2)]
  set y : ℝ := A * (n / (sizeB n : ℝ) ^ (3 / 2 : ℝ)) / (8 * d) with hy
  have hy1 : 2 * c * u ^ 60 ≤ y := by
    calc 2 * c * u ^ 60 = A * (u ^ 150 / (3 * u ^ 90)) / (8 * d) := by rw [hc]; field_simp; ring
      _ ≤ y := by rw [hy, h150]; gcongr
  have hy2 : y ≤ u ^ 61 / 8 := by
    calc y ≤ A * (u ^ 150 / u ^ 90) / (8 * d) := by rw [hy, h150]; gcongr
      _ = A / d * u ^ 60 / 8 := by field_simp
      _ ≤ u * u ^ 60 / 8 := by gcongr
      _ = _ := by ring
  have hcu : 1 ≤ c * u ^ 60 := by
    calc 1 = c * (1 / c) := by field_simp
      _ ≤ c * u := by gcongr
      _ ≤ c * u ^ 60 := by gcongr; exact le_self_pow₀ hu (by norm_num)
  have hm2 : (sizeM A d n : ℝ) ≤ y := Nat.floor_le (by positivity)
  have hm1 : c * u ^ 60 ≤ sizeM A d n := by
    have h : y < sizeM A d n + 1 := Nat.lt_floor_add_one y
    linarith
  have hm0 : (0 : ℝ) < sizeM A d n := lt_of_lt_of_le (by positivity) hm1
  have hz : (sizeS n * (sizeM A d n * sizeB n) : ℝ) ≤ (n : ℝ) ^ 2 * Real.log n := by
    calc (sizeS n * (sizeM A d n * sizeB n) : ℝ)
        ≤ u ^ 147 * (u ^ 61 / 8 * (2 * u ^ 60)) := by gcongr; exact hm2.trans hy2
      _ = u ^ 268 / 4 := by ring
      _ ≤ u ^ 268 := by linarith [hp 268]
      _ ≤ u ^ 300 := pow_le_pow_right₀ hu (by norm_num)
      _ = (n : ℝ) ^ 2 * 1 := by rw [h150]; ring
      _ ≤ (n : ℝ) ^ 2 * Real.log n := by gcongr
  have hg := ceil_mul_bounds (by positivity : (0 : ℝ) < sizeS n * (sizeM A d n * sizeB n)) hz
  rw [← mul_assoc 2] at hg
  have hg' : 2 * ((n : ℝ) ^ 2 * Real.log n) ≤ sizeS n * (sizeG A d n * (sizeM A d n * sizeB n)) ∧
      (sizeS n * (sizeG A d n * (sizeM A d n * sizeB n)) : ℝ) ≤
        3 * ((n : ℝ) ^ 2 * Real.log n) := by
    have h : (sizeS n * (sizeG A d n * (sizeM A d n * sizeB n)) : ℝ) =
        sizeS n * (sizeM A d n * sizeB n) * sizeG A d n := by ring
    rw [h, sizeG]
    exact ⟨by linarith [hg.1], hg.2⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hg1 : 1 ≤ sizeG A d n := Nat.one_le_ceil_iff.2 (by positivity)
  -- `g ≤ u^35`
  have hg2 : (sizeG A d n : ℝ) ≤ u ^ 35 := by
    have h1 : c * u ^ 267 / 2 * sizeG A d n ≤ 3 * u ^ 301 := by
      calc c * u ^ 267 / 2 * sizeG A d n
          = u ^ 147 / 2 * (sizeG A d n * (c * u ^ 60 * u ^ 60)) := by ring
        _ ≤ (sizeS n * (sizeG A d n * (sizeM A d n * sizeB n)) : ℝ) := by gcongr
        _ ≤ 3 * ((n : ℝ) ^ 2 * Real.log n) := hg'.2
        _ ≤ 3 * ((n : ℝ) ^ 2 * u) := by gcongr
        _ = 3 * u ^ 301 := by rw [h150]; ring
    have h2 : 0 < c * u ^ 267 / 2 := by positivity
    refine le_of_mul_le_mul_left (h1.trans ?_) h2
    calc 3 * u ^ 301 = c / 2 * (6 / c) * u ^ 301 := by field_simp; ring
      _ ≤ c / 2 * u * u ^ 301 := by gcongr
      _ = c * u ^ 267 / 2 * u ^ 35 := by ring
  have hg4 : (d * sizeG A d n ^ 4 : ℝ) ≤ u ^ 141 := by
    calc (d * sizeG A d n ^ 4 : ℝ) ≤ u * (u ^ 35) ^ 4 := by gcongr
      _ = u ^ 141 := by ring
  have h8y : 8 * d * y = A * (n / (sizeB n : ℝ) ^ (3 / 2 : ℝ)) := by rw [hy]; field_simp
  refine ⟨⟨hg1, hg4.trans ?_⟩, hg', ?_, ?_⟩
  · rw [h150]; exact pow_le_pow_right₀ hu (by norm_num)
  · rw [← h8y]
    have h1 : 1 ≤ y := by nlinarith
    nlinarith
  · have h1 : (4 * d * sizeM A d n : ℝ) ≤ A * u ^ 141 := by
      calc (4 * d * sizeM A d n : ℝ) ≤ 4 * d * y := by gcongr
        _ ≤ 8 * d * y := by nlinarith [hm0.trans_le hm2]
        _ = A * (u ^ 150 / (sizeB n : ℝ) ^ (3 / 2 : ℝ)) := by rw [h8y, h150]
        _ ≤ A * (u ^ 150 / u ^ 90) := by gcongr
        _ = A * u ^ 60 := by field_simp
        _ ≤ A * u ^ 141 := by gcongr; norm_num
    calc (d * sizeG A d n ^ 4 + (4 * d * sizeM A d n + 2 * d) : ℝ)
        ≤ u ^ 141 + (A * u ^ 141 + 2 * d * u ^ 141) :=
          add_le_add hg4 (add_le_add h1 (le_mul_of_one_le_right (by positivity) (hp 141)))
      _ = A' * ((1 + A + 2 * d) / A') * u ^ 141 := by field_simp; ring
      _ ≤ A' * u * u ^ 141 := by gcongr
      _ = A' * u ^ 142 := by ring
      _ ≤ A' * u ^ 150 := by gcongr; norm_num
      _ = A' * n := by rw [h150]

end Erdos1960
