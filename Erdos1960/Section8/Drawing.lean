module

public import Erdos1960.Basic.OnePage
public import Erdos1960.Defs

/-! # Section 8: drawings on one side of a line

If the points of a graph are put on a line in such an order that no two edges interleave, the graph
is planar: the edge between the points `x < y` of the line is drawn as the arc of the parabola
`Y = (X - x)(y - X)` above the line. -/

@[expose] public section

namespace Erdos1960

open unitInterval

variable {V : Type*}

/-- The arc of the parabola `Y = (X - x)(y - X)` between the points `x` and `y` of the line. -/
noncomputable def parabola (x y : ℝ) : C(I, ℂ) where
  toFun t := ⟨x + t * (y - x), t * (1 - t) * (y - x) ^ 2⟩
  continuous_toFun := by
    have : (fun t : I => (⟨x + t * (y - x), t * (1 - t) * (y - x) ^ 2⟩ : ℂ)) = fun t : I =>
        Complex.equivRealProdCLM.symm (x + t * (y - x), t * (1 - t) * (y - x) ^ 2) := rfl
    rw [this]
    fun_prop

theorem parabola_re (x y : ℝ) (t : I) : (parabola x y t).re = x + t * (y - x) := rfl

theorem parabola_im (x y : ℝ) (t : I) :
    (parabola x y t).im = ((parabola x y t).re - x) * (y - (parabola x y t).re) := by
  change (t : ℝ) * (1 - t) * (y - x) ^ 2 = (x + t * (y - x) - x) * (y - (x + t * (y - x)))
  ring

/-- The arc meets the line only in its end points. -/
theorem eq_zero_or_one_of_parabola_im {x y : ℝ} (h : x < y) {t : I}
    (ht : (parabola x y t).im = 0) : t = 0 ∨ t = 1 := by
  have h1 : (t : ℝ) * (1 - t) * (y - x) ^ 2 = 0 := ht
  have h2 : (y - x) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_pos.2 h).ne'
  rcases mul_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2) with h3 | h3
  · exact Or.inl (Subtype.ext h3)
  · exact Or.inr (Subtype.ext (sub_eq_zero.1 h3).symm)

/-- The arc of the parabola is simple. -/
theorem parabola_injective {x y : ℝ} (h : x < y) : Function.Injective (parabola x y) := by
  intro s t hst
  have h1 : x + s * (y - x) = x + t * (y - x) := congrArg Complex.re hst
  exact Subtype.ext (mul_right_cancel₀ (sub_pos.2 h).ne' (add_left_cancel h1))

/-- Two arcs over different intervals that do not interleave meet only on the line. -/
theorem parabola_im_eq_zero {x y x' y' : ℝ} (h : x < y) (h' : x' < y') (hne : ¬ (x = x' ∧ y = y'))
    (h1 : ¬ (x < x' ∧ x' < y ∧ y < y')) (h2 : ¬ (x' < x ∧ x < y' ∧ y' < y)) {s t : I}
    (hst : parabola x y s = parabola x' y' t) : (parabola x y s).im = 0 := by
  by_contra h0
  have hs := parabola_im x y s
  have ht := parabola_im x' y' t
  rw [← hst] at ht
  have hs0 := s.2.1
  have hs1 := s.2.2
  have ht0 := t.2.1
  have ht1 := t.2.2
  have e1 : (parabola x y s).re = x + s * (y - x) := rfl
  have e2 : (parabola x y s).re = x' + t * (y' - x') := by rw [hst]; rfl
  set X := (parabola x y s).re
  set Y := (parabola x y s).im
  have a1 : x ≤ X := by nlinarith
  have a2 : X ≤ y := by nlinarith
  have a3 : x' ≤ X := by nlinarith
  have a4 : X ≤ y' := by nlinarith
  have b1 : x ≠ X := fun h => h0 (by rw [hs, h]; ring)
  have b2 : X ≠ y := fun h => h0 (by rw [hs, h]; ring)
  have b3 : x' ≠ X := fun h => h0 (by rw [ht, h]; ring)
  have b4 : X ≠ y' := fun h => h0 (by rw [ht, h]; ring)
  have c1 := lt_of_le_of_ne a1 b1
  have c2 := lt_of_le_of_ne a2 b2
  have c3 := lt_of_le_of_ne a3 b3
  have c4 := lt_of_le_of_ne a4 b4
  have heq : (X - x) * (y - X) = (X - x') * (y' - X) := hs.symm.trans ht
  rcases lt_trichotomy x x' with hx | rfl | hx
  · have hy : y' ≤ y := not_lt.1 fun hy => h1 ⟨hx, c3.trans c2, hy⟩
    nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 c2),
      mul_nonneg (sub_pos.2 c3).le (sub_nonneg.2 hy)]
  · exact hne ⟨rfl, by have := mul_left_cancel₀ (sub_pos.2 c1).ne' heq; linarith⟩
  · have hy : y ≤ y' := not_lt.1 fun hy => h2 ⟨hx, c1.trans c4, hy⟩
    nlinarith [mul_pos (sub_pos.2 hx) (sub_pos.2 c4),
      mul_nonneg (sub_pos.2 c1).le (sub_nonneg.2 hy)]

/-- A graph whose points can be numbered so that no two edges interleave is planar. -/
theorem isPlanar_of_not_interleave {G : SimpleGraph V} {q : V → ℤ} (hq : Function.Injective q)
    (h : ∀ a b c d, G.Adj a b → G.Adj c d → ¬ SimpleGraph.Interleave q a b c d) : IsPlanar G := by
  have hends : ∀ e : G.edgeSet, ∃ u v, (e : Sym2 V) = s(u, v) ∧ q u < q v := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    rcases lt_or_gt_of_ne (hq.ne he.ne) with huv | huv
    exacts [⟨u, v, rfl, huv⟩, ⟨v, u, Sym2.eq_swap, huv⟩]
  choose u v he huv using hends
  have huv' : ∀ e, (q (u e) : ℝ) < q (v e) := fun e => by exact_mod_cast huv e
  have hadj : ∀ e, G.Adj (u e) (v e) := fun e => by
    have := e.2
    rwa [he e] at this
  have hcross : ∀ e f, e ≠ f → ∀ s t, parabola (q (u e)) (q (v e)) s =
      parabola (q (u f)) (q (v f)) t → s = 0 ∨ s = 1 := by
    intro e f hef s t hst
    refine eq_zero_or_one_of_parabola_im (huv' e) (parabola_im_eq_zero (huv' e) (huv' f) ?_ ?_ ?_
      hst)
    · rintro ⟨h1, h2⟩
      refine hef (Subtype.ext ?_)
      rw [he e, he f, hq (Int.cast_injective h1), hq (Int.cast_injective h2)]
    · rintro ⟨h1, h2, h3⟩
      exact h _ _ _ _ (hadj e) (hadj f) ⟨by exact_mod_cast h1, by exact_mod_cast h2,
        by exact_mod_cast h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact h _ _ _ _ (hadj f) (hadj e) ⟨by exact_mod_cast h1, by exact_mod_cast h2,
        by exact_mod_cast h3⟩
  refine ⟨fun w => ((q w : ℝ) : ℂ), fun e => parabola (q (u e)) (q (v e)), ?_,
    fun e => parabola_injective (huv' e), fun e => ?_, fun e t w hw => ?_,
    fun e f hef s t hst => ?_⟩
  · intro a b hab
    exact hq (Int.cast_injective (Complex.ofReal_injective hab))
  · have h0 : parabola (q (u e)) (q (v e)) 0 = ((q (u e) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [parabola_re]
      · simp [parabola_im, parabola_re]
    have h1 : parabola (q (u e)) (q (v e)) 1 = ((q (v e) : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [parabola_re]
      · simp [parabola_im, parabola_re]
    rw [h0, h1, he e, Sym2.map_mk]
  · exact eq_zero_or_one_of_parabola_im (huv' e) (by rw [hw, Complex.ofReal_im])
  · exact ⟨hcross e f hef s t hst, hcross f e hef.symm t s hst.symm⟩

end Erdos1960
