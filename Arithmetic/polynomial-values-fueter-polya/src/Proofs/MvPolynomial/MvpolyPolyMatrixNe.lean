import Proofs.MvPolynomial.MvpolyDetAlgHom3

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs3954
open MvPolynomial aux_sym_5167.AuxNs288.AuxNs4518 aux_sym_5167.AuxNs288.AuxNs3840 MvpolyDetNs2
open scoped Polynomial

namespace MvpolyPolyNs24

theorem eval_ne_of_poly_finset_lem (h_step_23429 : polyFinsetEvalDef_6) (T : ℕ → ℕ → ℤ × ℤ) (r₁ r₂ r₃ r₄ : ℚ)
    (hT : ∀ x y : ℕ, r₁ * ((T x y).1 : ℚ) + r₂ * ((T x y).2 : ℚ) = x ∧
      r₃ * ((T x y).1 : ℚ) + r₄ * ((T x y).2 : ℚ) = y)
    (L : Finset (ℚ[X] × ℚ[X])) : ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
      (l.1.eval r, l.2.eval r) ≠ (((T x y).1 : ℚ), ((T x y).2 : ℚ)) := by
  classical
  obtain ⟨x, y, hxy⟩ := h_step_23429 (L.image fun l =>
    (Polynomial.C r₁ * l.1 + Polynomial.C r₂ * l.2, Polynomial.C r₃ * l.1 + Polynomial.C r₄ * l.2))
  refine ⟨x, y, fun l hl r h => hxy _ (Finset.mem_image_of_mem _ hl) r ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  rw [h1, h2]
  exact Prod.ext (hT x y).1 (hT x y).2

theorem aux_mem_lem_1809 {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ auxDef_2651 α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

def aux_sym_7090 (p : AuxStruct203) (k x y : ℕ) : ℤ × ℤ := auxDef_712 p ((x : ℤ) + k * y, (y : ℤ))

theorem aux_mem_lem_864 {p : AuxStruct203} {k : ℕ} (hk : 1 ≤ (k : ℝ) * p.α) (x y : ℕ) :
    (((aux_sym_7090 p k x y).1 : ℚ), ((aux_sym_7090 p k x y).2 : ℚ)) ∈ p.set :=
  aux_mem_lem_644 (aux_mem_lem_1809 p.pos hk x y)

theorem aux_eq_lem_7877 (p : AuxStruct203) (k x y : ℕ) :
    ((p.a : ℚ) - k * p.c) * ((aux_sym_7090 p k x y).1 : ℚ) + ((p.b : ℚ) - k * p.d) * ((aux_sym_7090 p k x y).2 : ℚ) = x ∧
      (p.c : ℚ) * ((aux_sym_7090 p k x y).1 : ℚ) + p.d * ((aux_sym_7090 p k x y).2 : ℚ) = y := by
  obtain ⟨h1, h2⟩ := aux_eq_lem_13885 p ((x : ℤ) + k * y, (y : ℤ))
  dsimp only at h1 h2
  have e1 : (p.a : ℚ) * ((aux_sym_7090 p k x y).1 : ℚ) + p.b * ((aux_sym_7090 p k x y).2 : ℚ) = x + k * y := by
    simp only [aux_sym_7090]
    exact_mod_cast h1
  have e2 : (p.c : ℚ) * ((aux_sym_7090 p k x y).1 : ℚ) + p.d * ((aux_sym_7090 p k x y).2 : ℚ) = y := by
    simp only [aux_sym_7090]
    exact_mod_cast h2
  exact ⟨by linear_combination e1 - (k : ℚ) * e2, e2⟩

theorem eq_of_mvpoly_lem_67 {f : aux_sym_3199} (h : f.totalDegree ≤ 1) :
    ∃ c₀ c₁ c₂ : ℚ, ∀ z : ℤ × ℤ, val f z = c₀ + c₁ * z.1 + c₂ * z.2 := by
  refine ⟨∑ d ∈ f.support, f.coeff d * (1 - (d 0 : ℚ) - (d 1 : ℚ)),
    ∑ d ∈ f.support, f.coeff d * (d 0 : ℚ), ∑ d ∈ f.support, f.coeff d * (d 1 : ℚ), fun z => ?_⟩
  rw [val, ev, eval_eq', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hs := (le_totalDegree hd).trans h
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hs
  rw [Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hc : d 0 = 0 ∧ d 1 = 0 ∨ d 0 = 1 ∧ d 1 = 0 ∨ d 0 = 0 ∧ d 1 = 1 := by omega
  rcases hc with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> push_cast <;> ring

theorem aux_ne_zero_lem_853 (c₁ c₂ : ℚ) : ∃ u : ℤ × ℤ, u ≠ 0 ∧ c₁ * u.1 + c₂ * u.2 = 0 := by
  by_cases h2 : c₂ = 0
  · exact ⟨(0, 1), by simp, by simp [h2]⟩
  refine ⟨(c₂.num * c₁.den, -(c₁.num * c₂.den)), fun h => ?_, ?_⟩
  · have h1 := congrArg Prod.fst h
    simp only [Prod.fst_zero] at h1
    rcases mul_eq_zero.1 h1 with h' | h'
    · exact h2 (Rat.num_eq_zero.1 h')
    · exact c₁.den_nz (by exact_mod_cast h')
  · push_cast
    rw [← Rat.mul_den_eq_num c₁, ← Rat.mul_den_eq_num c₂]
    ring

theorem aux_mem_lem_1947 {α : ℝ} (hα : 0 < α) (m : ℤ × ℤ) : ∃ W : ℤ × ℤ,
    ((W.1 : ℚ), (W.2 : ℚ)) ∈ auxDef_2651 α ∧ ((((W.1 + m.1 : ℤ) : ℚ)), (((W.2 + m.2 : ℤ) : ℚ))) ∈ auxDef_2651 α := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * |(m.2 : ℝ)|) / α + |(m.1 : ℝ)|)
  have hN' : 2 * |(m.2 : ℝ)| + α * |(m.1 : ℝ)| ≤ α * N := by
    have := mul_le_mul_of_nonneg_left hN hα.le
    rwa [mul_add, mul_div_cancel₀ _ hα.ne'] at this
  have a1 := abs_nonneg (m.2 : ℝ)
  have a2 := le_abs_self (m.2 : ℝ)
  have a3 := neg_abs_le (m.2 : ℝ)
  have aux_sym_6438 := neg_abs_le (m.1 : ℝ)
  have aux_sym_6135 := abs_nonneg (m.1 : ℝ)
  refine ⟨((N : ℤ), |m.2|), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast
  · exact abs_nonneg _
  · nlinarith [mul_nonneg hα.le aux_sym_6135]
  · have := neg_abs_le (m.2 : ℚ)
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left aux_sym_6438 hα.le]

theorem mvpoly_le_lem_170 {f : aux_sym_3199} {S : Set (ℚ × ℚ)} (hP : auxDef_6045 f S) (p : AuxStruct203)
    (hp : p.set ⊆ S) : 2 ≤ f.totalDegree := by
  by_contra hlt
  obtain ⟨c₀, c₁, c₂, hf⟩ := eq_of_mvpoly_lem_67 (by omega : f.totalDegree ≤ 1)
  obtain ⟨u, hu0, hu⟩ := aux_ne_zero_lem_853 c₁ c₂
  obtain ⟨W, hW, hW'⟩ := aux_mem_lem_1947 p.pos (p.a * u.1 + p.b * u.2, p.c * u.1 + p.d * u.2)
  have hz : (((auxDef_712 p W).1 : ℚ), ((auxDef_712 p W).2 : ℚ)) ∈ S := hp (aux_mem_lem_644 hW)
  have hz' : (((auxDef_712 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))).1 : ℚ),
      ((auxDef_712 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))).2 : ℚ)) ∈ S :=
    hp (aux_mem_lem_644 (w := (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))) hW')
  have e : auxDef_712 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2)) =
      ((auxDef_712 p W).1 + u.1, (auxDef_712 p W).2 + u.2) :=
    Prod.ext (by simp only [auxDef_712]; linear_combination u.1 * aux_eq_lem_4574 p)
      (by simp only [auxDef_712]; linear_combination u.2 * aux_eq_lem_4574 p)
  have h1 : val f (auxDef_712 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))) =
      val f (auxDef_712 p W) := by
    rw [e, hf, hf]
    push_cast
    linear_combination hu
  have aux_sym_6589 := hP.injOn hz' hz h1
  rw [e] at aux_sym_6589
  have a := congrArg Prod.fst aux_sym_6589
  have b := congrArg Prod.snd aux_sym_6589
  dsimp only at a b
  exact hu0 (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))

end MvpolyPolyNs24

open MvpolyPolyNs24 in
theorem aux_lem_16349 : auxDef_11234 := by
  intro h_step_23429 hSp h_step_17727 f S hS hP
  obtain ⟨P, aux_sym_8036, h_step_32314⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P aux_sym_8036
  have hp : p.set ⊆ S := fun z hz => (h_step_32314 z).2 ⟨p, hpP, hz⟩
  have h2 := mvpoly_le_lem_170 hP p hp
  by_contra hne2
  have h3 : 3 ≤ f.totalDegree := by omega
  obtain ⟨L, n₀, hL⟩ := h_step_17727 f S hS hP (hSp f S hS hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have h_step_33441 : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have hTS : ∀ x y, (((aux_sym_7090 p k x y).1 : ℚ), ((aux_sym_7090 p k x y).2 : ℚ)) ∈ S :=
    fun x y => hp (aux_mem_lem_864 h_step_33441 x y)
  choose g h_step_2469 h_step_13826 using fun m : ℕ => hP.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := eval_ne_of_poly_finset_lem h_step_23429 (aux_sym_7090 p k) _ _ _ _ (aux_eq_lem_7877 p k)
    (L ∪ (Finset.range n₀).image fun m => (Polynomial.C ((g m).1 : ℚ), Polynomial.C ((g m).2 : ℚ)))
  obtain ⟨n, hn⟩ := hP.mapsTo (hTS x y)
  by_cases hlt : n < n₀
  · have hg : g n = aux_sym_7090 p k x y := hP.injOn (h_step_2469 n) (hTS x y) (by rw [h_step_13826 n, hn])
    exact hxy _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0
      (by simp [hg])
  · obtain ⟨l, hl, z, hz, aux_sym_1515, h_step_26775⟩ := hL n (not_lt.1 hlt)
    have h_step_2415 : z = aux_sym_7090 p k x y := hP.injOn hz (hTS x y) (by rw [aux_sym_1515, hn])
    exact hxy l (Finset.mem_union_left _ hl) n (by rw [← h_step_2415]; exact h_step_26775)

end aux_sym_5167.AuxNs288.AuxNs3954
