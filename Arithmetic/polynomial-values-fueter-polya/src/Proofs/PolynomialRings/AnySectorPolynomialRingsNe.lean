import Proofs.PolynomialRings.AnySectorMatrixLinearMvpoly

noncomputable section
namespace Arithmetic2.Deduction.AnySector
open MvPolynomial Arithmetic2.Deduction.BinaryValues Arithmetic2.Deduction.SectorPacking PolynomialRingsNs1854
open scoped Polynomial

namespace PolynomialRingsNs624

theorem polynomial_rings_ne_lem_2 (h_ne_zero_hyp_828 : IsPolynomialRingsExistsPred304) (T : ℕ → ℕ → ℤ × ℤ) (r₁ r₂ r₃ r₄ : ℚ)
    (hT : ∀ x y : ℕ, r₁ * ((T x y).1 : ℚ) + r₂ * ((T x y).2 : ℚ) = x ∧
      r₃ * ((T x y).1 : ℚ) + r₄ * ((T x y).2 : ℚ) = y)
    (L : Finset (ℚ[X] × ℚ[X])) : ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
      (l.1.eval r, l.2.eval r) ≠ (((T x y).1 : ℚ), ((T x y).2 : ℚ)) := by
  classical
  obtain ⟨x, y, hxy⟩ := h_ne_zero_hyp_828 (L.image fun l =>
    (Polynomial.C r₁ * l.1 + Polynomial.C r₂ * l.2, Polynomial.C r₃ * l.1 + Polynomial.C r₄ * l.2))
  refine ⟨x, y, fun l hl r h => hxy _ (Finset.mem_image_of_mem _ hl) r ?_⟩
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
  rw [h1, h2]
  exact Prod.ext (hT x y).1 (hT x y).2

theorem core_arithmetic_mem_lem_878 {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 1 ≤ (k : ℝ) * α) (x y : ℕ) :
    (((((x : ℤ) + k * y : ℤ) : ℚ)), (((y : ℤ) : ℚ))) ∈ IsAbsLePred38 α := by
  refine ⟨by positivity, ?_⟩
  push_cast
  have hx : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  nlinarith [mul_nonneg hα.le hx, mul_le_mul_of_nonneg_right hk hy]

def measurableDef_6 (p : ArtinGaloisNs1844) (k x y : ℕ) : ℤ × ℤ := polynomialRingsDef_84 p ((x : ℤ) + k * y, (y : ℤ))

theorem polynomial_rings_mem_lem_212 {p : ArtinGaloisNs1844} {k : ℕ} (hk : 1 ≤ (k : ℝ) * p.α) (x y : ℕ) :
    (((measurableDef_6 p k x y).1 : ℚ), ((measurableDef_6 p k x y).2 : ℚ)) ∈ p.set :=
  polynomial_rings_mem_lem_160 (core_arithmetic_mem_lem_878 p.pos hk x y)

theorem polynomial_rings_eq_lem_3502 (p : ArtinGaloisNs1844) (k x y : ℕ) :
    ((p.a : ℚ) - k * p.c) * ((measurableDef_6 p k x y).1 : ℚ) + ((p.b : ℚ) - k * p.d) * ((measurableDef_6 p k x y).2 : ℚ) = x ∧
      (p.c : ℚ) * ((measurableDef_6 p k x y).1 : ℚ) + p.d * ((measurableDef_6 p k x y).2 : ℚ) = y := by
  obtain ⟨h1, h2⟩ := polynomial_rings_eq_lem_6234 p ((x : ℤ) + k * y, (y : ℤ))
  dsimp only at h1 h2
  have e1 : (p.a : ℚ) * ((measurableDef_6 p k x y).1 : ℚ) + p.b * ((measurableDef_6 p k x y).2 : ℚ) = x + k * y := by
    simp only [measurableDef_6]
    exact_mod_cast h1
  have e2 : (p.c : ℚ) * ((measurableDef_6 p k x y).1 : ℚ) + p.d * ((measurableDef_6 p k x y).2 : ℚ) = y := by
    simp only [measurableDef_6]
    exact_mod_cast h2
  exact ⟨by linear_combination e1 - (k : ℚ) * e2, e2⟩

theorem polynomial_rings_eq_of_tot_deg_lem {f : BinaryPolynomial} (h : f.totalDegree ≤ 1) :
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

theorem sum_ne_zero_of_mvpoly_poly_lem_10 (c₁ c₂ : ℚ) : ∃ u : ℤ × ℤ, u ≠ 0 ∧ c₁ * u.1 + c₂ * u.2 = 0 := by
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

theorem polynomial_rings_mem_lem_452 {α : ℝ} (hα : 0 < α) (m : ℤ × ℤ) : ∃ W : ℤ × ℤ,
    ((W.1 : ℚ), (W.2 : ℚ)) ∈ IsAbsLePred38 α ∧ ((((W.1 + m.1 : ℤ) : ℚ)), (((W.2 + m.2 : ℤ) : ℚ))) ∈ IsAbsLePred38 α := by
  obtain ⟨N, hN⟩ := exists_nat_ge ((2 * |(m.2 : ℝ)|) / α + |(m.1 : ℝ)|)
  have hN' : 2 * |(m.2 : ℝ)| + α * |(m.1 : ℝ)| ≤ α * N := by
    have := mul_le_mul_of_nonneg_left hN hα.le
    rwa [mul_add, mul_div_cancel₀ _ hα.ne'] at this
  have a1 := abs_nonneg (m.2 : ℝ)
  have a2 := le_abs_self (m.2 : ℝ)
  have a3 := neg_abs_le (m.2 : ℝ)
  have polynomial_rings_le_lem_1128 := neg_abs_le (m.1 : ℝ)
  have polynomial_rings_le_lem_1056 := abs_nonneg (m.1 : ℝ)
  refine ⟨((N : ℤ), |m.2|), ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast
  · exact abs_nonneg _
  · nlinarith [mul_nonneg hα.le polynomial_rings_le_lem_1056]
  · have := neg_abs_le (m.2 : ℚ)
    linarith
  · nlinarith [mul_le_mul_of_nonneg_left polynomial_rings_le_lem_1128 hα.le]

theorem tot_deg_le_lem_78 {f : BinaryPolynomial} {S : Set (ℚ × ℚ)} (hP : IsAbsMemPred18 f S) (p : ArtinGaloisNs1844)
    (hp : p.set ⊆ S) : 2 ≤ f.totalDegree := by
  by_contra hlt
  obtain ⟨c₀, c₁, c₂, hf⟩ := polynomial_rings_eq_of_tot_deg_lem (by omega : f.totalDegree ≤ 1)
  obtain ⟨u, hu0, hu⟩ := sum_ne_zero_of_mvpoly_poly_lem_10 c₁ c₂
  obtain ⟨W, hW, hW'⟩ := polynomial_rings_mem_lem_452 p.pos (p.a * u.1 + p.b * u.2, p.c * u.1 + p.d * u.2)
  have hz : (((polynomialRingsDef_84 p W).1 : ℚ), ((polynomialRingsDef_84 p W).2 : ℚ)) ∈ S := hp (polynomial_rings_mem_lem_160 hW)
  have hz' : (((polynomialRingsDef_84 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))).1 : ℚ),
      ((polynomialRingsDef_84 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))).2 : ℚ)) ∈ S :=
    hp (polynomial_rings_mem_lem_160 (w := (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))) hW')
  have e : polynomialRingsDef_84 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2)) =
      ((polynomialRingsDef_84 p W).1 + u.1, (polynomialRingsDef_84 p W).2 + u.2) :=
    Prod.ext (by simp only [polynomialRingsDef_84]; linear_combination u.1 * det_abs_lt_lem p)
      (by simp only [polynomialRingsDef_84]; linear_combination u.2 * det_abs_lt_lem p)
  have h1 : val f (polynomialRingsDef_84 p (W.1 + (p.a * u.1 + p.b * u.2), W.2 + (p.c * u.1 + p.d * u.2))) =
      val f (polynomialRingsDef_84 p W) := by
    rw [e, hf, hf]
    push_cast
    linear_combination hu
  have core_arithmetic_eq_lem_15176 := hP.injOn hz' hz h1
  rw [e] at core_arithmetic_eq_lem_15176
  have a := congrArg Prod.fst core_arithmetic_eq_lem_15176
  have b := congrArg Prod.snd core_arithmetic_eq_lem_15176
  dsimp only at a b
  exact hu0 (Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))

end PolynomialRingsNs624

open PolynomialRingsNs624 in
theorem polynomial_rings_eq_lem_3658 : IsPolynomialRingsEqPred1326 := by
  intro h_ne_zero_hyp_828 hSp h_step_hyp_20032 f S hS hP
  obtain ⟨P, coeff_ne_zero_of_val_lem, h_step_hyp_36616⟩ := id hS
  obtain ⟨p, hpP⟩ := List.exists_mem_of_ne_nil P coeff_ne_zero_of_val_lem
  have hp : p.set ⊆ S := fun z hz => (h_step_hyp_36616 z).2 ⟨p, hpP, hz⟩
  have h2 := tot_deg_le_lem_78 hP p hp
  by_contra hne2
  have h3 : 3 ≤ f.totalDegree := by omega
  obtain ⟨L, n₀, hL⟩ := h_step_hyp_20032 f S hS hP (hSp f S hS hP h3)
  obtain ⟨k, hk⟩ := exists_nat_ge (1 / p.α)
  have h_step_hyp_37860 : 1 ≤ (k : ℝ) * p.α := (div_le_iff₀ p.pos).1 hk
  have hTS : ∀ x y, (((measurableDef_6 p k x y).1 : ℚ), ((measurableDef_6 p k x y).2 : ℚ)) ∈ S :=
    fun x y => hp (polynomial_rings_mem_lem_212 h_step_hyp_37860 x y)
  choose g h_step_hyp_2866 h_step_hyp_15664 using fun m : ℕ => hP.surjOn (Set.mem_range_self m)
  classical
  obtain ⟨x, y, hxy⟩ := polynomial_rings_ne_lem_2 h_ne_zero_hyp_828 (measurableDef_6 p k) _ _ _ _ (polynomial_rings_eq_lem_3502 p k)
    (L ∪ (Finset.range n₀).image fun m => (Polynomial.C ((g m).1 : ℚ), Polynomial.C ((g m).2 : ℚ)))
  obtain ⟨n, hn⟩ := hP.mapsTo (hTS x y)
  by_cases hlt : n < n₀
  · have hg : g n = measurableDef_6 p k x y := hP.injOn (h_step_hyp_2866 n) (hTS x y) (by rw [h_step_hyp_15664 n, hn])
    exact hxy _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨n, Finset.mem_range.2 hlt, rfl⟩)) 0
      (by simp [hg])
  · obtain ⟨l, hl, z, hz, zmodDef_48, h_log_norm_hyp_2⟩ := hL n (not_lt.1 hlt)
    have h_norm_lt_hyp_2 : z = measurableDef_6 p k x y := hP.injOn hz (hTS x y) (by rw [zmodDef_48, hn])
    exact hxy l (Finset.mem_union_left _ hl) n (by rw [← h_norm_lt_hyp_2]; exact h_log_norm_hyp_2)

end Arithmetic2.Deduction.AnySector
