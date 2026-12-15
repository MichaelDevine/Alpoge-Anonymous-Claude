module
public import Proofs.PolynomialRings.PolynomialRingsNs2332PolynomialRings548

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
open MvPolynomial Arithmetic2.TorusFourierNs28.ConvexMeasureNs20

namespace PolynomialRingsNs1894

theorem nat_deg_le_of_poly_lem_6 {f g : Polynomial ℚ} (hf : 0 ≤ f.leadingCoeff)
    (hg : 0 ≤ g.leadingCoeff) :
    (f + g).natDegree = max f.natDegree g.natDegree ∧ 0 ≤ (f + g).leadingCoeff := by
  rcases eq_or_ne f 0 with rfl | core_arithmetic_eq_zero_lem_46
  · simpa using hg
  rcases eq_or_ne g 0 with rfl | hg0
  · simpa using hf
  have hf' : 0 < f.leadingCoeff := lt_of_le_of_ne hf (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 core_arithmetic_eq_zero_lem_46))
  have hg' : 0 < g.leadingCoeff := lt_of_le_of_ne hg (Ne.symm (Polynomial.leadingCoeff_ne_zero.2 hg0))
  rcases lt_trichotomy f.natDegree g.natDegree with h | h | h
  · refine ⟨by rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h, max_eq_right h.le], ?_⟩
    rw [Polynomial.leadingCoeff_add_of_degree_lt (Polynomial.degree_lt_degree h)]
    exact hg
  · have coeff_ne_zero_of_val_lem : f.leadingCoeff + g.leadingCoeff ≠ 0 := (add_pos hf' hg').ne'
    have IsPolyCoeffNatDegLePred6 : f.degree = g.degree := by
      rw [Polynomial.degree_eq_natDegree core_arithmetic_eq_zero_lem_46, Polynomial.degree_eq_natDegree hg0, h]
    refine ⟨?_, ?_⟩
    · have hsum := Polynomial.degree_add_eq_of_leadingCoeff_add_ne_zero coeff_ne_zero_of_val_lem
      rw [IsPolyCoeffNatDegLePred6, max_self] at hsum
      rw [Polynomial.natDegree_eq_of_degree_eq hsum, h, max_self]
    · rw [Polynomial.leadingCoeff_add_of_degree_eq IsPolyCoeffNatDegLePred6 coeff_ne_zero_of_val_lem]
      exact (add_pos hf' hg').le
  · refine ⟨by rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt h, max_eq_left h.le], ?_⟩
    rw [Polynomial.leadingCoeff_add_of_degree_lt' (Polynomial.degree_lt_degree h)]
    exact hf

theorem nat_deg_le_of_poly_lem_4 (f : Polynomial ℚ) :
    (f ^ 2).natDegree = 2 * f.natDegree ∧ 0 ≤ (f ^ 2).leadingCoeff := by
  refine ⟨Polynomial.natDegree_pow f 2, ?_⟩
  rw [Polynomial.leadingCoeff_pow]
  exact sq_nonneg _

theorem nat_deg_eq_zero_of_poly_lem {u : Fin 3 → Polynomial ℚ} {a : ℚ}
    (h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = Polynomial.C a) (i : Fin 3) : (u i).natDegree = 0 := by
  obtain ⟨d0, convexMeasureDef_642⟩ := nat_deg_le_of_poly_lem_4 (u 0)
  obtain ⟨d1, l1⟩ := nat_deg_le_of_poly_lem_4 (u 1)
  obtain ⟨d2, sqrtNormIntegralDef⟩ := nat_deg_le_of_poly_lem_4 (u 2)
  obtain ⟨mvpoly_poly_fld_10, h_step_hyp_20846⟩ := nat_deg_le_of_poly_lem_6 convexMeasureDef_642 l1
  obtain ⟨h_step_hyp_43772, -⟩ := nat_deg_le_of_poly_lem_6 h_step_hyp_20846 sqrtNormIntegralDef
  rw [h, Polynomial.natDegree_C, mvpoly_poly_fld_10, d0, d1, d2] at h_step_hyp_43772
  fin_cases i <;> simp <;> omega

theorem poly_eq_of_mvpoly_lem_92 (p : Fin (2 + 10) → Polynomial ℚ) (z : Fin 4 → ℚ)
    (f : MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ) :
    aeval p (rename finSumFinEquiv (aeval (Sum.elim (fun j => C (z j)) X) f)) =
      aeval (Sum.elim (fun j => Polynomial.C (z j)) (fun l => p (finSumFinEquiv l))) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f n h =>
    simp only [map_mul, h]
    congr 1
    cases n <;> simp

end PolynomialRingsNs1894

theorem poly_exists_lem_26 : PolynomialRingsNs1894 := by
  rintro c m x₀ H y ⟨p, ⟨i, hi⟩, -, hF⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin 2 ⊕ Fin 10 → Polynomial ℚ, p = fun i => q (finSumFinEquiv.symm i) :=
    ⟨fun l => p (finSumFinEquiv l), by simp⟩
  have heq : ∀ k, aeval (Sum.elim (fun j => Polynomial.C (polynomialRingsDef_686 m x₀ j)) q) (mvpolyPolyDef_1378 c k) = 0 := by
    intro k
    have h := hF _ (Set.mem_insert_of_mem _ ⟨k, rfl⟩)
    rw [PolynomialRingsNs1894.poly_eq_of_mvpoly_lem_92] at h
    simpa using h
  have h0 := heq 0
  have h1 := heq 1
  have h2 := heq 2
  have h3 := heq 3
  have h4 := heq 4
  have h5 := heq 5
  have core_arithmetic_eq_lem_23628 := heq 6
  have h7 := heq 7
  have h_dvd_hyp_98 := heq 8
  have h_eq_hyp_32 := heq 9
  simp [mvpolyPolyDef_1378, polynomialRingsDef_686] at h0 h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32
  have hu : ∀ j, (q (mvpolyPolyWeightedHomogDef_2 c j)).natDegree = 0 :=
    PolynomialRingsNs1894.nat_deg_eq_zero_of_poly_lem (u := fun j => q (mvpolyPolyWeightedHomogDef_2 c j)) (a := m)
      (by rw [map_natCast]; linear_combination h0)
  choose a ha using fun j => Polynomial.natDegree_eq_zero.1 (hu j)
  have ha0 := ha 0
  have polynomial_rings_lt_lem_106 := ha 1
  have matrix_linear_eq_lem_2406 := ha 2
  have hc : ∀ l, ∃ b : ℚ, Polynomial.C b = q l := by
    rintro (l | k)
    · fin_cases c <;> fin_cases l <;> simp [mvpolyPolyWeightedHomogDef_2] at ha0 polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 ⊢ <;>
        first | exact ⟨_, ha0⟩ | exact ⟨_, polynomial_rings_lt_lem_106⟩ | exact ⟨_, matrix_linear_eq_lem_2406⟩
    · fin_cases k <;> simp only [Fin.reduceFinMk, Fin.isValue]
      · fin_cases c <;> simp [mvpolyPolyWeightedHomogDef_2] at ha0 polynomial_rings_lt_lem_106 matrix_linear_eq_lem_2406 ⊢ <;>
          first | exact ⟨_, ha0⟩ | exact ⟨_, polynomial_rings_lt_lem_106⟩ | exact ⟨_, matrix_linear_eq_lem_2406⟩
      · exact ⟨a 0 - x₀ 0, by simp only [map_sub, map_intCast]; linear_combination ha 0 - h1⟩
      · exact ⟨a 1 - x₀ 1, by simp only [map_sub, map_intCast]; linear_combination ha 1 - h2⟩
      · exact ⟨a 2 - x₀ 2, by simp only [map_sub, map_intCast]; linear_combination ha 2 - h3⟩
      · exact ⟨a 0 + 1, by simp only [map_add, map_one]; linear_combination ha 0 - h4⟩
      · exact ⟨a 1 + 1, by simp only [map_add, map_one]; linear_combination ha 1 - h5⟩
      · exact ⟨a 2 + 1, by simp only [map_add, map_one]; linear_combination ha 2 - core_arithmetic_eq_lem_23628⟩
      · exact ⟨a 0 - x₀ 0 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 0 - h7⟩
      · exact ⟨a 1 - x₀ 1 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 1 - h_dvd_hyp_98⟩
      · exact ⟨a 2 - x₀ 2 + 1, by simp only [map_add, map_sub, map_one, map_intCast]; linear_combination ha 2 - h_eq_hyp_32⟩
  obtain ⟨b, hb⟩ := hc (finSumFinEquiv.symm i)
  simp only [← hb, Polynomial.natDegree_C] at hi
  exact lt_irrefl 0 hi

end Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
