module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154ZmodZmod22

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField

namespace PolynomialRingsNs2244

theorem mvpoly_poly_nat_deg_le_lem_30 (p : MvPolynomial (Fin 2) ℚ) :
    (MvPolynomial.aeval ![(Polynomial.X : ℚ[X]), 1] p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at IsPolyCoeffNatDegLePred6
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)

theorem mvpoly_poly_coeff_mem_lem_10 (g : ℤ[X]) :
    MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (zmodZmodDef_22 g) =
      MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
        MvPolynomial.C ((g.coeff i : ℤ) : ℚ) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i) := by
  simp [zmodZmodDef_22, map_sum, map_mul, map_pow, MvPolynomial.map_X, map_intCast]

theorem mvpoly_poly_eq_lem_1870 (g : ℤ[X]) :
    MvPolynomial.aeval ![(Polynomial.X : ℚ[X]), 1] (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (zmodZmodDef_22 g)) =
      g.map (Int.castRingHom ℚ) := by
  rw [mvpoly_poly_coeff_mem_lem_10]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (g.map (Int.castRingHom ℚ)),
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
  simp [map_sum, Polynomial.coeff_map]

theorem mvpoly_poly_nat_deg_le_lem_34 (g : ℤ[X]) :
    (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (zmodZmodDef_22 g)).totalDegree ≤ g.natDegree + 1 := by
  rw [mvpoly_poly_coeff_mem_lem_10]
  refine (MvPolynomial.IsHomogeneous.totalDegree_le (n := 1 + g.natDegree) ?_).trans (by omega)
  refine (MvPolynomial.isHomogeneous_X ℚ 1).mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_)
  have hi' : i ≤ g.natDegree := by have := Finset.mem_range.mp hi; omega
  have h := ((MvPolynomial.isHomogeneous_X_pow (R := ℚ) (0 : Fin 2) i).mul
    (MvPolynomial.isHomogeneous_X_pow (R := ℚ) (1 : Fin 2) (g.natDegree - i))).C_mul ((g.coeff i : ℤ) : ℚ)
  rw [Nat.add_sub_cancel' hi'] at h
  simpa [mul_assoc] using h

end PolynomialRingsNs2244

open PolynomialRingsNs2244 in
theorem polynomial_rings_eq_lem_4896 : PolynomialRingsNs2244 := by
  intro g hg hsep y ⟨z, hz⟩
  set Φ := MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (zmodZmodDef_22 g) with hΦ
  set ψ := MvPolynomial.aeval (R := ℚ) ![(Polynomial.X : ℚ[X]), 1] with hψ
  have hf : ψ Φ = g.map (Int.castRingHom ℚ) := mvpoly_poly_eq_lem_1870 g
  have h_step_hyp_35008 : (g.map (Int.castRingHom ℚ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have core_arithmetic_eq_zero_lem_46 : g.map (Int.castRingHom ℚ) ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at h_step_hyp_35008; omega
  have h_step_hyp_7622 : Φ ≠ 0 := by intro h; rw [h, map_zero] at hf; exact core_arithmetic_eq_zero_lem_46 hf.symm
  have hy0 : y ≠ 0 := by rintro rfl; simp at hz; exact h_step_hyp_7622 hz
  have h_step_hyp_21172 : z ≠ 0 := by rintro rfl; simp at hz; exact h_step_hyp_7622 hz
  have h_step_hyp_6472 : ψ y * ψ y * ψ z = g.map (Int.castRingHom ℚ) := by rw [← hf, hz, map_mul, map_mul]
  have hunit : IsUnit (ψ y) := hsep.squarefree (ψ y) ⟨ψ z, h_step_hyp_6472.symm⟩
  have hdy : (ψ y).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hn : g.natDegree ≤ z.totalDegree := by
    calc g.natDegree = (ψ y * ψ y * ψ z).natDegree := by rw [h_step_hyp_6472, h_step_hyp_35008]
      _ ≤ (ψ y * ψ y).natDegree + (ψ z).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (ψ y).natDegree + (ψ y).natDegree + (ψ z).natDegree := by
          gcongr; exact Polynomial.natDegree_mul_le
      _ ≤ z.totalDegree := by rw [hdy]; simpa using mvpoly_poly_nat_deg_le_lem_30 z
  have h_le_hyp_7034 : y.totalDegree + y.totalDegree + z.totalDegree ≤ g.natDegree + 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hy0 hy0,
      ← MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hy0 hy0) h_step_hyp_21172, ← hz]
    exact mvpoly_poly_nat_deg_le_lem_34 g
  have h_step_hyp_46168 : y.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h_step_hyp_46168
  rw [h_step_hyp_46168] at hy0 ⊢
  exact (isUnit_iff_ne_zero.mpr fun h => hy0 (by rw [h, map_zero])).map MvPolynomial.C

end Arithmetic2.LinearRecurrenceNs154
