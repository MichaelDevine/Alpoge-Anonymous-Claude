module
public import Proofs.AbelianHeights.LinearRecurrenceNs154FieldMvpolyPolyPrime

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField

namespace PolynomialRingsNs1972

variable {F : Type} [Field F]

theorem mvpoly_poly_nat_deg_le_lem_30 {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) :
    (MvPolynomial.aeval ![(Polynomial.X : K[X]), 1] p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have IsPolyCoeffNatDegLePred6 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at IsPolyCoeffNatDegLePred6
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)

theorem mvpoly_poly_coeff_mem_lem_38 (g : (𝓞 F)[X]) :
    MvPolynomial.map (algebraMap (𝓞 F) F) (mvpolyPolyCoeffDef_26 g) =
      MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
        MvPolynomial.C (algebraMap (𝓞 F) F (g.coeff i)) * MvPolynomial.X 0 ^ i *
          MvPolynomial.X 1 ^ (g.natDegree - i) := by
  simp [mvpolyPolyCoeffDef_26, map_sum, map_mul, map_pow, MvPolynomial.map_X, MvPolynomial.map_C]

theorem mvpoly_poly_eq_lem_2604 (g : (𝓞 F)[X]) :
    MvPolynomial.aeval ![(Polynomial.X : F[X]), 1] (MvPolynomial.map (algebraMap (𝓞 F) F) (mvpolyPolyCoeffDef_26 g)) =
      g.map (algebraMap (𝓞 F) F) := by
  rw [mvpoly_poly_coeff_mem_lem_38]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (g.map (algebraMap (𝓞 F) F)),
    Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) F)]
  simp [map_sum, Polynomial.coeff_map]

theorem mvpoly_poly_nat_deg_le_lem_16 (g : (𝓞 F)[X]) :
    (MvPolynomial.map (algebraMap (𝓞 F) F) (mvpolyPolyCoeffDef_26 g)).totalDegree ≤ g.natDegree + 1 := by
  rw [mvpoly_poly_coeff_mem_lem_38]
  refine (MvPolynomial.IsHomogeneous.totalDegree_le (n := 1 + g.natDegree) ?_).trans (by omega)
  refine (MvPolynomial.isHomogeneous_X F 1).mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_)
  have hi' : i ≤ g.natDegree := by have := Finset.mem_range.mp hi; omega
  have h := ((MvPolynomial.isHomogeneous_X_pow (R := F) (0 : Fin 2) i).mul
    (MvPolynomial.isHomogeneous_X_pow (R := F) (1 : Fin 2) (g.natDegree - i))).C_mul
      (algebraMap (𝓞 F) F (g.coeff i))
  rw [Nat.add_sub_cancel' hi'] at h
  simpa [mul_assoc] using h

end PolynomialRingsNs1972

open PolynomialRingsNs1972 in
theorem polynomial_rings_eq_lem_1912 : PolynomialRingsNs1972 := by
  intro F _ _ g hg hsep y ⟨z, hz⟩
  set Φ := MvPolynomial.map (algebraMap (𝓞 F) F) (mvpolyPolyCoeffDef_26 g) with hΦ
  set ψ := MvPolynomial.aeval (R := F) ![(Polynomial.X : F[X]), 1] with hψ
  have hf : ψ Φ = g.map (algebraMap (𝓞 F) F) := mvpoly_poly_eq_lem_2604 g
  have h_step_hyp_35008 : (g.map (algebraMap (𝓞 F) F)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective (𝓞 F) F) g
  have core_arithmetic_eq_zero_lem_46 : g.map (algebraMap (𝓞 F) F) ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at h_step_hyp_35008; omega
  have h_step_hyp_7622 : Φ ≠ 0 := by intro h; rw [h, map_zero] at hf; exact core_arithmetic_eq_zero_lem_46 hf.symm
  have hy0 : y ≠ 0 := by rintro rfl; simp at hz; exact h_step_hyp_7622 hz
  have h_step_hyp_21172 : z ≠ 0 := by rintro rfl; simp at hz; exact h_step_hyp_7622 hz
  have h_step_hyp_6472 : ψ y * ψ y * ψ z = g.map (algebraMap (𝓞 F) F) := by rw [← hf, hz, map_mul, map_mul]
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
    exact mvpoly_poly_nat_deg_le_lem_16 g
  have h_step_hyp_46168 : y.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h_step_hyp_46168
  rw [h_step_hyp_46168] at hy0 ⊢
  exact (isUnit_iff_ne_zero.mpr fun h => hy0 (by rw [h, map_zero])).map MvPolynomial.C

end Arithmetic2.LinearRecurrenceNs154
