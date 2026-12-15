import Proofs.PolynomialRings.PolynomialRingsNs2074DerivCoeffEq

noncomputable section

open scoped LaurentSeries
open MvPolynomial Matrix

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.PolynomialRingsNs634.PolynomialRingsNs2118
open Arithmetic2.MilnorWood.PolynomialRingsNs482

variable {R : Type} [CommRing R]

theorem polynomial_rings_eq_of_matrix_lem_132 (M : Matrix (Fin 3) (Fin 3) R) (u v : Fin 3 → R) :
    (M *ᵥ u) ⨯₃ (M *ᵥ v) = M.adjugateᵀ *ᵥ (u ⨯₃ v) := by
  ext i
  fin_cases i <;>
    simp [cross_apply, mulVec, dotProduct, Fin.sum_univ_three, adjugate_fin_three] <;> ring

theorem mvpoly_poly_eq_of_supp_lem {σ τ : Type} [Fintype σ] (P : MvPolynomial σ R) (v : σ → MvPolynomial τ R)
    (i : τ) : pderiv i (aeval v P) = ∑ j, pderiv i (v j) * aeval v (pderiv j P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_add, mul_add]
  | mul_X p n hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, map_add,
      mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply]
    rw [mul_comm]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

private theorem matrix_linear_le_lem_1900 (r : R) : algebraMap R R⸨X⸩ r = HahnSeries.single 0 r := by
  simp [HahnSeries.algebraMap_apply']

private theorem coeff_eq_lem_786 (r : R) (y : R⸨X⸩) (n : ℤ) :
    (algebraMap R R⸨X⸩ r * y).coeff n = r * y.coeff n := by
  rw [matrix_linear_le_lem_1900, HahnSeries.coeff_single_zero_mul]

private theorem deriv_eq_lem_458 (r : R) (y : R⸨X⸩) :
    LaurentSeries.derivative R (algebraMap R R⸨X⸩ r * y) =
      algebraMap R R⸨X⸩ r * LaurentSeries.derivative R y := by
  rw [matrix_linear_le_lem_1900, HahnSeries.single_zero_mul_eq_smul, HahnSeries.single_zero_mul_eq_smul,
    LinearMap.map_smul]

private theorem coeff_sum_eq_of_matrix_lem (M : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → R⸨X⸩) (i : Fin 3) (n : ℤ) :
    ((M.map (algebraMap R R⸨X⸩) *ᵥ X) i).coeff n = (M *ᵥ fun j => (X j).coeff n) i := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three, HahnSeries.coeff_add,
    coeff_eq_lem_786]

private theorem mvpoly_poly_eq_of_matrix_lem_2 {A : Type} [CommRing A] [Algebra R A] (M : Matrix (Fin 3) (Fin 3) R)
    (X : Fin 3 → A) (k : Fin 3) :
    aeval X ((M.map C *ᵥ MvPolynomial.X) k) = (M.map (algebraMap R A) *ᵥ X) k := by
  simp [mulVec, dotProduct, Fin.sum_univ_three]

private theorem mvpoly_poly_eq_of_matrix_lem_12 {A : Type} [CommRing A] [Algebra R A]
    (M : Matrix (Fin 3) (Fin 3) R) (X : Fin 3 → A) (P : PolynomialRingsNs232 R) :
    aeval X (aeval (M.map C *ᵥ MvPolynomial.X) P) = aeval (M.map (algebraMap R A) *ᵥ X) P := by
  rw [MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
  exact congrArg (fun v => aeval v P) (funext fun k => mvpoly_poly_eq_of_matrix_lem_2 M X k)

private theorem mvpoly_poly_eq_of_matrix_lem_18 (M : Matrix (Fin 3) (Fin 3) R) (j k : Fin 3) :
    pderiv k ((M.map C *ᵥ (MvPolynomial.X : Fin 3 → PolynomialRingsNs232 R)) j) = C (M j k) := by
  fin_cases k <;> simp [mulVec, dotProduct, Fin.sum_univ_three, pderiv_X]

private theorem mvpoly_poly_prop_of_matrix_lem (N : Matrix (Fin 3) (Fin 3) R) (k : Fin 3) :
    ((N.map C *ᵥ (MvPolynomial.X : Fin 3 → PolynomialRingsNs232 R)) k).IsHomogeneous 1 := by
  simp only [mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three]
  exact ((isHomogeneous_C_mul_X _ _).add (isHomogeneous_C_mul_X _ _)).add (isHomogeneous_C_mul_X _ _)

private theorem polynomial_rings_prop_of_matrix_lem_4 {M N : Matrix (Fin 3) (Fin 3) R} (hNM : N * M = 1)
    {X : Fin 3 → R⸨X⸩} {y : R⸨X⸩} (hy : LinearRecurrenceNs X y) :
    LinearRecurrenceNs (M.map (algebraMap R R⸨X⸩) *ᵥ X) y := by
  intro l hl
  obtain ⟨n, H, hH, h⟩ := hy (Mᵀ *ᵥ l) (by
    rw [← hl]
    simp only [coeff_sum_eq_of_matrix_lem]
    simp only [mulVec, dotProduct, transpose_apply, Fin.sum_univ_three]
    ring)
  refine ⟨n, aeval (N.map C *ᵥ MvPolynomial.X) H, ?_, ?_⟩
  · have h1 := hH.aeval _ (mvpoly_poly_prop_of_matrix_lem N)
    rwa [one_mul] at h1
  · rw [mvpoly_poly_eq_of_matrix_lem_12, mulVec_mulVec, ← Matrix.map_mul, hNM,
      Matrix.map_one _ (map_zero _) (map_one _), one_mulVec, ← h]
    congr 2
    simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply, Fin.sum_univ_three,
      ← HahnSeries.single_zero_mul_eq_smul, matrix_linear_le_lem_1900, ← HahnSeries.C_apply, map_add,
      map_mul]
    ring

private theorem polynomial_rings_eq_lem_6194 (M : GL (Fin 3) R) (X : Fin 3 → R⸨X⸩) :
    lin_indep_eq_lem (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = lin_indep_eq_lem X := by
  unfold lin_indep_eq_lem
  congr 1
  ext y
  constructor
  · intro hy
    have := polynomial_rings_prop_of_matrix_lem_4 (M := (M⁻¹ : GL (Fin 3) R).1) (N := M.1) (Units.mul_inv M) hy
    rwa [mulVec_mulVec, ← Matrix.map_mul, Units.inv_mul, Matrix.map_one _ (map_zero _) (map_one _),
      one_mulVec] at this
  · exact polynomial_rings_prop_of_matrix_lem_4 (Units.inv_mul M)

theorem polynomial_rings_exists_of_mvpoly_poly_lem_120 (G G' : PolynomialRingsNs232 R) (x : Fin 3 → R) (X : Fin 3 → R⸨X⸩)
    (ρ : R⸨X⸩) (hb : IsDerivCoeffEqZeroPred G x X ρ) (M : GL (Fin 3) R) (c : Rˣ)
    (hG : G = C (c : R) * aeval (M.1.map C *ᵥ MvPolynomial.X) G') :
    lin_indep_eq_lem (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) = lin_indep_eq_lem X ∧
      ∃ ρ', IsDerivCoeffEqZeroPred G' (M.1 *ᵥ x) (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) ρ' := by
  refine ⟨polynomial_rings_eq_lem_6194 M X, ?_⟩
  obtain ⟨h0, hc, h_norm_hyp_176, h_step_hyp_51088, h_step_hyp_10702⟩ := hb
  have h_step_hyp_59642 : aeval X G = algebraMap R R⸨X⸩ c * aeval (M.1.map (algebraMap R R⸨X⸩) *ᵥ X) G' := by
    rw [hG, map_mul, aeval_C, mvpoly_poly_eq_of_matrix_lem_12]
  have h_log_height_hyp_54 : deriv_sum_eq_lem_42 G X = algebraMap R R⸨X⸩ c •
      ((M.1.map (algebraMap R R⸨X⸩))ᵀ *ᵥ deriv_sum_eq_lem_42 G' (M.1.map (algebraMap R R⸨X⸩) *ᵥ X)) := by
    funext k
    simp only [deriv_sum_eq_lem_42, Pi.smul_apply, smul_eq_mul]
    rw [hG, pderiv_C_mul, mvpoly_poly_eq_of_supp_lem]
    simp only [mvpoly_poly_eq_of_matrix_lem_18, map_mul, aeval_C, map_sum, mvpoly_poly_eq_of_matrix_lem_12]
    simp only [mulVec, dotProduct, transpose_apply, Matrix.map_apply]
    rfl
  have diff_deriv_eq_lem_12 : (fun i => LaurentSeries.derivative R ((M.1.map (algebraMap R R⸨X⸩) *ᵥ X) i)) =
      M.1.map (algebraMap R R⸨X⸩) *ᵥ fun i => LaurentSeries.derivative R (X i) := by
    funext i
    simp only [mulVec, dotProduct, Matrix.map_apply, map_sum, deriv_eq_lem_458]
  have diff_det_eq_of_matrix_lem_6 : IsUnit M.1.det := isUnit_det_of_left_inverse (Units.inv_mul M)
  refine ⟨algebraMap R R⸨X⸩ ((c : R) * M.1.det) * ρ, ?_, fun i => ?_, fun n hn => ?_, ?_, ?_⟩
  · have h1 := congrArg (algebraMap R R⸨X⸩ (↑c⁻¹ : R) * ·) (h_step_hyp_59642.symm.trans h0)
    simpa [← mul_assoc, ← map_mul] using h1
  · refine ⟨?_, fun n hn => ?_⟩
    · rw [coeff_sum_eq_of_matrix_lem]
      congr 1
      funext j
      exact (hc j).1
    · rw [coeff_sum_eq_of_matrix_lem]
      have h2 : (fun j => (X j).coeff n) = 0 := funext fun j => (hc j).2 n hn
      rw [h2, mulVec_zero]
      rfl
  · rw [coeff_eq_lem_786, h_norm_hyp_176 n hn, mul_zero]
  · rw [coeff_eq_lem_786]
    exact (c.isUnit.mul diff_det_eq_of_matrix_lem_6).mul h_step_hyp_51088
  · rw [diff_deriv_eq_lem_12, polynomial_rings_eq_of_matrix_lem_132, h_step_hyp_10702, h_log_height_hyp_54, mulVec_smul, mulVec_smul, mulVec_mulVec, ← transpose_mul,
      mul_adjugate, transpose_smul, transpose_one, smul_mulVec, one_mulVec, smul_smul,
      smul_smul]
    congr 1
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_mul]
    ring

end Arithmetic2.MilnorWood.PolynomialRingsNs482.ConvexMeasureNs1032.PolynomialRingsNs634.PolynomialRingsNs2118
