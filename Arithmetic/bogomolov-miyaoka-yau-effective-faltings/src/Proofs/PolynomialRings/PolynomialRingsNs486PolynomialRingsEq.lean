import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsNs2074DerivCoeffEq
import Proofs.MatrixLinear.MatrixLinearNs1948MatrixLinearExists

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs486
open Genus

variable {R : Type} [CommRing R]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_558 {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    HahnSeries.ofPowerSeries ℤ R (aeval u P) = aeval (fun i => HahnSeries.ofPowerSeries ℤ R (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, matrix_linear_le_lem_1900, PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]
    rfl
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_352 {σ : Type} (u : σ → PowerSeries R) (P : MvPolynomial σ R) :
    PowerSeries.constantCoeff (aeval u P) = eval (fun i => PowerSeries.constantCoeff (u i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p n hp => simp [map_mul, hp]

private lemma coeff_eq_zero_lem_178 (p : PowerSeries R) {n : ℤ} (hn : n < 0) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff n = 0 := by
  have := PowerSeries.coeff_coe (f := p) n
  simpa [hn] using this

private lemma coeff_eq_lem_1010 (p : PowerSeries R) :
    (HahnSeries.ofPowerSeries ℤ R p).coeff 0 = PowerSeries.constantCoeff p := by
  have := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) p 0
  simpa using this

theorem polynomial_rings_exists_lem_616 (δ : ℕ) (G : PolynomialRingsNs232 R) (hG : G.IsHomogeneous δ) (h0 : eval ![0, 1, 0] G = 0)
    (hu : IsUnit (deriv_sum_eq_lem_42 G (![0, 1, 0] : Fin 3 → R) 2)) :
    ∃ X ρ, X 0 = HahnSeries.single 1 1 ∧ X 1 = 1 ∧ IsDerivCoeffEqZeroPred G ![0, 1, 0] X ρ := by
  classical
  set φ := HahnSeries.ofPowerSeries ℤ R with hφ
  let v : Fin 3 → PowerSeries R := ![PowerSeries.X, 1, 0]
  let f := MvPolynomial.aeval (fun j => if j = 2 then Polynomial.X else Polynomial.C (v j)) G
  have h_exp_le_hyp_16 : ∀ a : PowerSeries R, PowerSeries.constantCoeff a = 0 →
      (fun i => PowerSeries.constantCoeff (Function.update v 2 a i)) = ![0, 1, 0] := by
    intro a ha
    funext j; fin_cases j <;> simp [v, ha]
  have h_log_height_hyp_54 : deriv_sum_eq_lem_42 G (![0, 1, 0] : Fin 3 → R) 2 = eval ![0, 1, 0] (pderiv 2 G) := by
    simp [deriv_sum_eq_lem_42]
  have h₁ : f.eval 0 ∈ Ideal.span {(PowerSeries.X : PowerSeries R)} := by
    rw [ConvexMeasureNs1032.PolynomialRingsNs634.MatrixLinearNs1948.mvpoly_poly_eq_lem_480, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff,
      polynomial_rings_eq_of_mvpoly_poly_lem_352, h_exp_le_hyp_16 0 (map_zero _), h0]
  have h₂ : IsUnit (f.derivative.eval 0) := by
    rw [ConvexMeasureNs1032.PolynomialRingsNs634.MatrixLinearNs1948.mvpoly_poly_deriv_eq_lem_136, ConvexMeasureNs1032.PolynomialRingsNs634.MatrixLinearNs1948.mvpoly_poly_eq_lem_480, PowerSeries.isUnit_iff_constantCoeff,
      polynomial_rings_eq_of_mvpoly_poly_lem_352, h_exp_le_hyp_16 0 (map_zero _), ← h_log_height_hyp_54]
    exact hu
  obtain ⟨a, ha, ha0⟩ := ConvexMeasureNs1032.PolynomialRingsNs634.MatrixLinearNs1948.matrix_linear_exists_of_ideal_deriv_lem _ f 0 h₁ h₂
  rw [sub_zero, Ideal.mem_span_singleton, PowerSeries.X_dvd_iff] at ha0
  rw [Polynomial.IsRoot, ConvexMeasureNs1032.PolynomialRingsNs634.MatrixLinearNs1948.mvpoly_poly_eq_lem_480] at ha
  set u := Function.update v 2 a with hu'
  have hcu := h_exp_le_hyp_16 a ha0
  have hg2 : IsUnit (aeval u (pderiv 2 G)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, polynomial_rings_eq_of_mvpoly_poly_lem_352, hcu, ← h_log_height_hyp_54]
    exact hu
  set X : Fin 3 → R⸨X⸩ := fun i => φ (u i) with hX
  set w : R⸨X⸩ := φ ↑(hg2.unit⁻¹) with hw
  have h_step_hyp_61424 : X 0 = HahnSeries.single 1 1 := by
    simp [hX, u, v, hφ, HahnSeries.ofPowerSeries_X]
  have hX1 : X 1 = 1 := by simp [hX, u, v]
  have hGX : aeval X G = 0 := by
    rw [hX, ← polynomial_rings_eq_of_mvpoly_poly_lem_558, ha, map_zero]
  have h_le_hyp_11190 : ∀ i, aeval X (pderiv i G) = φ (aeval u (pderiv i G)) := fun i => by
    rw [hX, polynomial_rings_eq_of_mvpoly_poly_lem_558]
  have h_step_hyp_20044 : w * aeval X (pderiv 2 G) = 1 := by
    rw [h_le_hyp_11190, hw, ← map_mul, IsUnit.val_inv_mul, map_one]
  have hD1 : LaurentSeries.hasseDeriv R 1 (HahnSeries.single (1 : ℤ) (1 : R)) = 1 := by
    rw [LaurentSeries.hasseDeriv_single]
    simp
  have hD0 : LaurentSeries.hasseDeriv R 1 (1 : R⸨X⸩) = 0 := by
    rw [← HahnSeries.single_zero_one, LaurentSeries.hasseDeriv_single]
    simp
  have hchain := ConvexMeasureNs1032.PolynomialRingsNs634.PolynomialRingsNs2074.poly_deriv_eq_of_mvpoly_lem_12 X G
  simp only [hGX, map_zero, Fin.sum_univ_three, h_step_hyp_61424, hX1, LaurentSeries.derivative_apply, hD1, hD0,
    mul_one, mul_zero, add_zero] at hchain
  have h_deriv_eq_hyp_12 := congrArg (aeval X) hG.sum_X_mul_pderiv
  rw [map_nsmul, hGX, smul_zero, map_sum, Fin.sum_univ_three] at h_deriv_eq_hyp_12
  simp only [map_mul, aeval_X, h_step_hyp_61424, hX1, one_mul] at h_deriv_eq_hyp_12
  refine ⟨X, -w, h_step_hyp_61424, hX1, hGX, fun i => ⟨?_, fun n hn => coeff_eq_zero_lem_178 _ hn⟩,
    fun n hn => ?_, ?_, ?_⟩
  · rw [coeff_eq_lem_1010]
    exact congrFun hcu i
  · rw [HahnSeries.coeff_neg, hw, coeff_eq_zero_lem_178 _ hn, neg_zero]
  · rw [HahnSeries.coeff_neg, hw, coeff_eq_lem_1010]
    exact ((hg2.unit⁻¹).isUnit.map _).neg
  · funext j
    fin_cases j <;> simp [cross_apply, deriv_sum_eq_lem_42, h_step_hyp_61424, hX1, hD0, hD1]
    · linear_combination (-(LaurentSeries.hasseDeriv R 1 (X 2))) * h_step_hyp_20044 + (-w) * hchain
    · linear_combination (-(X 2) + HahnSeries.single 1 1 * LaurentSeries.hasseDeriv R 1 (X 2)) * h_step_hyp_20044 +
        w * h_deriv_eq_hyp_12 + (HahnSeries.single 1 1 * w) * hchain
    · linear_combination (-1 : R⸨X⸩) * h_step_hyp_20044

end Arithmetic2.MilnorWood.PolynomialRingsNs482.PolynomialRingsNs486
