import Proofs.SchemesCurves.AbelianSettingPolynomialRingsEq
import Proofs.CoreArithmetic.AbelianSettingArtinGaloisNs2900
import Proofs.AbelianHeights.PolynomialRingsNs106DiscrAbsLe

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent
  Arithmetic2.V.EffectiveForm

open SchemesCurvesNs834 in
theorem artin_galois_eq_lem_5110 : IsCoreArithmeticEqPred1862 := by
  intro val_fld_2044 presentation core_arithmetic_eq_lem_16682 G G' matrix_eq_zero_lem_168 resize approx g K _ θ A r c hc n σ e hn h_le_hyp_13238 h_ne_zero_hyp_1246 F _ h P z hz coeff_ne_zero_of_val_lem V
  obtain ⟨m, ρ, ω, G₁, f, L, _, _, o, ζ, hρ, span, closed, hΛ, h_step_hyp_17138, h_eq_hyp_9320, hgen, hf⟩ :=
    matrix_linear_prop_lem val_fld_2044 presentation core_arithmetic_eq_lem_16682 resize hc
  letI : Algebra K F := (IntermediateField.inclusion h).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h_mem_hyp_342 := (hf P _).2 hz
  have h_step_hyp_21172 : z ≠ 0 := fun h0 => h_mem_hyp_342.matrix_linear_ne_zero_lem_18 (funext fun l => by simp [h0])
  have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i => by
    have h1 := h_mem_hyp_342.mvpoly_poly_iff_lem_6 hρ i
    rw [show (fun l => (z l : Algebraic2)) = algebraMap F Algebraic2 ∘ z from rfl, aeval_algebraMap_apply] at h1
    exact (algebraMap F Algebraic2).injective (h1.trans (map_zero _).symm)
  have hg := abelian_heights_le_lem_8 matrix_eq_zero_lem_168 g
  have hA := approx (G g) K θ r (Fin m) ρ hρ ω G₁ span closed hΛ h_step_hyp_17138 (schemes_curves_prop_of_mvpoly_poly_lem_30 hg h_eq_hyp_9320) L o ζ hgen
    (Fin n) σ e h_le_hyp_13238 (by rw [Fintype.card_fin]; omega) (fun i => polynomial_rings_prop_lem_1226 hg (h_ne_zero_hyp_1246 i)) F z h_step_hyp_21172 hzρ coeff_ne_zero_of_val_lem V
  refine hA.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_right ?_ (logHeight_nonneg z))
    (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun w _ => Real.log_natCast_nonneg _)))
    (mul_le_mul_of_nonneg_right ?_ (by linarith [Arithmetic2.V.PolynomialRingsNs106.discr_abs_le_lem_22 F])))
  · exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hg 1)
  · exact_mod_cast schemes_curves_le_lem_382 matrix_eq_zero_lem_168 g
  · exact_mod_cast schemes_curves_le_lem_34 matrix_eq_zero_lem_168 g _

end AbelianSetting
