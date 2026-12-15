import Proofs.SchemesCurves.SchemeSchemesCurvesStruct36

noncomputable section

namespace Arithmetic2.Parshin.Scheme

open Module CoreArithmeticNs3662 IntermediateField NumberField DynamicalSetting SmoothCurve KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

theorem schemes_curves_eq_lem_2322 : IsSchemesCurvesEqPred236 := by
  intro matrix_linear_eq_lem_7804 E _ _ C m t t' hm ht ht'
  have hf : IsFunctionField E C.field := (matrix_linear_eq_lem_7804.IsCombinatoricsGraphIffPred16 E C).1
  have hsep := matrix_linear_eq_lem_7804.IsMvpolyPolyExistsPred114 E C.field hf.1
  have h_step_hyp_20956 : ∀ u : C.field, Transcendental E u → IsDerivCoeffExistsPred2 E u := by
    intro u hu
    have : FiniteDimensional E⟮u⟯ C.field := hsep.1 u hu
    exact ⟨hu, Algebra.IsAlgebraic.isSeparable_of_perfectField⟩
  obtain ⟨d, hd⟩ := (hsep.2.2 t' (h_step_hyp_20956 t' ht')).2 (D E C.field t)
  have core_arithmetic_exists_lem_828 : d ≠ 0 := by
    rintro rfl
    have matrix_linear_le_lem_662 := (hsep.2.2 t (h_step_hyp_20956 t ht)).1
    have : (1 : C.field) = 0 := matrix_linear_le_lem_662 (by simp only [one_smul, zero_smul] at hd ⊢; exact hd.symm)
    exact one_ne_zero this
  have deriv_coeff_nat_deg_le_lem_6 : power_2 E m (D E C.field t) = d ^ m • power_2 E m (D E C.field t') := by
    have h2 := ((matrix_linear_eq_lem_7804.powers E C.field hf.1) t' m (h_step_hyp_20956 t' ht')).2 (fun _ => d)
    rw [← hd]
    simpa [power_2, Finset.prod_const] using h2
  refine ⟨d ^ m, pow_ne_zero _ core_arithmetic_exists_lem_828, fun s => ⟨?_, fun σ => ?_⟩⟩
  · rw [deriv_coeff_nat_deg_le_lem_6, mul_smul]
  · rw [matrix_linear_eq_lem_7804.val_fld_1014 E C σ m s t]
    exact matrix_linear_eq_lem_7804.val_fld_748 E C.field hf σ m t' t s d hm ht' hd.symm

end Arithmetic2.Parshin.Scheme
