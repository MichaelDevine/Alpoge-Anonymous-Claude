import Proofs.MatrixLinear.AllDegreesFormLawsIdealFinrankLogPart2
import Proofs.WittSubspace.AllDegreesFormCoreArithmeticEq

open scoped BigOperators ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module WittSubspaceNs70

private theorem combinatorics_graph_eq_of_finrank_lem_4 {A : MatrixLinearNs110} {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]
    {ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)} (E : WittSubspaceNs622 A.toConvexMeasureNs210 𝔽 ω) (U : A.M.Sub Unit) :
    ConvexMeasureNs826.matrixLinearDef_900 (E.ext Unit U) = ConvexMeasureNs826.matrixLinearDef_900 U := by
  have key := E.st.matrixLinearDef_900 (E.ext Unit U)
  rw [E.matrix_linear_eq_lem_2918, ConvexMeasureNs826.card_sum_eq_lem_26, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) ≠ 0 := by
    rw [Fintype.card_fin]
    exact_mod_cast (Module.finrank_pos (R := ℚ) (M := 𝔽)).ne'
  exact (mul_left_cancel₀ hd key).symm

theorem finrank_eq_lem_168 : IsMatrixLinearExistsPred340 := by
  intro power act A 𝔽 _ _ ω E IsCombinatoricsGraphIffPred16 scalar h_step_hyp_55066 val_fld_5272 h_step_hyp_47796
  have : Nonempty (Fin (finrank ℚ 𝔽)) := ⟨⟨0, Module.finrank_pos⟩⟩
  choose T' hT' using fun ℓ : Nat.Primes => power (A.pl ℓ).T (Fin (finrank ℚ 𝔽))
  let h : ∀ ℓ, WittSubspaceNs156 (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) := fun ℓ => (hT' ℓ).some
  choose a ha using fun ℓ => act (A.pl ℓ).T (T' ℓ) (Fin (finrank ℚ 𝔽)) (h ℓ) (A.polynomial_rings_eq_of_mvpoly_poly_lem_238 ℓ)
  have prop_fld_578 : ∀ U, ConvexMeasureNs826.matrixLinearDef_900 (E.ext Unit U) = ConvexMeasureNs826.matrixLinearDef_900 U := combinatorics_graph_eq_of_finrank_lem_4 E
  refine ⟨{ toConvexMeasureNs210 := E.B
            pl := fun ℓ => Place.convexMeasureDef_302 (T' ℓ) E.B.mass (E.coreArithmeticDef_1062 ℓ (h ℓ) Unit)
              (fun S => (E.core_arithmetic_eq_lem_17298 ℓ (h ℓ) S).1)
                  (fun S => (E.core_arithmetic_eq_lem_17298 ℓ (h ℓ) S).2.trans (ConvexMeasureNs826.convex_measure_eq_lem_1920 S).symm)
            prop_fld_412 := fun _ => rfl
            coeffAbsSumDef := fun ℓ => (h ℓ).witt_subspace_eq_zero_of_prime_lem_2 (A.witt_subspace_eq_zero_of_prime_lem_2 ℓ)
            IsPolynomialRingsExistsPred102 := fun ℓ ι _ => E.coreArithmeticDef_1062 ℓ (h ℓ) ι
            prop_fld_2220 := fun _ _ => rfl
            prop_fld_224 := fun ℓ _ _ S => E.core_arithmetic_eq_lem_17298 ℓ (h ℓ) S
            prop_fld_1888 := fun ℓ _ _ _ _ S S' => E.core_arithmetic_eq_lem_17134 ℓ (h ℓ) S S'
            core_arithmetic_eq_of_matrix_prime_lem_12 := fun ℓ _ _ _ _ t S S' => E.core_arithmetic_eq_of_matrix_lem_296 ℓ (h ℓ) t S S'
            polynomial_rings_eq_of_mvpoly_poly_lem_238 := a
            prop_fld_916 := fun ℓ g ι _ S => E.core_arithmetic_eq_lem_23800 ℓ (h ℓ) (a ℓ) (ha ℓ) g ι S
            op := fun ℓ _ _ _ _ t X => (h ℓ).matrixMatrixDef_52 ω t X
            matrix_eq_fld_2 := fun ℓ _ _ _ _ t X => (h ℓ).finrank_eq_of_matrix_lem ω t X
            op_mul := fun ℓ _ _ _ _ _ _ t s X => (h ℓ).core_arithmetic_eq_of_matrix_lem_738 ω t s X
            op_sup := fun ℓ _ _ _ _ t X X' => (h ℓ).core_arithmetic_eq_of_matrix_lem_820 ω t X X'
            op_add := fun ℓ _ _ _ _ t t' X => (h ℓ).core_arithmetic_le_of_matrix_lem_6 ω t t' X
            matrix_fld_12 := fun ℓ _ _ _ _ t S => E.core_arithmetic_le_of_matrix_lem_10 ℓ (h ℓ) t S
            prime_ne_zero_fld := fun ℓ b S hb => E.padic_val_finrank_matrix_eq_lem ℓ (h ℓ) scalar b S hb
            red := fun π ι _ => ⟨fun S => E.zmodZmodDef π S, fun _ _ hS =>
              CoreArithmeticNs170.Sub.matrix_le_lem_6 _ ((A.red π.1).monotone (OrderHomClass.mono (E.st.e ι) hS))⟩
            convex_measure_eq_lem_6836 := fun π ι _ S => h_step_hyp_55066 π ι S
            convex_measure_eq_zero_lem_36 := fun π g ι _ S => (val_fld_5272 π).1 g ι S
            matrix_linear_eq_of_finrank_lem_2 := fun π ι κ _ _ S S' => (val_fld_5272 π).2.1 ι κ S S'
            matrix_fld_2 := fun π ι κ _ _ t S => (val_fld_5272 π).2.2.1 ι κ t S
            convex_measure_le_of_matrix_lem_34 := fun P s ι κ _ _ t S =>
              (h_step_hyp_47796 P s ι κ t S).trans_eq (E.finrank_eq_of_matrix_lem_12 P (h P) t S).symm
            ext := E.ext Unit
            prop_fld_578 := prop_fld_578
            ext_top := CoreArithmeticExtendNs4.convex_measure_le_lem_2720 (((prop_fld_578 ⊤).trans A.mass).trans E.B.mass.symm).ge
            prop_fld_914 := fun U hU => IsCombinatoricsGraphIffPred16.2.1 Unit U hU
            prop_fld_58 := fun π U => (val_fld_5272 π).2.2.2 U },
    ⟨{ toFinrankStruct64 := ⟨E.b, E.b_eq, E.st, E.act, IsCombinatoricsGraphIffPred16.1, E.matrix_linear_eq_lem_2918 Unit,
          fun ℓ _ _ _ _ t S => E.finrank_eq_of_matrix_lem_12 ℓ (h ℓ) t S⟩
       pow := h
       prop_fld_438 := fun ℓ _ _ S => E.core_arithmetic_eq_lem_11672 ℓ (h ℓ) S
       e_op := fun ℓ _ _ _ _ t X => OrderIso.apply_symm_apply _ _ }⟩⟩

end Arithmetic2.AllDegreesForm
