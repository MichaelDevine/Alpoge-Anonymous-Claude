import Proofs.PolynomialRings.EffectiveFormMono
noncomputable section
namespace Arithmetic2.EffectiveForm
open MvPolynomial V.SchemeSetting SearchHeights Encodable PolynomialRingsNs446

theorem polynomial_rings_eq_lem_3058 : IsArtinGaloisEqPred974 := by
  intro T S C
  obtain ⟨CoreArithmeticNs3436, h_step_hyp_52128, h_has_deriv_hyp_10⟩ := S.list
  obtain ⟨N, cN, hN⟩ := computable_iff_lem_28 C
  obtain ⟨Z, matrixLinearDef_836, IsConvexMeasureExistsPred82⟩ := mvpoly_poly_computable_iff_lem T
  obtain ⟨A, coreArithmeticDef_2748, hA⟩ := computable_iff_lem_6 T
  obtain ⟨U, h_le_hyp_6934, hU⟩ := computable_iff_lem_12 T
  obtain ⟨MatrixLinearNs1840, h_step_hyp_63168, h_log_le_hyp_542⟩ := S.prog _ _ N cN
  obtain ⟨matrixLinearDef_768, h_step_hyp_29160, h_le_hyp_12694⟩ := S.prog _ _ Z matrixLinearDef_836
  obtain ⟨MatrixLinearNs806, h_step_hyp_59238, h_mem_hyp_440⟩ := S.prog _ _ A coreArithmeticDef_2748
  obtain ⟨coreArithmeticDef_302, h_step_hyp_28176, hGU⟩ := S.prog _ _ U h_le_hyp_6934
  have matrix_linear_mem_lem_432 : ArtinGaloisNs2378 fun b : ℕ => matrixLinearDef_768 (CoreArithmeticNs3436 (b + (CoreArithmeticNs3436 (b * b + b) + 2) ^ 2)) := by fun_prop
  have h_mem_hyp_1832 : ArtinGaloisNs2378 fun b : ℕ => coreArithmeticDef_302 ((b + CoreArithmeticNs3436 ((b + 2) ^ 2 + 1) + 1) ^ 2) := by fun_prop
  have artinGaloisDef_970 : ArtinGaloisNs2378 fun b : ℕ => MatrixLinearNs806 (CoreArithmeticNs3436 b) := by fun_prop
  refine ⟨fun b => encode ([[(false, [])]] : List SearchProcedure) + matrixLinearDef_768 (CoreArithmeticNs3436 (b + (CoreArithmeticNs3436 (b * b + b) + 2) ^ 2)) + MatrixLinearNs1840 b +
    MatrixLinearNs806 (CoreArithmeticNs3436 b) + coreArithmeticDef_302 ((b + CoreArithmeticNs3436 ((b + 2) ^ 2 + 1) + 1) ^ 2),
    ((((ArtinGaloisNs2378.const _).add matrix_linear_mem_lem_432).add h_step_hyp_63168).add artinGaloisDef_970).add h_mem_hyp_1832, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact fun V p b => PolynomialRingsNs446.PolynomialRingsNs194.mono (polynomial_rings_eq_lem_3584 V p) (by omega)
  · exact fun V p b hp => PolynomialRingsNs446.PolynomialRingsNs194.mono (polynomial_rings_eq_zero_of_mvpoly_poly_lem_182 T h_has_deriv_hyp_10 IsConvexMeasureExistsPred82 h_le_hyp_12694 V p b hp) (by omega)
  · exact fun V R b h => PolynomialRingsNs446.PolynomialRingsNs194.mono (polynomial_rings_eq_lem_5848 hN h_log_le_hyp_542 V R b h) (by omega)
  · exact fun V J _ R b matrix_eq_zero_lem_168 h => PolynomialRingsNs446.PolynomialRingsNs194.mono (polynomial_rings_eq_of_card_lem_4 hA h_mem_hyp_440 h_has_deriv_hyp_10 V J R b matrix_eq_zero_lem_168 h) (by omega)
  · exact fun V W R b h => PolynomialRingsNs446.PolynomialRingsNs194.mono (polynomial_rings_exists_lem_86 S hU hGU h_has_deriv_hyp_10 V W R b h) (by omega)
  · intro V R e b h he
    obtain ⟨E, hE, hR⟩ := polynomial_rings_iff_lem_30 S hU hGU h_has_deriv_hyp_10 V R e b h he
    exact ⟨E, hE.trans (by omega), hR⟩

end Arithmetic2.EffectiveForm
