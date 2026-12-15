import Proofs.ArtinGalois.AbelianSettingMatrixLinearLe
import Proofs.PolynomialRings.AbelianSettingIrredEq20

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial Corollaries.LogCotangent
  Arithmetic2.V.EffectiveForm

open SchemesCurvesNs818 MatrixLinearNs2172 WittSubspaceNs620 ArtinGaloisNs1722 SchemesCurvesNs834 in
theorem artin_galois_eq_lem_9620 : IsCoreArithmeticEqPred1510 := by
  intro val_fld_2044 cut presentation core_arithmetic_eq_lem_16682 artin_galois_exists_lem_614 convex_measure_eq_of_cont_lem_46 G G' matrix_eq_zero_lem_168 resize core_arithmetic_eq_lem_20108 g K _ θ A r c hc n' σ e hn' hσ h_log_height_hyp_40
    W hW h_step_hyp_29056 h_cont_hyp_88
  obtain ⟨n, ρ, ω, G₁, f, _, _, _, _, _, hρ, span, closed, hΛ, h_step_hyp_17138, _, _, hf⟩ :=
    matrix_linear_prop_lem val_fld_2044 presentation core_arithmetic_eq_lem_16682 resize hc
  have hirr := polynomial_rings_prop_lem_1138 core_arithmetic_eq_lem_16682 hρ hΛ hf
  obtain ⟨MvpolyPolyStruct378, _, _, o, ξ, h_step_hyp_59752, h_step_hyp_7446, hadj, hξ⟩ := mvpoly_poly_eq_zero_lem_108 (E := Algebraic2) hρ hirr
  have h_mem_hyp_992 : ∀ (q : MvPolynomial (Fin (r + 1)) K) (m : ℕ), q.IsHomogeneous m →
      (aeval ξ q = 0 ↔ ∀ y : Fin (r + 1) → Algebraic2, MatrixLinearNs134 ρ y → aeval y q = 0) :=
    fun q m hq => artin_galois_eq_zero_of_mvpoly_poly_lem_80 hρ hirr h_step_hyp_59752 hξ hq
  have hgen := artin_galois_eq_lem_10544 (ω := ω) hρ hΛ h_step_hyp_59752 h_step_hyp_7446 hadj h_mem_hyp_992
  have matrix_linear_eq_lem_10524 := polynomial_rings_iff_lem_156 hρ hΛ hf
  have h_le_hyp_13238 : Homogeneous2 σ := fun i => ⟨e, hσ i⟩
  have h_eq_hyp_7724 : ∃ i, aeval ξ (σ i) ≠ 0 := by
    by_contra hno
    push_neg at hno
    have h_le_hyp_8298 : Set.univ ⊆ W := (core_arithmetic_eq_lem_16682 K A r c).2 _ W isClosed_univ hW fun P _ => by
      obtain ⟨y, hy⟩ := matrix_linear_exists_lem_1376 hf P
      exact h_step_hyp_29056 P y hy fun i => (h_mem_hyp_992 (σ i) e (hσ i)).1 (hno i) y ((matrix_linear_eq_lem_10524 y).1 ⟨P, hy⟩)
    obtain ⟨Y', -, -, hY', -⟩ := h_cont_hyp_88 Set.univ h_le_hyp_8298 isClosed_univ (irred_eq_lem_2 A)
    exact hY'.2 (Set.subset_univ _)
  have h_eq_hyp_1240 := artin_galois_exists_lem_614 K r (Fin n) ρ hρ ω G₁ span closed MvpolyPolyStruct378 o ξ hgen hΛ (Fin n') σ h_le_hyp_13238 h_eq_hyp_7724
  have h_step_hyp_49646 : ω.MvpolyPolyStruct128 MvpolyPolyStruct378 σ := fun L _ _ b x hx h_step_hyp_43982 =>
    artin_galois_prop_of_mvpoly_poly_lem_34 (E := Algebraic2) hρ hirr h_step_hyp_7446 hξ h_mem_hyp_992 σ h_le_hyp_13238
      (fun S hS h_card_hyp_122 h_sum_hyp_242 => convex_measure_exists_lem_438 cut core_arithmetic_eq_lem_16682 hρ hΛ hf σ hW h_step_hyp_29056 h_cont_hyp_88 S hS h_card_hyp_122 h_sum_hyp_242) L b x hx.2.1 hx.2.2 h_step_hyp_43982
  have h_eq_hyp_5008 := convex_measure_eq_of_cont_lem_46 K r (Fin n) ρ hρ ω G₁ span closed MvpolyPolyStruct378 o ξ hgen hΛ
  have hcard : Fintype.card (Fin n') ≤ G g := by
    rw [Fintype.card_fin]
    exact hn'.trans (matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_36 g).le
  obtain ⟨q, m, h_mem_hyp_2486, hq, h_eq_hyp_4006, h⟩ := core_arithmetic_eq_lem_20108 (G g) K θ r (Fin n) ρ hρ ω G₁ span closed h_step_hyp_17138 MvpolyPolyStruct378 o ξ hgen h_eq_hyp_5008 (Fin n')
    σ e hσ hcard (fun i => polynomial_rings_prop_lem_1226 (matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_36 g).le (h_log_height_hyp_40 i)) h_step_hyp_49646 h_eq_hyp_1240
  refine ⟨q, m, polynomial_rings_prop_lem_1226 (matrix_linear_le_lem_2 matrix_eq_zero_lem_168 g) h_mem_hyp_2486, hq, ?_, fun F _ h_le_hyp_5402 P z hz => ?_⟩
  · by_contra hno
    push_neg at hno
    exact h_eq_hyp_4006 ((h_mem_hyp_992 q m hq).2 fun y hy => by obtain ⟨P, hP⟩ := (matrix_linear_eq_lem_10524 y).2 hy; exact hno P y hP)
  letI : Algebra K F := (IntermediateField.inclusion h_le_hyp_5402).toRingHom.toAlgebra
  haveI : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  rcases h F Algebraic2 z (f (.ofMul P)) ((hf P _).2 hz) with ⟨H, hH, hb⟩ | hz'
  · refine .inl ⟨matrixLinearDef_40 f H, ?_, fun b hb' y hy => ?_⟩
    · exact Infinite.of_injective (β := H) (fun h => ⟨(f.symm h.1).toMul, by simp [schemes_curves_iff_of_ideal_scheme_lem_32, h.2]⟩)
        fun h h' e => Subtype.ext (f.symm.injective (by simpa using congrArg (fun x => Additive.ofMul x.1) e))
    · have hPb := hb _ ((schemes_curves_iff_of_ideal_scheme_lem_32 f H b).1 hb')
      rw [← map_add, ← ofMul_mul] at hPb
      exact (tensor_liouville_iff_of_mvpoly_poly_lem_6 ((hf _ _).2 hy) hq).1 (hPb ())
  · rw [schemes_curves_eq_zero_lem_146 hΛ, mul_zero, add_zero] at hz'
    exact .inr (polynomial_rings_le_lem_68 matrix_eq_zero_lem_168 (logHeight_nonneg z) (discr_log_abs_le_lem_24 F) hz')

end AbelianSetting
