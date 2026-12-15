import Proofs.CoreArithmetic.AbelianSettingArtinGaloisNs2604
import Proofs.SchemesCurves.AbelianSettingMatrixLinearNe
import Proofs.ArtinGalois.AbelianSettingArtinGaloisEqPart3
import Proofs.ArtinGalois.ArtinGaloisNs2604Size
import Proofs.ArtinGalois.ArtinGaloisNs2604LogHeightFinrank

namespace AbelianSetting

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

open SchemesCurvesNs818 MatrixLinearNs2172 ArtinGaloisNs2604 in
theorem artin_galois_eq_lem_7616 : ArtinGaloisNs2604 := by
  classical
  intro val_fld_2044 cut presentation core_arithmetic_eq_lem_16682 h_step_hyp_5124 α h K _ A r c X hX
  obtain ⟨n', σ, h_le_hyp_13238, hσ⟩ := cut K A r c X hX
  obtain ⟨n, ρ, ω, G, f, hρ, span, closed, hΛ, hf⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_454 val_fld_2044 presentation c
  obtain ⟨g, θ, h_step_hyp_17138, h_eq_hyp_9320, h_step_hyp_47366⟩ := schemes_curves_exists_lem_136 ω G σ
  have hirr := polynomial_rings_prop_lem_1138 core_arithmetic_eq_lem_16682 hρ hΛ hf
  obtain ⟨MvpolyPolyStruct378, _, _, o, ξ, h_step_hyp_59752, h_step_hyp_7446, hadj, hξ⟩ := mvpoly_poly_eq_zero_lem_108 (E := Algebraic2) hρ hirr
  have hgen := artin_galois_eq_lem_10544 (ω := ω) hρ hΛ h_step_hyp_59752 h_step_hyp_7446 hadj fun q m hq =>
    artin_galois_eq_zero_of_mvpoly_poly_lem_80 hρ hirr h_step_hyp_59752 hξ hq
  refine ⟨g, fun d => (h_step_hyp_5124 K r (Fin n) ρ ω G (α (g + d)) Algebraic2).toFinset.image (matrixLinearDef_40 f),
    fun F _ h_le_hyp_5402 P m z hP hm hz => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion h_le_hyp_5402).toRingHom.toAlgebra
  have : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  have h_eq_hyp_7688 : (m • f (.ofMul P)).ConvexMeasureNs74 fun l => algebraMap F Algebraic2 (z l) := by
    rw [← map_nsmul, ← ofMul_pow]
    exact (hf _ _).2 hz
  obtain ⟨H, Q, F', _, y, hH, hQ, hPQ, h_eq_hyp_4530, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω G span closed hΛ
    h_step_hyp_17138 h_eq_hyp_9320 MvpolyPolyStruct378 o ξ hgen σ h_le_hyp_13238 h_step_hyp_47366 F Algebraic2 (f (.ofMul P)) m z ((ideal_iff_lem_104 hf hσ P).2 hP) hm h_eq_hyp_7688
  obtain ⟨F'', _, y'', h_step_hyp_4456, h_step_hyp_26576, hrank, h_le_hyp_3772⟩ := log_height_finrank_exists_lem_4 F' y
  have h_mem_hyp_2654 : f (.ofMul (f.symm Q).toMul) = Q := f.apply_symm_apply Q
  refine ⟨matrixLinearDef_40 f H, Finset.mem_image.2 ⟨H, by simpa using hH, rfl⟩, (f.symm Q).toMul, F'', ‹_›, y'',
    h_step_hyp_4456, (hf _ _).1 ?_, ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [h_mem_hyp_2654]
    simpa only [h_step_hyp_26576] using hQ
  · rw [schemes_curves_iff_of_ideal_scheme_lem_32, ofMul_mul, map_add, ofMul_inv, map_neg, h_mem_hyp_2654, neg_add_eq_sub]
    exact hPQ
  · rw [← ideal_iff_lem_104 hf hσ, ofMul_mul, map_add, h_mem_hyp_2654]
    exact h_eq_hyp_4530 _ ((schemes_curves_iff_of_ideal_scheme_lem_32 f H b).1 hb)
  · rw [hrank, mul_comm]
    exact Nat.mul_le_mul_right _ IsPolyCoeffNatDegLePred6
  · rw [h_le_hyp_3772]
    exact h_eq_hyp_7622

end AbelianSetting
