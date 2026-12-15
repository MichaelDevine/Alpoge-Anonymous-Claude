import Proofs.CoreArithmetic.AbelianSettingArtinGaloisNs2604
import Proofs.ArtinGalois.ArtinGaloisNs2604Size
import Proofs.SchemesCurves.SchemesCurvesNs748Surj90
import Proofs.ArtinGalois.SchemesCurvesNs748SchemesCurvesClosed
import Proofs.ArtinGalois.SchemesCurvesNs232ArtinGaloisEq

namespace AbelianSetting.SchemesCurvesNs232

open CategoryTheory AlgebraicGeometry MonObj NumberField Module MvPolynomial Corollaries.LogCotangent

open SchemesCurvesNs748 AbelianSetting.SchemesCurvesNs818 SchemesCurvesNs818 in
theorem artin_galois_eq_lem_2734 : SchemesCurvesNs748 := by
  intro core_arithmetic_eq_lem_8948 val_fld_2044 presentation core_arithmetic_eq_lem_16682 artin_galois_eq_lem_730 core_arithmetic_eq_lem_17560 finite α β h K _ G
  obtain ⟨r, n, c, ρ, ω, H, e, hρ, span, closed, hΛ, he, h_eq_hyp_4572⟩ := core_arithmetic_eq_lem_17560 K G
  have log_height_le_lem_26 : ∀ m : ℕ, m ≠ 0 → ∀ p : H.CoreArithmeticNs62 Algebraic2, ∃ q, m • q = p := by
    intro m hm p
    obtain ⟨Q, hQ⟩ := schemes_curves_exists_lem_46 core_arithmetic_eq_lem_8948 val_fld_2044 presentation core_arithmetic_eq_lem_16682 artin_galois_eq_lem_730 K G m hm (e.symm p).toMul
    exact ⟨e (.ofMul Q), by rw [← map_nsmul, ← ofMul_pow, hQ, ofMul_toMul, AddEquiv.apply_symm_apply]⟩
  obtain ⟨L, _, _, o, ζ, hgen⟩ := schemes_curves_prop_of_closed_scheme_lem_8 artin_galois_eq_lem_730 hρ H span closed log_height_le_lem_26
  refine ⟨r + 1, c, fun X hX => ?_⟩
  obtain ⟨n', σ, h_le_hyp_13238, hσ⟩ := h_eq_hyp_4572 X hX
  obtain ⟨g, θ, h_step_hyp_17138, h_eq_hyp_9320, h_ne_zero_hyp_1246⟩ := AbelianSetting.ArtinGaloisNs2604.schemes_curves_exists_lem_136 ω H σ
  have hfin := finite K r (Fin n) ρ ω H (α g) Algebraic2
  refine ⟨g, (hfin.image (matrixLinearDef_40 e)).toFinset, fun F _ h_le_hyp_5402 P z hz hP => ?_⟩
  let : Algebra K F := (IntermediateField.inclusion h_le_hyp_5402).toRingHom.toAlgebra
  have : IsScalarTower K F Algebraic2 := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsAlgClosure F Algebraic2 := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) F⟩
  obtain ⟨H', Q', F', hF', y, h_lt_hyp_1960, hQ', hPQ, hon, IsPolyCoeffNatDegLePred6, h_eq_hyp_7622⟩ := h g K θ r (Fin n) (Fin n') ρ hρ ω H span closed
    h_step_hyp_17138 h_eq_hyp_9320 L o ζ hgen σ h_le_hyp_13238 h_ne_zero_hyp_1246 F Algebraic2 z (e (.ofMul P)) ((he P _).2 hz) ((hσ P).1 hP)
  have hQe : e (.ofMul (e.symm Q').toMul) = Q' := by rw [ofMul_toMul, AddEquiv.apply_symm_apply]
  refine ⟨matrixLinearDef_40 e H', (Set.Finite.mem_toFinset _).2 ⟨H', h_lt_hyp_1960, rfl⟩, (e.symm Q').toMul, F'.restrictScalars ℚ, hF',
    fun l => y l, fun x hx => F'.algebraMap_mem ⟨x, hx⟩, (he _ _).1 (by rw [hQe]; exact hQ'), ?_, fun b hb => ?_, ?_, ?_⟩
  · rw [schemes_curves_iff_of_ideal_scheme_lem_32, ofMul_mul, ofMul_inv, map_add, map_neg, hQe, neg_add_eq_sub]
    exact hPQ
  · rw [hσ, ofMul_mul, map_add, hQe]
    exact hon _ ((schemes_curves_iff_of_ideal_scheme_lem_32 e H' b).1 hb)
  · calc finrank ℚ (F'.restrictScalars ℚ) = finrank ℚ F * finrank F F' := (finrank_mul_finrank ℚ F F').symm
      _ ≤ α g * finrank ℚ F := by rw [mul_comm]; exact Nat.mul_le_mul_right _ IsPolyCoeffNatDegLePred6
  · rw [← artin_galois_eq_lem_256 hΛ]
    exact h_eq_hyp_7622

end AbelianSetting.SchemesCurvesNs232
