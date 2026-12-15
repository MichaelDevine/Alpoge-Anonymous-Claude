import Proofs.CoreArithmetic.CoreArithmeticNs190ComputableEqPred148
import Proofs.AbelianHeights.CoreArithmeticNs190LogCoprimeLt
import Proofs.PolynomialRings.EAuxiliaryConstant

namespace Arithmetic2.E.CoreArithmeticNs190
open Arithmetic2.WittSubspaceNs70

theorem core_arithmetic_eq_lem_17606 (hP : IsCoreArithmeticEqPred2144) (hC : ComputableStruct6) (hK : IsComputableEqPred148) (hA : IsComputableEqPred20) : Arithmetic2.E.IsComputableEqPred40 := by
  intro blockSize cF h_step_hyp_46146 hcF hO hF h_coeff_nat_deg_eq_hyp hG h_step_hyp_21358 h_step_hyp_10860
  obtain ⟨s, supp_coeff_eq_lem_2, kf, hmf, hkf, hc⟩ := h_step_hyp_21358
  obtain ⟨F, hFc, hF'⟩ := h_step_hyp_10860
  have hk : Computable₂ fun d t => polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t)) :=
    hK hP hC s supp_coeff_eq_lem_2 kf hmf hkf
  have hS : Computable₂ fun d t => blockSize (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t))) :=
    h_step_hyp_46146.comp₂ hk
  have matrix_eq_zero_lem_168 : Computable₂ fun d t => F (blockSize (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t)))) :=
    hFc.comp₂ hS
  have hJ1 := (hC (ℕ × ℕ) _ _ matrix_eq_zero_lem_168 (Computable.const 1)).1
  have hQ : Computable₂ fun d t => (F (blockSize (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t)))) + 1) *
      blockSize (polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t))) := (hC (ℕ × ℕ) _ _ hJ1 hS).2.1
  refine ⟨_, hA hP hC cF _ _ hcF matrix_eq_zero_lem_168 hQ, fun d t => ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact core_arithmetic_eq_zero_lem_680 _ _
  obtain ⟨h1, h2, h3, h4⟩ := card_le_lem_1086 s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t)) hd (core_arithmetic_le_lem_4364 d t)
  obtain ⟨k, hk⟩ : ∃ k, k = polynomial_rings_eq_lem_3802 d (matrixLinearDef_1332 d t) s (idealNormIdealDiscrDef_2 s d t) (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t)) := ⟨_, rfl⟩
  rw [← hk] at h1 h2 h3 h4
  have hs := hO.1 k
  have h_le_hyp_916 : k ≤ blockSize k := le_trans (by nlinarith) hs
  have h_eq_hyp_5490 := hF' (ArtinGaloisFramesNs (matrixLinearDef_1332 d t) × Fin d) (Fin 7 × Fin d) Unit (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t) + 1) (d + 1) (blockSize k)
    (by rw [Fintype.card_prod, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h1 (show d ≤ k by omega)])
    (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; nlinarith [Nat.mul_le_mul h2 (show d ≤ k by omega)])
    (by rw [Fintype.card_unit]; omega) (Nat.succ_pos _) (h4.trans h_le_hyp_916) (h3.trans h_le_hyp_916)
  have h_mem_hyp_2236 := hO.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3 h_eq_hyp_5490
  rw [hk] at h_mem_hyp_2236
  exact hG cF hF h_coeff_nat_deg_eq_hyp s (supp_coeff_eq_lem_2 (idealNormIdealDiscrDef_2 s d t)) (kf (idealNormIdealDiscrDef_2 s d t)) d t _ _ hd (hc _) h_mem_hyp_2236

theorem core_arithmetic_prop_lem_2260 (hP : IsCoreArithmeticEqPred2144) (hH : IsLogCoprimeLtPred) (hV : IsPrimeSpectrumIdealNormIdealIffPred) (hI : IsPrimeSpectrumIdealNormIdealEqPred) (hN : IsAbelianHeightsEqPred908) (hQ : IsAbelianHeightsLePred56) :
    Arithmetic2.E.IsPolynomialRingsEqPred642 := by
  rintro ⟨A, hA, h⟩
  refine ⟨fun n => 3 ^ A 1 n, hP.to_comp.comp (Computable.const 3) (hA.comp (Computable.const 1) Computable.id),
    fun n => ?_⟩
  exact hQ hH (hN hV hI) _ (A 1 n) (by positivity) (h 1 n)

end Arithmetic2.E.CoreArithmeticNs190
