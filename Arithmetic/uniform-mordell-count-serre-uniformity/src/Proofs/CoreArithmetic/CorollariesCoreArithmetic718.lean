module
public import Proofs.ArtinGalois.CorollariesFinrankPrimeStruct18
public import Proofs.AbelianHeights.CoreArithmeticNs3564FinrankMatrixPrime

@[expose] public section

namespace Corollaries

open AbcStatement CoreArithmeticNs3564

theorem core_arithmetic_prop_lem_718 (hκ : CoreArithmeticNs1998) (hρ : MatrixLinearNs2628) (hM : IsMatrixPrimeZmodExistsPred6)
    (hL : IsDiscrCoeffSumExistsPred) (hI : CombinatoricsGraphValuesNs4) (hC : IsSubmoduleCoeffAbsExistsPred) (hT : IsPrimeCoeffSumExistsPred)
    (hE : IsNormExistsPred78) (hG : ZetaLSeriesNs34) (hχ : CombinatoricsGraphNs78) (hV : IsAbelianHeightsEqPred704)
    (hF : IsAbelianHeightsEqPred614) (hP : AbelianHeightsLoopNs2) (hB : IsPrimeCardZmodLePred2) (hW : IsMatrixPrimeNormLePred)
    (hU : IsPrimeNormAbsExistsPred) (hA : CombinatoricsGraphNs414) (hθ : IsAbelianHeightsEqPred276) (hN : IsAbelianHeightsEqPred420)
    (hR : IsAbelianHeightsEqPred812) (loop : AbelianHeightsStruct120) (change : AbelianHeightsStruct228) (basis : PrimeProdZmodStruct)
    (group : IsSurjIffPred2) (ratio : PrimeSpectrumPrimeStruct4) : MatrixPrimeZmodStruct16 ∧ FinrankPrimeStruct10 :=
  have hg := hG hC hT hM group basis
  ⟨hg, hR (hθ hκ hρ hM (hI hL) hC hE hg (hF (hV hχ) hM (hI hL)) (hP loop change basis hg hκ hρ hE)
    (hA hB hW hU)) (hN ratio basis change hg hκ hρ hE)⟩

theorem core_arithmetic_prop_lem_1074 (hS : ArtinGaloisNs2160) (hM : IsAbelianHeightsEqPred936) (hN : MatrixLinearNs2258)
    (hE : AbelianHeightsNs500) (hI : AbelianHeightsStruct8) (hΛ : AbelianHeightsNs540) (hH : IsExpNormAbsNeZeroPred)
    (hC : IsAbelianHeightsEqPred354) (hD : IsAbelianHeightsEqPred356) (hV : IsAbelianHeightsEqPred1182) (hR : TensorLiouvilleNs20)
    (hF : IsAbelianHeightsEqPred60) (hP : AbelianHeightsNs464) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred674) (hL : AbelianHeightsNs434)
    (strip : CombinatoricsGraphNs1050) (matrix_linear_eq_lem_10600 : IsMatrixLinearLePred108) (h_step_hyp_2676 : AbelianHeightsNs336) (box : CombinatoricsGraphNs680)
    (hA : CoreArithmeticNs1338) (zero : IsPrimeSuppAbsExistsPred) (deriv_norm_eventually_lem : IsAbelianHeightsExistsPred252) (short : IsNormNeZeroPred2)
    (group : IsSurjIffPred2) (basis : PrimeProdZmodStruct) (dichotomy : IsMatrixPrimeCardExistsPred4)
    (dickson : IsMatrixDetPrimeExistsPred4) : IsZmodEqPred26 :=
  have hd := hD group short hH hI (hC deriv_norm_eventually_lem group short hΛ hH)
  hE (hM deriv_norm_eventually_lem group basis (hS dichotomy dickson))
    (hL hΛ short hd (hV hH hd) (hF hR hΛ) (matrix_eq_zero_lem_168 hP hd) (hA strip matrix_linear_eq_lem_10600 (h_step_hyp_2676 hΛ) box) zero) hN

theorem core_arithmetic_eq_lem_3314 (hS : IsArtinGaloisLePred48) (hI : FinrankPrimeStruct4)
    (hF : DiscrPrimeStruct6) (hE : IsZmodEqPred26) (A : ℕ → ℕ) (hA : ∀ d, ArtinGaloisNs1958 d (1 / 100) (A d)) :
    DiscrFinrankPrimeStruct8 (fun d D => linearRecurrenceDef_70 (10 ^ 700) 120 d (A d) D) ∧
      IsPrimeNeZeroPred32 (linearRecurrenceDef_70 (10 ^ 700) 120 1 (A 1) 1) :=
  hS hI hF _ _ A (le_trans (by norm_num : 360 ≤ 10 ^ 3) (Nat.pow_le_pow_right (by norm_num) (by norm_num)))
    (by norm_num) hE.1 hA

end Corollaries
