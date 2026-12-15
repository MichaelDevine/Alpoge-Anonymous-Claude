module
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart24
public import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix292Part3
public import Proofs.CoreArithmetic.AbelianHeightsMatrix752Part3
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart3
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyEqPart11
public import Proofs.MatrixLinear.AbelianHeightsMatrix108
public import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart10
public import Proofs.PolynomialRings.AbelianHeightsCardEq342Part3
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsEqPart28
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLtPart3
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLtPart6
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart45
public import Proofs.WittSubspace.CoreArithmeticNs3868WittSubspaceEq
public import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsSubsetPart2
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyEqPart5
public import Proofs.PolynomialRings.AbelianHeightsMatrix156
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart35
public import Proofs.MatrixLinear.AbelianHeightsMatrixExists28Part2
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPoly362
public import Proofs.PolynomialRings.AbelianHeightsContMatrixMatrixPart2
public import Proofs.WittSubspace.AbelianHeightsPolyCoeffEqPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmeticLtPart2
public import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmeticLt

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs3868

open Arithmetic2.AbelianHeights

theorem core_arithmetic_prop_lem_2876
    (hBD : IsMvpolyPolyWeightedHomogExistsPred6) (h_step_hyp_17834 : IsMatrixExistsPred238) (h_step_hyp_26088 : IsMatrixExistsPred10)
    (h_le_hyp_5604 : IsMatrixNeZeroPred4) (h_step_hyp_60528 : IsLinIndepMatrixDerivLtPred)
    {k : ℕ → ℕ} (hk : IsMvpolyPolyMatrixExistsPred164 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : IsMvpolyPolyMatrixEqZeroPred6 m) {SchemesCurvesNs922 : ℕ → ℕ}
    (h_step_hyp_39566 : ∀ g, 0 < SchemesCurvesNs922 g ∧ ∀ M : ℕ, 0 < M → SchemesCurvesNs922 g ∣ M → IsMatrixExistsPred184 g M)
    {c : ℕ → ℝ} (hc : IsPolynomialRingsLtPred88 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → IsMatrixExistsPred88 g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → IsMatrixExpNormExistsPred2 g (c g) M) {IsIdealMemPred2 : ℕ → ℕ}
    (witt_subspace_eq_lem_1574 : ∀ g, 0 < IsIdealMemPred2 g ∧ IsContMatrixAbsExistsPred g 2 (IsIdealMemPred2 g)) {coreArithmeticDef_2592 : ℕ → ℕ}
    (hKs : ∀ g, 0 < coreArithmeticDef_2592 g ∧ IsMatrixDetLtPred4 g (coreArithmeticDef_2592 g)) {CoreArithmeticNs3500 : ℕ → ℕ}
    (h_lt_hyp_576 : ∀ g, 0 < CoreArithmeticNs3500 g ∧ ∀ M : ℕ, 0 < M → CoreArithmeticNs3500 g ∣ M → IsMvpolyPolyIdealExistsPred6 g M)
    {h_step_hyp_24636 : ℕ → ℕ} {D : ℕ → ℕ → ℕ} (h_step_hyp_10350 : IsPolynomialRingsLtPred38 h_step_hyp_24636 D) :
    IsArtinGaloisLtPred34 (coreArithmeticDef_1826 k m SchemesCurvesNs922 B B' IsIdealMemPred2 coreArithmeticDef_2592 CoreArithmeticNs3500 h_step_hyp_24636) D :=
  core_arithmetic_prop_lem_3976 polynomial_rings_eq_lem_1378
    matrix_linear_dvd_lem_66 core_arithmetic_eq_lem_2758
    core_arithmetic_prop_lem_3618 polynomial_rings_dvd_lem_42
    matrix_linear_dvd_lem_22 matrix_linear_eq_lem_3588 polynomial_rings_eq_lem_6664
    polynomial_rings_eq_lem_560 core_arithmetic_dvd_lem_120 core_arithmetic_eq_lem_18180
    core_arithmetic_eq_lem_25174 witt_subspace_eq_lem_1534 polynomial_rings_eq_lem_3190
    polynomial_rings_eq_lem_2636 polynomial_rings_eq_lem_820
    core_arithmetic_eq_lem_8280 matrix_linear_eq_lem_2174
    polynomial_rings_eq_lem_6008 polynomial_rings_prop_lem_1394
    witt_subspace_prop_lem_836
    hBD h_step_hyp_17834 h_step_hyp_26088 h_le_hyp_5604 h_step_hyp_60528 hk hm h_step_hyp_39566 hc hB hB' witt_subspace_eq_lem_1574 hKs h_lt_hyp_576 h_step_hyp_10350

theorem core_arithmetic_prop_lem_266 {M₁ : ℕ → ℕ → ℕ} {C₁ : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hθ : IsLogHeightDiscrFinrankLePred2 M₁ C₁)
    (hBD : IsMvpolyPolyWeightedHomogExistsPred6) (h_step_hyp_17834 : IsMatrixExistsPred238) (h_step_hyp_26088 : IsMatrixExistsPred10)
    (h_le_hyp_5604 : IsMatrixNeZeroPred4) (h_step_hyp_60528 : IsLinIndepMatrixDerivLtPred)
    {k : ℕ → ℕ} (hk : IsMvpolyPolyMatrixExistsPred164 k) {m : ℕ → ℕ → ℕ → ℕ}
    (hm : IsMvpolyPolyMatrixEqZeroPred6 m) {SchemesCurvesNs922 : ℕ → ℕ}
    (h_step_hyp_39566 : ∀ g, 0 < SchemesCurvesNs922 g ∧ ∀ M : ℕ, 0 < M → SchemesCurvesNs922 g ∣ M → IsMatrixExistsPred184 g M)
    {c : ℕ → ℝ} (hc : IsPolynomialRingsLtPred88 c) {B B' : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → IsMatrixExistsPred88 g (c g) M)
    (hB' : ∀ g M : ℕ, B' g ≤ M → IsMatrixExpNormExistsPred2 g (c g) M) {IsIdealMemPred2 : ℕ → ℕ}
    (witt_subspace_eq_lem_1574 : ∀ g, 0 < IsIdealMemPred2 g ∧ IsContMatrixAbsExistsPred g 2 (IsIdealMemPred2 g)) {coreArithmeticDef_2592 : ℕ → ℕ}
    (hKs : ∀ g, 0 < coreArithmeticDef_2592 g ∧ IsMatrixDetLtPred4 g (coreArithmeticDef_2592 g)) {CoreArithmeticNs3500 : ℕ → ℕ}
    (h_lt_hyp_576 : ∀ g, 0 < CoreArithmeticNs3500 g ∧ ∀ M : ℕ, 0 < M → CoreArithmeticNs3500 g ∣ M → IsMvpolyPolyIdealExistsPred6 g M)
    {h_step_hyp_24636 : ℕ → ℕ} {MatrixLinearNs1910 : ℕ → ℕ → ℕ} (h_step_hyp_10350 : IsPolynomialRingsLtPred38 h_step_hyp_24636 MatrixLinearNs1910)
    {L₂ R : ℕ → ℕ} {δ : ℕ → ℕ → ℕ} {b : ℕ → ℕ → ℝ} (hT : IsCoreArithmeticLtPred30 L₂ δ b)
    (hR : ∀ g, 0 < R g) (hC : ∀ (g M : ℕ) (hM : 0 < M), R g ∣ M → IsMvpolyPolyMatrixExistsPred18 g M hM)
    {CoreArithmeticNs2824 : ℕ → ℕ → ℕ → ℕ} (hD : IsPrimeSpectrumFinrankMatrixExistsPred CoreArithmeticNs2824) (hb : IsMatrixLtPred26)
    (hgen : IsMatrixLtPred40) (h_step_hyp_10650 : MatrixDetStruct26) :
    IsPrimeSpectrumIdealNormIdealLePred6 (artinGaloisDef_528
      (fun g n => M₁ g n * ((coreArithmeticDef_1826 k m SchemesCurvesNs922 B B' IsIdealMemPred2 coreArithmeticDef_2592 CoreArithmeticNs3500 h_step_hyp_24636 g * L₂ g * R g) *
        (coreArithmeticDef_1826 k m SchemesCurvesNs922 B B' IsIdealMemPred2 coreArithmeticDef_2592 CoreArithmeticNs3500 h_step_hyp_24636 g * L₂ g * R g)))
      (fun g n M d => C₁ g n M d + ⌈logSqrtDef_8 MatrixLinearNs1910 δ b g M d⌉₊) CoreArithmeticNs2824 logDef_76) :=
  core_arithmetic_eq_lem_352 hθ
    (core_arithmetic_prop_lem_2876 hBD h_step_hyp_17834 h_step_hyp_26088 h_le_hyp_5604 h_step_hyp_60528 hk hm h_step_hyp_39566 hc hB hB' witt_subspace_eq_lem_1574 hKs h_lt_hyp_576
      h_step_hyp_10350)
    hT hR hC hD hb hgen h_step_hyp_10650

end Arithmetic2.AbelianHeights.CoreArithmeticNs3868
