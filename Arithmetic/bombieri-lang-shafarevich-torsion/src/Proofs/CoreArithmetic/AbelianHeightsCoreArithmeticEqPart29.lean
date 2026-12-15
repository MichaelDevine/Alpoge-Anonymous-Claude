import Proofs.CoreArithmetic.CoreArithmeticNs2256CoreArithmetic1314
import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmeticLt
import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmetic2876
import Proofs.MatrixLinear.AbelianHeightsMatrixMatrix188
import Proofs.MatrixLinear.AbelianHeightsMatrixDetLe
import Proofs.MatrixLinear.AbelianHeightsMatrixLinearEqPart24
import Proofs.MatrixLinear.AbelianHeightsAbsSumLePart5
import Proofs.CoreArithmetic.AbelianHeightsMatrixEq352Part2
import Proofs.PolynomialRings.AbelianHeightsExpEq114Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3868CoreArithmetic2114
import Proofs.PolynomialRings.AbelianHeightsPolynomialRingsDvd
import Proofs.WittSubspace.WittSubspaceNs1154WittSubspace1048
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisNePart2
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmeticEqPart20
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart43
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart73
import Proofs.CoreArithmetic.CoreArithmeticNs2522ComputableLe28
import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticLtPart5
import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic3830
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRings1450
import Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisExists
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesExistsPart4
import Proofs.SchemesCurves.CoreArithmeticNs2522SchemesCurvesFrequently

namespace Arithmetic2.AbelianHeights

open CoreArithmeticNs3868

theorem core_arithmetic_eq_lem_1596 :
    IsCoreArithmeticLtPred30 (fun g => 4 * CoreArithmeticNs2522.coreArithmeticDef_1530 g) CoreArithmeticNs2522.coreArithmeticDef_1120
      (fun g _ => 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g) := by
  intro g
  refine ⟨by unfold CoreArithmeticNs2522.coreArithmeticDef_1530; positivity, fun M hM hd => ?_⟩
  have hL : CoreArithmeticNs2522.coreArithmeticDef_1530 g ≤ M := Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)
  have h₄ : 4 ∣ M := (dvd_mul_right _ _).trans hd
  have h₂ : Even M := even_iff_two_dvd.2 (.trans (by decide) h₄)
  exact ⟨by positivity, CoreArithmeticNs2522.polynomial_rings_prop_lem_1450 hL h₂,
    CoreArithmeticNs2522.artin_galois_exists_lem_384 hM h₄, CoreArithmeticNs2522.polynomial_rings_ne_zero_lem_334 hM h₂⟩

theorem core_arithmetic_lt_lem_84 (g : ℕ) :
    0 < CoreArithmeticNs2522.polynomialRingsDef_48 g ∧ ∀ M : ℕ, 0 < M → CoreArithmeticNs2522.polynomialRingsDef_48 g ∣ M →
      IsMvpolyPolyIdealExistsPred6 g M :=
  ⟨matrix_exists_lem_288 g, fun _ hM hd _ hτ L _ _ i y hy hζ =>
    (polynomial_rings_prop_of_matrix_lem_24 hM hd hτ L i y hy hζ).ge⟩

theorem core_arithmetic_le_lem_2998 : IsPolynomialRingsLtPred88 coreArithmeticDef_764 :=
  core_arithmetic_prop_lem_690 abs_eq_lem_1164 matrix_linear_eq_lem_1346
    matrix_linear_eq_lem_2070

theorem core_arithmetic_eq_lem_25008 {k : ℕ → ℕ} (hk : IsMvpolyPolyMatrixExistsPred164 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : IsMvpolyPolyMatrixEqZeroPred6 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → IsMatrixExistsPred88 g (coreArithmeticDef_764 g) M)
    {IsIdealMemPred2 : ℕ → ℕ} (witt_subspace_eq_lem_1574 : ∀ g, 0 < IsIdealMemPred2 g ∧ IsContMatrixAbsExistsPred g 2 (IsIdealMemPred2 g))
    {coreArithmeticDef_2592 : ℕ → ℕ} (hKs : ∀ g, 0 < coreArithmeticDef_2592 g ∧ IsMatrixDetLtPred4 g (coreArithmeticDef_2592 g))
    {h_step_hyp_24636 : ℕ → ℕ} {MatrixLinearNs1910 : ℕ → ℕ → ℕ} (h_step_hyp_10350 : IsPolynomialRingsLtPred38 h_step_hyp_24636 MatrixLinearNs1910) :
    IsArtinGaloisLtPred34 (coreArithmeticDef_1826 k m coreArithmeticDef_1654 B
      (fun g => matrixLinearDef_234 g (coreArithmeticDef_764 g)) IsIdealMemPred2 coreArithmeticDef_2592 CoreArithmeticNs2522.polynomialRingsDef_48 h_step_hyp_24636) MatrixLinearNs1910 :=
  core_arithmetic_prop_lem_2876 CoreArithmeticNs2522.core_arithmetic_prop_lem_3830.2.2.1 CoreArithmeticNs2522.core_arithmetic_prop_lem_3830.2.2.2.2.2.1
    CoreArithmeticNs2522.core_arithmetic_prop_lem_3830.2.2.2.2.1 WittSubspaceNs1154.witt_subspace_eq_lem_2032
    WittSubspaceNs1154.witt_subspace_eq_lem_2102 hk hm
    (core_arithmetic_prop_lem_2370 abs_eq_lem_1164 matrix_linear_eq_lem_1346
      matrix_linear_eq_lem_2070 matrix_linear_prop_lem_790
      core_arithmetic_eq_lem_8640)
    core_arithmetic_le_lem_2998 hB
    (fun g _ hM => polynomial_rings_eq_lem_7298 g (coreArithmeticDef_764 g) (core_arithmetic_le_lem_2998 g).1 _ hM)
    witt_subspace_eq_lem_1574 hKs core_arithmetic_lt_lem_84 h_step_hyp_10350


noncomputable def coreArithmeticDef_2638 (k : ℕ → ℕ) (m : ℕ → ℕ → ℕ → ℕ) (B IsIdealMemPred2 coreArithmeticDef_2592 h_step_hyp_24636 : ℕ → ℕ) (g : ℕ) : ℕ :=
  coreArithmeticDef_1826 k m coreArithmeticDef_1654 B
      (fun g => matrixLinearDef_234 g (coreArithmeticDef_764 g)) IsIdealMemPred2 coreArithmeticDef_2592 CoreArithmeticNs2522.polynomialRingsDef_48 h_step_hyp_24636 g *
    (4 * CoreArithmeticNs2522.coreArithmeticDef_1530 g) * CoreArithmeticNs2522.polynomialRingsDef_48 g

noncomputable def IsCoreArithmeticLePred416 (g _M : ℕ) : ℝ := 1 / 16 * (1 / (2 * (g + 1).factorial)) ^ g

theorem core_arithmetic_eq_lem_2200 {k : ℕ → ℕ} (hk : IsMvpolyPolyMatrixExistsPred164 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : IsMvpolyPolyMatrixEqZeroPred6 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → IsMatrixExistsPred88 g (coreArithmeticDef_764 g) M)
    {IsIdealMemPred2 : ℕ → ℕ} (witt_subspace_eq_lem_1574 : ∀ g, 0 < IsIdealMemPred2 g ∧ IsContMatrixAbsExistsPred g 2 (IsIdealMemPred2 g))
    {coreArithmeticDef_2592 : ℕ → ℕ} (hKs : ∀ g, 0 < coreArithmeticDef_2592 g ∧ IsMatrixDetLtPred4 g (coreArithmeticDef_2592 g))
    {h_step_hyp_24636 : ℕ → ℕ} {MatrixLinearNs1910 : ℕ → ℕ → ℕ} (h_step_hyp_10350 : IsPolynomialRingsLtPred38 h_step_hyp_24636 MatrixLinearNs1910) :
    IsMvpolyPolyFinrankExistsPred14
        (fun g n => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_248 g n *
          (coreArithmeticDef_2638 k m B IsIdealMemPred2 coreArithmeticDef_2592 h_step_hyp_24636 g * coreArithmeticDef_2638 k m B IsIdealMemPred2 coreArithmeticDef_2592 h_step_hyp_24636 g))
        (fun g n M d => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_300 g n M d +
          ⌈logSqrtDef_8 MatrixLinearNs1910 CoreArithmeticNs2522.coreArithmeticDef_1120 IsCoreArithmeticLePred416 g M d⌉₊) ∧
      IsMvpolyPolyMatrixExistsPred86 :=
  ⟨core_arithmetic_eq_lem_10520 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.core_arithmetic_eq_lem_22082
    (core_arithmetic_eq_lem_11258 (core_arithmetic_eq_lem_25008 hk hm hB witt_subspace_eq_lem_1574 hKs h_step_hyp_10350)
      core_arithmetic_eq_lem_1596 (R := CoreArithmeticNs2522.polynomialRingsDef_48) matrix_exists_lem_288
      fun _ _ hM hd => polynomial_rings_prop_lem_82 hM hd),
    core_arithmetic_eq_lem_19624⟩

theorem core_arithmetic_eq_lem_14072 {k : ℕ → ℕ} (hk : IsMvpolyPolyMatrixExistsPred164 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : IsMvpolyPolyMatrixEqZeroPred6 m) {B : ℕ → ℕ}
    (hB : ∀ g M : ℕ, B g ≤ M → IsMatrixExistsPred88 g (coreArithmeticDef_764 g) M)
    {IsIdealMemPred2 : ℕ → ℕ} (witt_subspace_eq_lem_1574 : ∀ g, 0 < IsIdealMemPred2 g ∧ IsContMatrixAbsExistsPred g 2 (IsIdealMemPred2 g))
    {coreArithmeticDef_2592 : ℕ → ℕ} (hKs : ∀ g, 0 < coreArithmeticDef_2592 g ∧ IsMatrixDetLtPred4 g (coreArithmeticDef_2592 g))
    {h_step_hyp_24636 : ℕ → ℕ} {MatrixLinearNs1910 : ℕ → ℕ → ℕ} (h_step_hyp_10350 : IsPolynomialRingsLtPred38 h_step_hyp_24636 MatrixLinearNs1910) :
    IsCoreArithmeticLtPred74 (artinGaloisDef_528
      (fun g n => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_248 g n *
        ((coreArithmeticDef_1826 k m coreArithmeticDef_1654 B
            (fun g => matrixLinearDef_234 g (coreArithmeticDef_764 g)) IsIdealMemPred2 coreArithmeticDef_2592 CoreArithmeticNs2522.polynomialRingsDef_48 h_step_hyp_24636 g *
            (4 * CoreArithmeticNs2522.coreArithmeticDef_1530 g) * CoreArithmeticNs2522.polynomialRingsDef_48 g) *
          (coreArithmeticDef_1826 k m coreArithmeticDef_1654 B
            (fun g => matrixLinearDef_234 g (coreArithmeticDef_764 g)) IsIdealMemPred2 coreArithmeticDef_2592 CoreArithmeticNs2522.polynomialRingsDef_48 h_step_hyp_24636 g *
            (4 * CoreArithmeticNs2522.coreArithmeticDef_1530 g) * CoreArithmeticNs2522.polynomialRingsDef_48 g)))
      (fun g n M d => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_300 g n M d +
        ⌈logSqrtDef_8 MatrixLinearNs1910 CoreArithmeticNs2522.coreArithmeticDef_1120 IsCoreArithmeticLePred416 g M d⌉₊)
      artinGaloisDef_1314 logDef_76) :=
  core_arithmetic_eq_lem_18222 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.core_arithmetic_eq_lem_22082
    (core_arithmetic_eq_lem_25008 hk hm hB witt_subspace_eq_lem_1574 hKs h_step_hyp_10350) core_arithmetic_eq_lem_1596 matrix_exists_lem_288
    (fun _ _ hM hd => polynomial_rings_prop_lem_82 hM hd) CoreArithmeticNs2522.artin_galois_ne_zero_lem_20
    CoreArithmeticNs2522.schemes_curves_exists_lem_4 CoreArithmeticNs2522.schemes_curves_exists_lem_24 CoreArithmeticNs2522.schemes_curves_ne_zero_lem_36
    core_arithmetic_eq_lem_23558 core_arithmetic_eq_lem_7138

theorem core_arithmetic_eq_lem_9820 :
    IsPrimeSpectrumFinrankLePred (fun g n => 8 * Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_248 (8 * g) n)
      (fun g M d => ArtinGaloisNs2628.IsFinrankNeZeroPred (g + M + d))
      (abelianHeightsDef_728 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_300
        (fun g M d => ArtinGaloisNs2628.IsFinrankNeZeroPred (g + M + d)) fun D _ => logDef_30 D) :=
  core_arithmetic_eq_lem_21550 Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.core_arithmetic_eq_lem_22082
    CoreArithmeticNs2522.core_arithmetic_eq_lem_25384

theorem core_arithmetic_eq_lem_18034 : IsMatrixExistsPred188 :=
  core_arithmetic_eq_lem_8680 CoreArithmeticNs2522.core_arithmetic_prop_lem_3830.2.2.2.2.2.1 WittSubspaceNs1154.witt_subspace_eq_lem_2032

theorem core_arithmetic_eq_lem_4540 {k : ℕ → ℕ} (hk : IsMvpolyPolyMatrixExistsPred164 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : IsMvpolyPolyMatrixEqZeroPred6 m)
    {h_step_hyp_24636 : ℕ → ℕ} {MatrixLinearNs1910 : ℕ → ℕ → ℕ} (h_step_hyp_10350 : IsPolynomialRingsLtPred38 h_step_hyp_24636 MatrixLinearNs1910) :
    IsMvpolyPolyFinrankExistsPred14
        (fun g n => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_248 g n *
          (coreArithmeticDef_2638 k m coreArithmeticDef_318 (fun _ => 4) (fun _ => 12) h_step_hyp_24636 g *
            coreArithmeticDef_2638 k m coreArithmeticDef_318 (fun _ => 4) (fun _ => 12) h_step_hyp_24636 g))
        (fun g n M d => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_300 g n M d +
          ⌈logSqrtDef_8 MatrixLinearNs1910 CoreArithmeticNs2522.coreArithmeticDef_1120 IsCoreArithmeticLePred416 g M d⌉₊) ∧
      IsMvpolyPolyMatrixExistsPred86 :=
  core_arithmetic_eq_lem_2200 hk hm (B := coreArithmeticDef_318) core_arithmetic_eq_lem_2198
    core_arithmetic_lt_lem_668
    (core_arithmetic_lt_lem_12 core_arithmetic_eq_lem_18034 WittSubspaceNs1154.witt_subspace_eq_lem_2032) h_step_hyp_10350

theorem core_arithmetic_eq_lem_17462 {k : ℕ → ℕ} (hk : IsMvpolyPolyMatrixExistsPred164 k)
    {m : ℕ → ℕ → ℕ → ℕ} (hm : IsMvpolyPolyMatrixEqZeroPred6 m)
    {h_step_hyp_24636 : ℕ → ℕ} {MatrixLinearNs1910 : ℕ → ℕ → ℕ} (h_step_hyp_10350 : IsPolynomialRingsLtPred38 h_step_hyp_24636 MatrixLinearNs1910) :
    IsCoreArithmeticLtPred74 (artinGaloisDef_528
      (fun g n => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_248 g n *
        ((coreArithmeticDef_1826 k m coreArithmeticDef_1654 coreArithmeticDef_318
            (fun g => matrixLinearDef_234 g (coreArithmeticDef_764 g)) (fun _ => 4) (fun _ => 12)
            CoreArithmeticNs2522.polynomialRingsDef_48 h_step_hyp_24636 g *
            (4 * CoreArithmeticNs2522.coreArithmeticDef_1530 g) * CoreArithmeticNs2522.polynomialRingsDef_48 g) *
          (coreArithmeticDef_1826 k m coreArithmeticDef_1654 coreArithmeticDef_318
            (fun g => matrixLinearDef_234 g (coreArithmeticDef_764 g)) (fun _ => 4) (fun _ => 12)
            CoreArithmeticNs2522.polynomialRingsDef_48 h_step_hyp_24636 g *
            (4 * CoreArithmeticNs2522.coreArithmeticDef_1530 g) * CoreArithmeticNs2522.polynomialRingsDef_48 g)))
      (fun g n M d => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_300 g n M d +
        ⌈logSqrtDef_8 MatrixLinearNs1910 CoreArithmeticNs2522.coreArithmeticDef_1120 IsCoreArithmeticLePred416 g M d⌉₊)
      artinGaloisDef_1314 logDef_76) :=
  core_arithmetic_eq_lem_14072 hk hm (B := coreArithmeticDef_318)
    core_arithmetic_eq_lem_2198 core_arithmetic_lt_lem_668
    (core_arithmetic_lt_lem_12 core_arithmetic_eq_lem_18034 WittSubspaceNs1154.witt_subspace_eq_lem_2032) h_step_hyp_10350

theorem core_arithmetic_eq_lem_20632 :
    IsMvpolyPolyFinrankExistsPred14
        (fun g n => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_248 g n *
          (coreArithmeticDef_2638 CoreArithmeticNs2522.coreArithmeticDef_1608 CoreArithmeticNs2522.coreArithmeticDef_644 coreArithmeticDef_318
              (fun _ => 4) (fun _ => 12) CoreArithmeticNs2522.coreArithmeticDef_1674 g *
            coreArithmeticDef_2638 CoreArithmeticNs2522.coreArithmeticDef_1608 CoreArithmeticNs2522.coreArithmeticDef_644 coreArithmeticDef_318
              (fun _ => 4) (fun _ => 12) CoreArithmeticNs2522.coreArithmeticDef_1674 g))
        (fun g n M d => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_300 g n M d +
          ⌈logSqrtDef_8 CoreArithmeticNs2522.coreArithmeticDef_2858 CoreArithmeticNs2522.coreArithmeticDef_1120
            IsCoreArithmeticLePred416 g M d⌉₊) ∧
      IsMvpolyPolyMatrixExistsPred86 :=
  core_arithmetic_eq_lem_4540 CoreArithmeticNs2522.computable_le_lem_28.1.1 CoreArithmeticNs2522.computable_le_lem_28.1.2.1
    CoreArithmeticNs2522.computable_le_lem_28.1.2.2

theorem core_arithmetic_eq_lem_16980 :
    IsCoreArithmeticLtPred74 (artinGaloisDef_528
      (fun g n => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_248 g n *
        ((coreArithmeticDef_1826 CoreArithmeticNs2522.coreArithmeticDef_1608 CoreArithmeticNs2522.coreArithmeticDef_644
            coreArithmeticDef_1654 coreArithmeticDef_318
            (fun g => matrixLinearDef_234 g (coreArithmeticDef_764 g)) (fun _ => 4) (fun _ => 12)
            CoreArithmeticNs2522.polynomialRingsDef_48 CoreArithmeticNs2522.coreArithmeticDef_1674 g *
            (4 * CoreArithmeticNs2522.coreArithmeticDef_1530 g) * CoreArithmeticNs2522.polynomialRingsDef_48 g) *
          (coreArithmeticDef_1826 CoreArithmeticNs2522.coreArithmeticDef_1608 CoreArithmeticNs2522.coreArithmeticDef_644
            coreArithmeticDef_1654 coreArithmeticDef_318
            (fun g => matrixLinearDef_234 g (coreArithmeticDef_764 g)) (fun _ => 4) (fun _ => 12)
            CoreArithmeticNs2522.polynomialRingsDef_48 CoreArithmeticNs2522.coreArithmeticDef_1674 g *
            (4 * CoreArithmeticNs2522.coreArithmeticDef_1530 g) * CoreArithmeticNs2522.polynomialRingsDef_48 g)))
      (fun g n M d => Arithmetic2.CoreArithmeticNs1306.CoreArithmeticNs2256.coreArithmeticDef_300 g n M d +
        ⌈logSqrtDef_8 CoreArithmeticNs2522.coreArithmeticDef_2858 CoreArithmeticNs2522.coreArithmeticDef_1120
          IsCoreArithmeticLePred416 g M d⌉₊)
      artinGaloisDef_1314 logDef_76) :=
  core_arithmetic_eq_lem_17462 CoreArithmeticNs2522.computable_le_lem_28.1.1 CoreArithmeticNs2522.computable_le_lem_28.1.2.1
    CoreArithmeticNs2522.computable_le_lem_28.1.2.2

end Arithmetic2.AbelianHeights

