import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinear394
import Proofs.ArtinGalois.CoreArithmeticNs3752MvpolyPolyCard
import Proofs.MatrixLinear.ComplexAnalyticNs10SubmoduleEqZero
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearNs1018
import Proofs.MatrixLinear.MatrixLinearNs1676MatrixLinearEqPart3
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3752.Sc]
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1676
open Matrix Complex
open W hiding IsPolynomialRingsEqPred1054 ArtinGaloisNs72 IsMatrixLinearExistsPred224 IsFinrankSubmoduleMatrixEqZeroPred IsLogCardExistsPred10 IsBijExistsPred2 IsMatrixExistsPred16 SchemesCurvesNs922 IsMatrixLinearExistsPred560 IsCardSumExistsPred8 IsLinIndepExistsPred22 IsIdealPrimeExistsPred32 ArtinGaloisStruct224 IsArtinGaloisLePred64 MatrixLinearStruct282 GaloisFinrankStruct2 NormStruct12 IsNormSumProdExistsPred IsCompactNormExistsPred
open CombinatoricsGraphNs1064 (AbelianHeightsNs314 IsAbsPropPred2 CoreArithmeticNs1730 matrixMatrixDef_4 tensorKronecker)
open CoreArithmeticNs3740 hiding IsCoprimeMemPred4 IsMeasurableAbsEqZeroPred IsMatrixLinearExistsPred560 IsLinIndepExistsPred22 IsMatrixLinearEqPred862 IsMatrixLinearExistsPred36
theorem core_arithmetic_eq_lem_15940 (matrix_linear_eq_lem_4540 : PureShimuraBounds.W.ComplexAnalyticNs10.IsSubmoduleEqZeroPred) (hTR : ArtinGaloisNs3102) (h_le_hyp_3118 : ArtinGaloisStruct496) (hFI : IsArtinGaloisExistsPred328) (h_eq_hyp_3928 : WittSubspaceNs386) (hBC : MatrixLinearNs2184) (hHK : MatrixLinearNs1246) : MatrixLinearNs2832 := fun D₀ y₀ t₀ c n => .up (.abelianHeightsDef_120 (j := 892)
  ((matrix_linear_eq_lem_10082 hTR h_le_hyp_3118 hFI h_eq_hyp_3928 hBC hHK D₀ y₀ t₀ c n).imp fun _ ⟨τ, h⟩ => .intro τ (b := ⟨fun _ _ => trivial⟩) h) fun R _ s =>
  ⟨PureShimuraBounds.A 892 R, le_refl (PureShimuraBounds.A 892 R), .intro () (b := ⟨fun _ _ => trivial⟩) ⟨trivial, fun D ι X t a l b e B Z k f linear_recurrence_eq_lem_476 hf i =>
    PureShimuraBounds.W.ComplexAnalyticNs10.core_arithmetic_eq_lem_9206 matrix_linear_eq_lem_4540 (PureShimuraBounds.CoreArithmeticNs3752.artin_galois_iff_lem_370.1 s.1.1.1) s.2.1 hBC hHK c (PureShimuraBounds.CoreArithmeticNs3752.poly_le_lem_50.1 s.1.2.1) (fun i => PureShimuraBounds.CoreArithmeticNs3752.artin_galois_iff_of_matrix_lem.1 (s.1.2.2 i))
      D ι X t a l b e i B Z k f linear_recurrence_eq_lem_476 hf⟩⟩)
end PureShimura.MatrixLinearNs1676
