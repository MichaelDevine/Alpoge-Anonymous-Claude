import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmeticEq
import Proofs.ArtinGalois.ArtinGaloisNs2176MvpolyPolyCard
import Proofs.CoreArithmetic.MatrixLinearNs2610SubmoduleIff
import Proofs.MatrixLinear.MatrixLinearNs1352Card58
import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmetic222
import Proofs.LinearRecurrence.LinearRecurrenceNs168ComplexAnalytic6
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe
import Proofs.ArtinGalois.CoreArithmeticNs1968ArtinGaloisIff
import Proofs.CoreArithmetic.CoreArithmeticNs1734CoreArithmeticExistsPart3
import Proofs.ArtinGalois.EGaloisIdealNorm

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
namespace PureShimuraBounds.CoreArithmeticNs3352
open PureShimura PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1968 PureShimuraBounds.Y
variable [MvpolyPolyStruct20]
class PolynomialRingsNs2228 : Prop where
  env : ∀ S, IsPrimeExistsPred202 S
  ExpStruct28 : ∀ S, PolynomialRingsNs606.IsMvpolyPolyCoeffLePred12 S
  zmodZmodDef_192 : PolynomialRingsNs606.IsPolynomialRingsExistsPred404
  ch : E.IsGaloisIdealNormIdealExistsPred
  hd : MatrixLinearNs78
  core_arithmetic_eq_lem_13294 : IsArtinGaloisLePred34
  gen : IsCoreArithmeticEqPred1290
  hb : ∀ S, IsPrimeLtPred2 S
  cn : LinearRecurrenceNs168.TensorLiouvilleNs22
  IsNormAbsLtPred : LinearRecurrenceNs168.IsCoprimeEqZeroPred2
  ce : LinearRecurrenceNs168.IsLinearRecurrenceLePred8
namespace CoreArithmeticNs3758
theorem core_arithmetic_eq_lem_19974 (o : CoreArithmeticNs1968.IsInjCoeffExistsPred2) : IsInjCoeffEqZeroPred := fun s a => mvpoly_poly_coeff_ne_zero_lem 9 (o s a) fun R b h => MatrixLinearNs1352.matrix_linear_eq_lem_2426 s R b h a
theorem val_exists_lem_92 (o : CoreArithmeticNs1968.IsArtinGaloisExistsPred68) : IsFinrankIffPred2 := fun s => artin_galois_eq_lem_736 15 (o s) fun _ b h =>
  let ⟨c, a, r, d, e⟩ := ArtinGaloisNs2176.artin_galois_exists_lem_30 (ArtinGaloisNs2176.IsSubmoduleMatrixMatrixIffPred K.CoreArithmeticNs186.polynomial_rings_eq_lem_1386 K.CoreArithmeticNs186.affineHeight coreArithmeticDef_224) s b (s.hH.2.1 ▸ h); ⟨c, a, r, ArtinGaloisNs2270.up d, e⟩
theorem core_arithmetic_eq_lem_14030 (_ : CoreArithmeticNs1968.IsMatrixLinearExistsPred574) : IsMvpolyPolyCoeffNeZeroPred2 := fun d J => ⟨(2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1), ArtinGaloisNs2176.artin_galois_eq_lem_7604 d J⟩
theorem core_arithmetic_eq_lem_1130 (_ : CoreArithmeticNs1968.IsDiscrFinrankLogExistsPred18) : IsDiscrFinrankLogExistsPred36 := fun n => ⟨n * n + n + 4 + (2 * (n + 2) + 3), ArtinGaloisNs2176.artin_galois_eq_lem_7766 n⟩
theorem combinatoricsGraphDef_234 (o : CoreArithmeticNs3962) : IsCoreArithmeticExistsPred448 := fun n l H σ => mvpoly_poly_coeff_ne_zero_lem 9 (o n l H σ) fun R b h => MatrixLinearNs2610.core_arithmetic_eq_lem_16112 o n l H σ R b h.2.2
theorem matrixLinearDef_20 (artinGaloisDef_260 : TensorLiouvilleNs180.IsDetSeparableNormNeZeroPred2) : IsAbsExistsPred148 := fun D => .intro (convexMeasureDef_830 D.n (∑ i, ∑ j, ∑ k, (D.L.c k i j).natAbs))
  (b := by unfold convexMeasureDef_830 IsSumEqPred54 coreArithmeticDef_222 CoreArithmeticNs2564.K; infer_instance) (CoreArithmeticNs3352.matrixLinearDef_20 artinGaloisDef_260 D fun i => Finset.single_le_sum
    (f := fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
end CoreArithmeticNs3758
end PureShimuraBounds.CoreArithmeticNs3352
