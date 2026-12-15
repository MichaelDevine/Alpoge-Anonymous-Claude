module
public import Proofs.ArtinGalois.TensorLiouvilleTellNsLinearRecurrenceEq
public import Proofs.PolynomialRings.PolynomialRingsNs1948CombinatoricsGraphLe
public import Proofs.MatrixLinear.MatrixLinearNs710CombinatoricsGraphEq
public import Proofs.ArtinGalois.ArtinGaloisValuesNs6ValuesPolynomialRingsEq
public import Proofs.WittSubspace.TensorLiouvilleTellNsAbelianHeightsLePart2
public import Proofs.MatrixLinear.TensorLiouvilleTellNsValuesPolynomialRingsEqPart2
public import Proofs.WittSubspace.TensorLiouvilleTellNsPointArtinGaloisMemPart2
public import Proofs.WittSubspace.TensorLiouvilleTellNsWittSubspaceMvpoly
public import Proofs.AbelianHeights.TensorLiouvilleTellNsMvpolyPolySupp
public import Proofs.WittSubspace.TensorLiouvilleTellNsAbelianHeightsLePart3
public import Proofs.ArtinGalois.TensorLiouvilleTellNsArtinGaloisEq
public import Proofs.AbelianHeights.TensorLiouvilleTellNsAbelianHeightsLePart2
public import Proofs.PolynomialRings.TensorLiouvilleTellNsPolynomialRingsEq

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1728
open Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs

structure WittSubspaceNs1034 : Prop where
  minpoly : FinrankCoeffStruct
  tower : ArtinGaloisNs494
  val_fld_1488 : SchemesCurvesNs486
  pole : IsWittSubspaceEqPred1056
  sum : IsWittSubspaceEqPred1090
  core_arithmetic_eq_lem_20278 : PolynomialRingsNs336
  val_fld_6622 : IsWittSubspaceEqPred380
  frames : IsWittSubspaceEqPred1066
  quot : IsWittSubspaceEqPred646
  sum_eq_lem_2612 : IsWittSubspaceEqPred818
  field : IsWittSubspaceEqPred1244
  val_fld_930 : IsWittSubspaceEqPred284
  core_arithmetic_eq_of_log_lem_2 : IsWittSubspaceEqPred1310

theorem core_arithmetic_prop_lem_2590 : WittSubspaceNs1034 where
  minpoly := artin_galois_eq_lem_6312
  tower := polynomial_rings_eq_lem_3080
  val_fld_1488 := schemes_curves_eq_lem_874
  pole := artin_galois_eq_lem_9134
  sum := witt_subspace_eq_lem_3164
  core_arithmetic_eq_lem_20278 := core_arithmetic_le_lem_2924
  val_fld_6622 := witt_subspace_eq_lem_3358
  frames := witt_subspace_le_lem_834
  quot := abelian_heights_le_lem_824
  sum_eq_lem_2612 := witt_subspace_eq_lem_3016
  field := artin_galois_eq_lem_9948
  val_fld_930 := abelian_heights_eq_lem_2500
  core_arithmetic_eq_of_log_lem_2 := polynomial_rings_eq_lem_2780

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1728
