module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart65
public import Proofs.ArtinGalois.CombinatoricsGraphNs618WittSubspaceNs622
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmeticExists
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLeIdeal
public import Proofs.CoreArithmetic.FieldArtinGaloisMem

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

theorem artin_galois_eq_of_galois_lem_10 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : MatrixLinearNs110) (deg : ConvexMeasureNs62 A)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : deg.IsLogLePred30 2000) (exact : IsPrimeMemPred4 A) (frob : IsMatrixPrimeEqPred4 A) (input : GaloisFinrankStruct4) :
    ∃ h : ConvexMeasureReductionNs L, h.A = A ∧ HEq h.deg deg := by
  classical
  obtain ⟨E, hA, IsPolyCoeffNatDegLePred6⟩ := Ext.core_arithmetic_exists_lem_872 L A deg witt_subspace_eq_of_mvpoly_poly_lem_350 exact frob input
  refine ⟨{ toExt := E
            core_arithmetic_eq_lem_17920 := E.artinGaloisDef_1204
            res := E.artinGaloisDef_402
            artin_galois_eq_lem_5446 := ?_
            polynomial_rings_eq_of_mvpoly_poly_lem_238 := fun p => (E.artinGaloisDef_276 p).a
            convex_measure_prop_lem_1384 := ?_
            artin_galois_mem_of_matrix_lem_14 := ?_
            prop_fld_1974 := ?_
            matrix_sum_eq_lem_206 := fun P s hs {_ _} _ _ t S => E.sum_le_of_matrix_prime_lem P s hs t S }, hA, IsPolyCoeffNatDegLePred6⟩
  · intro p κ _ _ S
    exact E.artin_galois_prop_of_prime_lem_36 p.1.ι _ _ S
  · intro p g κ _ S
    exact E.artin_galois_prop_of_ideal_prime_lem_8 p (E.artinGaloisDef_276 p).val_fld_6550 (E.artinGaloisDef_276 p).ε (E.artinGaloisDef_276 p).hε (E.artinGaloisDef_276 p).prop_fld_734 (E.artinGaloisDef_276 p).hε0
      (E.artinGaloisDef_276 p).hu (E.artinGaloisDef_276 p).hu' (E.artinGaloisDef_276 p).hcard (E.artinGaloisDef_276 p).a (E.artinGaloisDef_276 p).ha g S
  · intro p g κ κ' _ _ t S hS
    exact ArtinGaloisStableNs.artin_galois_mem_of_matrix_lem_14 (E.artinGaloisDef_276 p).val_fld_6550 (E.A.polynomial_rings_eq_of_mvpoly_poly_lem_238 p.1.P) (E.artinGaloisDef_276 p).a (E.artinGaloisDef_276 p).ha g t S hS
  · intro p U hU U' hU'
    exact E.artin_galois_eq_of_ideal_prime_lem_14 p (E.artinGaloisDef_276 p).val_fld_6550 (E.artinGaloisDef_276 p).ε (E.artinGaloisDef_276 p).hε (E.artinGaloisDef_276 p).prop_fld_734 (E.artinGaloisDef_276 p).hε0
      (E.artinGaloisDef_276 p).hu (E.artinGaloisDef_276 p).hu' (E.artinGaloisDef_276 p).hcard U U' hU hU'

end AnalyticZeroFree.Field
