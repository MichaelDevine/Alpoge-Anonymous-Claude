import Proofs.CoreArithmetic.WittSubspaceNs66DiscrLogAbs
import Proofs.CoreArithmetic.OneCoreArithmeticEqPart2
import Proofs.WittSubspace.OneWittSubspaceEq
import Proofs.WittSubspace.OneIdealNeZero
import Proofs.AbelianHeights.OneAbelianHeights492
import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart3
import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLePart2
import Proofs.PolynomialRings.ArtinGaloisNs2960InjEq554
import Proofs.CoreArithmetic.ArtinGaloisNs2960CoreArithmeticLe
import Proofs.CoreArithmetic.ArtinGaloisNs2960PolyNatDeg
import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsEq
import Proofs.CombinatoricsGraph.ArtinGaloisNs2960CardCoeffNorm
import Proofs.PolynomialRings.ArtinGaloisNs2960PolynomialRingsLe
import Proofs.CoreArithmetic.AbcStatementSharpInequalityAll

namespace Arithmetic2.One
open Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm

theorem core_arithmetic_eq_lem_6200 (model : IsWittSubspaceEqPred100) : CoreArithmeticStruct30 :=
  ⟨polynomial_rings_eq_lem_1288, polynomial_rings_eq_lem_7356, witt_subspace_eq_lem_3242, card_le_lem_790, model, abelian_heights_eq_lem_2256⟩

open Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960 in
theorem core_arithmetic_eq_lem_14656 : ArtinGaloisConstantsNs2 PolynomialRingsNs70.IsArtinGaloisLePred164 := fun _ _ _ _ _ _ S hd hX hdb hrel =>
  PolynomialRingsNs70.artin_galois_nonempty_lem_22 polynomial_rings_lt_lem_240 combinatorics_graph_eq_lem_1352 polynomial_rings_eq_lem_4200 core_arithmetic_le_lem_694 nat_deg_eq_lem_72
    (combinatorics_graph_eq_lem_4220 combinatorics_graph_eq_lem_1352 (norm_le_lem_780 polynomial_rings_eq_lem_4200)) (fun _ => le_rfl) S hd hX hdb hrel

theorem core_arithmetic_iff_lem_462 (step : CoreArithmeticNs24) : AbcStatement.SharpInequalityAllDegrees := fun d n F _ _ hF x h0 h1 =>
  (core_arithmetic_eq_lem_3342 core_arithmetic_eq_lem_14656 WittSubspaceWeightNs10.ArtinGaloisNs2960.log_lt_of_finrank_lem WittSubspaceWeightNs10.ArtinGaloisNs2960.polynomial_rings_eq_lem_6968
    step d n F hF x h0 h1).trans (add_le_add le_rfl (Nat.cast_le.2 (core_arithmetic_le_lem_5260 d n)))

theorem core_arithmetic_iff_lem_876 : AbcStatement.SharpInequalityAllDegrees ↔ AbcStatement.IsMvpolyPolyEqPred12 := Iff.rfl

end Arithmetic2.One
