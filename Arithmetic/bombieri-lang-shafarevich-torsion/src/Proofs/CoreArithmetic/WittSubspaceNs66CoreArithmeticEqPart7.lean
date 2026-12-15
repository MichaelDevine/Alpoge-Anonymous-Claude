import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticEqPart4
import Proofs.ArtinGalois.PolynomialRingsNs52ArtinGalois2536
import Proofs.CombinatoricsGraph.WittSubspaceNs66SizeMvpolyPolySupp
import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticLe
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceLe
import Proofs.WittSubspace.WittSubspaceNs66CoeffEqZero
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceLePart2
import Proofs.CoreArithmetic.WittSubspaceNs66AbsLe356
import Proofs.CoreArithmetic.WittSubspaceNs66CoreArithmeticLePart2
import Proofs.CombinatoricsGraph.WittSubspaceNs66ArtinGaloisLe
import Proofs.WittSubspace.WittSubspaceNs66WittSubspace728
import Proofs.WittSubspace.WittSubspaceNs66PolynomialRingsEq
import Proofs.WittSubspace.WittSubspaceNs66WittMvpolyPoly
import Proofs.WittSubspace.WittSubspaceNs66PolynomialRingsLe
import Proofs.CombinatoricsGraph.WittSubspaceNs66CombinatoricsGraphLe
import Proofs.WittSubspace.WittSubspaceNs66WittSubspaceMvpolyPart2
import Proofs.CombinatoricsGraph.WittSubspaceNs66CoreArithmeticLe
import Proofs.CoreArithmetic.WittSubspaceNs66AbsLe2340
import Proofs.MatrixLinear.WittSubspaceNs66CombinatoricsGraphLe
import Proofs.PolynomialRings.WittSubspaceNs66MonomialPolynomialRingsEq
import Proofs.PolynomialRings.WittSubspaceNs66PolynomialRingsLePart2
import Proofs.PolynomialRings.WittSubspaceNs66LawsMvpolyPolySupp
import Proofs.WittSubspace.WittSubspaceNs66LawsWittSubspaceWitt
import Proofs.PolynomialRings.WittSubspaceNs66NormMvpolyPolySupp
import Proofs.WittSubspace.WittSubspaceNs66DiscrAbsLe
import Proofs.CoreArithmetic.Arithmetic2Prime
import Proofs.CoreArithmetic.Arithmetic2CoreArithmetic326
import Proofs.AbelianHeights.PolynomialRingsNs52AbelianHeightsEq

namespace Arithmetic2.V.WittSubspaceNs66
open Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.PolynomialRingsNs52

theorem core_arithmetic_eq_lem_7722 : CombinatoricsGraphNs718 :=
  ⟨CombinatoricsGraphNs718.combinatorics_graph_eq_lem_1580, CombinatoricsGraphNs718.PolynomialRingsNs704, CombinatoricsGraphNs718.MatrixLinearAppendNs,
    CombinatoricsGraphNs718.matrix_linear_eq_lem_8344, CombinatoricsGraphNs718.artin_galois_eq_lem_3990, CombinatoricsGraphNs718.witt_subspace_le_lem_522,
    CombinatoricsGraphNs718.combinatorics_graph_le_lem_216, CombinatoricsGraphNs718.polynomial_rings_eq_lem_5378, CombinatoricsGraphNs718.polynomial_rings_le_lem_354,
    CombinatoricsGraphNs718.polynomial_rings_eq_lem_1302, CombinatoricsGraphNs718.witt_subspace_eq_lem_1834, CombinatoricsGraphNs718.witt_subspace_eq_lem_934⟩

theorem core_arithmetic_lt_lem_622 (a : ℕ) : IsMvpolyPolyIdealLePred20 a (artinGaloisDef_40 a 6) fun _ => True := by
  have up : ∀ i j, i < j → CoreArithmeticNs24 a (artinGaloisDef_40 a i) (artinGaloisDef_40 a j) := fun _ _ h => core_arithmetic_eq_lem_17012 core_arithmetic_le_lem_5918 h
  have leaf : ∀ {P}, MatrixLinearNs1300 P → ∀ j, P (artinGaloisDef_40 a (j + 1)) := fun h j => h a _ _ (up 0 _ j.succ_pos)
  have submodule_mem_lem_284 : ∀ b Q, artinGaloisDef_40 a 2 (b + Q) ≤ (Q + 2) ^ artinGaloisDef_40 a 2 b := fun b Q => by
    have := abs_eq_lem_794 a (9 ^ 2 - 1) b Q
    rwa [Nat.sub_add_cancel (by norm_num)] at this
  have s := core_arithmetic_eq_lem_7722
  have wi := witt_subspace_eq_lem_1644 a _ _ (up 1 2 (by norm_num))
    (leaf (card_le_lem_460 EffectiveAbcEngine.core_arithmetic_eq_lem_20718 core_arithmetic_prop_lem_326) 0)
  have st := polynomial_rings_eq_lem_478 a _ _ (up 2 3 (by norm_num)) submodule_mem_lem_284 wi (leaf s.algebra 1) (leaf s.short 1)
    (leaf s.mvpolyPolyDef_276 1)
  have matrix_eq_lem_2602 := witt_subspace_eq_lem_320 a _ _ (up 3 4 (by norm_num)) (leaf s.witt_mvpoly_poly_le_lem_6 2) (leaf s.mvpolyPolyDef_276 2) st
  have mvpoly_poly_tot_deg_exists_lem_18 := nat_deg_eq_lem_114 a _ _ (up 4 5 (by norm_num)) matrix_eq_lem_2602 (leaf s.merge 3) (leaf s.mvpolyPolyDef_368 3)
    (leaf s.input 3) (leaf s.mvpolyPolyDef_276 3) (leaf s.height 3)
  have convexMeasureDef_652 := core_arithmetic_eq_lem_8290 a _ _ (up 0 1 (by norm_num))
  have de := witt_subspace_eq_lem_2948 a _ _ (up 2 5 (by norm_num))
    (witt_subspace_eq_lem_3482 a _ _ (up 1 2 (by norm_num)) convexMeasureDef_652)
  exact abs_le_lem_992 abelian_heights_eq_lem_2852 a _ _ (up 5 6 (by norm_num)) (leaf s.weights 4) (leaf s.base 4) de mvpoly_poly_tot_deg_exists_lem_18

theorem core_arithmetic_prop_lem_3918 (clear : WittSubspaceNs48.IsWittPrimeCoeffExistsPred2) (elim : PolynomialRingsNs1992.PolynomialRingsNs1714) (a : ℕ) :
    IsMvpolyPolyPrimeExistsPred68 a (artinGaloisDef_40 a 3) :=
  witt_subspace_exists_lem_26 clear elim a _ _ (core_arithmetic_eq_lem_17012 (i := 0) core_arithmetic_le_lem_5918)

end Arithmetic2.V.WittSubspaceNs66
