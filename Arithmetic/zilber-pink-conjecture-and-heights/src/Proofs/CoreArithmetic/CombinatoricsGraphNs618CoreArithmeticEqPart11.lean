module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618WittSubspaceNs958
import Proofs.CoreArithmetic.PlaquetteModelsFourPlaquetteInapproximablePart2
import Proofs.CoreArithmetic.CoreArithmeticUnitPart21
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart62
import Proofs.CoreArithmetic.PlacedTensorLiouvillePrimeMem38
import Proofs.CoreArithmetic.CoreArithmeticNs134CoreArithmeticEqPart6
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart73

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville

theorem core_arithmetic_eq_lem_15056 : PlacedTensorLiouville.IsConvexMeasureExistsPred10 :=
  let ⟨c⟩ := PlacedTensorLiouville.PlaquetteModels.four_plaquette_inapproximable.core_arithmetic_eq_lem_14512
  PlacedTensorLiouville.LiouvilleMeasureExtraction.convexMeasureDef_26 c

theorem artin_galois_exists_of_deg_lem : ∃ A : MatrixLinearNs110, IsPrimeMemPred4 A := by
  obtain ⟨m⟩ := core_arithmetic_eq_lem_15056
  obtain ⟨m'⟩ := m.convexMeasureDef_792.polynomial_rings_exists_of_matrix_lem
  obtain ⟨P⟩ := m'.convex_measure_eq_lem_3538
  obtain ⟨Z⟩ := P.convex_measure_eq_lem_7066
  exact Z.prime_mem_lem_38

theorem core_arithmetic_eq_lem_17322 : IsConvexMeasureIffPred8 :=
  ⟨fun _ => rfl, fun _ _ _ => ⟨fun h => ⟨h.val_fld_5902, h.val_fld_3528, h.val_fld_1200, h.prop_fld_308, h.hip⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩⟩

theorem core_arithmetic_eq_lem_12414 (witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A), d.IsLogLePred30 2000) : WittSubspaceNs958 :=
  ⟨artin_galois_exists_of_deg_lem, PlacedTensorLiouville.convex_measure_eq_lem_2980, witt_subspace_eq_of_mvpoly_poly_lem_350, core_arithmetic_eq_lem_17322⟩

theorem core_arithmetic_eq_lem_13418 : WittSubspaceNs958 := core_arithmetic_eq_lem_12414 AnalyticZeroFree.CoreArithmeticNs134.core_arithmetic_eq_lem_7038

end AnalyticZeroFree
