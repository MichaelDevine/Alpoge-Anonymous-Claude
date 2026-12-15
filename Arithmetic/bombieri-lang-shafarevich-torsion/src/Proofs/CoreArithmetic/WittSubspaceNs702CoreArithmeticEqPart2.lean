import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceNs862

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

theorem core_arithmetic_eq_lem_7002 (val_fld_2784 : WittSubspaceNs862) (matrixDetZmodDef_4 : WittSubspaceNs406)
    (product : WittSubspaceNs996) (levels : IsWittSubspaceEqPred78) (base : IsWittSubspaceEqPred106) :
    IsPrimePropPred6 fun S U lam _ => IsWittEventuallyPred S U lam := by
  intro p _ _ W _ Dg S U lam _ hU hI ok o ξ ι Ω X φ hφ hξ e z
  have odd : p ≠ 2 := by have := S.val_fld_5902; omega
  obtain ⟨deriv_norm_eventually_lem, core_arithmetic_eq_of_matrix_lem_476⟩ := levels p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e
  have T := val_fld_2784 p W (o + 1) _ ξ _ (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) (fun y => (X.CombinatoricsGraphNs350 y).map hφ)
    hξ.2 hξ.1.1 deriv_norm_eventually_lem core_arithmetic_eq_of_matrix_lem_476
  have CoreArithmeticNs1252 := matrixDetZmodDef_4 p W (o + 1) _ ξ _ _ odd hξ.1.1 deriv_norm_eventually_lem T
  obtain ⟨c, hc⟩ := product p W o _ ξ _ _ hξ.1.1 deriv_norm_eventually_lem CoreArithmeticNs1252 z 0 (Pi.single ((), Fin.last o) 1)
  refine ⟨c, hc.mono fun M hM x hx => ?_⟩
  rw [base p W Dg S U lam o hU hI ok ξ ι Ω X φ hφ hξ e]
  simpa using hM x hx

theorem core_arithmetic_prop_lem_3020 (val_fld_2784 : WittSubspaceNs862) (matrixDetZmodDef_4 : WittSubspaceNs406)
    (product : WittSubspaceNs996) (levels : IsWittSubspaceEqPred78) (base : IsWittSubspaceEqPred106) (scheme_eq_lem_200 : IsWittSubspaceExistsPred254) :
    IsWittSubspaceExistsPred42 := by
  intro p _ _ W _ Dg S U lam m hU hI ok full agree ξ hξ
  exact scheme_eq_lem_200 p W Dg S U lam m hU hI ok full agree
    (core_arithmetic_eq_lem_7002 val_fld_2784 matrixDetZmodDef_4 product levels base p W Dg S U lam m hU hI ok) ξ hξ

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
