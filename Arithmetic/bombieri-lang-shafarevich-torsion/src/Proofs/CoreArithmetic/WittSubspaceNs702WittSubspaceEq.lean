import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceNs862

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

variable {p o : ℕ}

private theorem witt_subspace_eq_of_zmod_lem_22 [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0 b ω) := by
  have h := (matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p o) 2).comp
    (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodZmodDef_158, MatrixLinearNs370.matrix_linear_exists_lem, Equiv.arrowCongr, finTwoEquiv]

private theorem sum_eq_of_zmod_lem_14 (ι : ℕ ↪ ℕ) (z : ZMod (p ^ (o + 1))) :
    Function.update (fun k : Bool => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 k.toNat : IsSubmoduleIffPred42 p o)) false
      (polynomial_rings_iff_lem_218 ι (∑ k : Bool, (if k then z else 1) • convexMeasureDef_40 k.toNat : IsSubmoduleIffPred42 p o)) =
      zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) z := by
  funext b ω
  simp only [Fintype.sum_bool, polynomial_rings_iff_lem_218, MatrixLinearNs370.zmod_eq_lem_1160, MatrixLinearNs370.norm_eq_lem_112]
  cases b <;> simp [zmodZmodDef_158, add_comm]

private theorem sum_eq_of_zmod_lem_24 (z : ZMod (p ^ (o + 1))) :
    mvpolyPolyDef_42 (convexMeasureDef_40 0 + z • convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o) (o + 1) = coreArithmeticDef_62 (∑ k : Bool, (if k then z else 1) • convexMeasureDef_40 k.toNat : IsSubmoduleIffPred42 p o) := by
  simp [mvpolyPolyDef_42, coreArithmeticDef_62, add_comm]

theorem core_arithmetic_eq_lem_16632 : IsWittSubspaceEqPred78 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ val
  refine ⟨witt_subspace_eq_of_zmod_lem_22 ι, fun z => ?_⟩
  let i : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩
  obtain ⟨N, hN, up, deriv_norm_integral_le_lem_2⟩ := hξ.1.2 ι i false (fun k => if k then z else 1) rfl
  have hNX : N = (X.CombinatoricsGraphNs350 z).map hφ := by
    refine ConvexMeasureCellNs8.ext ?_ ?_
    · rw [up]
      change _ = artin_galois_eq_lem_1890 hφ (X.CombinatoricsGraphNs350 z).up
      rw [MatrixLinearNs850.zmod_eq_lem_862, artin_galois_eq_lem_1890, val _ (.inl (submodule_eq_lem_286 _ _)), sum_eq_of_zmod_lem_24]
      rfl
    · rw [deriv_norm_integral_le_lem_2]
      change _ = artin_galois_eq_lem_1890 hφ (X.CombinatoricsGraphNs350 z).deriv_norm_integral_le_lem_2
      rw [MatrixLinearNs850.witt_eq_of_zmod_lem, artin_galois_eq_lem_1890, val _ (.inr (submodule_eq_lem_464 _ _))]
      rfl
  rw [← hNX, ← sum_eq_of_zmod_lem_14 ι z]
  exact hN

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
