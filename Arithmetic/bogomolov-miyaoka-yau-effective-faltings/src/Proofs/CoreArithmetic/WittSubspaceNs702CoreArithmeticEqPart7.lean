import Proofs.WittSubspace.WittSubspaceNs702WittSubspaceNs862

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

private theorem core_arithmetic_eq_of_prime_lem_14 {p o : ℕ} [Fact p.Prime] (ι : ℕ ↪ ℕ) :
    MatrixLinearNs1134 (fun ω b => zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0 b ω) := by
  have h := MatrixLinearNs370.MatrixLinearNs1134.comp (matrix_linear_eq_of_zmod_lem_106 (ι := ι) (1 : MatrixLinearNs806 p o) 2)
    (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (o + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [zmodZmodDef_158, Equiv.arrowCongr, MatrixLinearNs370.matrix_linear_exists_lem] <;> rfl

theorem core_arithmetic_eq_lem_17938 : IsWittSubspaceEqPred106 := by
  intro p _ _ W _ D S U lam o hU hI ok ξ ι Ω X φ hφ hξ hX
  have mvpoly_poly_ideal_exists_lem_42 : ((X.CombinatoricsGraphNs350 0).map hφ).up = S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) := by
    show artin_galois_eq_lem_1890 hφ (X.CombinatoricsGraphNs350 0).up = _
    rw [X.zmod_eq_lem_862, zero_smul, add_zero]
    refine (hX _ (.inl (submodule_eq_lem_286 _ _))).trans ?_
    rw [S.matrix_linear_eq_lem_7706 (submodule_eq_lem_286 _ _), S.matrix_linear_eq_lem_13140 ok.pf matrix_linear_eq_lem_12532 le_rfl]
  rw [mvpoly_poly_ideal_exists_lem_42]
  have hE : MatrixLinearNs1134 fun ω (_ : Unit) => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) ω :=
    MatrixLinearNs370.MatrixLinearNs1134.comp (matrix_linear_eq_lem_4522 matrix_linear_eq_lem_12532) (MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.funUnique Unit _).symm)
  have h_step_hyp_20834 : (fun (α : Unit) ω => ∑ β, (((Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1) α β :
      ℤ) : ZMod (p ^ (o + 1))) * zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0 β ω) =
      fun _ => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) := by
    funext α ω
    simp [zmodZmodDef_158]
  have hframe : IsFrame (1 : Matrix Unit Unit (WittSubspaceNs46 p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    simpa using congrFun h ()
  have analyticMatrixDef := hξ.2.pull (A := Unit) (σ := Unit)
    (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0)
    (Matrix.of fun _ b => if b then 0 else 1) 1 (Pi.single ((), Fin.last o) 1) (core_arithmetic_eq_of_prime_lem_14 ι)
    (by rw [funext fun ω => funext fun α => congrFun (congrFun h_step_hyp_20834 α) ω]; exact hE) hframe
  have artin_galois_le_lem_3434 : (1 : Matrix Unit Unit (WittSubspaceNs46 p)) * (Matrix.of fun (_ : Unit) (b : Bool) => if b then (0 : ℤ) else 1).map
      (Int.cast : ℤ → WittSubspaceNs46 p) = matrixZmodDef_6 0 := by
    ext _ b
    cases b <;> simp [matrixZmodDef_6]
  have hbase : ξ (fun _ : Unit => polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (1 : Matrix Unit Unit (WittSubspaceNs46 p)) (Pi.single ((), Fin.last o) 1) =
      S.G (artinGaloisDef_1432 U) (o + 1) (o + 1) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) := by
    refine (hξ.2.base _ _ hE).trans ?_
    rw [S.combinatorics_graph_eq_lem_618 ok.pf hE, Fin.val_last]
  refine hbase.symm.trans ((congrArg (fun Z : Unit → towerBound → ZMod (p ^ (o + 1)) =>
    ξ Z (1 : Matrix Unit Unit (WittSubspaceNs46 p)) (Pi.single ((), Fin.last o) 1)) h_step_hyp_20834.symm).trans (analyticMatrixDef.trans ?_))
  exact congrArg (fun w : Matrix Unit Bool (WittSubspaceNs46 p) =>
    ξ (zmodZmodDef_158 (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o)) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p o)) 0) w (Pi.single ((), Fin.last o) 1)) artin_galois_le_lem_3434

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
