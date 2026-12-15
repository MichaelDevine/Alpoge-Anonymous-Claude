import Proofs.CoreArithmetic.MatrixLinearNs86Split

namespace Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86

open scoped Classical NNReal

theorem core_arithmetic_eq_lem_6990 : IsMatrixLinearEqPred1960 := by
  intro cl co la abs_ne_zero_lem_124 matrixLinearDef_1370 sg L ι _ S f π D z N hD hp
  have := (S.polynomial_rings_mem_of_has_deriv_deriv_lem S.pos.some).val_fld_5046
  let α : (∀ i, S.K i) → S.CoreArithmeticNs3758 → ℤ → L := fun g β i => β.2.mvpoly_poly_tot_deg_exists_lem (z β) i (g β.1 * (S.X β.1).D (z β))
  let x : ∀ i, S.K i := fun i => (S.X i).x
  refine ⟨(IsAbsPropPred42 (α 1) (α (x * f)) + IsAbsPropPred42 (α f) (α x)) / 6, fun n hn e r q τ hq he hτ => ?_⟩
  obtain ⟨Y, hY, hG, ap, hT⟩ := matrixLinearDef_1370 L S n z fun β => (hp β).1
  choose T hT IsMatrixSumEqPred2 using hT
  obtain ⟨Γ, convexMeasureDef_662⟩ := sg L ι S n z Y π D e r q hn hY hG ap hD he hq
  have := abs_ne_zero_lem_124 L _ _ _ Y n _ Γ π D e r q _ _ _ _ _ _ _ _ N τ convexMeasureDef_662 (IsMatrixSumEqPred2 f) (IsMatrixSumEqPred2 1) (IsMatrixSumEqPred2 x) (IsMatrixSumEqPred2 (x * f))
    (LinearMap.ext fun g => funext fun i => by
      simpa [hT, IsCoreArithmeticEqPred2178] using CoreArithmeticNs1078.split la (S.X i) n (f i) (g i))
    (fun β i hi => ((co L _ (S.X _) β.2 _ (hp β).1).2.2.2.2.1 _ _).1 (hp β).2 i (by convert hi)) (by
      convert hτ using 1
      simp only [IsCoreArithmeticPropPred50, IsMatrixLinearPropPred88, hY, hT, IsCoreArithmeticLePred472])
  simp only [IsCoreArithmeticLePred472]
  push_cast at this ⊢
  linear_combination this / 6

end Arithmetic2.CoreArithmeticNs3662.MatrixLinearNs86
