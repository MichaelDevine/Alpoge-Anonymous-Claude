import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666

theorem core_arithmetic_eq_lem_23846 : IsPrimeMemPred20 := by
  intro p _ _ W _ σ Γ _ _ Z x s i IsConvexMeasureExistsPred82 hx hi
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 IsConvexMeasureExistsPred82 hx
  rw [← convex_measure_eq_lem_5106 h_step_hyp_13302 (s.notMem_erase i) fun j _ => hmem j, Finset.insert_erase hi]

end Arithmetic2.E.CoreArithmeticNs4020
