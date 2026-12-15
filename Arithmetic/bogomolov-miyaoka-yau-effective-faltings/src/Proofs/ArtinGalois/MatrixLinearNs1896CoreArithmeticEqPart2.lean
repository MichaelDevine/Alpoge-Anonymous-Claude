import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem core_arithmetic_eq_lem_1296 : IsMonoNeZeroPred := by
  intro hB L Ω K _ _ _ _ _ t x _ hx S
  have hM := hB.2.mean Ω K x hx
  obtain ⟨N, -, hS, -⟩ := hM.level CoreArithmeticNs172.IsWittSubspaceLePred2 (insert x S)
  have hC : MatrixLinearNs232 Ω N.1 := (hM.card_le_lem_860 N).1
  refine ⟨N.1.restrictScalars Ω, hC, hS x (Finset.mem_insert_self x S), fun s hs => ?_⟩
  exact hS s (Finset.mem_insert_of_mem hs)

end Arithmetic2.Parshin.MatrixLinearNs1896
