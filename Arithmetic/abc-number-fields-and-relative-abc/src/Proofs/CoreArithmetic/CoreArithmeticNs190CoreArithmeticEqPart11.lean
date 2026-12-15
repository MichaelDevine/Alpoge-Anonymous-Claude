import Proofs.CoreArithmetic.CoreArithmeticNs190CoreArithmeticEqPart12
import Proofs.CoreArithmetic.Arithmetic2CalculusMvpolyPolyDerivPart2

namespace Arithmetic2.E.CoreArithmeticNs190
open Arithmetic2 Arithmetic2.WittSubspaceNs70

theorem core_arithmetic_eq_lem_10444 : IsCoreArithmeticEqPred2144 := Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem core_arithmetic_eq_lem_4956 : ComputableStruct6 := fun _ _ _ _ hf hg =>
  ⟨mvpoly_poly_deriv_exists_lem_52 hf hg, matrix_det_eq_zero_lem_2 hf hg, computable_eq_lem hf hg, Primrec.nat_max.to_comp.comp hf hg,
      Primrec.nat_sub.to_comp.comp hf hg⟩

end Arithmetic2.E.CoreArithmeticNs190
