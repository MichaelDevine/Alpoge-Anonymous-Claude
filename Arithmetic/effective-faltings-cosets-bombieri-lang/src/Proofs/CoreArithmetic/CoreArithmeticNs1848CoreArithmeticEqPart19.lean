module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmetic2460

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.Bounded2.ExplicitInequalities CoreArithmeticNs514

theorem core_arithmetic_eq_lem_13260 (all : IsCoreArithmeticEqPred1920) (lang : AbelianHeightsNs238) : IsCoreArithmeticEqPred1030 := by
  intro A hA G' hG'
  have weak : CoreArithmeticStruct370 (jump^[8] A) := hA.2.1 _ fun b => by simpa using hA.1.core_arithmetic_le_lem_2706 0 8 b
  have sections : Lang.IsMvpolyPolyLogHeightExistsPred46 (jump^[9] A) :=
    artin_galois_eq_lem_434 _ _ (core_arithmetic_prop_lem_2460 hA.1 8 fun _ => le_rfl) weak.core_arithmetic_eq_lem_13418.1 weak.core_arithmetic_eq_lem_13418.2.2.2.2.2.2.2.1
      weak.sumDef_416
  have core_arithmetic_eq_of_log_lem_2 : IsMvpolyPolyLogHeightLePred6 (jump^[9] A) (jump^[9] A) := (all A hA _ fun _ => le_rfl).2.2
  exact lang _ _ (core_arithmetic_prop_lem_2460 hA.1 9 hG') sections core_arithmetic_eq_of_log_lem_2

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
