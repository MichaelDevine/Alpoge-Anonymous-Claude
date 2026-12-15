import Proofs.CoreArithmetic.CoreArithmeticNs2854ConvexMeasureNs4

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def IsPrimeNeZeroPred24 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' : A.M.Sub Unit), a ≠ 0 →
    0 ≤ A.B.logPrimeSumDef_12 q a U U' ∧ A.B.logPrimeSumDef_12 q a U U' ≤ logNorm a * ConvexMeasureNs2062.rel U U'

def IsPrimeNeZeroPred40 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' h_step_hyp_4496 : A.M.Sub Unit), a ≠ 0 →
    A.B.logPrimeSumDef_12 q a U h_step_hyp_4496 ≤ A.B.logPrimeSumDef_12 q a U U' + A.B.logPrimeSumDef_12 q a U' h_step_hyp_4496

def IsPrimeNeZeroPred42 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' V : A.M.Sub Unit), a ≠ 0 → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    A.B.logPrimeSumDef_12 q a (U ⊔ U') V ≤ A.B.logPrimeSumDef_12 q a U V + A.B.logPrimeSumDef_12 q a U' V + A.B.logPrimeDef_2 q U U' ∧
    A.B.logPrimeSumDef_12 q a V (U ⊓ U') ≤ A.B.logPrimeSumDef_12 q a V U + A.B.logPrimeSumDef_12 q a V U' + A.B.logPrimeDef_2 q U U' ∧
    padicValFinrankLogDef q a * ConvexMeasureNs2062.rel U U' - A.B.logPrimeSumDef_12 q a U U' ≤ A.B.logPrimeDef_2 q U U'

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134
