import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeNeZero

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

def IsPrimeEqPred134 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (U U' : A.M.Sub Unit), A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊓ U') = A.B.IsPolynomialRingsExistsPred102 ℓ U ⊓ A.B.IsPolynomialRingsExistsPred102 ℓ U'

def CoreArithmeticNs2180 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (U U' : A.M.Sub Unit), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    (∀ ℓ : Nat.Primes, (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ (U ⊔ U')) (A.B.IsPolynomialRingsExistsPred102 ℓ U ⊔ A.B.IsPolynomialRingsExistsPred102 ℓ U') ≠ ∞) ∧
    Summable fun ℓ : Nat.Primes => Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U'

def IsLogPrimeSumLePred16 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (q : Nat.Primes) (U U' : A.M.Sub Unit) (s : Finset Nat.Primes), A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' → q ∉ s →
    ∑ ℓ ∈ s, Real.log ℓ * A.B.matrixPrimeDef_8 ℓ U U' ≤ A.B.logPrimeDef_2 q U U'

def WittSubspaceNs916 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' : A.M.Sub Unit), a ≠ 0 →
    A.B.IsCoreArithmeticNePred24 ℓ a U U' ≤ (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ConvexMeasureNs2062.rel U U'

def CoreArithmeticNs1270 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' V : A.M.Sub Unit), a ≠ 0 → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    A.B.IsCoreArithmeticNePred24 ℓ a (U ⊔ U') V ≤ A.B.IsCoreArithmeticNePred24 ℓ a U V + A.B.IsCoreArithmeticNePred24 ℓ a U' V + A.B.matrixPrimeDef_8 ℓ U U'

def WittSubspaceNs770 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' V : A.M.Sub Unit), a ≠ 0 → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    A.B.IsCoreArithmeticNePred24 ℓ a V (U ⊓ U') ≤ A.B.IsCoreArithmeticNePred24 ℓ a V U + A.B.IsCoreArithmeticNePred24 ℓ a V U' + A.B.matrixPrimeDef_8 ℓ U U'

def WittSubspaceNs1124 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (ℓ : Nat.Primes) (a : A.CoreArithmeticNs16) (U U' : A.M.Sub Unit), a ≠ 0 → A.ConvexMeasureNs104 U → A.ConvexMeasureNs104 U' →
    (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ A.F * ConvexMeasureNs2062.rel U U' ≤
      A.B.IsCoreArithmeticNePred24 ℓ a U U' + A.B.matrixPrimeDef_8 ℓ U U'

def WittSubspaceNs214 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (q : Nat.Primes) (a : 𝓞 F), a ≠ 0 →
    logNorm a = ∑ ℓ ∈ Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F) ∧
    padicValFinrankLogDef q a = ∑ ℓ ∈ (Heights.ConvexMeasureNs30.coreArithmeticDef_100 (Algebra.norm ℤ a).natAbs).erase q,
      Real.log ℓ * ((padicValInt ℓ (Algebra.norm ℤ a) : ℝ) / Module.finrank ℚ F)

def WittSubspaceNs522 : Prop := WittSubspaceNs916 → WittSubspaceNs214 → IsPrimeNeZeroPred24

def CoreArithmeticNs2254 : Prop := CoreArithmeticNs1270 → WittSubspaceNs770 → WittSubspaceNs1124 → WittSubspaceNs214 → IsLogPrimeSumLePred16 → IsPrimeNeZeroPred42

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
