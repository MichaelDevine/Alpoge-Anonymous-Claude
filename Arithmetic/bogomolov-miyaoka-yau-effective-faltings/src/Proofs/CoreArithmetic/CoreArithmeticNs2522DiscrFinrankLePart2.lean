import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Proofs.SchemesCurves.AffineGaloisSchemesCurves170
import Proofs.LinearRecurrence.LinearRecurrenceNatNs4NatComputableEq784

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open NumberField in
def IsDiscrFinrankLePred (b n : ℕ) (P : ∀ {g}, AddSubgroup (Fin g → ℂ) → Prop) : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] (A : SchemesCurvesStruct128 K) (σ : K →+* ℂ) (U : _)
    (t : Fin (schemesCurvesDef_674 A) → _) (u : _ →+ SchemesCurvesGaloisNs2 A σ),
    Module.finrank ℚ K ≤ b → schemesCurvesDef_674 A ≤ b → Module.finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n →
    (∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), n < E.p → IsSchemesCurvesPropPred20 A w) →
      SchemesCurvesStruct172 (U := U) t u → P u.ker

end CoreArithmeticNs2522
