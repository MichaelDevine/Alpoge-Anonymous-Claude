import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Proofs.SchemesCurves.AffineGaloisSchemesCurves170
import Proofs.LinearRecurrence.LinearRecurrenceNatNs4NatComputableEq784

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open NumberField CategoryTheory

def Isomorphic {K : schemesCurvesDef_174} (A B : SchemesCurvesStruct128 K) : Prop :=
  ∃ (f : A.X ≅ B.X) (φ : SchemesCurvesStruct194 A →+ SchemesCurvesStruct194 B), ∀ P,
    (φ P).schemesCurvesDef_356 = P.schemesCurvesDef_356 ≫ f.hom

def CoreArithmeticNs2442 (g d n N : ℕ) : Prop :=
  ∀ (K : schemesCurvesDef_174) [NumberField K] (A : Fin (N + 1) → SchemesCurvesStruct128 K),
  Module.finrank ℚ K ≤ d → (discr K).natAbs ≤ n → (∀ i, schemesCurvesDef_674 (A i) = g) →
  (∀ i (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), n < E.p → IsSchemesCurvesPropPred20 (A i) w) → ∃ a b, a ≠ b ∧
    Isomorphic (A a) (A b)

end CoreArithmeticNs2522
