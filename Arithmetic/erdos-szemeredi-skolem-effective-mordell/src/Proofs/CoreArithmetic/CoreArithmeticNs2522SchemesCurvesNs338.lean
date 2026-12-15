import Proofs.SchemesCurves.SchemesCurvesGaloisNs4GaloisConvexMeasureCone
import Proofs.CoreArithmetic.CoreArithmeticUnitPart9

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4

def SchemesCurvesNs338 (g d t : ℕ) : Prop := ∀ (K : AlgClosureLoc10) [NumberField K] (A : SchemesCurvesNs602 K), Module.finrank ℚ K ≤ d →
  dim A ≤ g → {P : ArtinGaloisNs1088 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : CoreArithmeticNs1034 A | IsOfFinAddOrder P ∧ ∀ s : CoreArithmeticNs92 K, s • P = P}.encard ≤ t

def IsComputableExistsPred40 : Prop := (WittSubspaceNs424.PolynomialRingsNs106 → ∀ g d, ∃ t, SchemesCurvesNs338 g d t) ∧
  (WittSubspaceNs424.IsComputableExistsPred134 → ∃ t : ℕ → ℕ → ℕ, Computable₂ t ∧ ∀ g d, SchemesCurvesNs338 g d (t g d))

end CoreArithmeticNs2522
