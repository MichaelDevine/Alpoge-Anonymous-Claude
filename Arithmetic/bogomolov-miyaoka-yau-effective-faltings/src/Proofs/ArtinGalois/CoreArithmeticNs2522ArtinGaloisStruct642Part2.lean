import Proofs.SchemesCurves.CoreArithmeticNs2522WittSubspaceNs1084Part2

open ExplicitBounds.SchemesCurvesGaloisNs
namespace CoreArithmeticNs2522

open NumberField IntermediateField

abbrev ArtinGaloisStruct642 : Type := List ArtinGaloisStruct462 × List (List (ArtinGaloisStruct462 × List ℕ))

def CoreArithmeticNs3336 {K : schemesCurvesDef_174} (x : ArtinGaloisStruct642) (A : SchemesCurvesStruct128 K) : Prop :=
  (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : WittSubspaceNs1084 A.X (Fin x.1.length), c.SchemesCurvesNs414 (0 : SchemesCurvesStruct194 A).schemesCurvesDef x.1.get ∧
    ∀ y : Fin x.1.length → ArtinGaloisStruct462, (∃ P : SchemesCurvesStruct194 A, c.SchemesCurvesNs414 P.schemesCurvesDef y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def IsArtinGaloisLePred30 (b n : ℕ) {K : schemesCurvesDef_174} (A : SchemesCurvesStruct128 K) : Prop :=
  schemesCurvesDef_674 A ≤ b ∧ ∀ (w : primeSpectrumDef_50 K) (E : IsWittSubspaceExistsPred246 w), n < E.p → IsSchemesCurvesPropPred20 A w

end CoreArithmeticNs2522
