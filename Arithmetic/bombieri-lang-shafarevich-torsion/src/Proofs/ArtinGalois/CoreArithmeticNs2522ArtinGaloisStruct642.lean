import Proofs.SchemesCurves.CoreArithmeticNs2522WittSubspaceNs1084

namespace CoreArithmeticNs2522

open SchemesCurvesGaloisNs4 NumberField IntermediateField

abbrev ArtinGaloisStruct642 : Type := List AlgebraicNumbers × List (List (AlgebraicNumbers × List ℕ))

def CoreArithmeticNs3336 {K : AlgClosureLoc10} (x : ArtinGaloisStruct642) (A : SchemesCurvesNs602 K) : Prop := (∀ a ∈ x.1, a ∈ K) ∧ (∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K) ∧
  ∃ c : WittSubspaceNs1084 A.X (Fin x.1.length), c.SchemesCurvesNs414 (0 : CoreArithmeticNs1034 A).artinGaloisDef_16 x.1.get ∧
    ∀ y : Fin x.1.length → AlgebraicNumbers, (∃ P : CoreArithmeticNs1034 A, c.SchemesCurvesNs414 P.artinGaloisDef_16 y) ↔
      y ≠ 0 ∧ ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0

def IsArtinGaloisLePred30 (b n : ℕ) {K : AlgClosureLoc10} (A : SchemesCurvesNs602 K) : Prop := dim A ≤ b ∧ ∀ (w : ArtinGaloisNs2550 K) (E : CoreArithmeticNs40 w), n < E.p → ArtinGaloisNs3078 A w

def IsDiscrFinrankComputableExistsPred4 [Primcodable AlgebraicNumbers] (β : ℕ → ℕ) : Prop := ∃ R : AlgebraicNumbers × ℕ → List ArtinGaloisStruct642, Computable R ∧
  ∀ (α : AlgebraicNumbers) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n → Module.finrank ℚ ℚ⟮α⟯ ≤ min (β n) n → (discr ℚ⟮α⟯).natAbs ≤ n →
    (∀ x ∈ R (α, n), ∃ A : SchemesCurvesNs602 ℚ⟮α⟯, IsArtinGaloisLePred30 (β n) n A ∧ CoreArithmeticNs3336 x A) ∧
      ∀ A : SchemesCurvesNs602 ℚ⟮α⟯, IsArtinGaloisLePred30 (β n) n A → ∃ x ∈ R (α, n), CoreArithmeticNs3336 x A

def IsComputableEqPred28 [Primcodable AlgebraicNumbers] : Prop := (Computable₂ fun a b : AlgebraicNumbers => a + b) ∧ Computable₂ fun a b : AlgebraicNumbers => a * b

def IsArtinGaloisExistsPred530 : Prop := (∃ _ : Primcodable AlgebraicNumbers, IsComputableEqPred28) ∧ ∀ [Primcodable AlgebraicNumbers], IsComputableEqPred28 →
  (WittSubspaceNs424.PolynomialRingsNs106 → ∀ b, IsDiscrFinrankComputableExistsPred4 fun _ => b) ∧ (WittSubspaceNs424.IsComputableExistsPred134 → IsDiscrFinrankComputableExistsPred4 id)

end CoreArithmeticNs2522
