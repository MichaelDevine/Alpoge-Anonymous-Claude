module
public import Proofs.PolynomialRings.AbelianHeightsNs378CoreArithmeticExists

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs378

def IsNcardExistsPred30 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, IsNormExistsPred32 S → T ⊆ S → B < T.encard →
    EuclideanGeometry.Cospherical T →
      ∃ T' ⊆ S, (S \ T').encard ≤ 3 ∧ EuclideanGeometry.Cospherical T'

def IsTensorLiouvilleEqPred20 : Prop := ∀ B : ℕ, IsNcardExistsPred14 B → IsNcardExistsPred30 (B + 7)

def IsEuclidNcardExistsPred4 (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), IsEuclidExistsPred S → N < S.encard →
    ∃ T ⊆ S, (Collinear ℝ T ∧ (S \ T).encard ≤ 4) ∨
      (EuclideanGeometry.Cospherical T ∧ (S \ T).encard ≤ 3)

def IsTensorLiouvilleEqPred40 : Prop :=
  ∀ N B : ℕ, CoreArithmeticNs3686 N → IsNcardExistsPred30 B → IsEuclidNcardExistsPred4 (N + B + 4)

end Corollaries.AbelianHeightsNs378
