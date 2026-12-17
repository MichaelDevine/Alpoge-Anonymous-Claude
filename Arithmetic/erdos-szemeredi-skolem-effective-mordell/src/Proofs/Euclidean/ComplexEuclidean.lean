module
public import Proofs.NumberField.NumberFieldMvpolyPoly69

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

def complexDef_362 (B : ℕ) : Prop :=
  ∀ S T : Set ℂ, complexNormDef_10 S → T ⊆ S → B < T.encard →
    EuclideanGeometry.Cospherical T →
      ∃ T' ⊆ S, (S \ T').encard ≤ 3 ∧ EuclideanGeometry.Cospherical T'

def auxDef_1648 : Prop := ∀ B : ℕ, complexDef_168 B → complexDef_362 (B + 7)

def euclideanDef_8 (N : ℕ) : Prop :=
  ∀ S : Set (EuclideanSpace ℝ (Fin 2)), euclideanDistDef_3 S → N < S.encard →
    ∃ T ⊆ S, (Collinear ℝ T ∧ (S \ T).encard ≤ 4) ∨
      (EuclideanGeometry.Cospherical T ∧ (S \ T).encard ≤ 3)

def auxDef_5175 : Prop :=
  ∀ N B : ℕ, AuxNs6350 N → complexDef_362 B → euclideanDef_8 (N + B + 4)

end AuxNs3019.AuxNs4487
