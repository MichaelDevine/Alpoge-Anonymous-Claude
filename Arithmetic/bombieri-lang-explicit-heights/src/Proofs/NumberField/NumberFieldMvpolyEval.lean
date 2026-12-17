module
public import Proofs.NumberField.NumberFieldMvpolyMatrix89

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs3151

open NumberField Height Module MvPolynomial

def numberFieldDef_87 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) F) (deg : ι → ℕ)
    (g : MvPolynomial (Fin (r + 1)) F), (∀ i, (ρ i).IsHomogeneous (deg i)) → ∀ s : AuxNs134 ρ, s.mvpolyAevalDef_60 g →
    ∀ n : ℕ, 0 < n → ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ (z : Fin (r + 1) → F) (y : Fin n → Fin (r + 1) → F),
      (∀ j, AuxNs332 ρ z (y j)) → eval z g ≠ 0 → matrixDetDef_6 z y ≠ 0 →
        (n + 1 + c) * logHeight z ≤ logHeight (matrixDetDef_6 z y) + C

def numberFieldMvpolyEvalDef_3 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (S : Set (Projectivization F (Fin (r + 1) → F))), S.Infinite →
    ∃ n : ℕ, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (S' : Set (Projectivization F (Fin (r + 1) → F))), S' ⊆ S ∧
      S'.Infinite ∧ ∀ P ∈ S', ∃ y : Fin n → Fin (r + 1) → F, matrixDetDef_6 P.rep y ≠ 0 ∧
        logHeight (matrixDetDef_6 P.rep y) ≤ (n + 1 + ε) * logHeight P.rep + C ∧
        ∀ (G : MvPolynomial (Fin (r + 1)) F) (e : ℕ), G.IsHomogeneous e → (∀ Q ∈ S, eval Q.rep G = 0) →
          ∀ j, ∑ l, y j l * eval P.rep (pderiv l G) = 0

def numberFieldMvpolyEvalDef_10 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (k : ℕ) (b : Fin k) (T : Set (Fin k → F)), T.Infinite →
    (∀ z ∈ T, z b = 1 ∧ ∀ i, z i ≠ 0) →
    ∃ n : ℕ, 0 < n ∧ ∀ ε > (0 : ℝ), ∃ (C : ℝ) (T' : Set (Fin k → F)), T' ⊆ T ∧ T'.Infinite ∧
      ∀ z ∈ T', ∃ y : Fin n → Fin k → F, matrixDetDef_6 z y ≠ 0 ∧
        logHeight (matrixDetDef_6 z y) ≤ (n + 1 + ε) * logHeight z + C ∧
        ∀ G : MvPolynomial (Fin k) F, (∀ w ∈ T, eval w G = 0) → ∀ j, ∑ l, y j l * eval z (pderiv l G) = 0

def numberFieldDef_69 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (r : ℕ) (B : ℝ),
    {P : Projectivization F (Fin (r + 1) → F) | logHeight P.rep ≤ B}.Finite

def auxDef_1738 : Prop := numberFieldDef_87 → numberFieldMvpolyEvalDef_3 → numberFieldDef_69 → numberFieldMvpolyEvalDef_6

def auxDef_4876 : Prop := numberFieldMvpolyEvalDef_10 → numberFieldMvpolyEvalDef_3

end aux_sym_5167.AuxNs3151
