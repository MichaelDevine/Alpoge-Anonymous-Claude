import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank3
import Proofs.NumberField.NumberFieldMatrixFinrankExists2
import Proofs.Computability.Computable24

namespace AuxNs4304

open SchemeGaloisNs NumberField IntermediateField Finset

def sumDef_214 (M : ℕ → ℕ) (C : ℕ → ℕ → ℕ) (b : ℕ) : ℕ :=
  let D := AuxNs5712.auxDef_743 (auxDef_5965 b + ∑ g ∈ range (32 * b + 1), M g)
  D + ∑ g ∈ range (32 * b + 1), (M g ^ g * M g ^ g * (M g ^ g * M g ^ g) + ∑ d ∈ range (D + 1), C g d)

def auxDef_1357 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : ℕ → ℕ :=
  sumDef_214 (aux_decl_718 e) fun g => finsetSumDef_161 e C g (aux_decl_718 e g)

def numberFieldFinrankComputableDef_4 : Prop := ∀ [Primcodable aux_sym_4014], computableDef_38 →
  ∃ R : (ℕ × ℕ) × aux_sym_4014 × ℕ → List listDef_93, Computable R ∧ ∀ (b E : ℕ) (α : aux_sym_4014) (n : ℕ) [NumberField ℚ⟮α⟯], 2 ≤ n →
    (∀ x ∈ R ((b, E), α, n), ∃ A : AuxNs4256 ℚ⟮α⟯, auxDef_3244 b n A ∧ AuxNs5676 x A) ∧
      ∀ e C, AuxNs2565.AuxNs2475 e C → auxDef_1357 e C b ≤ E → Module.finrank ℚ ℚ⟮α⟯ ≤ min b n →
        (discr ℚ⟮α⟯).natAbs ≤ n → ∀ A : AuxNs4256 ℚ⟮α⟯, auxDef_3244 b n A → ∃ x ∈ R ((b, E), α, n), AuxNs5676 x A

end AuxNs4304
