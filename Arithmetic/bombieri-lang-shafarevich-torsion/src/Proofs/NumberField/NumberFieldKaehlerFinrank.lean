module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation11

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6232

open NumberField Module

def auxDef_8926 {K : Type} [Field K] (B O : Set K) : Prop :=
  ∀ y ∈ O, ∃ b ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ O ∧ y = b * s⁻¹

def numberFieldKaehlerFinrankDef : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (g : ℕ)
  (B : Subalgebra (𝓞 L) K), finrank K Ω[K⁄L] = g → localRingSubalgebraDef L B →
    ∃ t : Fin g → K, (∀ i, t i ∈ B) ∧ ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧
      KaehlerDifferential.D L K b = ∑ i, c i • KaehlerDifferential.D L K (t i)

def numberFieldSubalgebraDef_2 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (B O : Subalgebra (𝓞 L) K), localRingSubalgebraDef L B → B ≤ O → auxDef_8926 (B : Set K) O →
    Algebra.EssFiniteType (𝓞 L) O ∧ Algebra.FormallySmooth (𝓞 L) O

def AuxNs5260 : Prop := ∀ (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K]
  (B : Subalgebra (𝓞 L) K), localRingSubalgebraDef L B → IsNoetherianRing B ∧ IsIntegrallyClosed B

def subringDef_13 : Prop := ∀ (K : Type) [Field K] (B : Subring K), IsNoetherianRing B →
  IsIntegrallyClosed B → IsFractionRing B K → ∀ x ∉ B, ∃ O : Subring K, B ≤ O ∧ (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) ∧
    auxDef_8926 (B : Set K) O ∧ x ∉ O

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6232
