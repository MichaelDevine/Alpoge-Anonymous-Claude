import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs11

namespace aux_sym_5167.AuxNs228

open aux_sym_7962 aux_sym_7962.Cone aux_sym_7962.AuxNs2938

def auxDef_8173 : Prop := ∀ (B : Type) [CommRing B] [IsDomain B] [IsLocalRing B] [Algebra ℚ B]
  [Algebra.EssFiniteType ℚ B] [Algebra.FormallySmooth ℚ B], IsIntegrallyClosed B

def auxDef_4722 : Prop := ∀ (K : Type) [Field K] (B : Subring K), IsNoetherianRing B → IsIntegrallyClosed B →
  IsFractionRing B K → ∀ x ∉ B, ∃ O : Subring K, B ≤ O ∧ (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) ∧
    (∀ y ∈ O, ∃ b ∈ B, ∃ s ∈ B, s ≠ 0 ∧ s⁻¹ ∈ O ∧ y = b * s⁻¹) ∧ x ∉ O

def auxDef_8291 : Prop := ∀ (n : ℕ) (X : aux_sym_6047 n) (A : Subalgebra ℚ X.K), A.FG → Algebra.FormallySmooth ℚ A →
  IsFractionRing A X.K → (∀ i, X.τ i ∈ A) → (∀ i, ∀ w ∈ A, X.D i w ∈ A) → ∀ φ ∉ A, ∃ O : ValuationSubring X.K,
    mvpolyAlgHomAevalDef_18 n O ∧ (∀ w ∈ A, w ∈ O) ∧ φ ∉ O ∧ ∀ u, ((∀ l, O.valuation (u l) = 1) → auxDef_13294 X.D u ∈ O) ∧
      ∀ π, O.valuation π < 1 → π * auxDef_13294 X.D u ∈ O

def AuxNs6659 : Prop := auxDef_8173 → auxDef_4722 → mvpolyPrimeAevalDef_15 → auxDef_8291

end aux_sym_5167.AuxNs228
