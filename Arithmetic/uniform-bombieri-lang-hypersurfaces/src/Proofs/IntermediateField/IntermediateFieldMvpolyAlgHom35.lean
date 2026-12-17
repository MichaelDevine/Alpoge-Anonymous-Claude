import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly48

set_option autoImplicit false
namespace AuxNs2186
open IntermediateField GT aux_sym_9017 Set
def intermediateFieldMvpolyAlgHomDef_2 : Prop := AuxNs6835 fun k Ω R _ _ _ _ _ _ => ∀ (s q d : ℕ) (t : Fin q → Ω) (y : Fin d → R) (θ : R) (P : MvPolynomial (Option (Fin q ⊕ Fin d)) k),
  let x : Option (Fin q ⊕ Fin d) → R := (·.elim θ (Sum.elim (algebraMap Ω R ∘ t) y))
  AuxNs360 k Ω → AuxNs360 Ω R → auxDef_13048 Ω R → IsTranscendenceBasis k t → IsTranscendenceBasis Ω y → adjoin k (range x) = ⊤ → P ≠ 0 → MvPolynomial.aeval x P = 0 →
    q + d + P.totalDegree ≤ s → ∀ n ≥ ack 8 (s + 1), ∀ (L : Type) [Field L] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (ι : Fin n → R →ₐ[Ω] L), AuxNs216 ι →
      ∃ W : IntermediateField k L, auxDef_13048 k W ∧ Algebra.IsAlgebraic (adjoin Ω (W : Set L)) L
end AuxNs2186
