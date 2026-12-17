import Proofs.Valuation.ValuationDerivationSubalgebra
import Proofs.Valuation.ValuationDerivationAlgHom8

noncomputable section
namespace aux_sym_5167.aux_sym_6426
open aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899

section
variable {F : Type} [Field F] (t : F) (A B C : F → F)
def AuxNs5072 (w : Valuation F Γ) : Prop := ∀ g, w (A g ^ 2) ≤ w g ∧ w (t * B g ^ 2) ≤ w g ∧ w (C g) ≤ w g
def lift (δ : F → F) (g : F) : F := A g ^ 2 * t * B g ^ 2 +
  ((δ g - 2 * A g * δ (A g) - 2 * t * B g * δ (B g) - B g ^ 2 * δ t) / 2 - C g - δ (C g)) ^ 2
end

def AuxNs3808 : Prop := Over fun p _ F _ _ D => p = 2 → ∀ z c η Φ (H : AuxStruct28 D z c), AuxNs454 z c η Φ → H.AuxNs1035 η →
  AuxNs3358 z c η → ∀ a, AuxStruct101 c a ∨ a = 0 → ∃ A B C : F → F,
    (∀ g, g = A g ^ 2 + (z - algebraMap _ F a) * B g ^ 2 + 2 * C g) ∧
    (∀ ρ, aux_sym_7570 c a ρ → AuxNs5072 (z - algebraMap _ F a) A B C (H.v a ρ)) ∧
    (AuxStruct101 c a → AuxNs5072 (z - algebraMap _ F a) A B C (H.u a)) ∧
    ∀ b g, AuxStruct101 c b → H.u b g ≤ 1 → H.u b (A g) ≤ 1 ∧ H.u b (B g) ≤ 1 ∧ H.u b (C g) ≤ 1
def AuxNs67 : Prop := ∀ (K F : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Algebra K F]
  (w : Valuation F Γ) (δ : F → F) (t : F) (A B C : F → F), w 2 < 1 → aux_sym_49 2 w δ → Odd (aux_sym_9748 (w t)) →
  (∀ g, g = A g ^ 2 + t * B g ^ 2 + 2 * C g) → AuxNs5072 t A B C w → AuxStruct248 w δ (lift t A B C δ)
def auxDef_8287 : Prop := Over fun p _ _ _ _ D => p = 2 → ∀ l (A : AuxStruct20 l D), A.AuxNs3805 → aux_decl_37 D → auxDef_7250 D

def auxDef_3607 : Prop := auxDef_11376 → AuxNs3808 → AuxNs67 → auxDef_8287
def auxDef_495 : Prop := primeNormDef_2 → AuxNs400 → auxDef_3301 → normDef_33 → normDef_30 → auxDef_8287 → auxDef_9509

end aux_sym_5167.aux_sym_6426
