module
public import Proofs.WittVector.WittGaloisNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs5246
open aux_sym_5167.aux_sym_10678.Core NumberField

def galoisNumberFieldDef_4 : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : aux_sym_7730 L) (q : ℕ) (y : L),
  Over w q → (∀ h, auxDef_11916 w h → h y = y) → ∃ n : ℤ, aux_sym_7136 w q y = n

end aux_sym_5167.aux_sym_10678.AuxNs5246
