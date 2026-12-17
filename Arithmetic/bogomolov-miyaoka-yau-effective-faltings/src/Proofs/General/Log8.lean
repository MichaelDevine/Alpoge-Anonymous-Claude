import Proofs.NumberField.NumberFieldFinrankLog18
import Proofs.General.AuxDefs42

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934

def logDef_5 (G : ℕ → ℕ) : Prop :=
  aux_sym_6159.aux_sym_5681 (fun g _ => G g) fun g _ d L => G g * (L / d + (1 + Real.log d) ^ G g)

def auxDef_6087 : Prop := AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 → AuxNs416.AuxNs4368.auxDef_9426 → ∀ G G',
  Lift G G' → AuxNs32.AuxNs263 G → auxDef_3752 G → AuxNs228.auxDef_4300 G → AuxNs2660.subalgebraCardDef G → auxDef_3389 G'

def auxDef_5263 : Prop := AuxNs6103.numberFieldFinrankAevalDef_3 → aux_sym_279.numberFieldPlaceAlgHomDef_4 → ∀ G₀ G G' : ℕ → ℕ, (∀ b, G₀ b ≤ G b) →
  Lift G G' → AuxNs32.AuxNs263 G → auxDef_10424 G →
    (aux_sym_6159.auxDef_9033 G₀ → auxDef_513 G') ∧ (logDef_5 G₀ → logDef_4 G')

end aux_sym_5167.aux_sym_7962.AuxNs2938
