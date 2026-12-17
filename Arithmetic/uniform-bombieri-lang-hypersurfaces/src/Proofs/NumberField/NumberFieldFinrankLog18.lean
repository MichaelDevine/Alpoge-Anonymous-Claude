import Proofs.Derivation.DerivationMvpolySubmoduleDefs
import Proofs.NumberField.NumberFieldPlaceMvpoly99

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs2938
open NumberField Height Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_279

variable (G G' : ℕ → ℕ)

def numberFieldFinrankLogDef_84 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g d : ℕ) (X : AuxNs6477 d), X.AuxStruct302 g X.y →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (d + 2) → F), Function.Injective y → AuxNs3351 X.y y →
    aux_sym_6190 (e g (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
      primeSum_2 (placeDef_6 y) / finrank ℚ F + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

def auxDef_513 : Prop := numberFieldFinrankLogDef_84 (fun g r => G (g + r)) fun g r L => L / r + G (g + r)

def logDef_4 : Prop := numberFieldFinrankLogDef_84 (fun g _ => G g) fun g r L => G g * (L / r + (1 + Real.log r) ^ G g)

def AuxNs279 : Prop := ∀ (g d : ℕ) (F : Type) [Field F] [CharZero F] (y : Fin (d + 2) → F), d + 2 ≤ g →
  Function.Injective y → y 0 = 0 → y 1 = 1 → ∃ (s : ℕ) (X : AuxNs6477 d), g ≤ s ∧ G^[9] s ≤ G' g ∧ X.AuxStruct302 s X.y ∧
    AuxNs3351 X.y y ∧ ¬ aux_sym_6190 (G^[9] s) (y ∘ X.T)

def auxDef_5648 : Prop := ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y →
  diffHeight_2 y = 0 ∨ ∃ (d' : ℕ) (y' : Fin (d' + 2) → F), d = d' + 2 ∧ Function.Injective y' ∧ y' 0 = 0 ∧ y' 1 = 1 ∧
    placeDef_6 y' = placeDef_6 y ∧ diffHeight_2 y ≤ logHeight y' + finrank ℚ F

def AuxNs4548 : Prop := AuxNs5184 → AuxNs6622 → AuxNs5957.intermediateFieldDerivationDef_9 → AuxNs5957.intermediateFieldDerivationDef_13 →
  ∀ G, aux_sym_8606 G → AuxNs32.AuxNs263 G → AuxNs279 G (aux_sym_1727 G)
def auxDef_10659 : Prop := numberFieldPlaceAlgHomDef_4 → auxDef_5648 → ∀ G G₁ G', aux_sym_8606 G → Lift G₁ G' → AuxNs279 G G₁ →
  auxDef_513 G → AuxNs239 numberFieldFinrankLogDef_86 G'
def auxDef_5656 : Prop := numberFieldPlaceAlgHomDef_4 → auxDef_5648 → ∀ G G₁ G', aux_sym_8606 G → Lift G₁ G' → AuxNs279 G G₁ →
  logDef_4 G → AuxNs239 (fun d _ => numberFieldFinrankLogDef_55 d) G'

end aux_sym_5167.aux_sym_7962.AuxNs2938
