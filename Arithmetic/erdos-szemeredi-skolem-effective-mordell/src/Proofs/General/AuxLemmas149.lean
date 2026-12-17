module
public import Proofs.MvPolynomial.MvpolyMatrixDet29

@[expose] public section

namespace aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
open aux_sym_5167.V.AuxNs391 aux_sym_5167.One

def auxDef_6105 (a g : ℕ) : ℕ := (a + g + 2) ^ (6 * a + 50)

def AuxNs6678 : Prop := ∀ a g N s' W D l' : ℕ, N ≤ a → s' ≤ a → W ≤ a ^ 3 → D ≤ W → l' ≤ D →
  2 * g + auxDef_12751 N s' W ≤ auxDef_6105 a g ∧ auxDef_1545 N g W D l' ≤ auxDef_6105 a g ∧
    2 * (auxDef_4920 N g W D l' + 1) * (auxDef_12751 N s' W * auxDef_1545 N g W D l' + 1) ≤ auxDef_6105 a g ∧
    auxDef_6097 N s' W + 3 * (N + 1) ^ 2 + 4 ≤ auxDef_6105 a g ∧ 4 * (W + 1) * (D + l' + N + 2) ≤ auxDef_6105 a g ∧
    auxDef_6105 a g ≤ aux_sym_6031 a g

def AuxNs5461 : Prop := finsetDef_250 → AuxNs3499 → AuxNs5567 → AuxNs1189 → mvpolyMatrixIdealDef_13 → AuxNs6678 →
  auxDef_1115

end aux_sym_5167.AuxNs105.AuxNs6835.AuxNs207
