import Proofs.General.AuxLemmas1147
import Proofs.General.AuxLemmas1145

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477 aux_sym_5167.E.AuxNs6786 aux_sym_5167.AuxStruct14

def AuxNs4462 : Prop := ∀ B : ℕ → ℕ → ℕ, cardDef_135 AuxStruct12 B → ∀ d q t : ℕ, 3 ≤ q →
  numberFieldMvpolyFinrankDef_88 d q (1 / (t + 1)) (auxDef_2982 B d q t)

def AuxNs5566 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * auxDef_10095 q t ≤ 2 ^ (auxDef_6124 d q t + 6) →
  auxDef_3782 d q t ^ 4 ≤ 2 ^ (4 * auxDef_6124 d q t + 40)

def AuxNs5187 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * auxDef_10095 q t ≤ 2 ^ (auxDef_6124 d q t + 6) →
  auxDef_3782 d q t ^ 4 ≤ 2 ^ (4 * auxDef_6124 d q t + 40) → AuxNs1162 1 (auxDef_6124 d q t) 100 (auxDef_2130 d q t) →
  AuxNs1162 1 (4 * auxDef_6124 d q t + 130) 160 (auxDef_2982 auxDef_10945 d q t)

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
