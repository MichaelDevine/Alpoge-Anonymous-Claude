import Proofs.General.AuxLemmas1122

namespace aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
open aux_sym_5167.AuxNs477 aux_sym_5167.E.AuxNs6786

def auxDef_5225 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * auxDef_10095 q t ≤ 2 ^ (auxDef_6124 d q t + 6)

def auxDef_3860 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * auxDef_10095 q t ≤ 2 ^ (auxDef_6124 d q t + 6) →
  AuxNs1162 1 (auxDef_6124 d q t) 40 (aux_sym_4039 q t + 1)

def AuxNs6874 : Prop := ∀ d q t : ℕ, 3 ≤ q → 2 * auxDef_10095 q t ≤ 2 ^ (auxDef_6124 d q t + 6) →
  AuxNs1162 1 (auxDef_6124 d q t) 40 (aux_sym_4039 q t + 1) → AuxNs1162 1 (auxDef_6124 d q t) 100 (auxDef_2130 d q t)

def auxDef_7083 : Prop := ∀ d q t : ℕ, 3 ≤ q → AuxNs1162 1 (auxDef_6124 d q t) 100 (auxDef_2130 d q t) →
  AuxNs1162 7 (auxDef_6124 d q t) 300 (auxDef_10759 d q t)

def AuxNs3671 : Prop := ∀ d q t : ℕ, auxDef_6124 d q t + 300 ≤ d + 50 * (q + 6) ^ 2 * (t + 2)

def AuxNs3037 : Prop := ∀ (d q : ℕ) (δ A A' : ℝ), A ≤ A' → numberFieldMvpolyFinrankDef_88 d q δ A → numberFieldMvpolyFinrankDef_88 d q δ A'

end aux_sym_5167.AuxNs105.AuxNs3439.AuxNs1433.AuxNs781
