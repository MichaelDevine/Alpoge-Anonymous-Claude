module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix

@[expose] public section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open AuxNs3019

def weierstrassDef_10 : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

def primeDef_190 : Prop :=
  ∀ p : ℕ, p.Prime → p % 4 = 3 → weierstrassDef_14 weierstrassDef_10 p

def auxDef_724 : Prop := weierstrassNumberFieldZmodDef → primeDef_190

end aux_sym_5167.AuxNs105.aux_sym_66
