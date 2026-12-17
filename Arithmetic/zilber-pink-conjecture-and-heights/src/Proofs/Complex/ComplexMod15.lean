import Proofs.Scheme.SchemeMvpolyMatrix5
import Proofs.Matrix.MatrixSubmoduleSubgroupDefs

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open aux_sym_6671.AuxStruct23
open aux_sym_6671.aux_sym_10665 (aux_sym_5701)

def auxDef_2683 : Prop := ∀ D : AuxStruct54, ∃ c : ℕ, ∀ U y X, D.aux_sym_7570 U y → D.aux_sym_5355 U y ≤ D.sd y → aux_sym_2902.AuxNs4273 U X → aux_sym_2902.AuxNs4273 (D.aux_decl_364 y) ((X + 2) ^ c)
def auxDef_6966 : Prop := F.aux_sym_3740 → F.aux_sym_10759 → F.AuxNs5713 → F.AuxNs5361 → aux_sym_2902.auxDef_11408 → aux_sym_2902.aux_sym_5618 → auxDef_2683
def auxDef_13933 : Prop := ∀ (D : AuxStruct54) Γ, AuxNs326 D.L D.y₀ Γ →
  ∃ (r k : ℕ) (u : aux_sym_3583 D.n ℝ → Fin r → ℂ), AuxNs6671 D Γ k u ∧ ∀ i, aux_sym_5701 D k fun y => u y i
def auxDef_3240 : Prop := aux_sym_6649 → auxDef_13823 → auxDef_13933

end aux_sym_6671.AuxNs165
