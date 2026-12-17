import Proofs.Scheme.SchemeMvpolyMatrix5
import Proofs.Matrix.MatrixSubmoduleSubgroupDefs
import Proofs.Matrix.MatrixComplexNorm39

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs165
open aux_sym_6671.aux_sym_10665 (aux_sym_5701)

def auxDef_4220 : Prop := ∀ (D : AuxStruct54) Γ (M : ℕ), 0 < M → D.aux_sym_5807 M ≤ Γ → Γ ≤ D.aux_sym_5807 1 → ∃ (r k : ℕ) (u : aux_sym_3583 D.n ℝ → Fin r → ℂ),
  AuxNs6671 D Γ k u ∧ (∀ i, aux_sym_5701 D k fun y => u y i) ∧ ∀ y, D.aux_sym_3590 y → ∀ i j, IsAlgebraic ℚ (u y i / u y j)
def auxDef_3149 : Prop := aux_sym_6649 → aux_sym_10665.auxDef_10560 → H.complexNormExpDef_22 → F.AuxNs4347 → Nonempty aux_sym_10109 → auxDef_4220

end aux_sym_6671.AuxNs165
