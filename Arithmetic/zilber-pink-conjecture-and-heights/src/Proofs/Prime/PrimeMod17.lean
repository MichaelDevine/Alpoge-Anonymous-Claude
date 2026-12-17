import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix20
import Proofs.Matrix.MatrixDetFinrank23
import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix25

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.X
open aux_sym_6671
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def AuxNs3175 := auxDef_10688 F AuxNs301.auxDef_2249
def aux_sym_10315 : Prop := ∀ D n R, aux_sym_5021.AuxNs363 R D → D.n ≤ n → n ≤ R → AuxNs301.aux_sym_10315 S D n (F R)
def auxDef_1658 := auxDef_7314 F (AuxNs301.logDef_101 S)
def auxDef_5684 : Prop := ∀ D R, aux_sym_2788 D R → Top.auxDef_13952 D → aux_sym_10278.AuxNs363 D → aux_sym_5021.AuxNs363 (F R) D
def auxDef_12822 : Prop := ∀ D R (r₀ : ℕ) [Fact r₀.Prime], aux_sym_2788 D R → Top.auxDef_13952 D → 2 < r₀ → r₀ ≤ R → AuxNs5718.AuxStruct21 S D (F R) r₀
end aux_sym_4729.X
