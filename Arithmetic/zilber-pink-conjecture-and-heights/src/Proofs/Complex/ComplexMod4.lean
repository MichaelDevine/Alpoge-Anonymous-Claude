import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule
import Proofs.IntermediateField.IntermediateFieldMatrixComplex

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.G
open aux_sym_6671

def auxDef_2683 : Prop := ∀ (D : AuxStruct54) R, aux_sym_6058 R → aux_sym_270 D.L R → ∀ U y X, D.aux_sym_7570 U y → D.aux_sym_5355 U y ≤ D.sd y → aux_sym_2902.AuxNs4273 U X →
  aux_sym_2902.AuxNs4273 (D.aux_decl_364 y) ((X + 2) ^ A 9 R)
def auxDef_6583 : Prop := aux_sym_2902.auxDef_5044 fun D D' E e => ∀ R, aux_sym_6058 R → E.n ≤ R → ∀ (G : aux_sym_5898 E.n) (X : ℕ), aux_sym_2902.AuxNs4273 G X → (∀ b, aux_sym_2902.aux_sym_297 e 0 b ∈ G → b = 0) →
  ∃ N : ℕ, 0 < N ∧ N ≤ (X + 2) ^ A 9 R ∧ ∀ (a : aux_sym_3583 D.n ℤ) (b : aux_sym_3583 D'.n ℚ), aux_sym_2902.aux_sym_297 e (aux_sym_7755 a) b ∈ G → ∃ t, (N : ℚ) • b = aux_sym_7755 t
def auxDef_5913 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ J' ∈ aux_sym_94 L J, ∀ M R r (θ' : Fin r → aux_sym_2504 L J' → ℂ) ζ k,
  AuxNs400 L J' θ' M R ζ → auxDef_10500 L J' θ' M ζ k → ∃ θ : Fin r → aux_sym_2504 L J → ℂ, AuxNs400 L J θ M R ζ ∧ auxDef_10500 L J θ M ζ k
def auxDef_6280 : Prop := aux_sym_4729.F.schemeIntermediateFieldDef → aux_sym_4729.F.auxDef_9597 → auxDef_2683 → auxDef_6583 → auxDef_5913 → ∀ F, AuxStruct123 F → auxDef_13442 F → AuxNs92

end aux_sym_4729.G
