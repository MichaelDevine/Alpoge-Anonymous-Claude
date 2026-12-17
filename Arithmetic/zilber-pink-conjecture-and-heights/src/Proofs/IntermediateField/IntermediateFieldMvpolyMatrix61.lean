import Proofs.MvPolynomial.MvpolySubgroupComplex3
import Proofs.IntermediateField.IntermediateFieldMatrixComplex
import Proofs.MvPolynomial.MvpolyMatrixFinrank28

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.Q
open aux_sym_6671 aux_sym_6671.AuxStruct54 Matrix MvPolynomial

def aux_sym_3535 {B κ : Type} (b : ℕ) (X : Set B) (θ : B → κ → ℂ) (S : Set B) : Prop :=
  ∃ 𝒢 : Set (MvPolynomial κ ℂ), (∀ P ∈ 𝒢, AuxNs30 b P) ∧ S = {y ∈ X | ∀ P ∈ 𝒢, ∀ s : ℂ, eval (s • θ y) P = 0}
variable (F : ℕ → ℕ)
def aux_sym_5183 : Prop := ∀ (D : AuxStruct54) R U, aux_sym_2788 D R → aux_sym_5021.aux_sym_5784 R U → D.Sub U → (aux_sym_108 D.L D.y₀ U).Nonempty → ∃ (H : AuxStruct54) (α : _) (z : _),
  aux_sym_2788 H (F R) ∧ AuxNs4330 (F R) α ∧ auxDef_6426 ℝ (F R) z ∧ aux_sym_3340 H D α z ∧ aux_sym_108 D.L D.y₀ U = (aux_sym_4062 α *ᵥ · + z) '' H.X
def auxDef_8563 : Prop := auxDef_3007 fun D C M R => ∀ Γ, D.aux_sym_5807 M ≤ Γ → Γ ≤ D.aux_sym_5807 1 → ∀ S, submoduleDef_86 D.L D.y₀ Γ R S → aux_sym_3535 (F R) D.X (C.θ M) S
def auxDef_13442 : Prop := auxDef_3007 fun D C M R => ∃ a ≤ F R, ∃ (r : ℕ) (θ' : Fin r → aux_sym_2504 D.L D.y₀ → ℂ) (ζ' : ℂ),
  C.ζ M ∈ IntermediateField.adjoin ℚ {ζ'} ∧ AuxNs400 D.L D.y₀ θ' M (F R) ζ' ∧ aux_sym_4729.F.aux_sym_6157 D (C.θ M) θ' ζ' a ∧
    ∀ b S, aux_sym_6058 b → aux_sym_3535 b D.X (C.θ M) S → mvpolyComplexOptionDef_6 D.L D.y₀ θ' (A 9 b) S
def auxDef_10406 : Prop := ∀ (D : AuxStruct54) M Γ, 0 < M → D.aux_sym_5807 M ≤ Γ → Γ ≤ D.aux_sym_5807 1 → ∀ S V W, auxDef_1201 D.L D.y₀ Γ V W →
  IsLeast {S | AuxNs5216 D.L D.y₀ Γ S ∧ W ⊆ S} S → AuxNs5 D.L D.y₀ Γ W (V ∩ S)
def auxDef_13932 : Prop := ∀ F, AuxStruct114 F → aux_sym_5021.aux_sym_8373 F → aux_sym_5021.matrixLinearMapDef_8 F → aux_sym_5183 (aux_sym_8270 F)
def auxDef_9853 : Prop := ∀ F, aux_decl_957 F → auxDef_12687 F → aux_sym_5183 F → auxDef_8563 (aux_sym_8270 F)
def auxDef_6280 : Prop := aux_sym_4729.F.schemeIntermediateFieldDef → aux_sym_4729.F.auxDef_9597 → auxDef_10406 → ∀ F, AuxStruct123 F → auxDef_13442 F → auxDef_8563 F → AuxNs237

end aux_sym_4729.Q
