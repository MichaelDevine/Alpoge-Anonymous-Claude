import Proofs.Matrix.MatrixComplex25
import Proofs.Matrix.MatrixFinrankSubmodule36

set_option autoImplicit false
noncomputable section
namespace AuxNs1671
open Matrix aux_sym_6671 AuxNs6218
open aux_sym_9078.F (aux_sym_4243)
def aux_sym_9788 {g r : ℕ} {B : AuxNs6218 g} (M : ℕ) (𝔲 : aux_sym_2832.Sub r) (a : B.P r) (S : Set (B.P r)) : Prop :=
  ∃ (E₂ : AuxStruct54) (e₂ : _) (𝔥 : _) (G : aux_sym_5898 E₂.n), aux_sym_2902.auxDef_688 (E := E₂) e₂ ∧ S.Nonempty ∧ (∀ T T', aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2832.aux_sym_2836 T T') →
    ∀ Z ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T, ∀ Z' ∈ aux_sym_2832.aux_sym_179 (aux_sym_2832.aux_decl_215 g 𝔲) T', aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2832.aux_sym_2836 Z Z')) ∧ S = aux_sym_1032 M {z | AuxNs21 B B e₂ 𝔥 G a z}
def auxDef_1637 (S : aux_sym_10109) : Prop := complexDef_642 S fun _ r M 𝔲 B _ _ θ => ∀ a ∈ B.X r,
  aux_sym_9078.F.auxDef_10868 (B.X r) (aux_sym_4243 θ) (aux_sym_9788 M 𝔲 a) ∧ aux_sym_9078.F.auxDef_7149 (B.X r) (aux_sym_4243 θ) (aux_sym_9788 M 𝔲 a)
def auxDef_10781 : Prop := auxDef_6380 → finrankDef_40 → complexEventuallyNhdsDef_6 → aux_sym_7009 → complexDef_334 → auxDef_4306 → finrankSubfieldComplexDef → auxDef_11638 → iUnionDef_5 → ∀ S, schemeDef_63 S → auxDef_3173 S → auxDef_1637 S
def auxDef_13187 : Prop := auxDef_9058 fun _ D μ₀ _ _ _ 𝔲 e => ∀ M Γ, e.subgroupDef_3 M Γ → ∀ a ∈ aux_sym_94 D μ₀, ∀ W ⊆ aux_sym_94 D μ₀, aux_sym_2832.aux_decl_443 (Eqv D Γ) W = W →
  (submoduleComplexDef_32 D μ₀ Γ a W ↔ aux_sym_9788 M 𝔲 (e.σ a) (aux_sym_1032 M (e.σ '' W)))
def auxDef_6593 : Prop := AuxNs1431 fun _ D μ₀ => ∀ Γ S, AuxNs326 D μ₀ Γ → AuxNs5921 D μ₀ Γ S → aux_sym_9078.F.auxDef_14139 (aux_sym_94 D μ₀) (aux_sym_4531 D μ₀ Γ) S
def auxDef_366 : Prop := AuxNs1431 fun _ D μ₀ => ∀ Γ, ∀ a ∈ aux_sym_94 D μ₀, (∀ S, submoduleComplexDef_32 D μ₀ Γ a S → AuxNs5921 D μ₀ Γ S) ∧
  ∀ p ∈ aux_sym_6318 D μ₀ a, submoduleComplexDef_32 D μ₀ Γ a (aux_sym_2832.aux_decl_443 (Eqv D Γ) {p})
def auxDef_6498 : Prop := auxDef_6233 → AuxNs3028 → auxDef_11238 → auxDef_8653 → auxDef_14198 → auxDef_8021 → auxDef_11117 → auxDef_13187 → auxDef_6593 → auxDef_366 → auxDef_4306 → auxDef_11638 → (∃ S, auxDef_1637 S) → finrankSubgroupComplexDef_2
def auxDef_10840 : Prop := (auxDef_11364 → auxDef_5437) ∧ (auxDef_366 → finrankSubgroupComplexDef_2 → subgroupComplexDef_14)
end AuxNs1671
