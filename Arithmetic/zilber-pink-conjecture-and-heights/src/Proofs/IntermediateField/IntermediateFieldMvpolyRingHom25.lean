import Proofs.IntermediateField.IntermediateFieldRingHomSubgroupDefs
import Proofs.Scheme.SchemeIntermediateFieldMvpoly5
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix61

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs6148
open aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial AuxNs6332
open aux_sym_9078 (aux_sym_5591)
open aux_sym_3620 (AuxNs6792)

section
variable (D : AuxStruct54) {r : ℕ} (θ' : Fin r → aux_sym_2504 D.L D.y₀ → ℂ)
def AuxNs3073 (K : Set ℂ) (U : Set (aux_sym_3583 D.n ℝ)) : Prop := ∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ U, ∃ y' ∈ U,
  (σ ∘ ·) '' aux_decl_194 D.L D.y₀ θ' {y} = aux_decl_194 D.L D.y₀ θ' {y'}
def intermediateFieldComplexDef_4 (M : ℕ) (C : ℕ → ℕ → ℕ) (κ : ℕ) : Prop := ∀ Λ, D.aux_sym_5807 M ≤ Λ → Λ ≤ D.aux_sym_5807 1 → ∀ U (w d e : ℕ) (K : IntermediateField ℚ ℂ),
  0 < e → AuxNs317 d K → AuxNs200 D.L D.y₀ Λ w U → AuxNs3073 D θ' K U → AuxNs1384 D.L D.y₀ Λ θ' K (C w e * (d : ℝ) ^ (1 / (e : ℝ))) ((C w 1 * d : ℝ) ^ κ) U
end
def auxDef_2625 : Prop := ∀ (B κ : Type) (X : Set B) (θ : B → κ → ℂ) (K : Subfield ℂ) δ V, Countable K → AuxNs6792 X θ Set.univ δ V →
  (∀ σ : ℂ ≃+* ℂ, (∀ z ∈ K, σ z = z) → ∀ y ∈ V, ∃ y' ∈ V, aux_sym_5591 (σ ∘ θ y) (θ y')) → AuxNs6792 X θ K δ V
def auxDef_768 : Prop := auxDef_13075 fun D M κ _ θ => ∀ r θ' Θ k l a (ξ : ℂ) b C aux_sym_6518, AuxStruct68 D (r := r) θ θ' Θ k l a → 16 ≤ b → Fintype.card κ ≤ b → r ≤ b →
  k ≤ b → aux_sym_1701 b ξ → (∀ m i, (a m).coeff i ∈ IntermediateField.adjoin ℚ {ξ}) →
  (∀ σ : ℂ ≃+* ℂ, σ ξ = ξ → ∀ y ∈ D.X, ∃ y' ∈ D.X, aux_sym_5591 (σ ∘ θ y) (θ y')) → complexDef_33 D M θ ξ C aux_sym_6518 →
    intermediateFieldComplexDef_4 D θ' M (fun w e => aux_sym_8248 3 b * (C w (b * e) + C w 1 + 1) ^ b) aux_sym_6518
def auxDef_1590 : Prop := ∀ (D : AuxStruct54) M s r θ' ζ b₀ b C C' κ, 0 < M → 3 ∣ M → AuxNs400 D.L D.y₀ (r := r) θ' M s ζ → subgroupDef_26 D 1 b₀ →
  (s * M ^ D.n ^ 2).factorial + 2 ^ s * s + (D.n * b₀ + D.n + 1) ^ (s + 1) ≤ b → 0 < κ → intermediateFieldComplexDef_4 D θ' M C κ →
  (∀ δ e, b ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e) → auxDef_3491 D.L D.y₀ θ' M s ζ C' κ
def cardDef_23 : Prop := ∀ (D : AuxStruct54) (κ : Type) [Fintype κ] r θ θ' Θ k l a b S, AuxStruct68 D (κ := κ) (r := r) θ θ' Θ k l a → aux_sym_6058 b → Fintype.card κ ≤ b →
  r ≤ b → l ≤ b → (∀ m, AuxNs30 b (a m)) → aux_sym_7604 b (· ∈ aux_sym_10149 D.X θ) → Q.aux_sym_3535 b D.X θ S → mvpolyComplexOptionDef_6 D.L D.y₀ θ' (A 60 b) S
def auxDef_10406 : Prop := ∀ (D : AuxStruct54) M Γ, 0 < M → AuxNs326 D.L D.y₀ Γ → ∀ S V W, auxDef_1201 D.L D.y₀ Γ V W →
  IsLeast {S | AuxNs5216 D.L D.y₀ Γ S ∧ W ⊆ S} S → AuxNs5 D.L D.y₀ Γ W (V ∩ aux_sym_1032 (D.aux_sym_5807 M) S)
def auxDef_5913 : Prop := ∀ n (L : MatrixSumStruct n), ∀ J ∈ aux_sym_8060 L, ∀ J' ∈ aux_sym_94 L J, ∀ M R r (θ : Fin r → aux_sym_2504 L J → ℂ) ζ, AuxNs400 L J θ M R ζ →
  ∃ θ' : Fin r → aux_sym_2504 L J' → ℂ, AuxNs400 L J' θ' M R ζ ∧ ∀ C k c, auxDef_3491 L J' θ' M R ζ C k ∧ auxDef_1373 L J' θ' M c →
    auxDef_3491 L J θ M R ζ C k ∧ auxDef_1373 L J θ M c
def auxDef_6280 : Prop := F.schemeIntermediateFieldDef → schemeCardDef → auxDef_10987 → auxDef_13383 → auxDef_5913 → auxDef_768 → auxDef_1590 → cardDef_23 → auxDef_10406 → ∀ F, AuxStruct123 F → auxDef_12687 F → Q.auxDef_8563 F → AuxNs896

end aux_sym_4729.AuxNs6148
