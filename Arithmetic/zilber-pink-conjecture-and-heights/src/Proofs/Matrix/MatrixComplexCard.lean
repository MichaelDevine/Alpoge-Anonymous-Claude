import Proofs.MvPolynomial.MvpolyMatrixFinrank28
import Proofs.IntermediateField.IntermediateFieldPolyMatrix21

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021
open aux_sym_6671 Matrix
open aux_sym_6671.Top (aux_sym_6424)
open aux_sym_6671.LT.M (AuxStruct41)
def auxDef_1194 : Prop := ∀ R (E : aux_sym_6424) (K : AuxStruct41 E) (ι : Type) [Fintype ι] [DecidableEq ι], aux_sym_6058 R → aux_sym_8288 R K.a → aux_sym_8288 R K.b →
  ∃ (β : Matrix ι (Fin (Fintype.card (ι × Fin K.d))) ℂ) (γ : _), LT.M.aux_sym_2504 β γ K ∧ aux_sym_10453 R β ∧ aux_sym_10453 R γ
def complexDef_502 (F : Sc) : Prop := ∀ (D : AuxStruct54) R 𝔱 y (l : aux_sym_3583 D.n ℚ → ℂ) x (E : aux_sym_6424), aux_sym_9112 R D.L → D.aux_sym_7570 𝔱 y → D.aux_sym_5619 𝔱 = 𝔱 → aux_sym_5784 R 𝔱 → x ∉ aux_sym_13 𝔱 →
  (∀ a ∈ 𝔱, ad D.L ℂ (aux_sym_135 (aux_sym_8218 a)) *ᵥ x = l a • x ∧ l a ∈ E) → (∀ a ∈ 𝔱, aux_sym_8288 R a → aux_sym_1701 (F R) (l a)) ∧
    ∃ s : ℂ, s ≠ 0 ∧ aux_sym_8288 (F R) (s • x) ∧ ∀ k, (s • x) k ∈ E
end aux_sym_4729.aux_sym_5021
