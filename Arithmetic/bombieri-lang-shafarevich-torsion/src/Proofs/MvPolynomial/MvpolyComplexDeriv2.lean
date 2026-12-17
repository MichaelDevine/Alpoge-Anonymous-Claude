import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly28

set_option autoImplicit false
noncomputable section
namespace AuxNs5946
open MvPolynomial
variable {N d : ℕ}

def AuxNs1847.AuxStruct28 (f : AuxNs1847 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop := ∃ a b : ℕ, a < b ∧ f.aux_sym_387^[b] '' Y = f.aux_sym_387^[a] '' Y
def aux_decl_207 (Y : Set (Fin (N + 1) → ℂ)) (x : Fin (N + 1) → ℂ) : Set (Fin (N + 1) → ℂ) :=
  {v | ∀ P : MvPolynomial (Fin (N + 1)) ℂ, (∀ y ∈ Y, eval y P = 0) → ∑ i, eval x (pderiv i P) * v i = 0}
def AuxNs1847.complexDerivDef_18 (f : AuxNs1847 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Set (Fin (N + 1) → ℂ) :=
  {x | ∃ a b : ℕ, a < b ∧ (∃ c : ℂ, f.aux_sym_387^[b] x = c • f.aux_sym_387^[a] x) ∧ Function.Bijective (fderiv ℂ f.aux_sym_387^[b] x) ∧
    fderiv ℂ f.aux_sym_387^[b] x '' aux_decl_207 Y x = fderiv ℂ f.aux_sym_387^[a] x '' aux_decl_207 Y x}
def complexDerivDef_36 : Prop := ∀ (N d : ℕ) (f : AuxNs1847 ℂ N d), 2 ≤ d → ∀ Y, AuxNs4790 Y →
  (auxDef_7163 (f.complexDerivDef_18 Y) Y ↔ f.AuxStruct28 Y ∧ ∀ n, ∃ x ∈ Y, Function.Bijective (fderiv ℂ f.aux_sym_387^[n] x))
def AuxNs1847.auxDef_803 (f : AuxNs1847 ℂ N d) (Y : Set (Fin (N + 1) → ℂ)) : Prop :=
  ∃ (n j M : ℕ) (θ : AuxNs1847 ℂ M (d ^ j)) (B : Set (Fin (M + 1) → ℂ)) (H : AuxNs70 θ B) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → ℂ)),
    1 ≤ j ∧ auxDef_1054 Γ ∧ (∀ p ∈ Γ, Sum.elim (f.aux_sym_387^[j] (p ∘ Sum.inl)) (θ.aux_sym_387 (p ∘ Sum.inr)) ∈ Γ) ∧ (· ∘ Sum.inr) '' Γ = B ∧
    dim Γ = dim ((· ∘ Sum.inl) '' Γ) + 1 ∧ f.aux_sym_387^[n] '' Y ⊆ (· ∘ Sum.inl) '' Γ ∧ ∀ m > 0, ∀ c : ℂ, H.φ ^ m ≠ c • 1
def AuxNs6074 : Prop := ∀ (N d : ℕ) (f : AuxNs1847 ℂ N d), 2 ≤ d → ∀ Y, AuxNs4790 Y → auxDef_7163 f.aux_decl_996 Y → f.AuxStruct28 Y ∨ f.auxDef_803 Y

end AuxNs5946
