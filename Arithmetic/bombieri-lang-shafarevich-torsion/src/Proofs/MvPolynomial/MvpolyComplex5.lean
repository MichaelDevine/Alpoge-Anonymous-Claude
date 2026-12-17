import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly28

set_option autoImplicit false
namespace AuxNs5946
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}

def AuxNs1847.AuxNs294 (f : AuxNs1847 k N d) : Prop := ∀ (j M : ℕ) (θ : AuxNs1847 k M (d ^ j)) (Γ : Set (Fin (N + 1) ⊕ Fin (M + 1) → k)), 1 ≤ j → auxDef_1054 Γ →
  (∀ p ∈ Γ, Sum.elim (f.aux_sym_387^[j] (p ∘ Sum.inl)) (θ.aux_sym_387 (p ∘ Sum.inr)) ∈ Γ) → (· ∘ Sum.inl) '' Γ = {x | x ≠ 0} → dim Γ = N + 2 →
    dim ((· ∘ Sum.inr) '' Γ) = 1 ∨ dim ((· ∘ Sum.inr) '' Γ) = N + 1
def AuxNs1847.mvpolyDef_97 (f : AuxNs1847 k N d) : Prop := ∀ h : MvPolynomial (Fin (N + 1)) k, h ≠ 0 → ∃ (n e : ℕ) (Q P P' : MvPolynomial (Fin (N + 1)) k),
  Q.IsHomogeneous e ∧ Irreducible Q ∧ Irreducible P ∧ Irreducible P' ∧ ¬ P ∣ h ∧ ¬ P' ∣ h ∧ P' ∣ (bind₁ f.F)^[n] Q ∧
    multiplicity P' ((bind₁ f.F)^[n] Q) < multiplicity P ((bind₁ f.F)^[n] Q)
def AuxNs1847.auxDef_8280 (f : AuxNs1847 k N d) (Y : Set (Fin (N + 1) → k)) : Prop :=
  ∃ (a b : ℕ) (X : Set (Fin (N + 1) → k)), 1 ≤ b ∧ AuxNs4790 X ∧ dim X ≤ N ∧ f.aux_sym_387^[b] '' X = X ∧ f.aux_sym_387^[a] '' Y ⊆ X

def complexDef_253 : Prop := ∀ (N d : ℕ) (f : AuxNs1847 ℂ N d), 2 ≤ d → f.AuxNs294 → f.mvpolyDef_97 → ∀ Y, AuxNs4790 Y → dim Y ≤ N → auxDef_7163 f.aux_decl_996 Y → f.auxDef_8280 Y

end AuxNs5946
