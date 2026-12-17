import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly28

set_option autoImplicit false
noncomputable section
namespace AuxNs5946
open MvPolynomial
variable {k : Type} [Field k] {N d : ℕ}
def aux_decl_443 (C : ℕ) (P : Set (Fin (N + 1) → k)) : Set (Fin (N + 1) → k) :=
  {x | x ≠ 0 ∧ ∀ A : MvPolynomial (Fin (N + 1)) k, A.totalDegree ≤ C → (∀ y ∈ P, eval y A = 0) → eval x A = 0}
def AuxNs200 (D : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := aux_decl_443 D Y = Y ∧ ∀ y ∈ Y, ∀ c : k, c ≠ 0 → c • y ∈ Y
def auxDef_2227 (n : ℕ) (P : Set (Fin (N + 1) → k)) : Prop := ∃ x : Fin n → Fin (N + 1) → k, ∀ y ∈ P, ∃ i, ∃ c : k, y = c • x i
def AuxNs1847.aux_sym_388 (f : AuxNs1847 k N d) (D C : ℕ) : Prop := ∀ Y, AuxNs200 D Y →
  auxDef_7163 (f.aux_decl_996 ∩ Y) (aux_decl_443 C (f.aux_decl_996 ∩ Y)) ∧ ∀ n, auxDef_2227 n (f.aux_decl_996 ∩ Y) → auxDef_2227 C (f.aux_decl_996 ∩ Y)
def complexDef_163 : Prop := ∀ (N d D : ℕ) (f : AuxNs1847 ℂ N d), 2 ≤ d → ∃ C, f.aux_sym_388 D C
def coeffDef_13 : Prop := ∀ (N d D : ℕ) (H : ℝ), 2 ≤ d → ∃ C : ℕ, ∃ ε > (0 : ℝ), ∀ f : AuxNs1847 aux_sym_7787 N d, (∀ i m, aux_decl_136 ![1, (f.F i).coeff m] ≤ H) →
  f.aux_sym_388 D C ∧ ∀ Y, AuxNs200 D Y → ∀ η ∈ Set.Ioc 0 ε, ∃ Z, AuxNs200 C Z ∧ f.small η ∩ Y ⊆ Z ∧ Z ⊆ Y ∧ auxDef_7163 (f.small (C * η)) Z
end AuxNs5946
