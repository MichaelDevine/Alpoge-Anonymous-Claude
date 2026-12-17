import Proofs.MvPolynomial.MvpolyComplexCoeff
import Proofs.NumberField.NumberFieldMvpolyAlgHom10
set_option autoImplicit false
noncomputable section
namespace aux_sym_4970
open MvPolynomial AuxNs5946
section aux_sym_4681
variable {k : Type} [Field k] {ι : Type} {N d : ℕ}
def AuxNs32 (σ : ℕ) (a : k) : Prop :=
  ∃ p : Polynomial ℤ, p ≠ 0 ∧ p.natDegree ≤ σ ∧ (∀ i, (p.coeff i).natAbs ≤ σ) ∧ Polynomial.aeval a p = 0
def mvpolyCoeffDef_2 (σ : ℕ) (A : MvPolynomial ι k) : Prop := A.totalDegree ≤ σ ∧ ∀ m, AuxNs32 σ (A.coeff m)
def AuxNs302 (σ : ℕ) (Y : Set (Fin (N + 1) → k)) : Prop := ∃ W : Set (MvPolynomial (Fin (N + 1)) k),
  (∀ A ∈ W, mvpolyCoeffDef_2 σ A ∧ ∃ e, A.IsHomogeneous e) ∧ Y = {x | x ≠ 0 ∧ ∀ A ∈ W, eval x A = 0}
def auxDef_9530 (σ : ℕ) (f : AuxNs1847 k N d) : Prop := N ≤ σ ∧ 2 ≤ d ∧ ∀ i, mvpolyCoeffDef_2 σ (f.F i)
def auxDef_2422 (f : AuxNs1847 k N d) (n : ℕ) : Set (Fin (N + 1) → k) :=
  {x | ∃ a b : ℕ, a < b ∧ b ≤ n ∧ ∃ c : k, f.aux_sym_387^[b] x = c • f.aux_sym_387^[a] x}
end aux_sym_4681
def AuxNs305 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f : AuxNs1847 aux_sym_7787 N d) (Y : Set (Fin (N + 1) → aux_sym_7787)), auxDef_9530 σ f → AuxNs302 σ Y →
    let Z := aux_decl_443 (G σ) (Y ∩ auxDef_2422 f (T σ))
    AuxNs302 (G σ) Z ∧ Z ⊆ Y ∧ auxDef_7163 f.aux_decl_996 Z ∧ Y ∩ f.small (1 / (G σ + 1)) ⊆ Z
def AuxNs95 : Prop := ∃ G T : ℕ → ℕ, Computable G ∧ Computable T ∧
  ∀ (σ N d : ℕ) (f g : AuxNs1847 aux_sym_7787 N d) (Y : Set (Fin (N + 1) → aux_sym_7787)), auxDef_9530 σ f → auxDef_9530 σ g → AuxNs302 σ Y →
    let Z := aux_decl_443 (G σ) (Y ∩ auxDef_2422 f (T σ) ∩ auxDef_2422 g (T σ))
    Z ⊆ Y ∧ auxDef_7163 (f.aux_decl_996 ∩ g.aux_decl_996) Z ∧ Y ∩ f.small (1 / (G σ + 1)) ∩ g.small (1 / (G σ + 1)) ⊆ Z
def auxDef_122 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ N d : ℕ) (f : AuxNs1847 ℂ N d), auxDef_9530 σ f → f.aux_sym_388 σ (G σ)
def AuxNs1909 : Prop := ∃ G : ℕ → ℕ, Computable G ∧ ∀ (σ : ℕ) (f : aux_sym_4686.aux_sym_5908 aux_sym_7787) (P : aux_sym_4686.aux_sym_360 aux_sym_7787), (∀ i, mvpolyCoeffDef_2 σ (f (X i))) → mvpolyCoeffDef_2 σ P →
  aux_sym_4686.auxDef_9158 f → Irreducible P →
    (∃ (s : aux_sym_4686.aux_sym_5908 aux_sym_7787) (l : ℕ), 0 < l ∧ l ≤ G σ ∧ aux_sym_4686.aux_sym_377 s ≤ G σ ∧ s * s = 1 ∧ s * f ^ l * s = (f ^ l)⁻¹ ∧
      Function.fixedPoints (aux_sym_4686.aux_sym_47 s) = aux_sym_4686.aux_sym_5085 P) ∨
    ∀ x ∈ aux_sym_4686.small f (1 / (G σ + 1)) ∩ aux_sym_4686.aux_sym_5085 P, ∃ n, 0 < n ∧ n ≤ G σ ∧ (aux_sym_4686.aux_sym_47 f)^[n] x = x
end aux_sym_4970
