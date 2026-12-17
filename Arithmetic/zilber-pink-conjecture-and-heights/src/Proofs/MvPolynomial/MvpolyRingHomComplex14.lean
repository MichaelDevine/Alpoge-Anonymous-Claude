import Proofs.MvPolynomial.MvpolyMatrixSubgroup13
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly15

set_option autoImplicit false
noncomputable section
namespace AuxNs5875
open aux_sym_6671 AuxNs1671 MvPolynomial
open aux_sym_4729 (aux_sym_6058 A AuxStruct114 aux_decl_957 aux_sym_8270 aux_sym_17 aux_sym_1701)
open AuxNs893 (aux_sym_6599)
open aux_sym_9078 (aux_sym_5591)

def aux_sym_7730 {S S' : AuxNs576} (R : S.AuxNs297 S') (ρ : ℂ) (b : ℕ) : Prop := ∀ p p' u u' x x', R.R p p' → aux_sym_5591 (S.θ p) u → aux_sym_5591 (S'.θ p') u' →
  (∀ f : MvPolynomial (Unit ⊕ S.κ ⊕ S'.κ) ℤ, aux_sym_9078.aux_sym_3096.aux_sym_4958 f b (2 ^ b) → aeval (Sum.elim (fun _ => ρ) (Sum.elim u u')) f = 0 →
    aeval (Sum.elim (fun _ => ρ) (Sum.elim x x')) f = 0) → (∀ i, u i ≠ 0 → x i ≠ 0) → (∀ i, u' i ≠ 0 → x' i ≠ 0) →
    ∃ T T', R.R T T' ∧ aux_sym_5591 (S.θ T) x ∧ aux_sym_5591 (S'.θ T') x'
def ringHomComplexCardDef : Prop := ∀ b, aux_sym_6058 b → ∃ ρ : ℂ, aux_sym_6599 (fun _ : Unit => ρ) (A 20 b) (A 20 b) ∧ (∀ σ : ℂ ≃+* ℂ, σ ρ = ρ → ∀ x, aux_sym_1701 b x → σ x = x) ∧
  ∀ (S S' : AuxNs576) (R : S.AuxNs297 S'), Fintype.card S.κ ≤ b → Fintype.card S'.κ ≤ b → aux_sym_3464 R b → aux_sym_7730 R ρ (A 20 b)
def auxDef_7790 : Prop := aux_sym_4729.K.auxDef_9569 → aux_sym_4729.K.auxDef_9620 → ringHomComplexCardDef
structure aux_sym_703 (F : ℕ → ℕ) (S : aux_sym_10109) : Prop where
  aux_sym_8744 : aux_decl_957 F
  aux_sym_6833 : ∀ D, aux_sym_4729.AuxStruct65 (S.C D)
  nm : aux_sym_4729.AuxNs3439 F S
  red : aux_sym_4729.auxDef_12687 F
  aux_sym_822 : aux_sym_4729.auxDef_12833 F
  aux_sym_6827 : aux_sym_6671.auxDef_37 S
  aux_sym_7690 : auxDef_9637 F
def aux_sym_10509 (X Y : (ℕ → ℕ) → aux_sym_10109 → Prop) : Prop := ∀ F S, aux_sym_703 F S → X F S → Y (aux_sym_8270 F) S
def auxDef_8844 : Prop := aux_sym_10509 auxDef_13299 finsetCardDef_3
def aux_decl_756 : Prop := aux_sym_10509 auxDef_13299 auxDef_6716
def auxDef_10847 : Prop := aux_sym_10509 (fun F S => auxDef_13299 F S ∧ auxDef_6716 F S) complexDef_620
def auxDef_1808 : Prop := aux_sym_10509 complexDef_620 fun F S => auxDef_7493 F S ∧ auxDef_14276 F S
def auxDef_13664 : Prop := ∀ F S, aux_sym_703 F S → auxDef_4151 F S → auxDef_7254 F S → numberFieldFinrankDef_106 (aux_sym_17 (aux_sym_8270 F)) S
def auxDef_4169 : Prop := aux_sym_10509 (fun F S => auxDef_7493 F S ∧ finsetCardDef_3 F S ∧ auxDef_4151 F S ∧ auxDef_7254 F S ∧ numberFieldFinrankDef_106 F S) fun F S => auxDef_10423 F S ∧ auxDef_1058 F S
def auxDef_13237 : Prop := aux_sym_10509 (fun F S => complexDef_620 F S ∧ auxDef_7493 F S ∧ auxDef_14276 F S ∧ auxDef_10423 F S) auxDef_9430
def auxDef_9256 : Prop := AuxNs189 → auxDef_12190 → AuxNs893.auxDef_12427 → ∀ F S, aux_sym_703 F S → auxDef_14276 F S → finsetCardDef_3 F S → auxDef_6716 F S → auxDef_1058 F S → auxDef_9430 F S → auxDef_2178 (aux_sym_17 (aux_sym_17 (aux_sym_8270 F))) S
end AuxNs5875
