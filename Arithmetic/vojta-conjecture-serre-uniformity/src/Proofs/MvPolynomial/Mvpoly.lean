module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly32

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open MvPolynomial

def auxDef_10590 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (a : F) (x : Fin 2 → F), f.lift (a • x) = a ^ δ • f.lift x

def auxDef_8208 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (x : Fin 2 → F), x ≠ 0 → f.lift x ≠ 0

def auxDef_13398 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (a : F) (x : Fin 2 → F), a ≠ 0 →
    (f.auxDef_7416 (a • x) ↔ f.auxDef_7416 x)

def auxDef_9831 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (x : Fin 2 → F), f.auxDef_7416 x → f.auxDef_7416 (f.lift x)

def auxDef_6897 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (S : Set F) (B : ℕ),
    {t : F | f.auxDef_7416 ![t, 1]} ⊆ S → S.encard ≤ B → f.auxDef_2468 (B + 1)

end aux_sym_5167.AuxNs1607
