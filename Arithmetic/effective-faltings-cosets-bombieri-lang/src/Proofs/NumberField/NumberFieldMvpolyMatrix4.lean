module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly32
public import Proofs.MvPolynomial.Mvpoly

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def auxDef_12632 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g h : AuxNs2124 F δ) (M N : GL (Fin 2) F), f.AuxNs39 g M → g.AuxNs39 h N → f.AuxNs39 h (N * M)

def AuxNs2029 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : AuxNs2124 F δ) (M : GL (Fin 2) F), f.AuxNs39 g M →
    ∀ x, g.auxDef_7416 ((M : Matrix (Fin 2) (Fin 2) F).mulVec x) ↔ f.auxDef_7416 x

def auxDef_9661 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f g : AuxNs2124 F δ) (M : GL (Fin 2) F) (B : ℕ), f.AuxNs39 g M → (g.auxDef_2468 B ↔ f.auxDef_2468 B)

def AuxNs496 : Prop := AuxNs2029 → auxDef_13398 → auxDef_9661

def AuxNs2743 : Prop := ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (M : GL (Fin 2) F), ∃ g : AuxNs2124 F δ, f.AuxNs39 g M

def auxDef_9601 : Prop :=
  ∀ (F : Type) [Field F] (δ : ℕ) (f : AuxNs2124 F δ) (a b c : Fin 2 → F), f.auxDef_7416 a → f.auxDef_7416 b →
    f.auxDef_7416 c → aux_decl_39 a b ≠ 0 → aux_decl_39 a c ≠ 0 → aux_decl_39 b c ≠ 0 →
      ∃ (g : AuxNs2124 F δ) (M : GL (Fin 2) F), f.AuxNs39 g M ∧ g.AuxNs3507

def AuxNs3233 : Prop := AuxNs2743 → AuxNs2029 → auxDef_13398 → auxDef_9601

end aux_sym_5167.AuxNs1607
