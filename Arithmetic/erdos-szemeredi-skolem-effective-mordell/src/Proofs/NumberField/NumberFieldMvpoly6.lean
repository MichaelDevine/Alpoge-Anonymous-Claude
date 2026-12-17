module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly32
public import Proofs.MvPolynomial.Mvpoly
public import Proofs.NumberField.NumberFieldMvpolyMatrix4
public import Proofs.NumberField.NumberFieldMvpolyFinrank23

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1607

open NumberField Height IsDedekindDomain Real Module MvPolynomial

def AuxNs749 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (X : ℝ), {s : ℝ | s ≤ X ∧ ∃ g : AuxNs2124 F δ, g.size = s}.Finite

def numberFieldDef_163 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (δ : ℕ) (f : AuxNs2124 F δ), ¬ f.auxDef_2468 2 →
    ∃ (g : AuxNs2124 F δ) (M : GL (Fin 2) F), f.AuxNs39 g M ∧ numberFieldDef_162 g

def auxDef_9104 : Prop := AuxNs749 → auxDef_9601 → auxDef_12632 → numberFieldDef_163

def AuxNs4292 : Prop := auxDef_9661 → numberFieldDef_163 → numberFieldDef_129

end aux_sym_5167.AuxNs1607
