module
public import Proofs.NumberField.NumberFieldFinrankLinIndep2
public import Proofs.NumberField.NumberFieldPolyFinrank17
public import Proofs.NumberField.NumberFieldPlaceFinrank42
public import Proofs.NumberField.NumberFieldPolyFinrank12
public import Proofs.NumberField.NumberFieldPlaceFinrank47

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191.AuxNs380
open NumberField

def computableDef_119 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => auxDef_7697 (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def computableDef_112 : Prop :=
  ∀ A : ℕ × ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => auxDef_7920 (fun n R d t => A (n, R, d, t)) p.1 p.2.1 p.2.2

def computableDef_151 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => auxDef_8256 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def computableDef_144 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    Computable fun p : ℕ × ℕ × ℕ => aux_decl_815 (fun n d t => A (n, d, t)) p.1 p.2.1 p.2.2

def computableDef_120 : Prop :=
  ∀ A : ℕ × ℕ × ℕ → ℕ, Computable A →
    (Computable fun p : ℕ × ℕ => auxDef_7442 (fun n d t => A (n, d, t)) p.1 p.2) ∧
      Computable fun n : ℕ => auxDef_8955 (fun n d t => A (n, d, t)) n

def computableDef_45 : Prop :=
  ∀ (A : ℕ × ℕ × ℕ → ℕ) (aux_sym_9065 : ℕ → ℕ), Computable A → Computable aux_sym_9065 →
    Computable fun p : ℕ × ℕ × ℕ => auxDef_10265 (fun n d t => A (n, d, t)) aux_sym_9065 p.1 p.2.1 p.2.2

def auxDef_13911 : Prop := ∀ A : ℕ → ℕ → ℕ → ℕ, auxDef_7604 A → numberFieldFinrankLogDef_106 A

end aux_sym_5167.AuxNs191.AuxNs380
