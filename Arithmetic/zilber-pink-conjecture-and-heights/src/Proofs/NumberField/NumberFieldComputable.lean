module
public import Proofs.NumberField.NumberFieldMvpolyFinrank3
public import Proofs.NumberField.NumberFieldFinrankIdeal2
public import Mathlib.Computability.Partrec

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2404.AuxNs3439

open aux_sym_4157 aux_sym_5167.AuxNs1607 IsDedekindDomain NumberField Real Module Height

def auxDef_1379 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ, numberFieldMvpolyFinrankDef_108 E C → mvpolyAevalSumDef → numberFieldFinrankPrimeDef_8 → numberFieldFinrankIdealDef_37 →
    numberFieldFinrankIdealDef_18 50400 → numberFieldFinrankLogDef_12 9 → mvpolyEvalDef_43 (finsetSumDef_99 E) (aux_sym_1869 C)

def auxDef_13850 : Prop :=
  ∀ E C : ℕ → ℕ, mvpolyEvalDef_43 E C →
    mvpolyEvalDef_47 (fun m => E (2 * m + 1)) (fun m => 923521 * C (2 * m + 1) ^ 2)

def auxDef_13313 : Prop := ∀ E C : ℕ → ℕ, mvpolyEvalDef_43 E C → mvpolyEvalDef_19

def auxDef_7673 : Prop := ∀ E C : ℕ → ℕ, mvpolyEvalDef_47 E C → mvpolyEvalDef_26

def computableDef_36 : Prop :=
  ∀ E C : ℕ → ℕ → ℕ → ℕ, Computable (fun p : ℕ × ℕ × ℕ => E p.1 p.2.1 p.2.2) →
    Computable (fun p : ℕ × ℕ × ℕ => C p.1 p.2.1 p.2.2) →
      Computable (auxDef_5897 E) ∧ Computable (auxDef_1036 C) ∧
        Computable (auxDef_6117 E) ∧ Computable (auxDef_3093 C)

end aux_sym_5167.AuxNs2404.AuxNs3439
