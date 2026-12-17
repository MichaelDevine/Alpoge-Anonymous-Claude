module
public import Proofs.NumberField.NumberFieldFinrankLog29

@[expose] public section

noncomputable section

namespace AuxNs3019.AuxNs4487

open Polynomial AuxNs3019.AuxNs6255

def polyDef_154 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → 0 < f.natDegree → AuxNs6188 (X ^ 2 - C f) t y → AuxNs699 k K

def polyAevalDef_2 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → y ^ 2 = aeval t f → y ≠ 0 →
      AuxNs19 k t y⁻¹ ∧ AuxNs19 k t (t * y⁻¹)

def polyDef_200 : Prop :=
  ∀ (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (f : k[X]) (t y : K),
    Squarefree f → f.natDegree = 6 → AuxNs6188 (X ^ 2 - C f) t y → AuxNs699 k K ∧ 2 ≤ aux_sym_2928 k K

def auxDef_9845 : Prop :=
  AuxNs6020 → kaehlerSubmoduleLinIndepDef_2 → polyDef_154 → polyAevalDef_2 → polyDef_200

def auxDef_10729 : Prop :=
  AuxNs1403 → polyDef_200 → ∀ G : ℕ → ℕ, numberFieldPolyFinrankDef_11 G → polyDef_60 (G 7)

end AuxNs3019.AuxNs4487
