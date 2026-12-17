module
public import Proofs.Weierstrass.MeasureWeierstrassComplex
public import Proofs.Weierstrass.WeierstrassNumberFieldFinrank

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real

def auxDef_5729 (c : ℕ) (P S : ℕ → ℕ) (n : ℕ) : ℕ :=
  80 * c ^ 2 * (72 * (n + 1) ^ 2) * P (3 * n + 2) * (S n + 1)

def auxDef_9851 (K : ℕ → ℕ) : ℕ → ℕ := auxDef_5729 auxDef_9683 auxDef_11450 (auxDef_10742 K)

def auxDef_930 : Prop :=
  ∀ K : ℕ → ℕ, (∀ n : ℕ, NaturalInequalityAtInternal (1 / ((n : ℝ) + 1)) (K n)) → weierstrassDef_22 (auxDef_9851 K)

def auxDef_4129 : Prop :=
  ∀ (c : ℕ) (P S : ℕ → ℕ), AuxNs1978 → AuxNs4869 → weierstrassDef_51 → weierstrassComplexLogDef_7 c →
    auxDef_10300 → auxDef_13404 P → weierstrassComplexDef_28 → weierstrassDef_64 S →
      weierstrassDef_22 (auxDef_5729 c P S)

def computableDef_104 : Prop :=
  Computable auxDef_2057 ∧ Computable auxDef_11450 ∧ Computable auxDef_5445 ∧
    ∀ K : ℕ → ℕ, Computable K → Computable (auxDef_9851 K)

end AuxNs3019
