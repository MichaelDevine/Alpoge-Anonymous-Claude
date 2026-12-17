import Proofs.MvPolynomial.MvpolyZmodPrime
import Proofs.General.AuxLemmas160
import Proofs.General.AuxLemmas484

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxStruct14
open E aux_sym_4249 aux_sym_4249.AuxNs1028 MvPolynomial aux_sym_349
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)

def cardDef_107 (F : ℕ → ℕ → ℕ) : Prop := ∀ (T : AuxNs4834) (a : ℕ), T.AuxNs406 → (∀ l, T.τ l ≤ 1) →
  Fintype.card T.ι ≤ a → T.n ≤ a → primeDef_102 T (F a T.k) (F a T.k)

def cardDef_135 (C : ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ], ℕ → ℕ → ℕ → ℕ → ℕ → Prop)
    (F : ℕ → ℕ → ℕ) : Prop :=
  ∀ (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s a k : ℕ), Fintype.card ι ≤ a → Fintype.card κ ≤ a →
    Fintype.card φ ≤ a → 0 < n → n ≤ a → s ≤ a → a ≤ k → C ι κ φ n s k (F a k) (F a k)

def auxDef_789 : Prop := ∀ F, cardDef_107 F → cardDef_135 mvpolyPrimeLogDef_3 (aux_sym_3224 F)

def auxDef_3064 : Prop := ∀ F, cardDef_135 mvpolyPrimeLogDef_3 F → cardDef_135 AuxStruct12 (auxDef_13421 F)

def auxDef_6727 : Prop := ∀ B, cardDef_135 AuxStruct12 B → ∀ d t : ℕ, aux_sym_4157.aux_sym_6738 d (1 / (t + 1)) (auxDef_4400 B d t)

def AuxNs6786 : Prop :=
  ∀ d t : ℕ, auxDef_9218 d t < aux_sym_4157.aux_sym_8097 3 (10 ^ 5 * 2 ^ d * (t + 2) - 1)

def auxDef_2375 : Prop := ∀ n A x : ℕ, A < aux_sym_4157.aux_sym_8097 3 x → aux_sym_4157.aux_sym_6738 1 (1 / (n + 1)) A →
  aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_4157.aux_sym_8097 4 (x + 1) : ℕ)

end aux_sym_5167.AuxStruct14
