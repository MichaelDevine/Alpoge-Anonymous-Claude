module

public import Proofs.Finset.NnrealFinsetCard17

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxStruct21

open aux_sym_9833 aux_sym_10207.AuxNs5455 aux_sym_10207.AuxNs200.AuxNs5531

def auxDef_8163 (β₀ : ℝ) : ℝ := min (β₀ / 3) (1 / 500)

def aux_decl_913 (β : ℝ) (r h₀ : ℕ) : ℕ := (aux_sym_637 β r + 1) * 2 ^ h₀

def auxDef_6018 (β : ℝ) (r h₀ : ℕ) : Fin (aux_decl_913 β r h₀) ≃ Fin (aux_sym_637 β r + 1) × Fin (2 ^ h₀) :=
  finProdFinEquiv.symm

def auxDef_2240 (η β : ℝ) (r h₀ : ℕ) (t : Fin (aux_decl_913 β r h₀)) : ℤ → ℕ :=
  nnrealFinsetCardDef_2 η β r h₀ (auxDef_6018 β r h₀ t)

def logDef_76 (η β : ℝ) : ℤ := ⌈Real.log (7 / 5 * (1 - β)) / η⌉

end aux_sym_10207.AuxNs200.AuxStruct21
