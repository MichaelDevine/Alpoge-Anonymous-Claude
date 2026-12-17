module

public import Proofs.Metric.ZmodDistLog6
public import Proofs.Metric.ZmodDistLogMem

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5735

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.aux_sym_5838

variable {w : aux_sym_9833.AuxNs1686} {σ : Type} [Fintype σ] [DecidableEq σ]

def auxDef_14168 (A B : σ → ℕ) : Box (Sum.elim A B) ≃ Box (Sum.elim B A) where
  toFun X := fun
    | .inl i => X (.inr i)
    | .inr i => X (.inl i)
  invFun Y := fun
    | .inl i => Y (.inr i)
    | .inr i => Y (.inl i)
  left_inv X := by funext s; cases s <;> rfl
  right_inv Y := by funext s; cases s <;> rfl

def auxDef_6608 (A B : σ → ℕ) [∀ s, NeZero (Sum.elim A B s)] [∀ s, NeZero (Sum.elim B A s)]
    (y : AuxStruct302 w (Box (Sum.elim A B))) : AuxStruct302 w (Box (Sum.elim B A)) :=
  aux_sym_254 (auxDef_14168 B A) (AuxNs207.aux_lem_18682 (auxDef_14168 B A)) y

end aux_sym_10207.AuxNs200.AuxNs1625.AuxNs5735
