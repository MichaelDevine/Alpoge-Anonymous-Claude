module
public import Proofs.Matrix.MatrixIdealRingHomDefs

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : aux_sym_223) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def matrixDef_296 (t : Matrix κ' κ O) (S : T.Sub (κ × D)) : T.Sub (κ' × D) := S.map (aux_decl_305 ω t)

def matrixDef_54 (t : Matrix κ' κ O) (S : T.Sub (κ' × D)) : T.Sub (κ × D) := S.aux_sym_254 (aux_decl_305 ω t)

def matrixDef_268 [DecidableEq κ] (a : O) (S : T.Sub (κ × D)) : T.Sub (κ × D) :=
  matrixDef_296 T ω (a • (1 : Matrix κ κ O)) S

def auxDef_13445 [DecidableEq κ] (S : T.Sub (κ × D)) : Prop := ∀ a : O, matrixDef_268 T ω a S ≤ S

def matrixDef_300 {α β : Type} [DecidableEq β] (e : α ≃ β) : Matrix β α ℤ := fun b a => if e a = b then 1 else 0

def idealDef_36 (P : ℕ) (ε : ℕ → O) : Prop :=
  ∀ N : ℕ, ε N * ε N - ε N ∈ Ideal.span {(P : O) ^ N} ∧ ε (N + 1) - ε N ∈ Ideal.span {(P : O) ^ N}

def auxDef_8472 (ε : ℕ → O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], u κ ∈ T.C (κ × D) ∧ ∀ N : ℕ,
    u κ ⊔ T.aux_sym_9569 N (T.o.pow (κ × D)) = matrixDef_268 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.aux_sym_9569 N (T.o.pow (κ × D))

end aux_sym_9833.Field
