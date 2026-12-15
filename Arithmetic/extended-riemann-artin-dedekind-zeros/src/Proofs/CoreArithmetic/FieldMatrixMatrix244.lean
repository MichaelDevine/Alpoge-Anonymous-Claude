module
public import Proofs.CoreArithmetic.FieldToF

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D] (T : Closed2) (ω : Module.Basis D ℤ O)
  {κ κ' : Type} [Fintype κ] [Fintype κ']

def matrixMatrixDef_244 (t : Matrix κ' κ O) (S : T.Sub (κ × D)) : T.Sub (κ' × D) := S.map (matrixDef_8 ω t)

def matrixDef_162 (t : Matrix κ' κ O) (S : T.Sub (κ' × D)) : T.Sub (κ × D) := S.tensorLiouvilleDef_10 (matrixDef_8 ω t)

def matrixDef_708 [DecidableEq κ] (a : O) (S : T.Sub (κ × D)) : T.Sub (κ × D) :=
  matrixMatrixDef_244 T ω (a • (1 : Matrix κ κ O)) S

def IsMatrixLePred38 [DecidableEq κ] (S : T.Sub (κ × D)) : Prop := ∀ a : O, matrixDef_708 T ω a S ≤ S

def matrixDef_788 {α β : Type} [DecidableEq β] (e : α ≃ β) : Matrix β α ℤ := fun b a => if e a = b then 1 else 0

def IsIdealMemPred8 (P : ℕ) (ε : ℕ → O) : Prop :=
  ∀ N : ℕ, ε N * ε N - ε N ∈ Ideal.span {(P : O) ^ N} ∧ ε (N + 1) - ε N ∈ Ideal.span {(P : O) ^ N}

def CoreArithmeticStruct310 (ε : ℕ → O) (u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)) : Prop :=
  ∀ (κ : Type) [Fintype κ] [DecidableEq κ], u κ ∈ T.C (κ × D) ∧ ∀ N : ℕ,
    u κ ⊔ T.tensorPower N (T.o.pow (κ × D)) = matrixDef_708 T ω (ε N) (T.o.pow (κ × D)) ⊔ T.tensorPower N (T.o.pow (κ × D))

end AnalyticZeroFree.Field
