import Proofs.WittVector.WittMatrixZmod22

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

def AuxNs1970 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (ζ : AuxNs5297 W n),
  MatrixZmodNnrealStruct ζ ξ κ → matrixZmodDef_21 ξ κ → matrixZmodDistDef_3 ξ κ

def AuxNs5935 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (ζ : AuxNs5297 W n),
  MatrixZmodNnrealStruct ζ ξ κ → matrixZmodDef_23 ξ κ → matrixZmodDef_21 ξ κ

def AuxNs3577 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (ζ : AuxNs5297 W n),
  MatrixZmodNnrealStruct ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : AuxNs265 p)
    (a b : σ × Fin n → ℝ≥0), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    WittMatrixZmodStruct ξ κ Z w top bot N s a b (aux_sym_10033.AuxNs4528.aux_sym_2745 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) (ξ Z w b))

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
