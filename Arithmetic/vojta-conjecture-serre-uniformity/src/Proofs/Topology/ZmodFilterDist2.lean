import Proofs.Matrix.MatrixZmodPrime15
import Proofs.WittVector.WittMatrixDet5

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

def AuxNs501 : Prop := primeDef_21 fun ζ ξ κ => MatrixZmodNnrealStruct ζ ξ κ → ∀ l, matrixZmodDistDef_4 ξ l → matrixZmodDistDef_2 ξ l

def AuxNs4909 : Prop := AuxNs3848 → primeDef_21 fun {p} _ _ _ {n} ζ ξ κ => MatrixZmodNnrealStruct ζ ξ κ →
  ∀ κ₁ l, ZmodDistNnrealStruct ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → aux_sym_1797 → ZMod (p ^ n)) (V : B → aux_sym_1797 → ZMod (p ^ n)),
    AuxNs2909 (fun ω α => Sum.elim Z V α ω) → AuxNs2909 (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, matrixZmodDef_40 ζ ξ (Sum.elim Z V) (.inr b) N ∧ matrixZmodDef_40 ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : aux_sym_1256.aux_sym_7932 p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (aux_sym_9448 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (aux_sym_9448 b k c t) (Pi.single ((), j) 1)) ≤ 4 * l * √(aux_sym_1256.H fun ω => Z k ω - Z' k ω)

def auxDef_10810 : Prop := AuxNs3848 → AuxNs6008 → AuxNs3316 → auxDef_13376 → auxDef_13803 → auxDef_6576 →
  AuxNs4909 → primeDef_21 fun ζ ξ κ => MatrixZmodNnrealStruct ζ ξ κ →
  ∀ κ₁ l, ZmodDistNnrealStruct ζ κ κ₁ l → matrixZmodDistDef_4 ξ l

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
