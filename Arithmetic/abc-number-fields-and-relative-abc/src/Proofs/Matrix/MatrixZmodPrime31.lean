import Proofs.Matrix.MatrixZmodPrime34
import Proofs.Matrix.MatrixZmodPrime35

open scoped NNReal
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

open Classical in
def AuxNs5965 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (ζ : AuxNs5297 W n),
  MatrixZmodNnrealStruct ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : AuxNs265 p)
    (a : σ × Fin n → ℝ≥0) (β : B) (j : Fin n) (θ : ℝ≥0) (c : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → Function.Injective (Sum.elim top bot) →
    (∀ β', aux_sym_437 (fun i => a (top β', i)) fun i => a (bot β', i)) →
    aux_decl_850 ξ κ Z w (top β) (bot β) (nnrealDef_150 (top β) (bot β) j)
      (insert ((s.coeff 0 : aux_sym_1256.aux_sym_7932 p)) (Finset.univ.image fun v => ((N v : AuxNs265 p).coeff 0 : aux_sym_1256.aux_sym_7932 p))) c →
    WittMatrixZmodStruct ξ κ Z w top bot N s a (θ • nnrealDef_150 (top β) (bot β) j) (θ • c)

def AuxNs3593 : Prop := AuxNs1970 → AuxNs5935 → AuxNs5012 → AuxNs3577 → AuxNs5965 →
  AuxNs5913 → AuxNs6497 → AuxNs4129.AuxNs2325 → auxDef_12217

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
