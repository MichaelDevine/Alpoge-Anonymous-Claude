import Proofs.Matrix.MatrixPrimeFilter

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

def AuxNs4616 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ),
    MatrixZmodNnrealStruct ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix Bool A (AuxNs265 p)) (j : Fin n) (N N' s : AuxNs265 p), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
      IsUnit (N - N') →
      ξ Z (matrixDef_12 N w) (nnrealDef_161 j) ⊞₂ ξ Z (matrixDef_12 N' w) (nnrealDef_161 j) = ξ Z (matrixDef_12 s w) (aux_sym_2299 j)

def AuxNs1868 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ),
    MatrixZmodNnrealStruct ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix Bool A (AuxNs265 p)) (j : Fin n), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
      aux_sym_2804 (ξ Z w (nnrealDef_161 j)) ^ 2 = (2 * (j : ℕ) + 1) * κ ∧
      aux_sym_6129 (ξ Z w (nnrealDef_161 j)) (ξ Z w (aux_sym_2299 j)) = 2 * aux_sym_2804 (ξ Z w (nnrealDef_161 j)) ^ 2 - κ ∧
      aux_sym_6129 (ξ Z w (aux_sym_2299 j)) (ξ Z w (aux_sym_2299 j)) + 4 * aux_sym_2804 (ξ Z w (nnrealDef_161 j)) ^ 2 -
        4 * aux_sym_6129 (ξ Z w (nnrealDef_161 j)) (ξ Z w (aux_sym_2299 j)) = 2 * κ

def AuxNs1166 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (h z V : W.M.F) (c : ℝ≥0) (κ : ℝ),
    (c + 2) * aux_sym_2804 z ^ 2 - κ ≤ aux_sym_6129 h z → dist h V ≤ c * aux_sym_2804 z → aux_sym_6129 z V = 2 * aux_sym_2804 z ^ 2 - κ →
    aux_sym_6129 V V + 4 * aux_sym_2804 z ^ 2 - 4 * aux_sym_6129 z V = 2 * κ → dist h ((c + 2) • z) ≤ √(2 * κ)

def AuxNs1200 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ),
    MatrixZmodNnrealStruct ζ ξ κ → matrixZmodDistDef_3 ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix Bool A (AuxNs265 p)) (j : Fin n) (k : ℕ) (N : Fin k → ℤ) (c : Fin k → ℝ≥0) (s : AuxNs265 p),
      AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → Function.Injective (fun v => (N v : ZMod p)) →
      (∀ v, IsUnit (s - (N v : AuxNs265 p))) → (∀ v, c v ≤ 1) →
      (∑ v, (c v : ℝ)) * aux_sym_2804 (ξ Z (matrixDef_12 s w) (nnrealDef_161 j)) ^ 2 - κ ≤
        aux_sym_6129 (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) (fun v => c v • ξ Z (matrixDef_12 (N v : AuxNs265 p) w) (nnrealDef_161 j))
          (auxDef_5373 s)) (ξ Z (matrixDef_12 s w) (nnrealDef_161 j))

def zmodPrimeDistDef_7 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F)
    (s : AuxNs265 p), Function.Injective (fun v => (N v : ZMod p)) →
    dist (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) u (auxDef_5373 s)) (u 0 ⊞₂ u 1) ≤ ∑ v : Fin k, aux_sym_2804 (u v.succ.succ)

def AuxNs3865 : Prop := AuxNs4616 → AuxNs1868 → AuxNs1166 → AuxNs1200 → zmodPrimeDistDef_7 → auxDef_5183

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
