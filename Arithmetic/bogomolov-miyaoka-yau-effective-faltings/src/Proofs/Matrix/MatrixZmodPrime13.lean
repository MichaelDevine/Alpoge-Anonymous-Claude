import Proofs.WittVector.WittMatrixZmod16

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

def AuxNs1970 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (ζ : AuxNs5297 W n),
  MatrixZmodNnrealStruct ζ ξ κ → matrixZmodDef_21 ξ κ → matrixZmodDistDef_3 ξ κ

def AuxNs5935 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (ζ : AuxNs5297 W n),
  MatrixZmodNnrealStruct ζ ξ κ → matrixZmodDef_23 ξ κ → matrixZmodDef_21 ξ κ

def matrixZmodPrimeDef_7 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (ζ : AuxNs5297 W n),
  MatrixZmodNnrealStruct ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : AuxNs265 p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → Function.Injective (Sum.elim top bot) →
    WittMatrixZmodStruct ξ κ Z w top bot N s a b₁ c₁ → WittMatrixZmodStruct ξ κ Z w top bot N s a b₂ c₂ →
    WittMatrixZmodStruct ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def AuxNs3577 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (ζ : AuxNs5297 W n),
  MatrixZmodNnrealStruct ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : AuxNs265 p)
    (a b : σ × Fin n → ℝ≥0), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → Function.Injective (Sum.elim top bot) →
    (∀ β j, b (top β, j) = b (bot β, j)) →
    WittMatrixZmodStruct ξ κ Z w top bot N s a b (aux_sym_10033.AuxNs4528.aux_sym_2745 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) (ξ Z w b))

open Classical in
def AuxNs2849 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (ζ : AuxNs5297 W n),
  MatrixZmodNnrealStruct ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : AuxNs265 p)
    (a : σ × Fin n → ℝ≥0) (β : B) (c : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → Function.Injective (Sum.elim top bot) →
    aux_decl_850 ξ κ Z w (top β) (bot β) (auxDef_12118 (top β) (bot β) a)
      (insert ((s.coeff 0 : aux_sym_1256.aux_sym_7932 p)) (Finset.univ.image fun v => ((N v : AuxNs265 p).coeff 0 : aux_sym_1256.aux_sym_7932 p))) c →
    WittMatrixZmodStruct ξ κ Z w top bot N s a (auxDef_12118 (top β) (bot β) a) c

def matrixZmodNnrealDef : Prop := AuxNs3848 → AuxNs4129.AuxNs2325 →
  primeDef_21 fun {p} _ _ {_} {n} ζ ξ κ => matrixZmodNnrealDef_4 ξ → MatrixZmodNnrealStruct ζ ξ κ → wittZmodEventuallyDef ζ ξ κ →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (aux_sym_1256.aux_sym_7932 p)), α ≠ γ →
      AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      aux_sym_437 (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, aux_decl_850 ξ κ Z w α γ e F c

def auxDef_5334 : Prop := AuxNs1970 → AuxNs5935 → matrixZmodPrimeDef_7 → AuxNs3577 → AuxNs2849 →
  matrixZmodNnrealDef → AuxNs4129.AuxNs2325 → auxDef_12217

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
