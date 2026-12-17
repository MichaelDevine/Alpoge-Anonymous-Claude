import Proofs.Matrix.MatrixZmodPrime13

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

variable {p : ℕ} [Fact p.Prime] [NeZero p] {n : ℕ}

def nnrealDef_150 {σ : Type} [DecidableEq σ] (α γ : σ) (j : Fin n) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∧ x.2 = j then 1 else if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

def AuxNs5913 : Prop := AuxNs3848 → AuxNs4129.AuxNs2325 →
  primeDef_21 fun {p} _ _ {_} {n} ζ ξ κ => matrixZmodNnrealDef_4 ξ → MatrixZmodNnrealStruct ζ ξ κ → wittZmodEventuallyDef ζ ξ κ →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (aux_sym_1256.aux_sym_7932 p)), α ≠ γ → AuxNs2909 (fun ω α => Z α ω) →
      ∃ c, aux_decl_850 ξ κ Z (1 : Matrix A A (AuxNs265 p)) α γ (nnrealDef_150 α γ j) F c

def AuxNs6497 : Prop := AuxNs3848 →
  primeDef_21 fun {p} _ _ {_} {n} ζ ξ κ => matrixZmodNnrealDef_4 ξ → MatrixZmodNnrealStruct ζ ξ κ →
    (∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (α γ : A) (j : Fin n)
      (F : Finset (aux_sym_1256.aux_sym_7932 p)), α ≠ γ → AuxNs2909 (fun ω α => Z α ω) →
      ∃ c, aux_decl_850 ξ κ Z (1 : Matrix A A (AuxNs265 p)) α γ (nnrealDef_150 α γ j) F c) →
    ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z : A → aux_sym_1797 → ZMod (p ^ n))
      (w : Matrix σ A (AuxNs265 p)) (α γ : σ) (j : Fin n) (F : Finset (aux_sym_1256.aux_sym_7932 p)), α ≠ γ →
      AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → ∃ c, aux_decl_850 ξ κ Z w α γ (nnrealDef_150 α γ j) F c

def matrixZmodPrimeDef_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) (ζ : AuxNs5297 W n),
  MatrixZmodNnrealStruct ζ ξ κ → ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (α γ : σ), α ≠ γ → AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
    (∀ (j : Fin n) (F : Finset (aux_sym_1256.aux_sym_7932 p)), ∃ c, aux_decl_850 ξ κ Z w α γ (nnrealDef_150 α γ j) F c) →
    ∀ (e : σ × Fin n → ℝ≥0) (F : Finset (aux_sym_1256.aux_sym_7932 p)), (∀ l j, l ≠ α → l ≠ γ → e (l, j) = 0) →
      aux_sym_437 (fun j => e (α, j)) (fun j => e (γ, j)) → ∃ c, aux_decl_850 ξ κ Z w α γ e F c

def auxDef_12476 : Prop := AuxNs5913 → AuxNs6497 → matrixZmodPrimeDef_19 → matrixZmodNnrealDef

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
