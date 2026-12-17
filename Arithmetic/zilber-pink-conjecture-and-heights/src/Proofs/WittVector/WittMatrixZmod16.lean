import Proofs.General.AuxLemmas422

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}

def aux_sym_2564 (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a : σ × Fin n → ℝ≥0) : ℝ :=
  ∑ β, (aux_sym_127 n κ (fun j => a (top β, j)) - aux_sym_127 n κ fun j => a (bot β, j))

def matrixZmodDef_21 (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : AuxNs265 p),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → Function.Injective (Sum.elim top bot) →
    (∀ β, aux_sym_437 (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : AuxNs265 p))) →
    k * aux_sym_2804 (ξ Z w a) ^ 2 - aux_sym_2564 κ top bot a ≤
      aux_sym_6129 (aux_decl_254 p (fun v => algHomZmodDef_7 (N v : ZMod p)) (fun v => ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) (auxDef_5373 s))
        (ξ Z (matrixDef_287 top bot s w) a)

structure WittMatrixZmodStruct (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) {A σ B : Type} [Fintype A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (top bot : B → σ) {k : ℕ} (N : Fin k → ℤ) (s : AuxNs265 p)
    (a b : σ × Fin n → ℝ≥0) (c : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M) : Prop where
  fin : c.AuxNs1207
  fib : c.aux_sym_347 (auxDef_5373 s) = ξ Z (matrixDef_287 top bot s w) b
  aux_sym_7162 : ∀ᶠ t in cofinite, c.aux_sym_347 (t : aux_sym_1256.aux_sym_7932 p) = ξ Z (matrixDef_287 top bot (WittVector.teichmuller p t) w) b
  deg : ∑ v, aux_sym_6129 (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) b) -
      aux_sym_2564 κ top bot b ≤ ∑ v, c.aux_sym_281 (algHomZmodDef_7 (N v : ZMod p)) (ξ Z (matrixDef_287 top bot (N v : AuxNs265 p) w) a) - c.aux_sym_92

def matrixZmodDef_23 (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) : Prop :=
  ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) a (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : AuxNs265 p),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → Function.Injective (Sum.elim top bot) →
    (∀ β, aux_sym_437 (fun j => a (top β, j)) fun j => a (bot β, j)) → Function.Injective (fun v => (N v : ZMod p)) →
    (∀ v, IsUnit (s - (N v : AuxNs265 p))) → ∃ c, WittMatrixZmodStruct ξ κ Z w top bot N s a a c

def matrixDef_187 {A σ : Type} [DecidableEq σ] (α γ : σ) (t : AuxNs265 p) (w : Matrix σ A (AuxNs265 p)) : Matrix σ A (AuxNs265 p) :=
  matrixDef_287 (fun _ : Unit => α) (fun _ => γ) t w

structure aux_decl_850 (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ) {A σ : Type} [Fintype A] [Fintype σ] [DecidableEq σ]
    (Z : A → aux_sym_1797 → ZMod (p ^ n)) (w : Matrix σ A (AuxNs265 p)) (α γ : σ) (e : σ × Fin n → ℝ≥0) (F : Finset (aux_sym_1256.aux_sym_7932 p))
    (c : aux_sym_10033.AuxNs4528 (aux_sym_10033.AuxNs1460.aux_decl_111 (aux_sym_1256.aux_sym_7932 p) p) W.M) : Prop where
  fin : c.AuxNs1207
  dg : c.aux_sym_92 ≤ aux_sym_127 n κ (fun j => e (α, j)) - aux_sym_127 n κ fun j => e (γ, j)
  fib : ∃ B : Finset (aux_sym_1256.aux_sym_7932 p), Disjoint B F ∧ ∀ t : aux_sym_1256.aux_sym_7932 p, t ∉ B → ∀ t' : AuxNs265 p, t'.coeff 0 = t →
    c.aux_sym_347 (t : aux_sym_1256.aux_sym_7932 p) = ξ Z (matrixDef_187 α γ t' w) e ∧
      aux_sym_2804 (ξ Z w e) ^ 2 ≤ c.aux_sym_281 (t : aux_sym_1256.aux_sym_7932 p) (ξ Z (matrixDef_187 α γ t' w) e)

def auxDef_12118 {σ : Type} [DecidableEq σ] (α γ : σ) (a : σ × Fin n → ℝ≥0) : σ × Fin n → ℝ≥0 := fun x =>
  if x.1 = α ∨ x.1 = γ then a x else 0

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxStruct209
