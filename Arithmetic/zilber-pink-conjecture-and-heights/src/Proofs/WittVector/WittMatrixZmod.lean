import Proofs.WittVector.WittMatrixZmod5
import Proofs.WittVector.WittPrimeFinset

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ}

def aux_sym_3669 {A : Type} (r : A → AuxNs265 p) : Matrix Unit A (AuxNs265 p) := Matrix.of fun _ => r

def wittSumDef {A L : Type} [Fintype L] [DecidableEq A] (k : L → A) (c : L → ℕ) (t : L → aux_sym_7932 p) : A → AuxNs265 p :=
  ∑ l, Pi.single (k l) ((p : AuxNs265 p) ^ c l * WittVector.teichmuller p (t l))

def wittZmodFinsetDef_2 (ξ : matrixZmodNnrealDef_2 W n) {A L N : Type} [Fintype A] [Fintype L] [Fintype N] [DecidableEq A] [DecidableEq L]
    [DecidableEq N] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (V : N × L → aux_sym_1797 → ZMod (p ^ n)) (k : L → A) (c : L → ℕ)
    (t : L → aux_sym_7932 p) (j : Fin n) (i : N) : W.M.F :=
  ξ (Sum.elim Z V) (aux_sym_3669 (Sum.elim 0 fun q => if q.1 = i then 1 else 0)) (Pi.single ((), j) 1) ⊞₂
    aux_sym_1256.aux_sym_4518 Finset.univ fun l => ξ (Sum.elim Z V)
      (aux_sym_3669 (Sum.elim (Pi.single (k l) ((p : AuxNs265 p) ^ c l * WittVector.teichmuller p (t l))) (Pi.single (i, l) 1)))
      (Pi.single ((), j) 1)

def AuxNs3574 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (n : ℕ) (ζ : AuxNs5297 W n) (ξ : matrixZmodNnrealDef_2 W n) (κ : ℝ),
    MatrixZmodNnrealStruct ζ ξ κ → ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (N L : ℕ)
      (V : Fin (N + 1) × Fin L → aux_sym_1797 → ZMod (p ^ n)) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → aux_sym_7932 p) (j : Fin n),
      AuxNs2909 (fun ω α => Sum.elim Z V α ω) → AuxNs564 (aux_sym_3669 (wittSumDef k c t)) →
      dist (ξ Z (aux_sym_3669 (wittSumDef k c t)) (Pi.single ((), j) 1))
          (aux_sym_1256.aux_sym_4518 Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • wittZmodFinsetDef_2 ξ Z V k c t j i) ^ 2 ≤
        L * ((j : ℝ) + 1) * κ / (N + 1)

def auxDef_8245 : Prop := wittPrimeFinsetDef_3 → AuxNs3574 → AuxNs3101 →
  primeNnrealDef_2 fun S U lam m => matrixZmodDef_29 S U lam m aux_decl_654 → matrixZmodDef_29 S U lam m fun _ => True

end aux_sym_5167.aux_sym_10058.AuxNs4129
