import Proofs.WittVector.WittMatrixDet2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.aux_sym_10058
open aux_sym_4249.AuxNs4096 (AuxNs285 aux_sym_7087 aux_sym_2222)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : aux_sym_1256.zmodPrimeDef_17 p} {n : ℕ}

def aux_sym_4389 {A : Type} (r : A → AuxNs265 p) : Matrix Unit A (AuxNs265 p) := Matrix.of fun _ => r

def auxDef_5458 (j : Fin n) : Fin n := ⟨n - 1, by have := j.isLt; omega⟩

def zmodDef_235 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (V : aux_sym_1797 → ZMod (p ^ n)) (v : A → AuxNs265 p)
    (j : Fin n), AuxNs2909 (fun ω α => Sum.elim Z (fun _ : Unit => V) α ω) → AuxNs564 (aux_sym_4389 v) →
    (ξ (Sum.elim Z fun _ : Unit => V) (aux_sym_4389 (Sum.elim v 0)) (Pi.single ((), j) 1) ⊞₂
        ξ (Sum.elim Z fun _ : Unit => V) (aux_sym_4389 (Sum.elim 0 1))
          (fun q => if (q.2 : ℕ) + j + 2 = n then 1 else 0)) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (aux_sym_4389 (Sum.elim 0 1)) (Pi.single ((), auxDef_5458 j) 1) =
    ξ (Sum.elim Z fun _ : Unit => V) (aux_sym_4389 (Sum.elim ((p : AuxNs265 p) ^ (n - 1 - j) • v) 1))
        (Pi.single ((), auxDef_5458 j) 1) ⊞₂
      ξ (Sum.elim Z fun _ : Unit => V) (aux_sym_4389 (Sum.elim 0 1)) (Pi.single ((), auxDef_5458 j) 1)

def zmodNnrealDef_22 (ξ : matrixZmodNnrealDef_2 W n) : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ n)) (N : ℕ) (V : Fin (N + 1) → aux_sym_1797 → ZMod (p ^ n))
    (b : Fin n → ℝ≥0), AuxNs2909 (fun ω α => Sum.elim Z V α ω) →
    aux_sym_2804 (((N + 1 : ℕ) : ℝ≥0)⁻¹ • aux_sym_5842 (fun s => if h : s < N + 1 then
            ξ (Sum.elim Z V) (aux_sym_4389 (Pi.single (Sum.inr ⟨s, h⟩) 1)) (fun q => b q.2) else 0) (N + 1)) ^ 2 =
      aux_sym_2804 (ξ (Sum.elim Z V) (aux_sym_4389 (Pi.single (Sum.inr 0) 1)) (fun q => b q.2)) ^ 2 / (N + 1)

def auxDef_13803 : Prop := AuxNs3848 → primeDef_21 fun ζ ξ κ => matrixZmodNnrealDef_4 ξ → MatrixZmodNnrealStruct ζ ξ κ → zmodDef_235 ξ

def auxDef_6576 : Prop := primeDef_21 fun ζ ξ κ => MatrixZmodNnrealStruct ζ ξ κ → zmodNnrealDef_22 ξ

end aux_sym_5167.aux_sym_10058.AuxNs4129.AuxNs100
