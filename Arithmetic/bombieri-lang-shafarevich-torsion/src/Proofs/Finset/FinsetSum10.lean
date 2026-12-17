import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrixEq5
import Proofs.Galois.GaloisMatrixTrace

namespace AuxNs4304

open Finset AuxNs2315

def aux_sym_1997 (g N : ℕ) : ℕ := auxDef_629 (auxDef_6241 (aux_decl_772 g N) 8 (4 * (g + 1)) (4 ^ g))

def aux_sym_5676 (t : ℕ) : ℕ := auxDef_1742 t (2 * (t * t)) ^ 2

def auxDef_11901 (t : ℕ) : ℕ := (8 ^ (2 * t)).factorial * (t * 16)

variable (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ)

def sumDef_223 (t : ℕ) : ℕ := 2 * (∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * aux_sym_5756 g
  let d := auxDef_13393 g k N
  auxDef_13363 e N d (auxDef_4689 g k N d)).factorial

def sumDef_22 (t : ℕ) : ℕ := ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1),
  let N := 2 * aux_sym_5756 g
  let d := auxDef_13393 g k N
  let n := auxDef_4689 g k N d
  (2 * 3 ^ auxDef_9564 g d n (aux_sym_1997 g N) (∑ m ∈ range (auxDef_14108 e n (auxDef_10069 n * d + 1)), C m 1) + 1) ^ n *
    (k * N * k) ^ (2 * g)

def aux_decl_733 (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  let c := (aux_sym_5676 (G + x.1 + sumDef_223 e (G + x.1))).factorial
  (x.1 * x.1 * c, x.2 * (sumDef_22 e C (G + x.1) + (c * x.1) ^ G * (c * x.1) ^ G + 1))

def auxDef_661 (g d : ℕ) : ℕ :=
  let G := 8 * g * auxDef_11901 (g + d)
  ((aux_decl_733 e C G)^[G + 1] (1, 1)).2

def auxDef_8914 : Prop :=
  ∀ e C, AuxNs2565.AuxNs2475 e C → ∀ g d, AuxNs2451 g d (auxDef_661 e C g d)

end AuxNs4304
