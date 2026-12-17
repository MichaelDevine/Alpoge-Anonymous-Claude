import Proofs.MvPolynomial.MvpolyMatrixComplex6
import Proofs.NumberField.NumberFieldMvpolyMatrix46
import Proofs.NumberField.NumberFieldMatrixDet9
import Proofs.Finset.FinsetSum10
import Proofs.NumberField.NumberFieldPlacePadicLe

namespace AuxNs4304

open AuxNs6749 AuxNs2565

def auxDef_6428 (d : ℕ) : ℕ := (d + 1 + ((d ^ 2 + 1 + 2 + 2) * d + (d + 1) + (d ^ 2 + 1 + 2) * d)) * d * d

def sumDef_48 (B : ℕ) : ℕ := ((listDef_27 ((B * B) ^ B * 2 ^ B * B ^ B) (B + 1)).map List.length).sum

def auxDef_13897 (g N d : ℕ) : ℕ := d * (auxDef_4748 g N + auxDef_6428 d) + 1

def auxDef_6237 (g N d : ℕ) : ℕ := ((4 * N ^ 2) ^ (2 * g)).factorial * d * 16

def auxDef_8590 (g N d c : ℕ) : ℕ :=
  c + (1 + c) * auxDef_243 g N (1 + sumDef_48 (3 ^ (1 + c * 2 + 4 ^ g * d + d))) ^ 2

variable (e C : ℕ → ℕ → ℕ) (g N d : ℕ)

def listSumDef_4 : ℕ := auxDef_13897 g N d * (auxDef_243 g N ((List.range (d + 1)).map fun k =>
    auxDef_11806 (e k) g N (auxDef_13897 g N d)).sum ^ 2 + (d * aux_sym_1997 g N + 4 ^ g + 1) * d + 1) +
  d * ((List.range (d + 1)).map fun k =>
    ((List.range (bound (e k) (auxDef_8071 g N (auxDef_13897 g N d)) + 1)).map (C k)).sum).sum

def auxDef_2374 : ℕ := auxDef_8590 g N d (listSumDef_4 e C g N d)

def auxDef_8556 : ℕ := auxDef_2374 e C g N (auxDef_6237 g N d) + auxDef_6237 g N d

def computableDef_147 : Prop := ∀ e C : ℕ → ℕ → ℕ,
  (∀ g N d : ℕ, g ≠ 0 → 2 * aux_sym_5756 g ≤ N →
    (4 ∣ N → (∀ k ≤ d, numberFieldMvpolyMatrixDef_39 k (e k) (C k)) → AuxNs337 g N d (auxDef_2374 e C g N d) fun _ => True) ∧
      (8 ∣ N → (∀ k ≤ auxDef_6237 g N d, numberFieldMvpolyMatrixDef_39 k (e k) (C k)) →
        numberFieldMatrixDetDef_10 g N d (auxDef_8556 e C g N d))) ∧
  (Computable₂ e → Computable₂ C → (Computable fun x : ℕ × ℕ × ℕ => auxDef_2374 e C x.1 x.2.1 x.2.2) ∧
    Computable fun x : ℕ × ℕ × ℕ => auxDef_8556 e C x.1 x.2.1 x.2.2)

end AuxNs4304
