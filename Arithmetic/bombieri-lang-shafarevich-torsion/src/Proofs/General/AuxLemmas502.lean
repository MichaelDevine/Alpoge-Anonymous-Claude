import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix13
import Proofs.Galois.GaloisNumberFieldFinrank
import Proofs.Computability.ComputableListSum3

namespace AuxNs4304.aux_sym_223

def aux_sym_8606 (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, (b + 2) ^ (b + 2) ≤ G b

def aux_sym_1727 (G : ℕ → ℕ) (b : ℕ) : ℕ := G^[G^[99] b] b

def auxDef_4561 (G : ℕ → ℕ) (g d : ℕ) : ℕ := G (g + d)

open AuxNs237 in
def auxDef_13125 : Prop := ∀ G, aux_sym_8606 G →
  (∀ g d k, auxDef_8483 G (auxDef_4561 G) (g, d, k) ≤ aux_sym_1727^[2] G (g + d + k)) ∧
  (∀ g d, auxDef_661 G (auxDef_4561 G) g d ≤ aux_sym_1727^[2] G (g + d)) ∧
  (∀ b n, let S := auxDef_5756 b n (auxDef_1357 G (auxDef_4561 G) b)
    (auxDef_9525 b S).factorial + auxDef_12437 b n S + auxDef_13821 b n S +
      AuxNs2426.auxDef_7885 G (auxDef_4561 G) b n ≤ aux_sym_1727^[2] G (b + n)) ∧
  (∀ g k N n, auxDef_12512 G (auxDef_4561 G) g k N n ≤ aux_sym_1727^[2] G (g + k + N + n)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ k n, e k n ≤ G (k + n)) → (∀ k n, C k n ≤ G (k + n)) →
    ∀ g N d, auxDef_2374 e C g N d ≤ aux_sym_1727^[2] G (g + N + d)

end AuxNs4304.aux_sym_223
