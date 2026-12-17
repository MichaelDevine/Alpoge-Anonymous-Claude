import Proofs.MvPolynomial.MvpolyPolyMatrix144

section

namespace aux_sym_4781.aux_sym_9190.AuxNs896

def aux_sym_6031 (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2

def AuxNs6762 (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, aux_sym_6031 a b ≤ G b

def AuxNs57 (a : ℕ) (G G' : ℕ → ℕ) : Prop := AuxNs6762 a G ∧ ∀ b, G^[9] b ≤ G' b

def auxDef_8382 : Prop := ∀ a : ℕ, AuxNs6762 a (aux_sym_6031 a) ∧
  (∀ i b, (aux_sym_6031 a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧ ∀ G, AuxNs6762 a G →
    (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
        (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤
        G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → AuxNs57 a G^[9 ^ i] G'

end aux_sym_4781.aux_sym_9190.AuxNs896
