import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170Part2

section

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138

def coreArithmeticDef_1626 (a b : ℕ) : ℕ := (a + b + 2) ^ (a + 10) ^ 2

def WittSubspaceNs1180 (a : ℕ) (G : ℕ → ℕ) : Prop := Monotone G ∧ ∀ b, coreArithmeticDef_1626 a b ≤ G b

def CoreArithmeticNs24 (a : ℕ) (G G' : ℕ → ℕ) : Prop := WittSubspaceNs1180 a G ∧ ∀ b, G^[9] b ≤ G' b

def IsCoreArithmeticLePred296 : Prop := ∀ a : ℕ, WittSubspaceNs1180 a (coreArithmeticDef_1626 a) ∧
  (∀ i b, (coreArithmeticDef_1626 a)^[i] b ≤ (a + b + 2) ^ (a + 11) ^ (2 * i)) ∧ ∀ G, WittSubspaceNs1180 a G →
    (∀ i j b b', i ≤ j → b ≤ b' → G^[i] b ≤ G^[j] b') ∧
        (∀ i b x e, x ≤ G^[i] b + a + 2 → e ≤ (a + 10) ^ 2 → x ^ e ≤ G^[i + 1] b) ∧
    (∀ i b x y, x ≤ G^[i] b → y ≤ G^[i] b → 1000 * (x + y + x * y + 1) ≤ G^[i + 1] b ∧ G x ≤
        G^[i + 1] b) ∧
    ∀ i G', (∀ b, G^[9 ^ (i + 1)] b ≤ G' b) → CoreArithmeticNs24 a G^[9 ^ i] G'

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
