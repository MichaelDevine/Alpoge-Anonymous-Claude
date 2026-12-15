module
public import Proofs.PolynomialRings.ArtinGaloisNs2296MvpolyPolyMvpoly
public import Proofs.CoreArithmetic.ArtinGaloisNs2296CoreArithmetic728

@[expose] public section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset Corollaries

def CoreArithmeticNs3446 {σ : Type*} (e H : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ e ∧ ∀ s, |P.coeff s| ≤ (H : ℤ)

def IsSeparableCoeffNatDegLePred4 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      CoreArithmeticNs12 (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1))
        (fun L => L / d + C f.natDegree H d n)

def linearRecurrenceDef_226 (n e H : ℕ) : ℕ := 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H)

def linearRecurrenceDef_28 (e : ℕ) : ℕ := 2 * e * e + e

def linearRecurrenceDef_182 (n e H : ℕ) : ℕ :=
  ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H) ^ (2 * e + 1)

def linearRecurrenceDef_164 (e : ℕ) : ℕ := linearRecurrenceDef_28 e + e

def absDef_102 (n e H : ℕ) : ℕ := (e + 1) ^ n * H * linearRecurrenceDef_182 n e H

def absDef_578 (s e : ℕ) : ℕ := s * linearRecurrenceDef_28 e

def absDef_360 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H => H
  | s + 1, n, e, H =>
    (linearRecurrenceDef_28 e + 1) ^ n * linearRecurrenceDef_182 n e (linearRecurrenceDef_226 (n + 1) e H) *
        absDef_360 s n e (linearRecurrenceDef_226 (n + 1) e H) + H

def linearRecurrenceDef_72 (n e : ℕ) : ℕ := 2 ^ n * (e + 1)

def linearRecurrenceDef_138 (n E IsCombinatoricsGraphPropPred20 e a : ℕ) : ℕ :=
  IsCombinatoricsGraphPropPred20 + 2 * e * linearRecurrenceDef_72 n E + linearRecurrenceDef_72 n E + 2 * e * ((a + 1) * (E + 1) + 1)

def absDef_266 (n E IsCombinatoricsGraphPropPred20 a z : ℕ) : ℕ := z ^ (a + 1) + (E + 1) ^ n * IsCombinatoricsGraphPropPred20 * 2 ^ E + 1

def absDef_416 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H, _ => H
  | n + 1, s, e, H, a =>
    absDef_416 n (s * (e + 1)) e H a +
      s * linearRecurrenceDef_138 n (absDef_578 s e) (absDef_360 s n e H) e a

def absDef_556 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | n + 1, s, e, H, a, z =>
    absDef_556 n (s * (e + 1)) e H a z +
      absDef_266 n (absDef_578 s e) (absDef_360 s n e H) a z

def linearRecurrenceDef_232 (r A : ℕ) : ℕ := r + 1 + A

def linearRecurrenceDef_152 (r A : ℕ) : ℕ := 2 * r ^ 2 * (2 + A)

def linearRecurrenceDef_46 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (s J : ℕ) : ℕ := C J (J ^ J) s 0 + J * J

def linearRecurrenceDef_208 (r A a : ℕ) : ℕ :=
  r * (2 * r * (a + 1) * (3 * (linearRecurrenceDef_232 r A + linearRecurrenceDef_232 1 2) + linearRecurrenceDef_152 r A + 1))

def sumDef_258 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) : ℕ :=
  3 ^ (4 + 2 * J * J + ∑ s ∈ range (r + 1), linearRecurrenceDef_46 C s J) + (J + 1) ^ (2 * (a + 1))

def linearRecurrenceDef_214 (r b : ℕ) : ℕ := 18 * (r + 1) * (b + 1)

def linearRecurrenceDef_68 (r A a b : ℕ) : ℕ := 6 * linearRecurrenceDef_208 r A a * (b + 1) + 1

def absDef_404 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r A a b z : ℕ) : ℕ :=
  sumDef_258 C r a (linearRecurrenceDef_68 r A a b) + z ^ (2 * (a + 1)) +
    (6 * (b + 1) * (linearRecurrenceDef_208 r A a + r * linearRecurrenceDef_68 r A a b)) ^ (a + 1) +
    linearRecurrenceDef_68 r A a b

def polynomialRingsDef_120 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, H, _, _ => H
  | n + 1, e, H, a, b =>
    polynomialRingsDef_120 n e (linearRecurrenceDef_226 (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * absDef_416 (n + 1) 2 e (linearRecurrenceDef_226 (n + 1) e H) a +
      4 * (b + 1) * absDef_416 (n + 1) 2 (linearRecurrenceDef_164 e)
        (absDef_102 n e (linearRecurrenceDef_226 (n + 1) e H)) a +
      linearRecurrenceDef_214 e (4 * b + 3)

def absDef_212 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | n + 1, e, H, a, b =>
    absDef_212 C n e (linearRecurrenceDef_226 (n + 1) e H) a (4 * b + 3) +
      absDef_556 (n + 1) 2 e (linearRecurrenceDef_226 (n + 1) e H) a (polynomialRingsDef_120 (n + 1) e H a b) +
      absDef_556 (n + 1) 2 (linearRecurrenceDef_164 e) (absDef_102 n e (linearRecurrenceDef_226 (n + 1) e H)) a
        (polynomialRingsDef_120 (n + 1) e H a b) +
      absDef_404 C e (e + 1) a (4 * b + 3) (polynomialRingsDef_120 (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * linearRecurrenceDef_226 (n + 1) e H + 2

def linearRecurrenceDef_228 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (n e H k a b : ℕ) : ℕ :=
  absDef_212 C n e H a (3 * b + 2) +
    (6 * n * (b + 1) * 4 ^ (k * polynomialRingsDef_120 n e H a (3 * b + 2)) + 1) ^ (a + 1)

end Corollaries.ArtinGaloisNs2296
