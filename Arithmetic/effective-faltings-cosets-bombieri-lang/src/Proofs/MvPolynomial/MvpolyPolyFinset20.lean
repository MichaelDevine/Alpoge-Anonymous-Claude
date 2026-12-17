module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly120
public import Proofs.Polynomial.PolyFinsetProd

@[expose] public section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset AuxNs3019

def AuxNs5898 {σ : Type*} (e H : ℕ) (P : MvPolynomial σ ℤ) : Prop :=
  P.totalDegree ≤ e ∧ ∀ s, |P.coeff s| ≤ (H : ℤ)

def polyCoeffDef_11 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ f : ℤ[X], (f.map (Int.castRingHom ℚ)).Separable → ∀ H d n : ℕ,
    (∀ i, |f.coeff i| ≤ (H : ℤ)) →
      AuxNs36 (f.map (Int.castRingHom ℚ)) d (1 / ((n : ℝ) + 1))
        (fun L => L / d + C f.natDegree H d n)

def auxDef_13239 (n e H : ℕ) : ℕ := 2 ^ ((e + 1) ^ n) * ((e + 1) ^ n * H)

def auxDef_2175 (e : ℕ) : ℕ := 2 * e * e + e

def auxDef_10940 (n e H : ℕ) : ℕ :=
  ((2 * e + 1) * (2 * e * e + 1) ^ n * (e + 1) * H) ^ (2 * e + 1)

def auxDef_10125 (e : ℕ) : ℕ := auxDef_2175 e + e

def auxDef_2278 (n e H : ℕ) : ℕ := (e + 1) ^ n * H * auxDef_10940 n e H

def auxDef_14080 (s e : ℕ) : ℕ := s * auxDef_2175 e

def auxDef_8718 : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H => H
  | s + 1, n, e, H =>
    (auxDef_2175 e + 1) ^ n * auxDef_10940 n e (auxDef_13239 (n + 1) e H) *
        auxDef_8718 s n e (auxDef_13239 (n + 1) e H) + H

def auxDef_4184 (n e : ℕ) : ℕ := 2 ^ n * (e + 1)

def auxDef_8162 (n E aux_sym_7051 e a : ℕ) : ℕ :=
  aux_sym_7051 + 2 * e * auxDef_4184 n E + auxDef_4184 n E + 2 * e * ((a + 1) * (E + 1) + 1)

def auxDef_6288 (n E aux_sym_7051 a z : ℕ) : ℕ := z ^ (a + 1) + (E + 1) ^ n * aux_sym_7051 * 2 ^ E + 1

def auxDef_10225 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, H, _ => H
  | n + 1, s, e, H, a =>
    auxDef_10225 n (s * (e + 1)) e H a +
      s * auxDef_8162 n (auxDef_14080 s e) (auxDef_8718 s n e H) e a

def auxDef_13697 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _, _ => 0
  | n + 1, s, e, H, a, z =>
    auxDef_13697 n (s * (e + 1)) e H a z +
      auxDef_6288 n (auxDef_14080 s e) (auxDef_8718 s n e H) a z

def auxDef_13550 (r A : ℕ) : ℕ := r + 1 + A

def auxDef_9011 (r A : ℕ) : ℕ := 2 * r ^ 2 * (2 + A)

def auxDef_3205 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (s J : ℕ) : ℕ := C J (J ^ J) s 0 + J * J

def auxDef_12113 (r A a : ℕ) : ℕ :=
  r * (2 * r * (a + 1) * (3 * (auxDef_13550 r A + auxDef_13550 1 2) + auxDef_9011 r A + 1))

def aux_sym_4215 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r a J : ℕ) : ℕ :=
  3 ^ (4 + 2 * J * J + ∑ s ∈ range (r + 1), auxDef_3205 C s J) + (J + 1) ^ (2 * (a + 1))

def auxDef_12503 (r b : ℕ) : ℕ := 18 * (r + 1) * (b + 1)

def auxDef_4090 (r A a b : ℕ) : ℕ := 6 * auxDef_12113 r A a * (b + 1) + 1

def auxDef_9796 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (r A a b z : ℕ) : ℕ :=
  aux_sym_4215 C r a (auxDef_4090 r A a b) + z ^ (2 * (a + 1)) +
    (6 * (b + 1) * (auxDef_12113 r A a + r * auxDef_4090 r A a b)) ^ (a + 1) +
    auxDef_4090 r A a b

def auxDef_1188 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, H, _, _ => H
  | n + 1, e, H, a, b =>
    auxDef_1188 n e (auxDef_13239 (n + 1) e H) a (4 * b + 3) +
      4 * (b + 1) * auxDef_10225 (n + 1) 2 e (auxDef_13239 (n + 1) e H) a +
      4 * (b + 1) * auxDef_10225 (n + 1) 2 (auxDef_10125 e)
        (auxDef_2278 n e (auxDef_13239 (n + 1) e H)) a +
      auxDef_12503 e (4 * b + 3)

def auxDef_4746 (C : ℕ → ℕ → ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, _ => 0
  | n + 1, e, H, a, b =>
    auxDef_4746 C n e (auxDef_13239 (n + 1) e H) a (4 * b + 3) +
      auxDef_13697 (n + 1) 2 e (auxDef_13239 (n + 1) e H) a (auxDef_1188 (n + 1) e H a b) +
      auxDef_13697 (n + 1) 2 (auxDef_10125 e) (auxDef_2278 n e (auxDef_13239 (n + 1) e H)) a
        (auxDef_1188 (n + 1) e H a b) +
      auxDef_9796 C e (e + 1) a (4 * b + 3) (auxDef_1188 (n + 1) e H a b) +
      (e + 1) ^ (n + 1) * auxDef_13239 (n + 1) e H + 2

def auxDef_13405 (C : ℕ → ℕ → ℕ → ℕ → ℕ) (n e H k a b : ℕ) : ℕ :=
  auxDef_4746 C n e H a (3 * b + 2) +
    (6 * n * (b + 1) * 4 ^ (k * auxDef_1188 n e H a (3 * b + 2)) + 1) ^ (a + 1)

end AuxNs3019.AuxNs5030
