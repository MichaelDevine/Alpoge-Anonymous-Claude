import Proofs.WittVector.WittNumberFieldMvpoly53

noncomputable section
namespace aux_sym_4781.AuxNs6255
open Polynomial

section
variable {K : Type} [Field K]

def aux_sym_5568 (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop :=
  ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n

def polySumDef_37 (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)

def poly_aux_2 (G u : K[X][X]) : K[X][X] := derivative G * polySumDef_37 u - polySumDef_37 G * derivative u

abbrev polyDef_127 (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure PolyNormStruct (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  fld_1079 : aux_sym_5568 a (a * N) G
  irreducible : Irreducible G
  aux_sym_9128 : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  poly_fld_2 : Δ.natDegree = a * N * (N - 1)
  fld_954 : aux_sym_5568 a (a * (N - 1) * (N - 1)) b
  fld_1742 : G ∣ C Δ - b * derivative G
  fld_1485 : aux_sym_5568 a (p * a * N) c
  fld_67 : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  fld_1024 : polySumDef_37 c = polySumDef_37 G ^ p * polyDef_127 p - G ^ (p - 1) * polySumDef_37 G
  fld_2562 : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ →
    h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * polySumDef_37 G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def AuxNs4748 (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs aux_sym_626 R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * aux_sym_626 - b ^ p * polySumDef_37 G ^ p * qs - R'

def polyDef_123 (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  aux_sym_5568 a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧
    aux_sym_5568 a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'

def polyEvalDef_24 (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

end

def auxDef_12160 (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def auxDef_3432 (p a N : ℕ) : ℕ := p * (a * N + 2)

def auxDef_5949 : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), aux_sym_5568 a n u → aux_sym_5568 a m v → aux_sym_5568 a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), aux_sym_5568 a n u → aux_sym_5568 a n v →
    aux_sym_5568 a n (u + v) ∧ aux_sym_5568 a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → aux_sym_5568 a n u → aux_sym_5568 a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), aux_sym_5568 a n u → aux_sym_5568 a (n - 1) (polySumDef_37 u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), aux_sym_5568 a n u → aux_sym_5568 a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → aux_sym_5568 a (a * N) G →
    aux_sym_5568 a n u → aux_sym_5568 a n (u %ₘ G) ∧ aux_sym_5568 a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 →
    (aux_sym_5568 a (n + h.natDegree) (C h * u) ↔ aux_sym_5568 a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), aux_sym_5568 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def polyDef_215 : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
  G₁.Monic → G₂.Monic → G.natDegree = N → aux_sym_5568 a (a * N : ℕ) G →
  aux_sym_5568 a (a * G₁.natDegree : ℕ) G₁ ∧ aux_sym_5568 a (a * G₂.natDegree : ℕ) G₂

def AuxNs506 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]), PolyNormStruct p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)})
      (AdjoinRoot.mk G (polySumDef_37 G ^ p)))))

end aux_sym_4781.AuxNs6255
