import Proofs.PolynomialRings.CurvesMvpolyPolyMvpolyPart2

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial

section
variable {K : Type} [Field K]

def CombinatoricsGraphNs552 (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop :=
  ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n

def derivDef_132 (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)

def derivDef_106 (G u : K[X][X]) : K[X][X] := derivative G * derivDef_132 u - derivDef_132 G * derivative u

abbrev polynomialRingsDef_736 (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure DerivDerivIrredStruct (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  one_le : 1 ≤ a
  two_le : 2 ≤ N
  monic : G.Monic
  natDegree_eq : G.natDegree = N
  val_fld_2416 : CombinatoricsGraphNs552 a (a * N) G
  irreducible : Irreducible G
  mvpoly_poly_discr_eq_lem : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  nat_deg_eq_fld : Δ.natDegree = a * N * (N - 1)
  val_fld_2144 : CombinatoricsGraphNs552 a (a * (N - 1) * (N - 1)) b
  deriv_dvd_fld : G ∣ C Δ - b * derivative G
  val_fld_3328 : CombinatoricsGraphNs552 a (p * a * N) c
  deriv_eq_fld : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  prop_fld_758 : derivDef_132 c = derivDef_132 G ^ p * polynomialRingsDef_736 p - G ^ (p - 1) * derivDef_132 G
  prop_fld_2050 : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ →
    h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * derivDef_132 G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def CoreArithmeticNs2784 (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs core_arithmetic_eq_lem_856 R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * core_arithmetic_eq_lem_856 - b ^ p * derivDef_132 G ^ p * qs - R'

def IsPolynomialRingsEqPred902 (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  CombinatoricsGraphNs552 a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧
    CombinatoricsGraphNs552 a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'

def polynomialRingsDef_830 (u : K[X][X]) (t0 s0 : K) : K := (u.eval (C s0)).eval t0

end

def polynomialRingsDef_1078 (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def polynomialRingsDef_322 (p a N : ℕ) : ℕ := p * (a * N + 2)

def WittSubspaceStruct126 : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a m v → CombinatoricsGraphNs552 a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a n v →
    CombinatoricsGraphNs552 a n (u + v) ∧ CombinatoricsGraphNs552 a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a (n - 1) (derivDef_132 u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → CombinatoricsGraphNs552 a (a * N) G →
    CombinatoricsGraphNs552 a n u → CombinatoricsGraphNs552 a n (u %ₘ G) ∧ CombinatoricsGraphNs552 a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 →
    (CombinatoricsGraphNs552 a (n + h.natDegree) (C h * u) ↔ CombinatoricsGraphNs552 a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), CombinatoricsGraphNs552 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def NatDegStruct38 : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ →
  G₁.Monic → G₂.Monic → G.natDegree = N → CombinatoricsGraphNs552 a (a * N : ℕ) G →
  CombinatoricsGraphNs552 a (a * G₁.natDegree : ℕ) G₁ ∧ CombinatoricsGraphNs552 a (a * G₂.natDegree : ℕ) G₂

def TensorLiouvilleNs20 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p]
  (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]), DerivDerivIrredStruct p a N G b c Δ → 12 * a * N ^ 2 < p →
  p * (2 * N + 1) ≤ Module.finrank K (LinearMap.range (LinearMap.mulLeft K
    (Ideal.Quotient.mk (Ideal.span {AdjoinRoot.mk G (derivative G ^ p)})
      (AdjoinRoot.mk G (derivDef_132 G ^ p)))))

end ExplicitBounds.Curves
