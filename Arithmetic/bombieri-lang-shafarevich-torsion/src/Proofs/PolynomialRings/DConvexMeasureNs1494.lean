import Proofs.PolynomialRings.DMvpolyPolyMvpoly

noncomputable section
namespace Arithmetic2.D
open Polynomial

section
variable {K : Type} [Field K]
def ConvexMeasureNs1494 (a : ℕ) (n : ℤ) (u : K[X][X]) : Prop := ∀ i, u.coeff i ≠ 0 → ((u.coeff i).natDegree + a * i : ℤ) ≤ n
def matrix_det_sum_eq_lem (u : K[X][X]) : K[X][X] := u.sum fun i c => monomial i (derivative c)
def convex_measure_eq_zero_lem_18 (G u : K[X][X]) : K[X][X] := derivative G * matrix_det_sum_eq_lem u - matrix_det_sum_eq_lem G * derivative u
abbrev submoduleDef_184 (p : ℕ) : K[X][X] := C (X ^ (p - 1))

structure CoreArithmeticNs448 (p a N : ℕ) (G b c : K[X][X]) (Δ : K[X]) : Prop where
  a1 : 1 ≤ a
  N2 : 2 ≤ N
  monic : G.Monic
  deg : G.natDegree = N
  wittMvpolyDef_14 : ConvexMeasureNs1494 a (a * N) G
  complex_analytic_eq_zero_of_mvpoly_poly_lem_12 : Irreducible G
  norm : Δ = Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))
  nat_deg_eq_fld_2 : Δ.natDegree = a * N * (N - 1)
  IsFinrankHasSumSumExistsPred : ConvexMeasureNs1494 a (a * (N - 1) * (N - 1)) b
  hb : G ∣ C Δ - b * derivative G
  cont_eq_lem_72 : ConvexMeasureNs1494 a (p * a * N) c
  cs : derivative c = derivative G ^ p * X ^ (p - 1) - G ^ (p - 1) * derivative G
  matrix_linear_le_lem_368 : matrix_det_sum_eq_lem c = matrix_det_sum_eq_lem G ^ p * submoduleDef_184 p - G ^ (p - 1) * matrix_det_sum_eq_lem G
  R : ∃ u v : K[X][X], ∀ h : K[X], h ∣ Δ → h ∣ Algebra.norm K[X] (AdjoinRoot.mk G (u * derivative G + v * matrix_det_sum_eq_lem G)) →
    h.natDegree + 2 * N < a * N * (N - 1)

def CoreArithmeticNs42 (p : ℕ) (G b c : K[X][X]) (Δ : K[X]) (q qs core_arithmetic_eq_lem_856 R R' : K[X][X]) : Prop :=
  G ∣ C (Δ ^ p) * q - b ^ p * c * qs - R ∧ G ∣ C (Δ ^ p) * core_arithmetic_eq_lem_856 - b ^ p * matrix_det_sum_eq_lem G ^ p * qs - R'

def CoreArithmeticNs3798 (p a N : ℕ) (k : ℤ) (R R' : K[X][X]) : Prop :=
  ConvexMeasureNs1494 a ((p * (a * N * (N - 1)) : ℕ) - k) R ∧ ConvexMeasureNs1494 a ((p * (a * N * (N - 1)) : ℕ) - k - 2 * p) R'
end

def linear_recurrence_eq_lem_486 (p N : ℕ) : ℕ := (p + 4 * N - 1) / (4 * N)

def WittSubspaceStruct126 : Prop := ∀ (K : Type) [Field K] (a : ℕ),
  (∀ (n m : ℤ) (u v : K[X][X]), ConvexMeasureNs1494 a n u → ConvexMeasureNs1494 a m v → ConvexMeasureNs1494 a (n + m) (u * v)) ∧
  (∀ (n : ℤ) (u v : K[X][X]), ConvexMeasureNs1494 a n u → ConvexMeasureNs1494 a n v → ConvexMeasureNs1494 a n (u + v) ∧ ConvexMeasureNs1494 a n (u - v)) ∧
  (∀ (n m : ℤ) (u : K[X][X]), n ≤ m → ConvexMeasureNs1494 a n u → ConvexMeasureNs1494 a m u) ∧
  (∀ (n : ℤ) (u : K[X][X]), ConvexMeasureNs1494 a n u → ConvexMeasureNs1494 a (n - 1) (matrix_det_sum_eq_lem u)) ∧
  (∀ (n : ℤ) (u : K[X][X]), ConvexMeasureNs1494 a n u → ConvexMeasureNs1494 a (n - a) (derivative u)) ∧
  (∀ (N : ℕ) (n : ℤ) (G u : K[X][X]), G.Monic → G.natDegree = N → ConvexMeasureNs1494 a (a * N) G → ConvexMeasureNs1494 a n u →
    ConvexMeasureNs1494 a n (u %ₘ G) ∧ ConvexMeasureNs1494 a (n - a * N) (u /ₘ G)) ∧
  (∀ (n : ℤ) (h : K[X]) (u : K[X][X]), h ≠ 0 → (ConvexMeasureNs1494 a (n + h.natDegree) (C h * u) ↔ ConvexMeasureNs1494 a n u)) ∧
  (∀ (j : ℕ) (e : ℕ), ConvexMeasureNs1494 a (j + a * e : ℕ) (C (X ^ j) * X ^ e : K[X][X]))

def DerivPrimeStruct : Prop := ∀ (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ) (G b c : K[X][X]) (Δ : K[X]),
  CoreArithmeticNs448 p a N G b c Δ →
  (∀ q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' →
    CoreArithmeticNs42 p G b c Δ (convex_measure_eq_zero_lem_18 G q - derivative G * submoduleDef_184 p * core_arithmetic_eq_lem_856 + matrix_det_sum_eq_lem G * X ^ (p - 1) * qs) (convex_measure_eq_zero_lem_18 G qs) (convex_measure_eq_zero_lem_18 G core_arithmetic_eq_lem_856)
      (convex_measure_eq_zero_lem_18 G R - derivative G * submoduleDef_184 p * R') (convex_measure_eq_zero_lem_18 G R')) ∧
  (∀ w q qs core_arithmetic_eq_lem_856 R R' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' → CoreArithmeticNs42 p G b c Δ (w * q) (w * qs) (w * core_arithmetic_eq_lem_856) (w * R) (w * R')) ∧
  (∀ q qs core_arithmetic_eq_lem_856 R R' q₂ h_step_hyp_47532 h_step_hyp_35366 R₂ R₂' : K[X][X], CoreArithmeticNs42 p G b c Δ q qs core_arithmetic_eq_lem_856 R R' → CoreArithmeticNs42 p G b c Δ q₂ h_step_hyp_47532 h_step_hyp_35366 R₂ R₂' →
    CoreArithmeticNs42 p G b c Δ (q + q₂) (qs + h_step_hyp_47532) (core_arithmetic_eq_lem_856 + h_step_hyp_35366) (R + R₂) (R' + R₂')) ∧
  CoreArithmeticNs42 p G b c Δ 1 0 0 (C (Δ ^ p)) 0

def DerivPrimeStruct2 : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] (p : ℕ) [Fact p.Prime] [CharP K p] (a N : ℕ)
  (G b c : K[X][X]) (Δ : K[X]), CoreArithmeticNs448 p a N G b c Δ → 12 * a * N ^ 2 < p →
  ∀ R R' : K[X][X], ¬ G ∣ R' → ¬ G ∣ R' * convex_measure_eq_zero_lem_18 G R - R * convex_measure_eq_zero_lem_18 G R' - derivative G * submoduleDef_184 p * R' ^ 2

def NatDegStruct38 : Prop := ∀ (K : Type) [Field K] (a N : ℕ) (G G₁ G₂ : K[X][X]), G = G₁ * G₂ → G₁.Monic → G₂.Monic →
  G.natDegree = N → ConvexMeasureNs1494 a (a * N : ℕ) G → ConvexMeasureNs1494 a (a * G₁.natDegree : ℕ) G₁ ∧ ConvexMeasureNs1494 a (a * G₂.natDegree : ℕ) G₂

end Arithmetic2.D
