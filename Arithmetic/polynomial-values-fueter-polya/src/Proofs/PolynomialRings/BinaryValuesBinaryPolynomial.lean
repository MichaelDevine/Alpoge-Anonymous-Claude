module
public import Mathlib

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial
open scoped Polynomial

abbrev BinaryPolynomial : Type := MvPolynomial (Fin 2) ℚ

def ev (f : BinaryPolynomial) (z : ℚ × ℚ) : ℚ := eval ![z.1, z.2] f

def val (f : BinaryPolynomial) (z : ℤ × ℤ) : ℚ := ev f ((z.1 : ℚ), (z.2 : ℚ))

def NotOntoNat : Prop := ∀ f : BinaryPolynomial, Set.range (val f) ≠ Set.range (Nat.cast : ℕ → ℚ)

def LandauFew (f : BinaryPolynomial) : Prop := ∃ C : ℝ, ∀ N : ℝ, 2 ≤ N → ∀ T : Finset ℚ,
  (∀ r ∈ T, r ∈ Set.range (val f) ∧ |(r : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * N / Real.sqrt (Real.log N)

def FewIfBelow : Prop := ∀ f : BinaryPolynomial, BddBelow (Set.range (val f)) → LandauFew f

def PairingUnique : Prop := ∀ (f : MvPolynomial (Fin 2) ℝ) (e : ℕ × ℕ ≃ ℕ),
  (∀ x y : ℕ, eval ![(x : ℝ), (y : ℝ)] f = (e (x, y) : ℝ)) →
    2 * f = (X 0 + X 1) ^ 2 + 3 * X 0 + X 1 ∨ 2 * f = (X 0 + X 1) ^ 2 + X 0 + 3 * X 1

def NoIntPairing : Prop := ∀ f : BinaryPolynomial, ¬ Set.BijOn (val f) Set.univ (Set.range (Int.cast : ℤ → ℚ))

def matrix_linear_le_lem_4 (z : ℤ × ℤ) : ℝ := 1 + |(z.1 : ℝ)| + |(z.2 : ℝ)|

def complexAnalyticDef_28 : Prop := ∀ (g₁ g₂ : BinaryPolynomial) (ε : ℝ), 0 < ε → ∃ (H : BinaryPolynomial) (C : ℝ), H ≠ 0 ∧ ∀ z, val H z ≠ 0 →
  |(val (pderiv 0 g₁ * pderiv 1 g₂ - pderiv 1 g₁ * pderiv 0 g₂) z : ℝ)| ≤ C * matrix_linear_le_lem_4 z ^ ε * |(val (g₁ * g₂) z : ℝ)|

def IsPolynomialRingsExistsPred120 : Prop := ∀ (H : BinaryPolynomial) (ε : ℝ), H ≠ 0 → 0 < ε → ∃ C : ℝ, ∀ Y : ℝ, 1 ≤ Y → ∀ T : Finset (ℤ × ℤ),
  (∀ z ∈ T, matrix_linear_le_lem_4 z ≤ Y ∧ val H z = 0 ∧ ¬ ∃ p q : ℚ[X], (0 < p.natDegree ∨ 0 < q.natDegree) ∧
    p.eval 0 = z.1 ∧ q.eval 0 = z.2 ∧ aeval ![p, q] H = 0) → (T.card : ℝ) ≤ C * Y ^ ε

def IsAbsEqZeroPred28 (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop := ∃ (H : BinaryPolynomial) (δ C : ℝ), H ≠ 0 ∧ 0 < δ ∧ ∀ N : ℝ, 1 ≤ N →
  ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N) →
    (T.card : ℝ) ≤ C * N ^ (1 - δ)

def Below (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop := ∃ (M : ℤ) (b : ℚ), 0 < M ∧ ∀ z : ℤ × ℤ,
  ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → M ∣ z.1 → M ∣ z.2 → b ≤ val f z

def CombinatoricsGraphNs350 (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (z : ℚ × ℚ) : ℚ × ℚ := (ev (σ (X 0)) z, ev (σ (X 1)) z)

def IsPrimeZmodLtPred8 (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop := ∃ (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (c₀ : ℚ), CombinatoricsGraphNs350 σ 0 = 0 ∧
  (σ f).degreeOf 0 ≤ 1 ∧ ∀ c, c₀ < c → ∃ t₀ : ℚ, ∀ t, t₀ < t → CombinatoricsGraphNs350 σ (t, c) ∈ S

def CoreArithmeticNs198 (f : BinaryPolynomial) : Prop := (∃ (P : ℚ[X]) (Q : BinaryPolynomial), 2 ≤ P.natDegree ∧ f = Polynomial.aeval Q P) ∨
  ∃ (u v : BinaryPolynomial) (Δ : ℤ) (c e : ℚ), ¬ IsSquare Δ ∧ f = C c * (u ^ 2 - C (Δ : ℚ) * v ^ 2) + C e

def IsPolyExistsPred6 (f : BinaryPolynomial) : Prop := ∃ (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (c b : ℚ) (g : ℚ[X]), CombinatoricsGraphNs350 σ 0 = 0 ∧
  σ f = C c * X 1 ^ 2 + C b * X 1 + Polynomial.aeval (X 0) g

def WittSubspaceNs904 (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop := IsPrimeZmodLtPred8 f S ∨ CoreArithmeticNs198 f ∨ (IsPolyExistsPred6 f ∧ ¬ Below f S)

def MatrixLinearNs2836 (lam : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def IsMatrixLinearExistsPred266 (lam : ℚ) (a κ c : ℝ) : Set (ℚ × ℚ) :=
  {z | |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ)}

def CoreArithmeticNs2236 (R : ℝ → ℝ → Set (ℚ × ℚ)) (P : Set (ℚ × ℚ) → Prop) : Prop := ∃ κ c : ℝ, 0 < κ ∧ 0 < c ∧ P (R κ c)

def ArtinGaloisNs1314 (S : Set (ℚ × ℚ)) : Prop := ∀ A : ℚ, ∃ c : ℚ, ∀ z : ℚ × ℚ, |z.1| ≤ A * z.2 → c < z.2 → z ∈ S

def wt (lam : ℚ) (m : Fin 2 →₀ ℕ) : ℚ := m 0 * lam + m 1

def CoreArithmeticNs54 (f : BinaryPolynomial) (lam μ : ℚ) : Prop := (∀ m ∈ f.support, wt lam m ≤ μ) ∧ ∃ m ∈ f.support, wt lam m = μ

def core_arithmetic_eq_lem_258 (f : BinaryPolynomial) (lam μ : ℚ) : ℚ[X] :=
  ∑ m ∈ f.support.filter (fun m => wt lam m = μ), Polynomial.monomial (m 0) (f.coeff m)

def sumDef_10 (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ) : ℕ := ((core_arithmetic_eq_lem_258 f lam μ).map (algebraMap ℚ ℝ)).rootMultiplicity a

def IsMatrixLinearExistsPred354 (f : BinaryPolynomial) (lam μ : ℚ) (κ c : ℝ) : Set (ℚ × ℚ) := {z | ∃ a : ℝ, 0 < a ∧ 0 < sumDef_10 f lam μ a ∧ z ∈ IsMatrixLinearExistsPred266 lam a κ c}

def IsIdealLinIndepPrimeExistsPred (f : BinaryPolynomial) (S : Set (ℚ × ℚ)) : Prop := ∃ c : ℚ, 0 < c ∧ ∀ z ∈ S, ∀ m ∈ f.support,
  c * (|z.1| ^ m 0 * |z.2| ^ m 1) ≤ |ev f z|

def CoreArithmeticNs2110 : Set (ℚ × ℚ) := {z | 0 ≤ z.1 ∧ 0 ≤ z.2}

def Chain2 : Prop := ∀ (f : BinaryPolynomial) (ε : ℝ), 0 < ε → ∃ (H : BinaryPolynomial) (C : ℝ), H ≠ 0 ∧ 1 ≤ C ∧ ∀ z, val H z ≠ 0 → ∀ i j : ℕ,
  |(val ((pderiv 0)^[i] ((pderiv 1)^[j] f)) z : ℝ)| ≤
    (C * matrix_linear_le_lem_4 z ^ ε) ^ (i + j) * (1 + |(z.2 : ℝ)|) ^ i * (1 + |(z.1 : ℝ)|) ^ j * |(val f z : ℝ)|

def IsCoreArithmeticEqPred972 : Prop := complexAnalyticDef_28 → Chain2

def IsAbsLePred84 : Prop := ∀ f : BinaryPolynomial, (∀ S S', S ⊆ S' → IsAbsEqZeroPred28 f S' → IsAbsEqZeroPred28 f S) ∧
  (∀ S S', IsAbsEqZeroPred28 f S → IsAbsEqZeroPred28 f S' → IsAbsEqZeroPred28 f (S ∪ S')) ∧
  ∀ A : ℚ, IsAbsEqZeroPred28 f {z | |z.1| ≤ A} ∧ IsAbsEqZeroPred28 f {z | |z.2| ≤ A}

def IsMatrixExistsPred4 : Prop := ∀ (f H : BinaryPolynomial) (S : Set (ℚ × ℚ)) (δ C A : ℝ), H ≠ 0 → 0 < δ → (∀ z ∈ S, 1 ≤ z.2) →
  (∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 → (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ A) →
  (∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ), (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val H z ≠ 0 ∧
    |(val f z : ℝ)| ≤ N ∧ B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ C * N ^ (1 - δ)) → IsAbsEqZeroPred28 f S

def IsPolyDerivCardExistsPred : Prop := ∀ k : ℕ, 0 < k → ∃ C : ℝ, ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
  (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
  (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) → (T.card : ℝ) ≤ C * (1 + (N / L) ^ (1 / k : ℝ))

def IsPolySuppAbsExistsPred : Prop := ∀ (g : BinaryPolynomial) (lam ν : ℚ) (A η : ℝ), (∀ m ∈ g.support, wt lam m ≤ ν) → 0 < η →
  ∃ c : ℝ, 1 ≤ c ∧ ∀ u v : ℝ, |u| ≤ A * v ^ (lam : ℝ) → c < v →
    |aeval ![u, v] g - v ^ (ν : ℝ) * Polynomial.aeval (u / v ^ (lam : ℝ)) (core_arithmetic_eq_lem_258 g lam ν)| ≤ η * v ^ (ν : ℝ)

def IsDerivAbsExistsPred : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ), CoreArithmeticNs54 f lam μ → 0 < lam → 0 < a →
  ∃ κ c e : ℝ, 0 < κ ∧ κ < a / 2 ∧ 1 ≤ c ∧ 0 < e ∧ ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
    e * v ^ ((μ : ℝ) - sumDef_10 f lam μ a * lam) ≤ |aeval ![u, v] ((pderiv 0)^[sumDef_10 f lam μ a] f)| ∧
    e * v ^ ((μ : ℝ) - sumDef_10 f lam μ a) ≤ |aeval ![u, v] ((pderiv 1)^[sumDef_10 f lam μ a] f)|

def IsPolynomialRingsEqPred394 : Prop := IsPolySuppAbsExistsPred → IsDerivAbsExistsPred

def IsPolynomialRingsExistsPred50 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (κ A : ℝ), CoreArithmeticNs54 f lam μ → 0 < lam → 0 < κ → ∃ c : ℝ, 0 < c ∧
  IsIdealLinIndepPrimeExistsPred f (MatrixLinearNs2836 lam A c \ (MatrixLinearNs2836 lam κ c ∪ IsMatrixLinearExistsPred354 f lam μ κ c))

def IsPolynomialRingsEqPred94 : Prop := IsPolySuppAbsExistsPred → IsPolynomialRingsExistsPred50

def IsNatDegAbsExistsPred2 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ), CoreArithmeticNs54 f lam μ → 0 < lam →
  (∃ A : ℚ, CoreArithmeticNs2236 (MatrixLinearNs2836 lam) fun S => IsIdealLinIndepPrimeExistsPred f (S ∩ {z | A < z.1})) ∨
  ∃ h_step_hyp_60558 μ' : ℚ, 0 < h_step_hyp_60558 ∧ h_step_hyp_60558 < lam ∧ CoreArithmeticNs54 f h_step_hyp_60558 μ' ∧
    (core_arithmetic_eq_lem_258 f h_step_hyp_60558 μ').natDegree = (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree ∧
    (core_arithmetic_eq_lem_258 f h_step_hyp_60558 μ').natTrailingDegree < (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree ∧
    ∃ κ : ℝ, 0 < κ ∧ ∀ κ' : ℝ, 0 < κ' → ∃ c : ℝ, 0 < c ∧
      IsIdealLinIndepPrimeExistsPred f (MatrixLinearNs2836 lam κ c \ (MatrixLinearNs2836 h_step_hyp_60558 κ' c ∪ IsMatrixLinearExistsPred354 f h_step_hyp_60558 μ' κ' c))

def IsPolynomialRingsEqPred1494 : Prop := IsPolynomialRingsExistsPred50 → IsNatDegAbsExistsPred2

def CombinatoricsGraphNs420 : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), IsIdealLinIndepPrimeExistsPred f S → (∀ z ∈ S, 0 < z.1 ∧ 0 < z.2) →
  3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (2 ≤ f.degreeOf 0 ∨ ∃ A : ℚ, ∀ z ∈ S, z.1 ≤ A * z.2) → IsAbsEqZeroPred28 f S

def IsDegTotDegLePred : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), f.totalDegree ≤ 2 → ArtinGaloisNs1314 S →
  IsPrimeZmodLtPred8 f S ∨ CoreArithmeticNs198 f ∨ f.degreeOf 0 ≤ 1

def IsPolynomialRingsLtPred102 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a κ c : ℝ), CoreArithmeticNs54 f lam μ → 0 < lam → 0 < a → 0 < κ → 0 < c →
  Below f (IsMatrixLinearExistsPred266 lam a κ c) → Even (sumDef_10 f lam μ a)

def IsPolynomialRingsEqPred704 : Prop := IsPolySuppAbsExistsPred → IsPolynomialRingsLtPred102

def IsCardNatDegAbsExistsPred : Prop := ∀ (θ : ℝ) (e : ℕ), Irrational θ → (minpoly ℚ θ).natDegree = e + 1 → ∃ C : ℝ, ∀ (s t w l : ℝ)
  (T : Finset (ℤ × ℤ)), 0 ≤ w → 1 ≤ l → (∀ z ∈ T, |(z.1 : ℝ) - θ * z.2 - s| ≤ w ∧ |(z.2 : ℝ) - t| ≤ l) →
    (T.card : ℝ) ≤ C * (1 + l * (w + w ^ (1 / e : ℝ)))

def ArtinGaloisNs1996 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ), CoreArithmeticNs54 f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ sumDef_10 f lam μ a → lam + sumDef_10 f lam μ a * (1 + lam) < μ → CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 lam a) (IsAbsEqZeroPred28 f)

def IsCoreArithmeticEqPred184 : Prop := Chain2 → IsMatrixExistsPred4 → IsPolyDerivCardExistsPred → IsDerivAbsExistsPred → ArtinGaloisNs1996

def IsNatDegExistsPred16 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ), CoreArithmeticNs54 f lam μ → 0 < lam → lam ≤ 1 → 0 < a →
  1 ≤ sumDef_10 f lam μ a → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  lam + sumDef_10 f lam μ a * (1 + lam) < μ ∨ (lam = 2 / 3 ∧ μ = 4 ∧ sumDef_10 f lam μ a = 2) ∨
    (lam = 1 ∧ μ = 2 * sumDef_10 f lam μ a + 1 ∧ ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3)) ∨
    (lam = 1 ∧ μ = 2 * sumDef_10 f lam μ a ∧ 2 ≤ sumDef_10 f lam μ a ∧ (minpoly ℚ a).natDegree = 2) ∨
    (μ = 2 ∧ sumDef_10 f lam μ a = 1 ∧ (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree = 0)

def IsPolynomialRingsLtPred150 : Prop := ∀ (f : BinaryPolynomial) (a : ℝ), CoreArithmeticNs54 f (2 / 3) 4 → 0 < a → sumDef_10 f (2 / 3) 4 a = 2 →
  CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 (2 / 3) a) (IsAbsEqZeroPred28 f)

def IsDerivSuppExistsPred : Prop := ∀ (f : BinaryPolynomial) (a : ℝ), CoreArithmeticNs54 f (2 / 3) 4 → 0 < a → sumDef_10 f (2 / 3) 4 a = 2 →
  ∃ (c r : ℚ) (g : BinaryPolynomial), c ≠ 0 ∧ 0 < r ∧ (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) ∧
    pderiv 1 f = C c * (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g)

def IsInjSuppAbsExistsPred : Prop := ∀ (g : BinaryPolynomial) (r : ℚ) (e : ℝ), 0 < r → 0 < e → (∀ m ∈ g.support, 2 * m 0 + 3 * m 1 ≤ 8) →
  ∃ c Y₀ : ℝ, 0 < c ∧ ∀ Y : ℝ, Y₀ ≤ Y → ∀ z : Fin 3 → ℤ × ℤ, (Function.Injective fun i => (z i).1) →
    (∀ i j, ((z i).1 : ℝ) - (z j).1 ≤ c * Y ^ (1 / 6 : ℝ)) →
    (∀ i, e * Y ≤ (z i).1 ∧ e * (z i).1 ≤ Y ∧ e * Y ^ (3 / 2 : ℝ) ≤ (z i).2 ∧ e * (z i).2 ≤ Y ^ (3 / 2 : ℝ)) →
    ∃ i, Y ^ (9 / 4 : ℝ) < |(val (X 1 * (X 0 ^ 3 - C r * X 1 ^ 2) + g) (z i) : ℝ)|

def IsPolynomialRingsEqPred1314 : Prop := Chain2 → IsMatrixExistsPred4 → IsPolyDerivCardExistsPred → IsDerivAbsExistsPred → IsDerivSuppExistsPred → IsInjSuppAbsExistsPred → IsPolynomialRingsLtPred150

def IsNatDegLePred8 : Prop := ∀ (f : BinaryPolynomial) (k : ℕ) (a : ℝ), CoreArithmeticNs54 f 1 (2 * k + 1) → 0 < a → Irrational a →
  ((minpoly ℚ a).natDegree = 2 ∨ (minpoly ℚ a).natDegree = 3) → 1 ≤ k → sumDef_10 f 1 (2 * k + 1) a = k →
  CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 1 a) (IsAbsEqZeroPred28 f)

def IsPolynomialRingsEqPred1250 : Prop := Chain2 → IsMatrixExistsPred4 → IsDerivAbsExistsPred → IsCardNatDegAbsExistsPred → IsNatDegLePred8

def IsCardLePred12 (f : BinaryPolynomial) (k : ℕ) (a b : ℝ) : Prop := ∃ (F : MvPolynomial (Fin 2) ℝ) (a' b' : ℝ), a' ≠ a ∧
  map (algebraMap ℚ ℝ) f = aeval ![X 0 - C a * X 1 - C b, X 0 - C a' * X 1 - C b'] F ∧
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) ∧
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) ∧ ∃ m ∈ F.support, m 0 < m 1

def IsNatDegExistsPred18 : Prop := ∀ (f : BinaryPolynomial) (k : ℕ) (a : ℝ), CoreArithmeticNs54 f 1 (2 * k) → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  sumDef_10 f 1 (2 * k) a = k → CoreArithmeticNs198 f ∨ ∃ b, IsCardLePred12 f k a b

def IsAbsExistsPred232 : Prop := ∀ (f : BinaryPolynomial) (k : ℕ) (a b ε : ℝ), 2 ≤ k → 0 < ε → IsCardLePred12 f k a b → ∃ (H : BinaryPolynomial) (C : ℝ), H ≠ 0 ∧
  CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 1 a) fun S => ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S → val H z ≠ 0 →
    (z.2 : ℝ) ≤ C * (1 + |(val f z : ℝ)|) ^ (4 * k + 2) ∧
    |(z.1 : ℝ) - a * z.2 - b| * z.2 ≤ C * (1 + |(val f z : ℝ)|) ^ (1 + ε)

def IsPolynomialRingsEqPred1458 : Prop := Chain2 → IsAbsExistsPred232

def IsNatDegLePred4 : Prop := ∀ (f : BinaryPolynomial) (k : ℕ) (a b : ℝ), Irrational a → (minpoly ℚ a).natDegree = 2 → 2 ≤ k →
  IsCardLePred12 f k a b → CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 1 a) (IsAbsEqZeroPred28 f)

def IsMvpolyPolyDerivExistsPred20 : Prop := ∀ (F : MvPolynomial (Fin 2) ℝ) (k : ℕ) (e : ℝ), 2 ≤ k → 0 < e →
  (∀ m ∈ F.support, (m 0 + m 1 < 2 * k ∨ (m 0 = k ∧ m 1 = k)) ∧ ¬ (m 0 + 1 = k ∧ m 1 = k)) →
  (∃ m ∈ F.support, m 0 = k ∧ m 1 = k) → ∃ C : ℝ, 1 ≤ C ∧ ∀ (B σ G : ℝ) (s t : Fin 2 → ℝ), C ≤ B → C ≤ σ * B → σ ≤ B →
    G ≤ σ ^ 2 * B ^ k → 0 < s 0 * s 1 → 0 < t 0 * t 1 → (∀ i, σ ≤ |s i| ∧ |s i| ≤ 2 * σ ∧ e * B ≤ |t i| ∧
      e * |t i| ≤ B ∧ |eval ![s i, t i] ((pderiv 0)^[k - 2] F)| ≤ G) →
    |s 0 - s 1| ≤ C * (G / (σ * B ^ k) + |t 0 - t 1| * σ / B)

def IsPolynomialRingsEqPred1506 : Prop := Chain2 → IsMatrixExistsPred4 → IsCardNatDegAbsExistsPred → IsAbsExistsPred232 → IsMvpolyPolyDerivExistsPred20 → IsNatDegLePred4

def IsPolynomialRingsEqZeroPred20 : Prop := ∀ (f : BinaryPolynomial) (lam : ℚ), CoreArithmeticNs54 f lam 2 → 0 < lam → (core_arithmetic_eq_lem_258 f lam 2).natTrailingDegree = 0 →
  IsPolyExistsPred6 f

def IsPolynomialRingsLtPred18 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ), CoreArithmeticNs54 f lam μ → 0 < lam → 0 < a →
  CoreArithmeticNs54 (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) ∧
  sumDef_10 (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) (a ^ (-(1 / lam : ℝ))) = sumDef_10 f lam μ a

def IsPolynomialRingsLtPred54 : Prop := ∀ (lam : ℚ) (a κ c : ℝ), 0 < lam → 0 < a → 0 < κ →
  CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 lam a) (· ⊆ Prod.swap ⁻¹' IsMatrixLinearExistsPred266 (1 / lam) (a ^ (-(1 / lam : ℝ))) κ c)

def IsMatrixLinearExistsPred6 : Prop := ∀ (σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial) (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), CombinatoricsGraphNs350 σ 0 = 0 →
  (∀ z, ev (σ f) z = ev f (CombinatoricsGraphNs350 σ z)) ∧ Function.Bijective (CombinatoricsGraphNs350 σ) ∧
  (∀ M : ℤ, 0 < M → ∃ M' : ℤ, 0 < M' ∧ ∀ z : ℤ × ℤ, M' ∣ z.1 → M' ∣ z.2 → ∃ w : ℤ × ℤ, M ∣ w.1 ∧ M ∣ w.2 ∧
    CombinatoricsGraphNs350 σ ((z.1 : ℚ), (z.2 : ℚ)) = ((w.1 : ℚ), (w.2 : ℚ))) ∧
  (CoreArithmeticNs198 (σ f) → CoreArithmeticNs198 f) ∧ (IsPolyExistsPred6 (σ f) → IsPolyExistsPred6 f) ∧ (WittSubspaceNs904 (σ f) (CombinatoricsGraphNs350 σ ⁻¹' S) → WittSubspaceNs904 f S) ∧
  ((∀ z : ℤ × ℤ, ∃ w : ℤ × ℤ, CombinatoricsGraphNs350 σ ((w.1 : ℚ), (w.2 : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))) →
    IsAbsEqZeroPred28 (σ f) S → IsAbsEqZeroPred28 f (CombinatoricsGraphNs350 σ '' S))

def IsPolynomialRingsExistsPred2 : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ), CoreArithmeticNs54 f lam μ → 0 < lam → 0 < a → 1 ≤ sumDef_10 f lam μ a →
  ¬ (lam.den = 1 ∧ ∃ r : ℚ, a = r) → ¬ (lam.num = 1 ∧ ∃ r : ℚ, a ^ lam.den = r) →
  CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 lam a) (IsAbsEqZeroPred28 f) ∨ CoreArithmeticNs198 f ∨ (IsPolyExistsPred6 f ∧ sumDef_10 f lam μ a = 1)

def IsPolynomialRingsEqPred502 : Prop := IsAbsLePred84 → IsMatrixLinearExistsPred6 → IsPolynomialRingsLtPred18 → IsPolynomialRingsLtPred54 → IsNatDegExistsPred16 → ArtinGaloisNs1996 → IsPolynomialRingsLtPred150 → IsNatDegLePred8 →
  IsNatDegExistsPred18 → IsNatDegLePred4 → IsPolynomialRingsEqZeroPred20 → IsPolynomialRingsExistsPred2

def IsDegTotDegExistsPred : Prop := ∀ (f : BinaryPolynomial) (n : ℕ) (μ a s : ℚ), CoreArithmeticNs54 f n μ → 1 ≤ n → s ≠ 0 → ∃ σ : BinaryPolynomial ≃ₐ[ℚ] BinaryPolynomial,
  (∀ z, CombinatoricsGraphNs350 σ z = (s * z.1 + a * z.2 ^ n, z.2)) ∧ CoreArithmeticNs54 (σ f) n μ ∧
  (core_arithmetic_eq_lem_258 (σ f) n μ).natTrailingDegree = sumDef_10 f n μ a ∧ (σ f).degreeOf 0 = f.degreeOf 0 ∧
  (n = 1 → (σ f).totalDegree = f.totalDegree)

def IsNatDegLePred10 : Prop := ∀ (f : BinaryPolynomial) (q : ℕ) (μ : ℚ) (a : ℝ), CoreArithmeticNs54 f (1 / q) μ → 1 ≤ q → 0 < a →
  q * sumDef_10 f (1 / q) μ a ≤ (core_arithmetic_eq_lem_258 f (1 / q) μ).natDegree

def IsDegTotDegLePred2 (f : BinaryPolynomial) (lam : ℚ) : Prop := ∀ S : Set (ℚ × ℚ), CoreArithmeticNs2236 (MatrixLinearNs2836 lam) (· ⊆ S) →
  ((3 ≤ f.totalDegree ∧ lam ≤ 1) ∨ ArtinGaloisNs1314 S) → CoreArithmeticNs2236 (MatrixLinearNs2836 lam) (IsAbsEqZeroPred28 f) ∨ WittSubspaceNs904 f S ∨
    (¬ (3 ≤ f.totalDegree ∧ lam ≤ 1) ∧ f.degreeOf 0 ≤ 1)

def IsDegTotDegLePred4 : Prop := ∀ (f : BinaryPolynomial) (n : ℕ) (μ a : ℚ) (S : Set (ℚ × ℚ)), CoreArithmeticNs54 f n μ → 1 ≤ n → CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 n a) (· ⊆ S) →
  3 ≤ f.totalDegree → (n = 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ g : BinaryPolynomial, CoreArithmeticNs54 g n μ → (core_arithmetic_eq_lem_258 g n μ).natTrailingDegree = sumDef_10 f n μ a → IsDegTotDegLePred2 g n) →
  CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 n a) (IsAbsEqZeroPred28 f) ∨ WittSubspaceNs904 f S

def IsPolynomialRingsEqPred478 : Prop := IsAbsLePred84 → IsMatrixLinearExistsPred6 → IsDegTotDegExistsPred → IsDegTotDegLePred4

def IsDegNatDegTotDegLePred : Prop := ∀ (f : BinaryPolynomial) (lam μ : ℚ) (a : ℝ) (S : Set (ℚ × ℚ)), CoreArithmeticNs54 f lam μ → 0 < lam → 0 < a →
  1 ≤ sumDef_10 f lam μ a → CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 lam a) (· ⊆ S) → 3 ≤ f.totalDegree → 2 ≤ f.degreeOf 1 → (lam ≤ 1 ∨ 2 ≤ f.degreeOf 0) →
  (∀ (g : BinaryPolynomial) (n : ℕ) (ν : ℚ), CoreArithmeticNs54 g n ν → 1 ≤ n → (core_arithmetic_eq_lem_258 g n ν).natTrailingDegree = sumDef_10 f lam μ a →
    ((n : ℚ) = lam ∨ sumDef_10 f lam μ a < (core_arithmetic_eq_lem_258 f lam μ).natDegree) → IsDegTotDegLePred2 g n) →
  CoreArithmeticNs2236 (IsMatrixLinearExistsPred266 lam a) (IsAbsEqZeroPred28 f) ∨ WittSubspaceNs904 f S

def IsPolynomialRingsEqPred542 : Prop := IsAbsLePred84 → IsMatrixLinearExistsPred6 → IsPolynomialRingsLtPred102 → IsPolynomialRingsExistsPred2 → IsDegTotDegLePred4 → IsPolynomialRingsLtPred18 → IsPolynomialRingsLtPred54 → IsNatDegLePred10 →
  IsDegNatDegTotDegLePred

def MatrixLinearStateNs : Prop := ∀ (f : BinaryPolynomial) (lam : ℚ), f ≠ 0 → 0 < lam → IsDegTotDegLePred2 f lam

def IsPolynomialRingsEqPred124 : Prop := IsAbsLePred84 → IsNatDegAbsExistsPred2 → CombinatoricsGraphNs420 → IsDegTotDegLePred → IsDegNatDegTotDegLePred → MatrixLinearStateNs

def Quantitative : Prop := ∀ f : BinaryPolynomial, 3 ≤ f.totalDegree → IsAbsEqZeroPred28 f CoreArithmeticNs2110 ∨ WittSubspaceNs904 f CoreArithmeticNs2110

def IsArtinGaloisEqPred566 : Prop := IsAbsLePred84 → IsPolynomialRingsExistsPred50 → CombinatoricsGraphNs420 → IsMatrixLinearExistsPred6 → IsDegNatDegTotDegLePred → MatrixLinearStateNs → Quantitative

def absDef_86 : Prop := ∀ f : BinaryPolynomial, IsAbsEqZeroPred28 f Set.univ ∨ WittSubspaceNs904 f Set.univ

def IsPolynomialRingsEqPred1432 : Prop := IsAbsLePred84 → IsMatrixLinearExistsPred6 → IsDegTotDegLePred → Quantitative → absDef_86

def PolynomialRingsNs42 : Prop := ∀ (G : BinaryPolynomial) (p q : ℚ[X]), Irreducible G → (0 < p.natDegree ∨ 0 < q.natDegree) →
  aeval ![p, q] G = 0 → ∃ (p₀ q₀ : ℚ[X]) (E : Finset (ℤ × ℤ)), ∀ z : ℤ × ℤ, val G z = 0 → z ∉ E →
    ∃ t : ℤ, (p₀.eval (t : ℚ), q₀.eval (t : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def IsIrredAbsExistsPred : Prop := ∀ f G : BinaryPolynomial, Irreducible G → ∃ (E : Finset ℚ) (C : ℝ) (A : ℕ), ∀ z : ℤ × ℤ, val G z = 0 →
  val f z ∉ E → matrix_linear_le_lem_4 z ≤ C * (1 + |(val f z : ℝ)|) ^ A

def IsPolyCardAbsExistsPred : Prop := ∀ f H : BinaryPolynomial, H ≠ 0 → ∃ (L : Finset (ℚ[X] × ℚ[X])) (C : ℝ),
  (∀ l ∈ L, aeval ![l.1, l.2] f = Polynomial.X) ∧ ∀ N : ℝ, 1 ≤ N → ∀ T : Finset ℚ,
    (∀ r ∈ T, |(r : ℝ)| ≤ N ∧ ∃ z : ℤ × ℤ, val H z = 0 ∧ val f z = r ∧
      ∀ l ∈ L, (l.1.eval r, l.2.eval r) ≠ ((z.1 : ℚ), (z.2 : ℚ))) → (T.card : ℝ) ≤ C * N ^ (1 / 2 : ℝ)

def IsPolynomialRingsEqPred62 : Prop := IsPolynomialRingsExistsPred120 → IsPolyDerivCardExistsPred → PolynomialRingsNs42 → IsIrredAbsExistsPred → IsPolyCardAbsExistsPred

def IsAbsMemPred48 : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), IsPrimeZmodLtPred8 f S →
  ¬ Set.InjOn (val f) {z | ((z.1 : ℚ), (z.2 : ℚ)) ∈ S}

def IsPolynomialRingsEqPred728 : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), IsPrimeZmodLtPred8 f S → BddBelow (Set.range (val f)) → CoreArithmeticNs198 f

def IsInjEqPred10 : Prop := ∀ f : BinaryPolynomial, IsPolyExistsPred6 f → ¬ Function.Injective (val f)

def IsPolynomialRingsEqPred868 : Prop := IsMatrixLinearExistsPred6 → IsAbsMemPred48 ∧ IsPolynomialRingsEqPred728 ∧ IsInjEqPred10

def IsPrimeZmodLtPred6 {q : ℕ} (χ : DirichletCharacter ℤ q) (m : ℕ) : Prop :=
  0 < m ∧ ∀ l : ℕ, l.Prime → χ (l : ZMod q) = -1 → Even (m.factorization l)

def IsCoreArithmeticLePred428 : Prop := ∀ Δ : ℤ, ¬ IsSquare Δ → ∃ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q ∧ χ ≠ 1 ∧
  ∀ x y : ℤ, x ^ 2 - Δ * y ^ 2 ≠ 0 → IsPrimeZmodLtPred6 χ (x ^ 2 - Δ * y ^ 2).natAbs

def IsLogSqrtSumExistsPred : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, IsPrimeZmodLtPred6 χ m ∧ (m : ℝ) ≤ Y) → ∑ m ∈ T, (1 / m : ℝ) ≤ C * Real.sqrt (Real.log Y)

def IsLogSqrtCardExistsPred : Prop := ∀ (q : ℕ) (χ : DirichletCharacter ℤ q), 0 < q → χ ≠ 1 → ∃ C : ℝ, ∀ Y : ℝ, 2 ≤ Y →
  ∀ T : Finset ℕ, (∀ m ∈ T, IsPrimeZmodLtPred6 χ m ∧ (m : ℝ) ≤ Y) → (T.card : ℝ) ≤ C * Y / Real.sqrt (Real.log Y)

def IsPolynomialRingsEqPred288 : Prop := IsLogSqrtSumExistsPred → IsLogSqrtCardExistsPred

def IsPolynomialRingsEqPred1134 : Prop := ∀ f : BinaryPolynomial, CoreArithmeticNs198 f → LandauFew f

def IsPolynomialRingsEqPred748 : Prop := IsPolyDerivCardExistsPred → IsCoreArithmeticLePred428 → IsLogSqrtCardExistsPred → IsPolynomialRingsEqPred1134

def IsPolynomialRingsExistsPred468 : Prop := ∀ f : BinaryPolynomial, LandauFew f → ∃ n : ℕ, (n : ℚ) ∉ Set.range (val f)

def IsPolynomialRingsEqPred318 : Prop := IsPolynomialRingsEqPred728 → absDef_86 → IsPolyCardAbsExistsPred → IsPolynomialRingsEqPred1134 → FewIfBelow

def IsPolynomialRingsEqPred520 : Prop := FewIfBelow → IsPolynomialRingsExistsPred468 → NotOntoNat

def IsPolynomialRingsExistsPred14 : Prop := ∀ (f : BinaryPolynomial) (S : Set (ℚ × ℚ)), S = CoreArithmeticNs2110 ∨ S = Set.univ → IsAbsEqZeroPred28 f S →
  (∀ n : ℕ, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n) → ∃ (L : Finset (ℚ[X] × ℚ[X])) (n₀ : ℕ),
    ∀ n : ℕ, n₀ ≤ n → ∃ l ∈ L, ∃ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ S ∧ val f z = n ∧
      (l.1.eval (n : ℚ), l.2.eval (n : ℚ)) = ((z.1 : ℚ), (z.2 : ℚ))

def IsPolynomialRingsEqPred1322 : Prop := IsPolyCardAbsExistsPred → IsPolynomialRingsExistsPred14

def IsPolynomialRingsExistsPred304 : Prop := ∀ L : Finset (ℚ[X] × ℚ[X]), ∃ x y : ℕ, ∀ l ∈ L, ∀ r : ℚ,
  (l.1.eval r, l.2.eval r) ≠ ((x : ℚ), (y : ℚ))

def IsPolynomialRingsEqPred360 : Prop := absDef_86 → IsPolynomialRingsExistsPred14 → IsPolynomialRingsExistsPred304 → IsAbsMemPred48 → IsInjEqPred10 → IsPolynomialRingsEqPred1134 → IsPolynomialRingsExistsPred468 →
  NoIntPairing

def MatrixLinearStruct8 (f : BinaryPolynomial) : Prop := ∃ e : ℕ × ℕ ≃ ℕ, ∀ x y : ℕ, val f ((x : ℤ), (y : ℤ)) = (e (x, y) : ℚ)

def IsTotDegLePred4 : Prop := ∀ f : BinaryPolynomial, MatrixLinearStruct8 f → f.totalDegree ≤ 2

def IsPolynomialRingsEqPred1228 : Prop := Quantitative → IsPolynomialRingsExistsPred14 → IsPolynomialRingsExistsPred304 → IsAbsMemPred48 → IsPolynomialRingsEqPred1134 → IsPolynomialRingsExistsPred468 → IsTotDegLePred4

def IsTotDegExistsPred18 : Prop := ∀ f : BinaryPolynomial, MatrixLinearStruct8 f → f.totalDegree ≤ 2 →
  ∃ d e g : ℚ, 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g

def IsPolynomialRingsEqPred1666 : Prop := IsAbsMemPred48 → IsPolynomialRingsEqPred1134 → IsPolynomialRingsExistsPred468 → IsTotDegExistsPred18

def IsPolynomialRingsEqZeroPred10 : Prop := ∀ (f : BinaryPolynomial) (d e g : ℚ), MatrixLinearStruct8 f → 2 * f = (X 0 + X 1) ^ 2 + C d * X 0 + C e * X 1 + C g →
  g = 0 ∧ ((d = 3 ∧ e = 1) ∨ (d = 1 ∧ e = 3))

def IsPolynomialRingsEqPred154 : Prop := IsTotDegLePred4 → IsTotDegExistsPred18 → IsPolynomialRingsEqZeroPred10 → PairingUnique

structure WittSubspaceNs1034 : Prop where
  coreArithmeticDef_296 : IsCoreArithmeticEqPred972
  polynomial_rings_eq_lem_7172 : IsAbsLePred84
  matrixAbsDef_16 : IsMatrixExistsPred4
  combinatorics_graph_exists_lem_192 : IsPolyDerivCardExistsPred
  polynomial_rings_eq_lem_2702 : IsPolySuppAbsExistsPred
  polynomial_rings_eq_lem_1728 : IsPolynomialRingsEqPred394
  polynomial_rings_eq_lem_3628 : IsPolynomialRingsEqPred94
  polynomial_rings_eq_lem_3826 : IsPolynomialRingsEqPred1494
  polynomial_rings_eq_lem_636 : CombinatoricsGraphNs420
  polyDef_34 : IsDegTotDegLePred
  polynomial_rings_eq_lem_7028 : IsPolynomialRingsEqPred704
  combinatorics_graph_eq_lem_576 : IsCardNatDegAbsExistsPred
  artin_galois_eq_lem_9820 : IsCoreArithmeticEqPred184
  abelianHeightsDef_528 : IsNatDegExistsPred16
  polynomial_rings_eq_lem_3076 : IsDerivSuppExistsPred
  core_arithmetic_eq_lem_21192 : IsInjSuppAbsExistsPred
  polynomial_rings_eq_lem_4356 : IsPolynomialRingsEqPred1314
  polynomial_rings_eq_lem_4536 : IsPolynomialRingsEqPred1250
  artin_galois_eq_lem_9200 : IsNatDegExistsPred18
  polynomial_rings_eq_lem_3186 : IsPolynomialRingsEqPred1458
  polynomial_rings_eq_lem_3744 : IsMvpolyPolyDerivExistsPred20
  polynomial_rings_eq_lem_2426 : IsPolynomialRingsEqPred1506
  polynomial_rings_eq_lem_4906 : IsPolynomialRingsEqZeroPred20
  polynomial_rings_ne_zero_lem_518 : IsPolynomialRingsLtPred18
  core_arithmetic_lt_lem_488 : IsPolynomialRingsLtPred54
  transport : IsMatrixLinearExistsPred6
  abs_eq_lem_246 : IsPolynomialRingsEqPred502
  witt_subspace_eq_lem_3216 : IsDegTotDegExistsPred
  combinatorics_graph_eq_lem_3318 : IsNatDegLePred10
  polynomial_rings_eq_lem_214 : IsPolynomialRingsEqPred478
  polynomial_rings_exists_lem_44 : IsPolynomialRingsEqPred542
  polynomial_rings_eq_lem_688 : IsPolynomialRingsEqPred124
  deg_le_lem_56 : IsArtinGaloisEqPred566
  abs_le_lem_854 : IsPolynomialRingsEqPred1432
  parameter : PolynomialRingsNs42
  IsCoreArithmeticLtPred80 : IsIrredAbsExistsPred
  mvpoly_poly_irred_exists_lem_4 : IsPolynomialRingsEqPred62
  polynomial_rings_eq_lem_6854 : IsPolynomialRingsEqPred868
  val_lt_lem_298 : IsCoreArithmeticLePred428
  zeta_lseries_eq_lem_24 : IsLogSqrtSumExistsPred
  zeta_lseries_eq_lem : IsPolynomialRingsEqPred288
  abs_eq_lem_1340 : IsPolynomialRingsEqPred748
  combinatorics_graph_eq_lem_1676 : IsPolynomialRingsExistsPred468
  abs_eq_lem_102 : IsPolynomialRingsEqPred318
  core_arithmetic_eq_lem_10294 : IsPolynomialRingsEqPred520
  polynomial_rings_eq_lem_3816 : IsPolynomialRingsEqPred1322
  combinatorics_graph_eq_lem_6222 : IsPolynomialRingsExistsPred304
  core_arithmetic_eq_lem_24538 : IsPolynomialRingsEqPred360
  tot_deg_le_lem_186 : IsPolynomialRingsEqPred1228
  polynomial_rings_eq_lem_1094 : IsPolynomialRingsEqPred1666
  polynomial_rings_eq_lem_2982 : IsPolynomialRingsEqZeroPred10
  polynomial_rings_eq_lem_3474 : IsPolynomialRingsEqPred154

theorem WittSubspaceNs1034.core_arithmetic_eq_lem_2052 (h : WittSubspaceNs1034) (J : complexAnalyticDef_28) (K : IsPolynomialRingsExistsPred120) :
    NotOntoNat ∧ FewIfBelow ∧ PairingUnique ∧ NoIntPairing := by
  have c := h.coreArithmeticDef_296 J
  have d := h.polynomial_rings_eq_lem_1728 h.polynomial_rings_eq_lem_2702
  have a := h.polynomial_rings_eq_lem_3628 h.polynomial_rings_eq_lem_2702
  have t := h.abs_eq_lem_246 h.polynomial_rings_eq_lem_7172 h.transport h.polynomial_rings_ne_zero_lem_518 h.core_arithmetic_lt_lem_488 h.abelianHeightsDef_528
    (h.artin_galois_eq_lem_9820 c h.matrixAbsDef_16 h.combinatorics_graph_exists_lem_192 d) (h.polynomial_rings_eq_lem_4356 c h.matrixAbsDef_16 h.combinatorics_graph_exists_lem_192 d h.polynomial_rings_eq_lem_3076 h.core_arithmetic_eq_lem_21192)
    (h.polynomial_rings_eq_lem_4536 c h.matrixAbsDef_16 d h.combinatorics_graph_eq_lem_576) h.artin_galois_eq_lem_9200
    (h.polynomial_rings_eq_lem_2426 c h.matrixAbsDef_16 h.combinatorics_graph_eq_lem_576 (h.polynomial_rings_eq_lem_3186 c) h.polynomial_rings_eq_lem_3744) h.polynomial_rings_eq_lem_4906
  have s := h.polynomial_rings_exists_lem_44 h.polynomial_rings_eq_lem_7172 h.transport (h.polynomial_rings_eq_lem_7028 h.polynomial_rings_eq_lem_2702) t
    (h.polynomial_rings_eq_lem_214 h.polynomial_rings_eq_lem_7172 h.transport h.witt_subspace_eq_lem_3216) h.polynomial_rings_ne_zero_lem_518 h.core_arithmetic_lt_lem_488 h.combinatorics_graph_eq_lem_3318
  have m := h.deg_le_lem_56 h.polynomial_rings_eq_lem_7172 a h.polynomial_rings_eq_lem_636 h.transport s
    (h.polynomial_rings_eq_lem_688 h.polynomial_rings_eq_lem_7172 (h.polynomial_rings_eq_lem_3826 a) h.polynomial_rings_eq_lem_636 h.polyDef_34 s)
  have w := h.abs_le_lem_854 h.polynomial_rings_eq_lem_7172 h.transport h.polyDef_34 m
  have v := h.mvpoly_poly_irred_exists_lem_4 K h.combinatorics_graph_exists_lem_192 h.parameter h.IsCoreArithmeticLtPred80
  obtain ⟨o₁, o₂, artinGaloisDef_346⟩ := h.polynomial_rings_eq_lem_6854 h.transport
  have l := h.abs_eq_lem_1340 h.combinatorics_graph_exists_lem_192 h.val_lt_lem_298 (h.zeta_lseries_eq_lem h.zeta_lseries_eq_lem_24)
  have b := h.abs_eq_lem_102 o₂ w v l
  exact ⟨h.core_arithmetic_eq_lem_10294 b h.combinatorics_graph_eq_lem_1676, b,
    h.polynomial_rings_eq_lem_3474 (h.tot_deg_le_lem_186 m (h.polynomial_rings_eq_lem_3816 v) h.combinatorics_graph_eq_lem_6222 o₁ l h.combinatorics_graph_eq_lem_1676)
      (h.polynomial_rings_eq_lem_1094 o₁ l h.combinatorics_graph_eq_lem_1676) h.polynomial_rings_eq_lem_2982,
    h.core_arithmetic_eq_lem_24538 w (h.polynomial_rings_eq_lem_3816 v) h.combinatorics_graph_eq_lem_6222 o₁ artinGaloisDef_346 l h.combinatorics_graph_eq_lem_1676⟩

end Arithmetic2.Deduction.BinaryValues
