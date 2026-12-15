module
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CardLePred64
public import Proofs.AbelianHeights.ConvexMeasureNs20MvpolyPolyNat
public import Proofs.PolynomialRings.ConvexMeasureNs20MvpolyPolyIdealPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
open MvPolynomial Arithmetic2.V.EffectiveForm Corollaries.CoreArithmeticNs1128 Arithmetic2.TorusFourierNs28.Frames2 Arithmetic2.TorusFourierNs28.ConvexMeasureNs20

def polynomialRingsDef_548 : Fin 3 → Fin 2 → Fin 3 := ![![1, 2], ![0, 2], ![0, 1]]

def mvpolyPolyWeightedHomogDef_2 : Fin 3 → Fin 3 → Fin 2 ⊕ Fin 10 :=
  ![![.inr 0, .inl 0, .inl 1], ![.inl 0, .inr 0, .inl 1], ![.inl 0, .inl 1, .inr 0]]

def mvpolyPolyDef_1378 (c : Fin 3) : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ :=
  let y : Fin 3 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun i => X (.inr (mvpolyPolyWeightedHomogDef_2 c i))
  let w : Fin 10 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun k => X (.inr (.inr k))
  let z : Fin 4 → MvPolynomial (Fin 4 ⊕ (Fin 2 ⊕ Fin 10)) ℤ := fun j => X (.inl j)
  ![y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 - z 0,
    w 1 - y 0 + z 1, w 2 - y 1 + z 2, w 3 - y 2 + z 3,
    w 4 - y 0 - 1, w 5 - y 1 - 1, w 6 - y 2 - 1,
    w 7 - y 0 + z 1 - 1, w 8 - y 1 + z 2 - 1, w 9 - y 2 + z 3 - 1]

def polynomialRingsDef_686 (m : ℕ) (x₀ : Fin 3 → ℤ) : Fin 4 → ℚ := ![(m : ℚ), x₀ 0, x₀ 1, x₀ 2]

def polynomialRingsDef_914 (c : Fin 3) (x x₀ : Fin 3 → ℤ) : Fin 2 ⊕ Fin 10 → ℤ :=
  Sum.elim (fun a => x (polynomialRingsDef_548 c a))
    ![x c, x 0 - x₀ 0, x 1 - x₀ 1, x 2 - x₀ 2, x 0 + 1, x 1 + 1, x 2 + 1,
      x 0 - x₀ 0 + 1, x 1 - x₀ 1 + 1, x 2 - x₀ 2 + 1]

def IsPolynomialRingsExistsPred446 : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ), coreArithmeticDef_812 x = m → x c ≠ 0 →
  ∃ v, IsMatrixLinearEqZeroPred40 (mvpolyPolyDef_1378 c) (polynomialRingsDef_686 m x₀) (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v

def WittSubspaceTangentNs : Prop := ∀ (c : Fin 3) (m : ℕ) (x x₀ : Fin 3 → ℤ) (ρ : ℝ), 0 < m → 1 ≤ ρ → coreArithmeticDef_812 x = m →
  coreArithmeticDef_150 x = 1 → (∀ i, |x i| ≤ |x c|) → (∀ i, |((x i - x₀ i : ℤ) : ℝ)| ≤ ρ) →
    ∀ v, IsMatrixLinearEqZeroPred40 (mvpolyPolyDef_1378 c) (polynomialRingsDef_686 m x₀) (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v →
      ∃ (I : Fin 2 → Fin 2 ⊕ Fin 10) (b : Nat.Primes → Fin 2 → Fin 2 ⊕ Fin 10),
        matrixDetDef_4 (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v I ≠ 0 ∧
        (∀ q, matrixDetDef_4 (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v (b q) ≠ 0) ∧
        Real.log m / 2 - 2 * Real.log ρ - 1 ≤ IsPadicNormLogPrimeExistsPred (polynomialRingsDef_686 m x₀) (fun l => (polynomialRingsDef_914 c x x₀ l : ℚ)) v I b

def PolynomialRingsNs1894 : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ)
  (y : Fin (2 + 10) → ℤ), ¬ IsMvpolyPolyNatDegExistsPred8 (mvpolyPolyIdealDef_128 (mvpolyPolyDef_1378 c) (polynomialRingsDef_686 m x₀) H) y

def PolynomialRingsNs550 : Prop := ∀ (c : Fin 3) (m : ℕ) (x₀ : Fin 3 → ℤ) (H : MvPolynomial (Fin 2) ℚ), H ≠ 0 →
  ringKrullDim (MvPolynomial (Fin (2 + 10)) ℚ ⧸ Ideal.span (mvpolyPolyIdealDef_128 (mvpolyPolyDef_1378 c) (polynomialRingsDef_686 m x₀) H)) ≤ 1

def polynomialRingsDef_956 (δ : ℝ) : ℕ := ⌈40 / min δ (1 / 4)⌉₊ + 40

def expDef_58 (G : ℕ → ℕ) (δ : ℝ) : ℕ :=
  ⌈Real.exp ((4 + 4 * G (polynomialRingsDef_956 δ + 1)) / min δ (1 / 4))⌉₊ +
    ⌈((6 * G (G (polynomialRingsDef_956 δ) + polynomialRingsDef_956 δ) + 6 : ℕ) : ℝ) ^ (2 / δ)⌉₊

def AbelianHeightsNs394 : Prop := ∀ G : ℕ → ℕ, CoreArithmeticNs3170 G → IsWittSubspaceEqPred96 G → PolynomialRingsNs1882 G → IsMvpolyPolyPrimeExistsPred8 → IsPolynomialRingsExistsPred446 →
  WittSubspaceTangentNs → PolynomialRingsNs1894 → PolynomialRingsNs550 → IsCardLePred64 (expDef_58 G)

def IsPolynomialRingsLePred70 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → ∀ n : ℕ, ⌈coreArithmeticDef_2884 (expDef_58 G) (1 / (n + 1))⌉₊ ≤ G' n

def IsPolynomialRingsLePred32 : Prop := ∀ K K' : ℕ → ℕ, (∀ n, K n ≤ K' n) → IsCardAbsLePred16 K → IsCardAbsLePred16 K'

def IsPolynomialRingsEqPred118 : Prop := ∀ G G' : ℕ → ℕ, Lift G G' → IsWittSubspaceEqPred96 G → PolynomialRingsNs1882 G → IsCardAbsLePred16 G'

theorem polynomial_rings_prop_lem_1826 (divisors : Pair.CombinatoricsGraphNs954) (convexMeasureDef_460 : CombinatoricsGraphNs918) (polynomial_rings_eq_lem_6386 : IsCoreArithmeticEqPred866)
    (matrix_linear_exists_lem_586 : IsCoreArithmeticEqPred1570) (count : IsMvpolyPolyPrimeExistsPred8) (vertical : IsPolynomialRingsExistsPred446) (score : WittSubspaceTangentNs)
    (core_arithmetic_eq_lem_7248 : PolynomialRingsNs1894) (matrix_linear_exists_of_mvpoly_poly_lem_62 : PolynomialRingsNs550) (abs_sum_le_of_matrix_det_lem : AbelianHeightsNs394) (le : IsPolynomialRingsLePred70)
    (mono : IsPolynomialRingsLePred32) : IsPolynomialRingsEqPred118 := fun G G' lift fibre polynomial_rings_mem_of_has_deriv_deriv_lem =>
  mono _ G' (le G G' lift) (core_arithmetic_eq_lem_6328 divisors convexMeasureDef_460 (expDef_58 G)
    (abs_sum_le_of_matrix_det_lem G lift.1 fibre polynomial_rings_mem_of_has_deriv_deriv_lem count vertical score core_arithmetic_eq_lem_7248 matrix_linear_exists_of_mvpoly_poly_lem_62) polynomial_rings_eq_lem_6386 matrix_linear_exists_lem_586)

end Arithmetic2.TorusFourierNs28.PolynomialRingsNs2332
