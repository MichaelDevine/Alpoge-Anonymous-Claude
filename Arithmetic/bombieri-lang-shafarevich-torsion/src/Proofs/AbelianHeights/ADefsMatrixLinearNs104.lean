import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.MatrixLinearNs1640AbelianHeightsPred24

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.A

open AbelianHeightsNs446.MatrixLinearNs1640
open scoped Polynomial

noncomputable section

structure MatrixLinearNs104 {l : ℂ} (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1]
    (ι : K1 →+* ℂ) (l1 : K1) (r : Fin 3 → K1) : Prop where
  hl : ι l1 = l
  hg : Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i)))
  hh : Height.logHeight (abelianHeightsDef_556 l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ tensorLiouvilleDef_12 l1 Λ.N
  hd : 1000 * (Module.finrank ℚ K1 : ℝ) * tensorLiouvilleDef_12 l1 Λ.N ≤ ℓ
  prop_fld_20 : 46000 ≤ ℓ

def rho (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 2

def abelianHeightsDef_498 (ℓ : ℕ) : ℝ := (ℓ : ℝ) ^ 7

def core_arithmetic_le_lem_14 (ℓ : ℕ) : ℝ := Real.exp (-rho ℓ)

def expDef_4 (ℓ : ℕ) : ℝ := Real.exp (-(3 * rho ℓ * CoreArithmeticNs1994 ℓ))

def MatrixLinearNs328 (ℓ : ℕ) : ℝ := Real.exp (rho ℓ * CoreArithmeticNs1994 ℓ / 2)

def IsDiffOnDiffExpLePred4 : Prop :=
  ∀ (φ : ℂ → ℂ) (Y M ε : ℝ) (n : ℕ), Odd n → 1 / (n : ℝ) ≤ Y → 0 ≤ ε →
    DifferentiableOn ℂ φ {t : ℂ | |t.im| ≤ Y} →
    (∀ t : ℂ, |t.im| ≤ Y → φ (t + 1) = φ t) →
    (∀ t : ℂ, |t.im| ≤ Y → ‖φ t‖ ≤ M) →
    (∀ j : ℕ, j < n → ‖φ ((j : ℂ) / (n : ℂ))‖ ≤ ε) →
      ∀ t : ℂ, |t.im| ≤ 1 / (n : ℝ) →
        ‖φ t‖ ≤ 24 * n * ε +
          12 * (M + n * ε * Real.exp (Real.pi * n * Y)) / Real.sinh (Real.pi * n * Y)

def IsDiffOnDiffNormLePred : Prop :=
  ∀ (φ : ℂ → ℂ) (M ε r : ℝ) (n : ℕ), 0 < n → 0 < r → r ≤ 1 / 2 → 0 ≤ ε →
    DifferentiableOn ℂ φ (Metric.closedBall (0 : ℂ) 1) →
    (∀ s : ℂ, ‖s‖ ≤ 1 → ‖φ s‖ ≤ M) →
    (∀ j : ℕ, j < n →
      ‖φ ((r : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (j : ℂ) / (n : ℂ)))‖ ≤ ε) →
      ∀ s : ℂ, ‖s‖ ≤ r → ‖φ s‖ ≤ 5 * n * ε + 4 * M * r ^ n

def LogInjCardStruct2 : Prop :=
  ∀ L : PeriodPair, CombinatoricsGraphNs10 L →
    (∀ m n : ℤ, Real.sqrt 3 / 2 * max |(m : ℝ)| |(n : ℝ)| * ‖L.ω₁‖ ≤
      ‖(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂‖) ∧
    ∀ w ∈ L.lattice, w ≠ 0 → ‖L.ω₁‖ ≤ ‖w‖

def LogInjCardStruct : Prop :=
  ∀ L : PeriodPair, CombinatoricsGraphNs10 L →
    Summable (fun w : L.lattice => ‖(w : ℂ)‖⁻¹ ^ 3) ∧
      ∑' w : L.lattice, ‖(w : ℂ)‖⁻¹ ^ 3 ≤ 21 * ‖L.ω₁‖⁻¹ ^ 3

def IsNormNeZeroPred4 : Prop :=
  ∀ L : PeriodPair, CombinatoricsGraphNs10 L → ∀ z : ℂ, z ≠ 0 → (∀ w ∈ L.lattice, ‖z‖ ≤ ‖z - w‖) →
    (∀ w ∈ L.lattice, ‖w‖ ≤ 2 * ‖w - z‖) ∧ ‖z / L.ω₁‖ ≤ ‖L.ω₂ / L.ω₁‖ ∧
      ‖PeriodPair.weierstrassP L z - 1 / z ^ 2‖ ≤
        252 * max ‖z / L.ω₁‖ (‖z / L.ω₁‖ ^ 2) * ‖L.ω₁‖⁻¹ ^ 2

def IsNormLePred6 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l), ‖Λ.L1.ω₁‖⁻¹ ^ 2 ≤ 21 * max 1 ‖l‖ ∧ ‖Λ.L1.ω₁‖ ≤ Λ.N * ‖Λ.L2.ω₁‖

def IsExpNormLePred4 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), MatrixLinearNs104 Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100) ∧ ‖Λ.L2.ω₁‖⁻¹ ≤ Real.exp (ℓ / 100)

def IsNormLePred16 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), MatrixLinearNs104 Λ ℓ K1 ι l1 r →
      ‖Λ.L1.ω₂ / Λ.L1.ω₁‖ ≤ ℓ ∧ ‖Λ.L2.ω₂ / Λ.L2.ω₁‖ ≤ ℓ

def IsAbsLePred66 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), MatrixLinearNs104 Λ ℓ K1 ι l1 r →
      ∀ i j : Fin 2, |(Λ.M i j : ℝ)| ≤ 2 * Λ.N * ℓ

section Defs

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

def abelianHeightsDef_232 : Fin 4 → ℂ :=
  ![Λ.L1.ω₂ / Λ.L1.ω₁, Λ.L1.ω₁ / Λ.L1.ω₂, Λ.L2.ω₂ / Λ.L2.ω₁, Λ.L2.ω₁ / Λ.L2.ω₂]

def MatrixLinearNs650 (ℓ : ℕ) (i : Fin 4) : ℕ := ⌊(abelianHeightsDef_498 ℓ + 2) / |(abelianHeightsDef_232 Λ i).im|⌋₊

def prodDef_48 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  ∏ k ∈ Finset.Icc (-(MatrixLinearNs650 Λ ℓ i : ℤ)) (MatrixLinearNs650 Λ ℓ i),
    Complex.sin ((Real.pi : ℂ) * (ζ - (k : ℂ) * abelianHeightsDef_232 Λ i))

open Classical in
def CombinatoricsGraphNs800 (ℓ : ℕ) (i : Fin 4) (ζ : ℂ) : ℂ :=
  if Λ.abelianHeightsDef_634 i * ζ ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice then deriv (prodDef_48 Λ ℓ i) ζ ^ 2 / Λ.abelianHeightsDef_634 i ^ 2
  else prodDef_48 Λ ℓ i ζ ^ 2 * Λ.abelianHeightsDef_14 i (Λ.abelianHeightsDef_634 i * ζ)

def IsConvexMeasureLePred (ℓ : ℕ) : ℝ := ‖Λ.L2.ω₁‖ / (2 * Λ.N * ℓ)

def ev (ℓ : ℕ) : Fin 4 → ℂ := fun k => (IsConvexMeasureLePred Λ ℓ : ℂ) * Λ.complexAnalyticDef_38 k

def hasDerivDef_8 (ℓ : ℕ) (i : Fin 4) (t s : ℂ) : ℂ := 1 / 2 + t + s * ev Λ ℓ i / Λ.abelianHeightsDef_634 i

def mvpolyPolySuppDef_78 (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ) : ℂ :=
  ∑ m ∈ F.support, ((F.coeff m : ℤ) : ℂ) *
    ∏ i, prodDef_48 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s) ^ (2 * (abelianHeightsDef_396 ℓ - m i)) * CombinatoricsGraphNs800 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s) ^ (m i)

def artinGaloisDef_1432 (F : MvPolynomial (Fin 4) ℤ) (a k : ℕ) : ℂ :=
  MvPolynomial.aeval Λ.tensorLiouvilleDef_20 ((⇑(Λ.val_iff_lem_160 (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38)))^[k]
    (mvpolyPolyDef_1246 (MvPolynomial.map (Int.castRingHom ℂ) F)))

end Defs

def IsAbsLePred80 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), MatrixLinearNs104 Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      1 / (2 * (ℓ : ℝ)) ≤ |(abelianHeightsDef_232 Λ i).im| ∧ (2 * MatrixLinearNs650 Λ ℓ i + 1 : ℝ) ≤ 5 * ℓ * abelianHeightsDef_498 ℓ

def IsAbelianHeightsEqPred240 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (i : Fin 4) (ζ : ℂ),
    prodDef_48 Λ ℓ i (ζ + 1) ^ 2 = prodDef_48 Λ ℓ i ζ ^ 2 ∧ CombinatoricsGraphNs800 Λ ℓ i (ζ + 1) = CombinatoricsGraphNs800 Λ ℓ i ζ

def IsDiffOnDiffExpLePred2 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), MatrixLinearNs104 Λ ℓ K1 ι l1 r → ∀ i : Fin 4,
      DifferentiableOn ℂ (CombinatoricsGraphNs800 Λ ℓ i) {ζ : ℂ | |ζ.im| ≤ abelianHeightsDef_498 ℓ + 1} ∧
      ∀ ζ : ℂ, |ζ.im| ≤ abelianHeightsDef_498 ℓ + 1 →
        ‖prodDef_48 Λ ℓ i ζ‖ ^ 2 ≤ Real.exp (71 * ℓ * abelianHeightsDef_498 ℓ ^ 2) ∧
          ‖CombinatoricsGraphNs800 Λ ℓ i ζ‖ ≤ Real.exp (71 * ℓ * abelianHeightsDef_498 ℓ ^ 2)

def IsNormLePred32 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), MatrixLinearNs104 Λ ℓ K1 ι l1 r → ∀ (i : Fin 4) (ζ : ℂ), ‖ζ - 1 / 2‖ ≤ 1 / (4 * (ℓ : ℝ)) →
      (4 * (ℓ : ℝ)) ^ (-(5 * (ℓ : ℝ) * abelianHeightsDef_498 ℓ)) ≤ ‖prodDef_48 Λ ℓ i ζ‖

def IsMvpolyPolyDegLtPred : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (F : MvPolynomial (Fin 4) ℤ) (t s : ℂ),
    (∀ i, F.degreeOf i < abelianHeightsDef_396 ℓ) →
    (∀ i, Λ.abelianHeightsDef_634 i * hasDerivDef_8 Λ ℓ i t s ∉ (Λ.core_arithmetic_eq_lem_17920 i).lattice) →
      mvpolyPolySuppDef_78 Λ ℓ F t s = (∏ i, prodDef_48 Λ ℓ i (hasDerivDef_8 Λ ℓ i t s) ^ (2 * abelianHeightsDef_396 ℓ)) *
        MvPolynomial.aeval (Λ.IsSuppAbsLePred fun i => Λ.abelianHeightsDef_634 i * hasDerivDef_8 Λ ℓ i t s)
          (mvpolyPolyDef_1246 (MvPolynomial.map (Int.castRingHom ℂ) F))

def IsMvpolyPolyDiffOnLePred : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), MatrixLinearNs104 Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < abelianHeightsDef_396 ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ CoreArithmeticNs1994 ℓ) →
        (∀ s : ℂ, ‖s‖ ≤ 1 →
          DifferentiableOn ℂ (fun t => mvpolyPolySuppDef_78 Λ ℓ F t s) {t : ℂ | |t.im| ≤ abelianHeightsDef_498 ℓ}) ∧
        (∀ t : ℂ, |t.im| ≤ abelianHeightsDef_498 ℓ →
          DifferentiableOn ℂ (fun s => mvpolyPolySuppDef_78 Λ ℓ F t s) (Metric.closedBall (0 : ℂ) 1)) ∧
        (∀ t s : ℂ, mvpolyPolySuppDef_78 Λ ℓ F (t + 1) s = mvpolyPolySuppDef_78 Λ ℓ F t s) ∧
        ∀ t s : ℂ, |t.im| ≤ abelianHeightsDef_498 ℓ → ‖s‖ ≤ 1 → ‖mvpolyPolySuppDef_78 Λ ℓ F t s‖ ≤ MatrixLinearNs328 ℓ

def IsAbelianHeightsExistsPred114 : Prop :=
  ∀ ℓ : ℕ, 46000 ≤ ℓ → ∃ n1 : ℕ, Odd n1 ∧ 2 * rho ℓ * CoreArithmeticNs1994 ℓ / abelianHeightsDef_498 ℓ ≤ n1 ∧
    (n1 : ℝ) ≤ 3 * rho ℓ * CoreArithmeticNs1994 ℓ / abelianHeightsDef_498 ℓ

def IsAbelianHeightsLePred66 : Prop :=
  ∀ ℓ n1 : ℕ, 46000 ≤ ℓ → (n1 : ℝ) ≤ 3 * rho ℓ * CoreArithmeticNs1994 ℓ / abelianHeightsDef_498 ℓ →
    (4 * MatrixLinearNs328 ℓ / expDef_4 ℓ) ^ (4 * CoreArithmeticNs1994 ℓ * n1) < (2 : ℝ) ^ (CoreArithmeticNs1994 ℓ * abelianHeightsDef_396 ℓ ^ 4)

def MatrixLinearNs224 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), MatrixLinearNs104 Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * rho ℓ * CoreArithmeticNs1994 ℓ / abelianHeightsDef_498 ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * rho ℓ * CoreArithmeticNs1994 ℓ / abelianHeightsDef_498 ℓ →
        ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < abelianHeightsDef_396 ℓ) ∧
          (∀ m, |F.coeff m| ≤ 2 ^ CoreArithmeticNs1994 ℓ) ∧
          ∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * CoreArithmeticNs1994 ℓ →
            ‖mvpolyPolySuppDef_78 Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((core_arithmetic_le_lem_14 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * CoreArithmeticNs1994 ℓ : ℕ) : ℂ)))‖ ≤ expDef_4 ℓ

def IsMvpolyPolyCoeffLePred8 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), MatrixLinearNs104 Λ ℓ K1 ι l1 r → ∀ n1 : ℕ, Odd n1 →
      2 * rho ℓ * CoreArithmeticNs1994 ℓ / abelianHeightsDef_498 ℓ ≤ n1 → (n1 : ℝ) ≤ 3 * rho ℓ * CoreArithmeticNs1994 ℓ / abelianHeightsDef_498 ℓ →
        ∀ F : MvPolynomial (Fin 4) ℤ, (∀ i, F.degreeOf i < abelianHeightsDef_396 ℓ) →
          (∀ m, |F.coeff m| ≤ 2 ^ CoreArithmeticNs1994 ℓ) →
          (∀ j : ℕ, j < n1 → ∀ k : ℕ, k < 2 * CoreArithmeticNs1994 ℓ →
            ‖mvpolyPolySuppDef_78 Λ ℓ F ((j : ℂ) / (n1 : ℂ))
              ((core_arithmetic_le_lem_14 ℓ : ℂ) * Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) /
                ((2 * CoreArithmeticNs1994 ℓ : ℕ) : ℂ)))‖ ≤ expDef_4 ℓ) →
            ∀ t s : ℂ, ‖t‖ ≤ core_arithmetic_le_lem_14 ℓ → ‖s‖ ≤ core_arithmetic_le_lem_14 ℓ →
              ‖mvpolyPolySuppDef_78 Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * rho ℓ * CoreArithmeticNs1994 ℓ))

def IsMvpolyPolyExpLePred4 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), MatrixLinearNs104 Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < abelianHeightsDef_396 ℓ) →
      (∀ t s : ℂ, ‖t‖ ≤ core_arithmetic_le_lem_14 ℓ → ‖s‖ ≤ core_arithmetic_le_lem_14 ℓ →
        ‖mvpolyPolySuppDef_78 Λ ℓ F t s‖ ≤ Real.exp (-(14 / 10 * rho ℓ * CoreArithmeticNs1994 ℓ))) →
        ∀ a : ℕ, a ≤ CoreArithmeticNs1994 ℓ → ∀ k : ℕ, k < CoreArithmeticNs1994 ℓ → ‖artinGaloisDef_1432 Λ F a k‖ ≤ Real.exp (-(rho ℓ * CoreArithmeticNs1994 ℓ / 4))

def IsMvpolyPolyExpEqZeroPred2 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), MatrixLinearNs104 Λ ℓ K1 ι l1 r → ∀ F : MvPolynomial (Fin 4) ℤ,
      (∀ i, F.degreeOf i < abelianHeightsDef_396 ℓ) → (∀ m, |F.coeff m| ≤ 2 ^ CoreArithmeticNs1994 ℓ) →
        ∀ a : ℕ, a ≤ CoreArithmeticNs1994 ℓ → ∀ k : ℕ, k < CoreArithmeticNs1994 ℓ →
          ‖artinGaloisDef_1432 Λ F a k‖ ≤ Real.exp (-(rho ℓ * CoreArithmeticNs1994 ℓ / 4)) → artinGaloisDef_1432 Λ F a k = 0

def IsMvpolyPolyEqZeroPred40 : Prop :=
  ∀ (l : ℂ) (Λ : AbelianHeightsNs22 l) (T : ℕ) (P : MatrixLinearNs2040),
    (∀ a : ℕ, a ≤ T → ∀ k : ℕ, k < T →
      MvPolynomial.aeval Λ.tensorLiouvilleDef_20 ((⇑(Λ.val_iff_lem_160 (Λ.abelianHeightsDef_260 + (a : ℂ) • Λ.complexAnalyticDef_38)))^[k] P) = 0) →
      ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.tensorLiouvilleDef_20 (Λ.abelianHeightsDef_568 κ P) = 0

theorem abelian_heights_eq_lem_1238 (h_le_hyp_4648 : IsAbelianHeightsExistsPred114) (h4 : MatrixLinearNs224) (h_step_hyp_2706 : IsMvpolyPolyCoeffLePred8) (h_step_hyp_40356 : IsMvpolyPolyExpLePred4) (h_step_hyp_23150 : IsMvpolyPolyExpEqZeroPred2) (h_step_hyp_24122 : IsMvpolyPolyEqZeroPred40) : IsMvpolyPolyLogHeightExistsPred6 := by
  intro l Λ ℓ K1 _ _ ι l1 r hl hg hh hd prop_fld_20
  have H : MatrixLinearNs104 Λ ℓ K1 ι l1 r := ⟨hl, hg, hh, hd, prop_fld_20⟩
  obtain ⟨n1, hodd, hlo, hhi⟩ := h_le_hyp_4648 ℓ prop_fld_20
  obtain ⟨F, hF0, IsPolyCoeffNatDegLePred6, h_step_hyp_40776, h_step_hyp_31558⟩ := h4 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi
  refine ⟨F, hF0, IsPolyCoeffNatDegLePred6, ?_⟩
  have h_step_hyp_47216 := h_step_hyp_2706 l Λ ℓ K1 ι l1 r H n1 hodd hlo hhi F IsPolyCoeffNatDegLePred6 h_step_hyp_40776 h_step_hyp_31558
  have hγ := h_step_hyp_40356 l Λ ℓ K1 ι l1 r H F IsPolyCoeffNatDegLePred6 h_step_hyp_47216
  exact h_step_hyp_24122 l Λ (CoreArithmeticNs1994 ℓ) _ fun a ha k hk => h_step_hyp_23150 l Λ ℓ K1 ι l1 r H F IsPolyCoeffNatDegLePred6 h_step_hyp_40776 a ha k hk (hγ a ha k hk)

end

end AbelianHeightsNs446.MatrixLinearNs1640.A
