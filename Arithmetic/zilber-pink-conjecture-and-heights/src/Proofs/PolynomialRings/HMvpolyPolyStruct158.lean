import Proofs.PolynomialRings.HComplexAnalytic58

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs1568.H
open MvPolynomial W V K
open LinearRecurrenceNs124 (MvpolyPolyStruct30)
open MatrixLinearNs2372.F (AlgebraicNumbers)

structure MvpolyPolyStruct158 (D : PolynomialRingsNs280) {r : ℕ} (w : ℕ) (z : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (G : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (Q : ℕ) (B : ℝ) (A : Fin (deriv_eq_zero_lem D + 1) → Fin r → ℂ)
    (q : Fin (deriv_eq_zero_lem D) → MvPolynomial (Fin (deriv_eq_zero_lem D)) MvpolyPolyStruct30) (d : ℂ) : Prop where
  d0 : d ≠ 0 ∧ CombinatoricsGraphNs186 B d ∧ (Q : ℝ) ≤ B
  lin : IsNcardAbsEqZeroPred z A ∧ (∀ j i, A j i ∈ AlgebraicNumbers) ∧ ∀ j, CombinatoricsGraphNs12 D.X B 1 (coreArithmeticDef_2880 z A · j) z
  abs_lt_lem_58 : CombinatoricsGraphNs12 D.X B (w * (deriv_eq_zero_lem D + 1) + 1) (fun y => d * G y) (coreArithmeticDef_2880 z A)
  det_eq_lem_342 : ∀ j, (q j).totalDegree ≤ Q ∧ ∀ i, j < i → (q j).degreeOf i = 0
  matrixLinearDef_900 : ∀ y, MatrixLinearNs838 D.X (fun x (o : Option _) => o.elim (G x) (z x)) y → G y ≠ 0 ∧ coreArithmeticDef_2880 z A y 0 ≠ 0 ∧ (∀ j, complexAnalyticDef_58 (artinGaloisDef_1592 (coreArithmeticDef_2880 z A y)) (q j) ≠ 0) ∧
    ∀ i, ArtinGaloisNs2632 Q (artinGaloisDef_1592 (coreArithmeticDef_2880 z A y)) (z y i / coreArithmeticDef_2880 z A y 0) ∧ MatrixLinearNs1324 q (artinGaloisDef_1592 (coreArithmeticDef_2880 z A y)) B w (d * (z y i * coreArithmeticDef_2880 z A y 0 ^ (w * (deriv_eq_zero_lem D + 1)) / G y))
def IsCardTotDegValExistsPred : Prop := IsPolynomialRingsEqPred1054 fun c D _ M w z Δ => ∀ β lam (B : ℝ), 0 ≤ B → MatrixLinearNs596 D M w z β lam ((Δ + 2) ^ c) B →
  ∃ Q A q d, MvpolyPolyStruct158 D w z (fun y => lam * deriv_dvd_lem D β (coreArithmeticDef_2880 z A) y ^ w) Q ((Δ + B + 2) ^ c) A q d
structure SchemesCurvesNs116 (D D' : PolynomialRingsNs280) (β : Fin (deriv_eq_zero_lem D) → IsPolynomialRingsEqPred490 D.n ℂ) (β' : Fin (deriv_eq_zero_lem D') → IsPolynomialRingsEqPred490 D'.n ℂ) (π : IsPolynomialRingsEqPred490 D'.n ℝ → IsPolynomialRingsEqPred490 D.n ℝ) (J : IsPolynomialRingsEqPred490 D'.n ℝ → ℂ)
    (L : ℕ) : Prop where
  on : Set.MapsTo π D'.X D.X ∧ Set.SurjOn π D'.X D.X
  artin_galois_prop_lem_1672 : (∀ y ∈ D'.X, J y ≠ 0) ∧ D'.ComplexAnalyticNs154 J ∧ ∀ f, D.ComplexAnalyticNs154 f → D'.ComplexAnalyticNs154 fun x => f (π x)
  wr : ∃ h : deriv_eq_zero_lem D' = deriv_eq_zero_lem D, ∀ s : IsPolynomialRingsEqPred490 D.n ℝ → Fin (deriv_eq_zero_lem D + 1) → ℂ, (∀ j, D.ComplexAnalyticNs154 (s · j)) → ∀ y ∈ D'.X,
    deriv_dvd_lem D' β' (fun x j => s (π x) (j.cast (congrArg (· + 1) h))) y = J y * deriv_dvd_lem D β s (π y)
  polynomial_rings_iff_lem_218 : ∀ M k f, D.ArtinGaloisNs1316 M k f → D'.ArtinGaloisNs1316 (M * L) k fun y => J y ^ k * f (π y)
def IsDetExistsPred32 : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : PolynomialRingsNs280) (r r' M M' w w' : ℕ) (z : _ → Fin r → ℂ) (z' : _ → Fin r' → ℂ) (Δ : ℕ) β β' lam h_step_hyp_60558
  (B : ℝ) (L ν : ℕ), D.n ≤ n → D'.n ≤ n → M ≤ Δ → M' ≤ Δ → 0 ≤ B → 0 < L → 0 < ν →
  CoreArithmeticNs40 D M w z Δ → CoreArithmeticNs40 D' M' w' z' Δ → MatrixLinearNs596 D M w z β lam ((Δ + 2) ^ c) B → MatrixLinearNs596 D' M' w' z' β' h_step_hyp_60558 ((Δ + 2) ^ c) B →
  ∃ d, d ≠ 0 ∧ CombinatoricsGraphNs186 ((Δ + B + Real.log (L * ν) + 2) ^ c) d ∧ ∀ π J, SchemesCurvesNs116 D D' β β' π J L → MatrixLinearNs510 D'.X (fun y => z (π y)) z' ν → ∀ i,
    CombinatoricsGraphNs12 D'.X ((Δ + B + Real.log (L * ν) + 2) ^ c) w (fun y => d * (h_step_hyp_60558 ^ w / lam ^ w' * (J y ^ w * z (π y) i) ^ w')) z'
def IsPolynomialRingsEqPred762 : Prop := IsMvpolyPolyValIffPred2 → MvpolyPolyMatrixStruct36 → IsDetExistsPred32 → IsDetLogAbsExistsPred

end PureShimura.PolynomialRingsNs1568.H
