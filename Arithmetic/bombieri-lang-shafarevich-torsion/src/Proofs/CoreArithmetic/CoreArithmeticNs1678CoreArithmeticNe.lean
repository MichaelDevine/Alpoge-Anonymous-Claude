import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Proofs.ComplexAnalytic.PolynomialRingsNs410AbelianHeightsNs112
import Proofs.CoreArithmetic.CoreArithmeticNs3620CoreArithmeticStep
import Proofs.CombinatoricsGraph.CoreArithmeticNs1678SumProdMatrix
import Proofs.SchemesCurves.SchemesCurvesNs536ComputableEq1182

namespace CoreArithmeticNs3620.CoreArithmeticNs1678

open ArtinGaloisNs790 SchemesCurvesNs286 PolynomialRingsNs410 CoreArithmeticNs1168.K Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
variable {M : AlgClosureLoc10} [NumberField M] {E : ℚ → AlgebraicNumbers} {θ : PolynomialRingsStruct384 n → AlgebraicNumbers} {Φ : CoreArithmeticNs92 M →* AddMonoid.End (PolynomialRingsStruct384 n ⧸ MatrixLinearNs2444 n)}
  {e₀ : AlgebraicNumbers →+* ℂ} {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}

theorem core_arithmetic_ne_zero_lem_758 (m : MatrixLinearNs1644 e₀ Ω c E θ) : c ≠ 0 := by
  obtain ⟨j, hj⟩ := complex_analytic_ne_zero_lem_56 m.sg le_rfl
  obtain ⟨b, -, hb⟩ := hj 0
  rw [zero_add, m.mvpolyPolyDef_720] at hb
  exact left_ne_zero_of_mul hb

theorem sum_prod_prop_of_card_lem_2 (m : MatrixLinearNs1644 e₀ Ω c E θ) (a : Fin 4 → PolynomialRingsStruct384 n) :
    2 ^ Fintype.card n * ∏ i, θ (a i - (2 : ℚ)⁻¹ • ∑ j, a j) =
      ∑ b : MatrixLinearNs1568 n 2, E (IsMatrixSumEqPred2 (polynomialRingsDef_1072 b) (∑ j, a j)) * ∏ i, θ (a i + polynomialRingsDef_1072 b) := by
  have : _ * ∏ i : Fin 4, _ = ∑ b, _ * ∏ i : Fin 4, _ := sum_prod_prop_of_matrix_card_lem_2 m.sg two_ne_zero a
  simp only [m.mvpolyPolyDef_720, ← m.ex, Pi.zero_apply, zero_add, Finset.prod_mul_distrib, Finset.prod_const,
    mul_left_comm _ (c ^ _), ← Finset.mul_sum] at this
  refine e₀.injective ?_
  simpa only [map_mul, map_pow, map_ofNat, map_prod, map_sum, Nat.cast_ofNat] using
    mul_left_cancel₀ (pow_ne_zero _ (core_arithmetic_ne_zero_lem_758 m)) this

end CoreArithmeticNs3620.CoreArithmeticNs1678
