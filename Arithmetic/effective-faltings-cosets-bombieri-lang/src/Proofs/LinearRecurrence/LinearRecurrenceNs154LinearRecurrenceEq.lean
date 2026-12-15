module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceExists
public import Proofs.LinearRecurrence.PolynomialRingsNs910CoprimeSeparableCoeff
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154PrimeCoprimeAbs
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154PrimeCardAbs
public import Proofs.CoreArithmetic.LinearRecurrenceNs154SumLe60
public import Proofs.CoreArithmetic.LinearRecurrenceNs154MvpolyPolyEq
public import Proofs.CoreArithmetic.LinearRecurrenceNs154CoreArithmeticLt
public import Proofs.CoreArithmetic.LinearRecurrenceNs154PrimeCoeffNat
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceLePart2
public import Proofs.CoreArithmetic.LinearRecurrenceNs154SuppCoeffLe
public import Proofs.CoreArithmetic.LinearRecurrenceNs154CoreArithmeticNe
public import Proofs.AbelianHeights.LinearRecurrenceNs154PrimeSpectrumFin
public import Proofs.PolynomialRings.LinearRecurrenceNs154PolynomialRings1234
public import Proofs.PolynomialRings.LinearRecurrenceNs154PolynomialRingsNe
public import Proofs.PolynomialRings.LinearRecurrenceNs154MvpolyPolyNatPart3
public import Proofs.PolynomialRings.LinearRecurrenceNs154MvpolyPolyNatPart4
public import Proofs.AbelianHeights.LinearRecurrenceNs154AbelianHeightsEq
public import Proofs.CoreArithmetic.LinearRecurrenceNs154CoreArithmeticEq
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CombinatoricsGraphExists
public import Proofs.PolynomialRings.LinearRecurrenceNs154PolynomialRings1234Part2
public import Proofs.PolynomialRings.LinearRecurrenceNs154MvpolyPolyMatrix
public import Proofs.PolynomialRings.LinearRecurrenceNs154MvpolyPolyNat
public import Proofs.PolynomialRings.LinearRecurrenceNs154MvpolyPolyNatPart2
public import Proofs.CoreArithmetic.LinearRecurrenceNs154CoreArithmeticDvd
public import Proofs.CoreArithmetic.LinearRecurrenceNs154AbsProd4
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154SumMem536
public import Proofs.CoreArithmetic.LinearRecurrenceNs154CoreArithmeticLe
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CombinatoricsGraphLePart2
public import Proofs.CoreArithmetic.LinearRecurrenceNs154CoreArithmeticLePart2
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CombinatoricsGraphDvd
public import Proofs.CoreArithmetic.LinearRecurrenceNs154SuppTotDeg
public import Proofs.CoreArithmetic.LinearRecurrenceNs154SumLe1274
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CardLe924
public import Proofs.ZetaLSeries.LinearRecurrenceNs154PrimeLePred40
public import Proofs.ZetaLSeries.LinearRecurrenceNs154LogLe1214
public import Proofs.ZetaLSeries.LinearRecurrenceNs154SumZmodMem
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CoprimeLe4
public import Proofs.CoreArithmetic.LinearRecurrenceNs154AbsLe2000
public import Proofs.CoreArithmetic.LinearRecurrenceNs154ExpLe430
public import Proofs.CoreArithmetic.LinearRecurrenceNs154CoreArithmeticLePart3
public import Proofs.CoreArithmetic.LinearRecurrenceNs154CoreArithmeticEqPart2
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CombinatoricsGraphDvdPart2
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CombinatoricsGraphIff
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CombinatoricsGraphLe
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154ZmodNeZero
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CoprimeCardAbs
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CoeffAbsLe
public import Proofs.CoreArithmetic.LinearRecurrenceNs154NatDegNe
public import Proofs.CoreArithmetic.LinearRecurrenceNs154PolyEq308
public import Proofs.LinearRecurrence.LinearRecurrenceNs154Separable18
public import Proofs.LinearRecurrence.LinearRecurrenceNs154LinearRecurrenceLe
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CombinatoricsGraphSubset
public import Proofs.CoreArithmetic.LinearRecurrenceNs154CoreArithmeticIff
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154MvpolyPolySupp
public import Proofs.AbelianHeights.LinearRecurrenceNs154NatDegEq
public import Proofs.AbelianHeights.LinearRecurrenceNs154AbelianHeightsIff
public import Proofs.CombinatoricsGraph.LinearRecurrenceNs154CardAbsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial NumberField

theorem linear_recurrence_eq_lem_184 : IsSeparableNatDegAbsExistsPred2 :=
  linear_recurrence_prop_lem_74 (combinatorics_graph_eq_lem_5572 core_arithmetic_ne_zero_lem_202 card_eq_lem_152) (combinatorics_graph_eq_lem_6078 core_arithmetic_ne_zero_lem_24)
    (abs_sum_le_lem_154 combinatorics_graph_eq_lem_2204) combinatorics_graph_eq_lem_2204 (combinatorics_graph_prop_lem_326 card_eq_lem_320 core_arithmetic_eq_lem_2550 combinatorics_graph_eq_lem_5956 combinatorics_graph_lt_lem_744)
    combinatorics_graph_eq_lem_5394 (core_arithmetic_eq_lem_6760 abs_lt_lem_304) abs_lt_lem_304

theorem linear_recurrence_eq_lem_12 : IsSeparableNatDegAbsExistsPred4 :=
  combinatorics_graph_prop_lem_1206 combinatorics_graph_eq_lem_6344 nat_deg_eq_zero_lem_8 poly_eq_lem_308 core_arithmetic_eq_lem_11180 prod_eq_lem_400

theorem linear_recurrence_le_lem_14 : IsPrimeSeparableNatDegExistsPred :=
  zeta_lseries_prop_lem_2 (core_arithmetic_eq_lem_12382 combinatorics_graph_eq_lem_5114 (combinatorics_graph_prop_lem_326 card_eq_lem_320 core_arithmetic_eq_lem_2550 combinatorics_graph_eq_lem_5956
    combinatorics_graph_lt_lem_744)) abs_sum_le_lem_150 (combinatorics_graph_eq_lem_4554 (combinatorics_graph_prop_lem_326 card_eq_lem_320 core_arithmetic_eq_lem_2550 combinatorics_graph_eq_lem_5956
    combinatorics_graph_lt_lem_744)) zeta_lseries_eq_lem_90 sum_eq_lem_910

theorem linear_recurrence_prop_lem_22 {n : ℕ} {δ A : ℝ} (hn : 1 ≤ n) (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (n + 1) δ A) :
    IsLogCoprimeSeparableNeZeroPred n δ A :=
  linear_recurrence_prop_lem_6 mvpoly_poly_nat_deg_lt_lem polynomial_rings_eq_lem_4896 polynomial_rings_le_lem_694 mvpoly_poly_matrix_eq_lem_56 prime_spectrum_finrank_eq_lem abelian_heights_eq_lem_584 core_arithmetic_eq_zero_lem_702 hn hF

theorem nat_deg_abs_le_of_separable_lem_2 {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    {k : ℕ} (hk : 2 ≤ k) {A : ℝ} (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ C : ℝ, ∀ X : ℕ, |(cardAbsDef_2 f k X : ℝ) - sumDef_456 f k * X| ≤ C * (X : ℝ) ^ (1 - absDef_56 f.natDegree A / 2) :=
  nat_deg_abs_le_of_separable_lem mvpoly_poly_nat_deg_lt_lem polynomial_rings_eq_lem_4896 polynomial_rings_le_lem_694 mvpoly_poly_matrix_eq_lem_56 prime_spectrum_finrank_eq_lem abelian_heights_eq_lem_584 core_arithmetic_eq_zero_lem_702
    linear_recurrence_eq_lem_900 linear_recurrence_eq_lem_12 combinatorics_graph_eq_lem_4730 linear_recurrence_eq_lem_184 hsep hr hk hF

theorem prime_abs_prop_of_separable_nat_deg_lem {f : ℤ[X]} (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree)
    (hl : IsPrimeExistsPred162 f) {A : ℝ} (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (3 * f.natDegree + 1) (1 / 4) A) :
    {p : ℕ | p.Prime ∧ Squarefree (f.eval (p : ℤ))}.Infinite :=
  prime_abs_prop_of_separable_nat_deg_lem_4 mvpoly_poly_nat_deg_lt_lem polynomial_rings_eq_lem_4896 polynomial_rings_le_lem_694 mvpoly_poly_matrix_eq_lem_56 prime_spectrum_finrank_eq_lem abelian_heights_eq_lem_584
    core_arithmetic_eq_zero_lem_702 linear_recurrence_eq_lem_900 linear_recurrence_eq_lem_12 combinatorics_graph_eq_lem_4730 linear_recurrence_le_lem_14 hsep hr hl hF

theorem tendsto_log_lt_of_separable_nat_deg_lem (h_step_hyp_52874 : IsTendstoLogPrimeLePred) {f : ℤ[X]}
    (hsep : (f.map (Int.castRingHom ℚ)).Separable) (hr : 1 ≤ f.natDegree) {A : ℝ}
    (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (3 * f.natDegree + 1) (1 / 4) A) :
    ∃ c : ℝ, (IsPrimeExistsPred162 f → 0 < c) ∧ Filter.Tendsto (cardDef_32 f) Filter.atTop (nhds c) ∧
      Filter.Tendsto (fun X : ℕ => (primeCardAbsDef f X : ℝ) * Real.log X / X) Filter.atTop (nhds c) :=
  tendsto_lt_of_separable_nat_deg_lem mvpoly_poly_nat_deg_lt_lem polynomial_rings_eq_lem_4896 polynomial_rings_le_lem_694 mvpoly_poly_matrix_eq_lem_56 prime_spectrum_finrank_eq_lem abelian_heights_eq_lem_584
    core_arithmetic_eq_zero_lem_702 linear_recurrence_eq_lem_900 linear_recurrence_eq_lem_12 combinatorics_graph_eq_lem_4730
    (combinatorics_graph_prop_lem_104 abs_eq_lem_906 combinatorics_graph_eq_lem_578 (core_arithmetic_eq_lem_12382 combinatorics_graph_eq_lem_5114
      (combinatorics_graph_prop_lem_326 card_eq_lem_320 core_arithmetic_eq_lem_2550 combinatorics_graph_eq_lem_5956 combinatorics_graph_lt_lem_744)))
    (combinatorics_graph_eq_lem_4554 (combinatorics_graph_prop_lem_326 card_eq_lem_320 core_arithmetic_eq_lem_2550 combinatorics_graph_eq_lem_5956 combinatorics_graph_lt_lem_744)) h_step_hyp_52874 hsep hr hF

theorem linear_recurrence_prop_lem_32 {d n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 d (n + 1) δ A) : FinrankSeparableCoeffStruct d n δ A :=
  linear_recurrence_prop_lem_58 mvpoly_poly_nat_deg_lt_lem_8 polynomial_rings_eq_lem_1912 polynomial_rings_le_lem_1156 polynomial_rings_ne_zero_lem_288 prime_spectrum_eq_lem_16 abelian_heights_eq_lem_908
    hn hδ hA hF

theorem exp_abs_le_of_log_coprime_lem {n : ℕ} {δ A : ℝ} (hn : 2 ≤ n) (hδ : δ ≤ 1) (hA : 0 ≤ A)
    (hF : Arithmetic2.WittSubspaceNs82.MvpolyPolyFinrankStruct38 1 (n + 1) δ A) {g : ℤ[X]} (hg : g.natDegree = n)
    (hsep : (g.map (Int.castRingHom ℚ)).Separable) {B : ℝ} (hB : ∀ i, Real.log (max 1 |(g.coeff i : ℝ)|) ≤ B)
    {a b : ℤ} (hab : IsCoprime a b) (coeff_ne_zero_of_val_lem : b * Corollaries.coeffNatDegSumDef_18 g a b ≠ 0) :
    Real.exp (-(((n : ℝ) - 1 - δ) * A * (1 + B))) * max |(a : ℝ)| |(b : ℝ)| ^ ((n : ℝ) - 1 - δ) ≤
      (AbcStatement.naturalRadical (b * Corollaries.coeffNatDegSumDef_18 g a b).natAbs : ℝ) :=
  core_arithmetic_ne_zero_lem_656 n δ A hn hδ hA (linear_recurrence_prop_lem_22 (by omega) hF) g hg hsep B hB a b hab coeff_ne_zero_of_val_lem

theorem linear_recurrence_eq_lem_310 (h : IsLinearRecurrenceExistsPred26) : IsLinearRecurrenceExistsPred32 :=
  linear_recurrence_prop_lem_136 mvpoly_poly_nat_deg_lt_lem polynomial_rings_eq_lem_4896 polynomial_rings_le_lem_694 mvpoly_poly_matrix_eq_lem_56 prime_spectrum_finrank_eq_lem abelian_heights_eq_lem_584
    core_arithmetic_eq_zero_lem_702 h

theorem core_arithmetic_eq_lem_23314 (h : IsLinearRecurrenceExistsPred26) : Corollaries.PolynomialRingsNs910.IsCoprimeSeparableCoeffExistsPred4 := abs_ne_zero_lem_188 (linear_recurrence_eq_lem_310 h)

theorem abelian_heights_eq_lem_2666 (h : IsLinearRecurrenceExistsPred26) : Corollaries.IsCoprimeSeparableNatDegExistsPred :=
  nat_deg_ne_zero_lem_12 core_arithmetic_ne_zero_lem_656 (linear_recurrence_eq_lem_310 h)

theorem linear_recurrence_eq_lem_812 (h : IsLinearRecurrenceExistsPred26) : Corollaries.PolynomialRingsNs910.IsPrimeSeparableAbsEqPred :=
  prime_coprime_separable_exists_lem mvpoly_poly_nat_deg_lt_lem polynomial_rings_eq_lem_4896 polynomial_rings_le_lem_694 mvpoly_poly_matrix_eq_lem_56 prime_spectrum_finrank_eq_lem abelian_heights_eq_lem_584
    core_arithmetic_eq_zero_lem_702 linear_recurrence_eq_lem_900 linear_recurrence_eq_lem_12 combinatorics_graph_eq_lem_4730 linear_recurrence_le_lem_14 coeff_eq_lem_602 core_arithmetic_eq_lem_24494 h

theorem linear_recurrence_eq_lem_800 (h : IsLinearRecurrenceExistsPred26) : Corollaries.PolynomialRingsNs910.IsSeparableAbsExistsPred2 := by
  intro f hsep
  obtain ⟨η, hη, C, hC⟩ := card_abs_le_of_separable_lem mvpoly_poly_nat_deg_lt_lem polynomial_rings_eq_lem_4896 polynomial_rings_le_lem_694 mvpoly_poly_matrix_eq_lem_56
    prime_spectrum_finrank_eq_lem abelian_heights_eq_lem_584 core_arithmetic_eq_zero_lem_702 linear_recurrence_eq_lem_900 linear_recurrence_eq_lem_12 combinatorics_graph_eq_lem_4730 linear_recurrence_eq_lem_184
    (sum_eq_lem_1154 card_eq_lem_320 (combinatorics_graph_prop_lem_326 card_eq_lem_320 core_arithmetic_eq_lem_2550 combinatorics_graph_eq_lem_5956 combinatorics_graph_lt_lem_744) combinatorics_graph_eq_lem_5394)
    core_arithmetic_iff_lem_142 (coeff_eq_lem_220 core_arithmetic_ne_zero_lem_202) h f hsep
  refine ⟨η, hη, C, fun X hX => ?_⟩
  convert hC X hX using 4
  unfold Corollaries.PolynomialRingsNs910.cardDef_116
  congr 1

end Arithmetic2.LinearRecurrenceNs154
