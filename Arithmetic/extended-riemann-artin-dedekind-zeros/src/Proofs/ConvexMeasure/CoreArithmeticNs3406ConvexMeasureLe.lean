module
public import Proofs.CoreArithmetic.CoreArithmeticNs3406CoreArithmeticIff
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Proofs.CoreArithmetic.CoreArithmeticNs908CoreArithmeticEqPart7

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.CoreArithmeticNs3406

theorem convex_measure_le_lem_2340 (γ e : ℝ) (N i : ℕ) : 0 ≤ card_exists_lem_2 γ e N i :=
  CoreArithmeticNs908.convex_measure_le_lem_2340 γ e N i

theorem convex_measure_le_lem_1464 {γ e : ℝ} (he : 0 ≤ e) (N : ℕ) : Antitone (card_exists_lem_2 γ e N) :=
  CoreArithmeticNs908.convex_measure_le_lem_1464 he N

theorem convex_measure_le_lem_3744 {γ e : ℝ} (he : 0 ≤ e) (N i : ℕ) : card_exists_lem_2 γ e N i ≤ card_exists_lem_2 γ e N (i + 1) + max γ 0 :=
  CoreArithmeticNs908.convex_measure_le_lem_3744 he N i

theorem convex_measure_le_lem_4164 {γ e : ℝ} (hγ : γ ≤ 1) (he : 0 ≤ e) (N i : ℕ) : card_exists_lem_2 γ e N i ≤ N / 4 :=
  CoreArithmeticNs908.convex_measure_le_lem_4164 hγ he N i

theorem measurable_eq_zero_lem_4 {γ e : ℝ} (hγ : γ ≤ 0) (he : 0 ≤ e) (N : ℕ) : card_exists_lem_2 γ e N = 0 :=
  CoreArithmeticNs908.measurable_eq_zero_lem_4 hγ he N

theorem measurable_eq_lem_224 {γ : ℝ → ℝ} (hγ : Measurable γ) (e : ℝ) (N i : ℕ) :
    Measurable fun μ => card_exists_lem_2 (γ μ) e N i :=
  CoreArithmeticNs908.measurable_eq_lem_224 hγ e N i

theorem convex_measure_le_lem_1630 {γ e : ℝ} (hγ : 0 ≤ γ) (he : 0 ≤ e) (N i : ℕ) :
    γ * card_exists_lem_2 1 0 N i - e * N ≤ card_exists_lem_2 γ e N i ∧ card_exists_lem_2 γ e N i ≤ γ * card_exists_lem_2 1 0 N i :=
  CoreArithmeticNs908.convex_measure_le_lem_1630 hγ he N i

theorem core_arithmetic_le_lem_1528 (j : ℕ) {i : ℕ} (hi : i < j) :
    1 / 2 ≤ card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) i - card_exists_lem_2 1 0 ((4 * j + 2) ^ 3) (i + 1) :=
  CoreArithmeticNs908.core_arithmetic_le_lem_1528 j hi

theorem abs_le_lem_402 {γ γ' e : ℝ} (he : 0 ≤ e) (N i : ℕ) :
    |card_exists_lem_2 γ e N i - card_exists_lem_2 γ' e N i| ≤ N / 4 * |max γ 0 - max γ' 0| :=
  CoreArithmeticNs908.abs_le_lem_402 he N i

end AnalyticZeroFree.CoreArithmeticNs3406
