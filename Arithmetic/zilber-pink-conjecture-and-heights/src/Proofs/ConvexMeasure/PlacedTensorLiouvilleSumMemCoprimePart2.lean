module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleLogLe942Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleFieldConvexMeasureNs1754Part2
import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasureEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace PlacedTensorLiouville
namespace CombinatoricsGraphSumsNs
open CoreArithmeticNs3666 MatrixLinearNs110 ConvexMeasureNs2026
variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {k : ℕ} (E : WittSubspaceNs624 A k) {p : ℤ × ℤ}

theorem sum_mem_of_coprime_lem_6 (hp : IsCoprime p.1 p.2) : d.D (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)) =
    ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), -d.deg ((E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)) := by
  have h0 := prime_ne_zero_of_coprime_lem ℚ hp
  rw [← d.convex_measure_eq_zero_lem_158, d.sum_mem_lem_882 (y := E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)) _ (convex_measure_prop_lem_1248 _ E.fin h0) (E.convex_measure_eq_lem_882 h0),
    CoreArithmeticFieldNs48.sum_mem_lem_2178 E.PolynomialRingsNs1248 fun a => d.logSumDef_18 (ConvexMeasureNs.triv A) ((E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)).step a),
    ← Finset.sum_neg_distrib]
  simp only [d.convex_measure_eq_lem_5944]

theorem card_prop_lem_98 (hp : IsCoprime p.1 p.2) {P : Nat.Primes} (E' : PolynomialRingsNs6 E P) :
    dist (A.primeDef_126 P (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p))) (E'.1.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)) ^ 2 ≤
      4 * E.PolynomialRingsNs1248 * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248),
        ConvexMeasureNs2062.convexMeasureDef_34 (A.red P ((E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j)))
          ((E'.1.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)).step (E.PolynomialRingsNs1248 - j)) := by
  set x := A.primeDef_126 P (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p))
  set y := E'.1.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)
  have hx : ConvexMeasureNs1194 x 1 E.PolynomialRingsNs1248 := abs_sum_integral_mem_lem_2 P (convex_measure_iff_lem_166.2 (E.convex_measure_eq_lem_882 (prime_ne_zero_of_coprime_lem ℚ hp)))
  have hy : ConvexMeasureNs1194 y 1 E.PolynomialRingsNs1248 := convex_measure_eq_lem_2842 E E' ▸ convex_measure_iff_lem_166.2 (E'.1.convex_measure_eq_lem_882 (prime_ne_zero_of_coprime_lem _ hp))
  have mean : x.integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem := by
    rw [MatrixLinearNs110.convex_measure_eq_lem_1674, E.sum_eq_lem_2154 (p := primeDef p) (prime_ne_zero_of_coprime_lem ℚ hp),
      E'.1.sum_eq_lem_2154 (prime_ne_zero_of_coprime_lem _ hp)]
    simp only [E'.2.2.1, MatrixLinearNs110.convex_measure_eq_lem_1674]
  have int := sum_integral_mem_lem_2 one_pos (r := E.PolynomialRingsNs1248) (f := fun a => ConvexMeasureNs2062.rel (x.step a) (y.step a))
    (fun a => by rw [hx.1 a, hy.1 a]) (fun a ha => by
      simp [hx.computable_exists_lem_38.low a (by linarith), hy.computable_exists_lem_38.low a (by linarith), ConvexMeasureNs2062.rel])
    (fun a ha => by
      simp [hx.computable_exists_lem_38.high a (by linarith), hy.computable_exists_lem_38.high a (by linarith), ConvexMeasureNs2062.rel])
  have key := (FilteredRingGrading.abs_integral_le_lem_4 hx.computable_exists_lem_38 hy.computable_exists_lem_38).1
  simp only [FilteredRingGrading.abs_integral_eq_lem_4 mean, int, one_mul, mul_one] at key
  rw [CoreArithmeticFieldNs48.sum_mem_lem_2178 E.PolynomialRingsNs1248 fun a => ConvexMeasureNs2062.rel (x.step a) (y.step a), ← mul_assoc,
    show (2 : ℝ) * E.PolynomialRingsNs1248 * 2 = 4 * E.PolynomialRingsNs1248 by ring] at key
  exact key.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ => ConvexMeasureNs2062.tendsto_le_lem_20 _ _) (by positivity))

theorem discr_log_abs_le_lem_54 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (hC : 16 * C₀ + 416 ≤ C) (p : ℤ × ℤ) :
    2 * (2 * E.PolynomialRingsNs1248 * artinGaloisDef_40 d E C₀ p) ≤ d.logSumDef_4 C E p := by
  have hS : 0 ≤ ∑ v, d.D (E.z v) := Finset.sum_nonneg fun v _ => d.convex_measure_eq_zero_lem_348 (E.fin v)
  have hh := log_height_le_lem_88 p
  have hR : 0 ≤ (E.PolynomialRingsNs1248 : ℝ) := Nat.cast_nonneg _
  have hL : 0 ≤ Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) := by exact_mod_cast Real.log_natCast_nonneg _
  have h_lt_hyp_1648 : Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ Real.log (2 * E.H * (E.PolynomialRingsNs1248 + 1)) := by
    rcases (Nat.zero_le (2 * E.H * E.PolynomialRingsNs1248)).eq_or_lt with h | h
    · rw [show (2 * E.H * E.PolynomialRingsNs1248 : ℝ) = 0 by exact_mod_cast h.symm, Real.log_zero]; exact hL
    · exact Real.log_le_log (by exact_mod_cast h) (by gcongr; linarith)
  simp only [artinGaloisDef_40, ArtinGaloisStruct12, ConvexMeasureNs62.logSumDef_4]
  nlinarith [mul_le_mul_of_nonneg_left h_lt_hyp_1648 (by positivity : 0 ≤ C₀ * E.PolynomialRingsNs1248 ^ 3 * (2 * E.PolynomialRingsNs1248 + 1)),
    mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 2)) hL, mul_nonneg (pow_nonneg hR 3) hL,
    mul_nonneg hR hS, mul_nonneg (pow_nonneg hR 4) hh, mul_nonneg (pow_nonneg hR 3) hh,
    mul_nonneg (pow_nonneg hR 2) hS, mul_nonneg (mul_nonneg h₀ (pow_nonneg hR 4)) hL,
    mul_nonneg (pow_nonneg hR 4) hL, mul_nonneg hR hh, mul_nonneg (pow_nonneg hR 2) hh,
    mul_nonneg (pow_nonneg hR 2) hL, mul_nonneg hR hL, mul_nonneg h₀ hL]

theorem log_prime_le_of_coprime_lem_2 {C₀ C : ℝ} (h₀ : 0 ≤ C₀) (artinGaloisDef_1432 : d.IsLogPrimeSumExistsPred4 C₀) (hC : 16 * C₀ + 416 ≤ C)
    (hp : IsCoprime p.1 p.2) : d.D (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)) ≤ d.logSumDef_4 C E p ∧
    ∃ err : Nat.Primes → ℝ, (∀ P, 0 ≤ err P) ∧
      (∀ s : Finset Nat.Primes, ∑ P ∈ s, err P * Real.log P ≤ d.logSumDef_4 C E p) ∧
      ∀ P (E' : Data2 (A.res P).M k), E.ArtinGaloisNs1788 P E' →
        dist (A.primeDef_126 P (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p))) (E'.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)) ^ 2 ≤ 4 * E.PolynomialRingsNs1248 * err P := by
  let ε (j : ℕ) := if h : j < 2 * E.PolynomialRingsNs1248 then (core_arithmetic_exists_of_coprime_lem_10 d E artinGaloisDef_1432 hp h).choose else 0
  have tr : ∀ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), CombinatoricsGraphSumsNs2 d ((E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)).step (E.PolynomialRingsNs1248 - j))
      (fun P (E' : PolynomialRingsNs6 E P) => (E'.1.matrixLinearDef_38.convex_measure_eq_lem_120 (p.1, p.2)).step (E.PolynomialRingsNs1248 - j)) (ε j) (artinGaloisDef_40 d E C₀ p) :=
    fun j hj => by
      rw [Finset.mem_range] at hj; simpa [ε, hj] using (core_arithmetic_exists_of_coprime_lem_10 d E artinGaloisDef_1432 hp hj).choose_spec
  have total := discr_log_abs_le_lem_54 d E h₀ hC p
  have count : ∑ _j ∈ Finset.range (2 * E.PolynomialRingsNs1248), artinGaloisDef_40 d E C₀ p = 2 * E.PolynomialRingsNs1248 * artinGaloisDef_40 d E C₀ p := by simp
  have hD : d.D (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)) ≤ 2 * E.PolynomialRingsNs1248 * artinGaloisDef_40 d E C₀ p :=
    sum_mem_of_coprime_lem_6 d E hp ▸ count ▸ Finset.sum_le_sum fun j hj => (tr j hj).log_prime_sum_le_lem_22
  have h_eq_hyp_3386 : 0 ≤ d.D (E.matrixLinearDef_38.convex_measure_eq_lem_120 (primeDef p)) := d.convex_measure_eq_zero_lem_348 (convex_measure_prop_lem_1248 _ E.fin (prime_ne_zero_of_coprime_lem ℚ hp))
  refine ⟨by linarith, fun P => 2 * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ε j P,
    fun P => mul_nonneg zero_le_two (Finset.sum_nonneg fun j hj => (tr j hj).nonneg P), fun s => ?_,
    fun P E' h_exp_le_hyp_114 => (card_prop_lem_98 E hp ⟨E', h_exp_le_hyp_114⟩).trans ?_⟩
  · calc _ = 2 * ∑ j ∈ Finset.range (2 * E.PolynomialRingsNs1248), ∑ P ∈ s, ε j P * Real.log P := by
          simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]; exact Finset.sum_comm
      _ ≤ _ := by linarith [(Finset.sum_le_sum fun j hj => (tr j hj).log_card_sum_le_lem_2 s).trans_eq count]
  · simp only [Finset.mul_sum]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left ((tr j hj).sum_ne_zero_of_abs_lem P ⟨E', h_exp_le_hyp_114⟩) (by positivity)

end CombinatoricsGraphSumsNs
end PlacedTensorLiouville
