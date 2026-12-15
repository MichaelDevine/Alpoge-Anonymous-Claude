module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphNs232
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1720
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_2818 {L : Type} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs x R) : x ≤ FilteredRingGrading.const R := by
  intro a
  rw [FilteredRingGrading.convex_measure_le_lem_3048]
  split_ifs with ha
  · exact le_top
  · exact le_of_eq (h.2 a (not_le.mp ha))

theorem artin_galois_le_lem_3406 {L : Type} [CoreArithmeticExtendNs4 L] {x : FilteredRingGrading L} {R : ℝ} (h : ConvexMeasureExactNs x R) : FilteredRingGrading.const (-R) ≤ x := by
  intro a
  rw [FilteredRingGrading.convex_measure_le_lem_3048]
  split_ifs with ha
  · calc (⊤ : L) = x.step (-R) := h.1.symm
      _ ≤ x.step a := x.anti ha
  · exact bot_le

theorem log_le_lem_1444 {S δ R R' : ℝ} (hS : 100 ≤ S) (hδ : 1 / S ≤ δ) (hδ₁ : δ ≤ 1) (h_step_hyp_14068 : 0 ≤ R) (h_step_hyp_56502 : 0 ≤ R')
    (hR : R ≤ S) (hR' : R' ≤ S) :
    max R R' + 2 * (δ / 40) ≤ R + R' + 1 ∧ max R R' + 2 * (δ / 40) ≤ 2 * S ∧
      Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ 3 * Real.log S := by
  have hS0 : 0 < S := by linarith
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (by positivity) hδ
  have hmax : max R R' ≤ R + R' := max_le (by linarith) (by linarith)
  have h_le_hyp_4782 : max R R' ≤ S := max_le hR hR'
  have hm0 : 0 ≤ max R R' := le_trans h_step_hyp_14068 (le_max_left R R')
  refine ⟨by linarith, by linarith, ?_⟩
  have hSd : 1 ≤ S * δ := by rw [div_le_iff₀ hS0] at hδ; linarith
  have h2 : 2 * (max R R' + 2 * (δ / 40)) / (δ / 40) ≤ S ^ 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h3 : 80 * S * 1 ≤ 80 * S * (S * δ) := mul_le_mul_of_nonneg_left hSd (by positivity)
    have h4 : S ^ 3 * (δ / 40) = S * (S * δ) * (S / 40) := by ring
    nlinarith [mul_le_mul_of_nonneg_left hSd (by positivity : (0 : ℝ) ≤ S * (S / 40))]
  calc Real.log (2 * (max R R' + 2 * (δ / 40)) / (δ / 40)) ≤ Real.log (S ^ 3) :=
        Real.log_le_log (by positivity) h2
    _ = 3 * Real.log S := by rw [Real.log_pow]; norm_num

theorem artin_galois_eq_lem_6376 (w : CombinatoricsGraphNs232 L) : PlacedTensorLiouville.mass_2 (w.W.M.Sub Unit) = 1 := ConvexMeasureNs826.sum_mem_lem_2074.trans w.W.mass

theorem artin_galois_eq_lem_9078 (w : CombinatoricsGraphNs232 L) (q : CoreArithmeticNs226 L) : PlacedTensorLiouville.mass_2 ((w.A.res q.1.P).M.Sub Unit) = 1 :=
  ConvexMeasureNs826.sum_mem_lem_2074.trans (w.A.res q.1.P).mass

theorem convex_measure_le_lem_1270 (w : CombinatoricsGraphNs232 L) (q : CoreArithmeticNs226 L) (y z : w.W.M.F) :
    dist y z ^ 2 = dist (w.primeDef_126 q y) (w.primeDef_126 q z) ^ 2 +
      2 * (tensorLiouvilleDef_126 (w.primeDef_126 q y).matrix_linear_eq_lem_3254 (w.primeDef_126 q z).matrix_linear_eq_lem_3254 - tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254) := by
  obtain ⟨m1, n1⟩ := ConvexMeasureReductionNs.convex_measure_eq_lem_1674 (h := w.toConvexMeasureReductionNs) q y
  obtain ⟨log_sum_prod_exists_lem, polynomial_rings_not_lem_24⟩ := ConvexMeasureReductionNs.convex_measure_eq_lem_1674 (h := w.toConvexMeasureReductionNs) q z
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 (artin_galois_eq_lem_9078 w q), FilteredRingGrading.convex_measure_eq_lem_3122 (artin_galois_eq_lem_6376 w), m1, log_sum_prod_exists_lem]
  unfold tensorLiouvilleDef_126
  rw [n1, polynomial_rings_not_lem_24]
  ring

theorem artin_galois_le_lem_2682 (w : CombinatoricsGraphNs232 L) (p : CoreArithmeticNs226 L) {y z : w.W.M.F} (hy : w.ConvexMeasureReductionNs2 y) (hz : w.ConvexMeasureReductionNs2 z) {R : ℝ}
    (hR : 0 < R) :
    0 ≤ w.artinGaloisDef_154 p y z R ∧
      dist (w.primeDef_126 p (y ⊞₂ z)) (w.primeDef_126 p y ⊞₂ w.primeDef_126 p z) ^ 2 ≤ 8 * R * w.artinGaloisDef_154 p y z R ∧
        dist y z ^ 2 ≤ dist (w.primeDef_126 p y) (w.primeDef_126 p z) ^ 2 + 8 * R * w.artinGaloisDef_154 p y z R := by
  have e := ConvexMeasureReductionNs.artin_galois_eq_lem_6914 (h := w.toConvexMeasureReductionNs) (p := p) hy hz hR
  have i := ConvexMeasureReductionNs.combinatorics_graph_le_of_prime_lem_58 (h := w.toConvexMeasureReductionNs) p y z
  have d := convex_measure_le_lem_1270 w p y z
  have s := sq_nonneg (dist (w.primeDef_126 p (y ⊞₂ z)) (w.primeDef_126 p y ⊞₂ w.primeDef_126 p z))
  have h_dvd_hyp_98 : 0 ≤ 8 * R * w.artinGaloisDef_154 p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 h_dvd_hyp_98, by linarith, by linarith⟩

def artinGaloisDef_198 (w : CombinatoricsGraphNs232 L) : w.ConvexMeasureNs := ⟨∅, fun _ => Chain2.o, fun q => (w.norm_iff_lem q).convex_measure_eq_zero_lem_570⟩

theorem artin_galois_exists_lem_54 (w : CombinatoricsGraphNs232 L) (x : w.W.M.F) : w.logSumDef_14 (artinGaloisDef_198 w) x = w.height_2 x := by
  simp [ConvexMeasureReductionNs.logSumDef_14, artinGaloisDef_198]

theorem convex_measure_eq_lem_2058 (w : CombinatoricsGraphNs232 L) {y : w.W.M.F} (hy : w.ConvexMeasureReductionNs2 y) (c : ℝ) : w.ConvexMeasureReductionNs2 (y.convex_measure_eq_lem_126 c) := by
  refine ⟨hy.1.subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact ⟨a - c, by simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412]⟩
  · simp only [FilteredRingGrading.convex_measure_eq_zero_lem_412]
    exact hy.2 (a - c)

theorem artin_galois_eq_of_prime_lem_52 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (y : w.W.M.F) :
    w.zmodZmodDef P y = w.primeDef_126 (w.convexMeasureDef_482 P hP) y := by
  unfold CombinatoricsGraphNs232.zmodZmodDef CombinatoricsGraphNs232.convexMeasureDef_482
  rw [dif_pos hP]

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1720
