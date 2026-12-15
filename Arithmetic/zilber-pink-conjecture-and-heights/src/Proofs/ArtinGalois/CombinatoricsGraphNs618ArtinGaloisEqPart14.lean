module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearEqPart8
import Proofs.ArtinGalois.CombinatoricsGraphNs618CutArtinGaloisEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart51
import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegralLeIntegrablePart4
import Proofs.ConvexMeasure.PlacedTensorLiouvilleTendstoLe20Part2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsMem34Part2
import Proofs.ConvexMeasure.CombinatoricsGraphNs618BasicConvexMeasureEq
import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureEqPart8
import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs976
import Proofs.CoreArithmetic.CoreArithmeticNs2318FlatAbelianHeightsIffPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart91
import Proofs.ConvexMeasure.PlacedTensorLiouvilleSumIntegralMemPart2
import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs1670
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : ConvexMeasureReductionNs L) (p : CoreArithmeticNs226 L) {y z : h.W.M.F}

theorem artin_galois_eq_lem_6376 : PlacedTensorLiouville.mass_2 (h.W.M.Sub Unit) = 1 := ConvexMeasureNs826.sum_mem_lem_2074.trans h.W.mass

theorem artin_galois_eq_lem_9078 (q : CoreArithmeticNs226 L) : PlacedTensorLiouville.mass_2 ((h.A.res q.1.P).M.Sub Unit) = 1 :=
  ConvexMeasureNs826.sum_mem_lem_2074.trans (h.A.res q.1.P).mass

theorem abs_le_lem_16 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (a b : X) :
    dist a b ^ 2 = norm_integral_eq_of_measurable_lem a ^ 2 + norm_integral_eq_of_measurable_lem b ^ 2 - 2 * tensorLiouvilleDef_126 a b := by
  unfold tensorLiouvilleDef_126; ring

theorem artin_galois_eq_lem_9400 (q : CoreArithmeticNs226 L) (y z : h.W.M.F) :
    dist (h.primeDef_126 q (y ⊞₂ z)) (h.primeDef_126 q y ⊞₂ h.primeDef_126 q z) ^ 2 +
        2 * (tensorLiouvilleDef_126 (h.primeDef_126 q y).matrix_linear_eq_lem_3254 (h.primeDef_126 q z).matrix_linear_eq_lem_3254 - tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254) =
      2 * (norm_integral_eq_of_measurable_lem (h.primeDef_126 q y ⊞₂ h.primeDef_126 q z).matrix_linear_eq_lem_3254 ^ 2 -
        tensorLiouvilleDef_126 (h.primeDef_126 q (y ⊞₂ z)).matrix_linear_eq_lem_3254 (h.primeDef_126 q y ⊞₂ h.primeDef_126 q z).matrix_linear_eq_lem_3254) := by
  have hW := artin_galois_eq_lem_6376 h
  have hR := artin_galois_eq_lem_9078 h q
  obtain ⟨m1, n1⟩ := ArtinGaloisNs1374.convex_measure_eq_lem_1674 h q y
  obtain ⟨log_sum_prod_exists_lem, polynomial_rings_not_lem_24⟩ := ArtinGaloisNs1374.convex_measure_eq_lem_1674 h q z
  obtain ⟨abelian_heights_eq_lem_2914, convexMeasureDef_106⟩ := ArtinGaloisNs1374.convex_measure_eq_lem_1674 h q (y ⊞₂ z)
  have mv : (h.primeDef_126 q y ⊞₂ h.primeDef_126 q z).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem + z.integrable_integral_eq_of_tendsto_lem := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, m1, log_sum_prod_exists_lem]
  have submodule_eq_lem_196 : (h.primeDef_126 q (y ⊞₂ z)).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem + z.integrable_integral_eq_of_tendsto_lem := by rw [abelian_heights_eq_lem_2914, FilteredRingGrading.convex_measure_eq_lem_1062]
  have mvpoly_poly_eq_lem_1986 := CoreArithmeticNs2318.convex_measure_le_lem_3988 y z
  have polynomial_rings_eq_lem_4406 := CoreArithmeticNs2318.convex_measure_le_lem_3988 (h.primeDef_126 q y) (h.primeDef_126 q z)
  rw [n1, polynomial_rings_not_lem_24] at polynomial_rings_eq_lem_4406
  simp only [FilteredRingGrading.convex_measure_eq_lem_3122 hR, FilteredRingGrading.convex_measure_eq_lem_3122 hW, FilteredRingGrading.convex_measure_eq_lem_4926 hR, mv, submodule_eq_lem_196, m1, log_sum_prod_exists_lem]
  rw [abs_le_lem_16, convexMeasureDef_106, mvpoly_poly_eq_lem_1986]
  linear_combination -polynomial_rings_eq_lem_4406

theorem artin_galois_eq_lem_6914 (hy : h.ConvexMeasureReductionNs2 y) (hz : h.ConvexMeasureReductionNs2 z) {R : ℝ} (hR : 0 < R) :
    dist (h.primeDef_126 p (y ⊞₂ z)) (h.primeDef_126 p y ⊞₂ h.primeDef_126 p z) ^ 2 +
        2 * (tensorLiouvilleDef_126 (h.primeDef_126 p y).matrix_linear_eq_lem_3254 (h.primeDef_126 p z).matrix_linear_eq_lem_3254 - tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254) = 8 * R * h.artinGaloisDef_154 p y z R := by
  rw [artin_galois_eq_lem_9400, ConvexMeasureReductionNs.artinGaloisDef_154]
  field_simp
  ring

theorem convex_measure_le_lem_1270 (q : CoreArithmeticNs226 L) (y z : h.W.M.F) :
    dist y z ^ 2 = dist (h.primeDef_126 q y) (h.primeDef_126 q z) ^ 2 +
      2 * (tensorLiouvilleDef_126 (h.primeDef_126 q y).matrix_linear_eq_lem_3254 (h.primeDef_126 q z).matrix_linear_eq_lem_3254 - tensorLiouvilleDef_126 y.matrix_linear_eq_lem_3254 z.matrix_linear_eq_lem_3254) := by
  obtain ⟨m1, n1⟩ := ArtinGaloisNs1374.convex_measure_eq_lem_1674 h q y
  obtain ⟨log_sum_prod_exists_lem, polynomial_rings_not_lem_24⟩ := ArtinGaloisNs1374.convex_measure_eq_lem_1674 h q z
  rw [FilteredRingGrading.convex_measure_eq_lem_3122 (artin_galois_eq_lem_9078 h q), FilteredRingGrading.convex_measure_eq_lem_3122 (artin_galois_eq_lem_6376 h), m1, log_sum_prod_exists_lem]
  unfold tensorLiouvilleDef_126
  rw [n1, polynomial_rings_not_lem_24]
  ring

theorem artin_galois_le_lem_2682 (hy : h.ConvexMeasureReductionNs2 y) (hz : h.ConvexMeasureReductionNs2 z) {R : ℝ} (hR : 0 < R) :
    0 ≤ h.artinGaloisDef_154 p y z R ∧
      dist (h.primeDef_126 p (y ⊞₂ z)) (h.primeDef_126 p y ⊞₂ h.primeDef_126 p z) ^ 2 ≤ 8 * R * h.artinGaloisDef_154 p y z R ∧
        dist y z ^ 2 ≤ dist (h.primeDef_126 p y) (h.primeDef_126 p z) ^ 2 + 8 * R * h.artinGaloisDef_154 p y z R := by
  have e := artin_galois_eq_lem_6914 h p hy hz hR
  have i := ArtinGaloisNs3136.combinatorics_graph_le_of_prime_lem_58 h p y z
  have d := convex_measure_le_lem_1270 h p y z
  have s := sq_nonneg (dist (h.primeDef_126 p (y ⊞₂ z)) (h.primeDef_126 p y ⊞₂ h.primeDef_126 p z))
  have h_dvd_hyp_98 : 0 ≤ 8 * R * h.artinGaloisDef_154 p y z R := by linarith
  exact ⟨(mul_nonneg_iff_of_pos_left (by positivity)).1 h_dvd_hyp_98, by linarith, by linarith⟩

theorem artin_galois_le_lem_326 (hy : h.ConvexMeasureReductionNs2 y) : 0 ≤ h.height_2 y := by
  unfold Ext.height_2
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.artin_galois_le_lem_2254 _ (hy.2 a)

theorem artin_galois_eq_lem_1946 (hy : h.ConvexMeasureReductionNs2 y) (hz : h.ConvexMeasureReductionNs2 z) : h.ConvexMeasureReductionNs2 (y ⊞₂ z) :=
  ⟨FilteredRingGrading.convex_measure_finite_lem_4 hy.1 hz.1, FilteredRingGrading.convex_measure_mem_lem_302 (𝒟 := {U | h.W.ConvexMeasureNs104 U})
    (fun s hs hsub => ConvexMeasureNs826.abs_mem_lem_34 hs hsub) (fun s hs hsub => ConvexMeasureNs826.abs_eq_lem_496 hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem artin_galois_eq_lem_8306 {x : h.W.M.F} {δ r S : ℝ} (hx : IsConvexMeasureEqPred84 x δ r) (hr : r ≤ S) : ConvexMeasureNs1194 x δ S := by
  refine ⟨hx.1, ?_, fun a ha => hx.2.2 a (by linarith)⟩
  have e := x.anti (show -S ≤ -r by linarith)
  rw [hx.2.1] at e
  exact top_unique e

def artinGaloisDef_198 : h.ConvexMeasureNs := ⟨∅, fun _ => Chain2.o, fun q => (h.norm_iff_lem q).convex_measure_eq_zero_lem_570⟩

theorem artin_galois_exists_lem_54 (x : h.W.M.F) : h.logSumDef_14 (artinGaloisDef_198 h) x = h.height_2 x := by
  simp [ConvexMeasureReductionNs.logSumDef_14, artinGaloisDef_198]

theorem log_prime_sum_exists_lem {artinGaloisDef_1328 : ℝ} (hB : h.IsLogLePred24 artinGaloisDef_1328) {R R' B B' δ S : ℝ} (hy : h.IsRat y R B)
    (hz : h.IsRat z R' B') (hδ : 0 < δ) (hR : R + 2 * δ ≤ S) (hR' : R' + 2 * δ ≤ S) :
    ∃ (y' z' : h.W.M.F) (f : CoreArithmeticNs226 L → ℝ),
      dist y' y ≤ 2 * δ ∧ dist z' z ≤ 2 * δ ∧ h.ConvexMeasureReductionNs2 (y' ⊞₂ z') ∧ ConvexMeasureExactNs (y' ⊞₂ z') (R + R' + 4 * δ) ∧
      h.height_2 (y' ⊞₂ z') ≤ B + B' + artinGaloisDef_1328 * S * Real.log (2 * S / δ) ∧ (∀ q, 0 ≤ f q) ∧
      (∀ T : Finset (CoreArithmeticNs226 L), ∑ q ∈ T, f q * h.galoisLogCardDef q ≤ B + B' + artinGaloisDef_1328 * S * Real.log (2 * S / δ)) ∧
      ∀ q, dist (h.primeDef_126 q (y' ⊞₂ z')) (h.primeDef_126 q y' ⊞₂ h.primeDef_126 q z') ^ 2 ≤ 8 * S * f q ∧
        dist y' z' ^ 2 ≤ dist (h.primeDef_126 q y') (h.primeDef_126 q z') ^ 2 + 8 * S * f q := by
  have hW := artin_galois_eq_lem_6376 h
  have h_step_hyp_14068 : 0 ≤ R := hy.range.convex_measure_le_lem_52 hW
  have hS : 0 < S := by linarith
  obtain ⟨y', polynomial_rings_eq_lem_7266, my, h_step_hyp_46168, matrix_exists_lem_224, -⟩ := ConvexMeasureBasicNs2.convex_measure_prop_lem hy hδ (le_refl (R + 2 * δ))
  obtain ⟨z', abelianHeightsDef_16, witt_subspace_eq_lem_2366, h_step_hyp_18114, mvpoly_poly_tot_deg_le_lem_236, -⟩ := ConvexMeasureBasicNs2.convex_measure_prop_lem hz hδ (le_refl (R' + 2 * δ))
  have fb := artin_galois_eq_lem_1946 h polynomial_rings_eq_lem_7266 abelianHeightsDef_16
  have key : ∀ s : Finset (CoreArithmeticNs226 L), h.height_2 (y' ⊞₂ z') + ∑ q ∈ s, h.galoisLogCardDef q * h.artinGaloisDef_154 q y' z' S ≤
      h.height_2 y' + h.height_2 z' + artinGaloisDef_1328 * S * Real.log (2 * S / δ) := by
    intro s
    have k := hB y' z' δ S hδ (by linarith) polynomial_rings_eq_lem_7266 abelianHeightsDef_16 (artin_galois_eq_lem_8306 h my hR) (artin_galois_eq_lem_8306 h witt_subspace_eq_lem_2366 hR')
      (artinGaloisDef_198 h) s (by intro _ _ _ hq; simp [artinGaloisDef_198] at hq)
    simpa only [artin_galois_exists_lem_54] using k
  refine ⟨y', z', fun q => h.artinGaloisDef_154 q y' z' S, matrix_exists_lem_224, mvpoly_poly_tot_deg_le_lem_236, fb, ?_, ?_, fun q => (artin_galois_le_lem_2682 h q polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hS).1,
    ?_, fun q => (artin_galois_le_lem_2682 h q polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hS).2⟩
  · have e : R + R' + 4 * δ = R + 2 * δ + (R' + 2 * δ) := by ring
    rw [e]
    exact my.2.box witt_subspace_eq_lem_2366.2
  · have k := key ∅
    rw [Finset.sum_empty, add_zero] at k
    linarith
  · intro T
    have k := key T
    have hn := artin_galois_le_lem_326 h fb
    have e : ∑ q ∈ T, h.artinGaloisDef_154 q y' z' S * h.galoisLogCardDef q = ∑ q ∈ T, h.galoisLogCardDef q * h.artinGaloisDef_154 q y' z' S :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [e]
    linarith

end AnalyticZeroFree.Field.ArtinGaloisNs1670
