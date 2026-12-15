module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCoreArithmetic2Part4
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticLePart14
public import Proofs.ConvexMeasure.FieldConvexMeasureLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.ArtinGaloisNs2682
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176
open Set

theorem convex_measure_le_lem_754 {𝔏 : Type} [CoreArithmeticExtendNs4 𝔏] (u : FilteredRingGrading 𝔏) {lo hi : ℝ} (h_exp_hyp_76 : lo ≤ hi)
    (hlo : u.step lo = ⊤) (hhi : ∀ a, hi < a → u.step a = ⊥) {A B : 𝔏} (hAB : A ≤ B) :
    lo * (val B - val A) ≤ tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator B) u - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) u ∧
      tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator B) u - tensorLiouvilleDef_126 (FilteredRingGrading.propIndicator A) u ≤ hi * (val B - val A) := by
  have hs0 : (u.convex_measure_eq_lem_126 (-lo)).step 0 = ⊤ := by rw [FilteredRingGrading.convex_measure_eq_zero_lem_412]; simpa using hlo
  have h_coeff_eq_hyp_48 : ∀ a, hi - lo < a → (u.convex_measure_eq_lem_126 (-lo)).step a = ⊥ := fun a ha => by
    rw [FilteredRingGrading.convex_measure_eq_zero_lem_412]; exact hhi _ (by linarith)
  obtain ⟨h1, h2⟩ := AnalyticZeroFree.Field.convex_measure_le_lem_3534 (u.convex_measure_eq_lem_126 (-lo)) le_rfl (by linarith) hs0 h_coeff_eq_hyp_48 hAB
  rw [FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_lem_5708, FilteredRingGrading.convex_measure_eq_lem_3758, FilteredRingGrading.convex_measure_eq_lem_3758] at h1 h2
  exact ⟨by nlinarith, by nlinarith⟩

end AnalyticZeroFree.Field.ArtinGaloisNs2682
