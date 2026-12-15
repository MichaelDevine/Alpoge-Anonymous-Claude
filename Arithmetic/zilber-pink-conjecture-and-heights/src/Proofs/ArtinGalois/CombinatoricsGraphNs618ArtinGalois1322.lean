module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure192

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

private def artinGaloisDef_1322 : w.ConvexMeasureNs := ⟨∅, fun _ => Chain2.o, fun q => (w.norm_iff_lem q).convex_measure_eq_zero_lem_570⟩

private theorem abs_exists_lem_338 (x : w.W.M.F) : w.logSumDef_14 (artinGaloisDef_1322 w) x = w.height_2 x := by
  simp [ConvexMeasureReductionNs.logSumDef_14, artinGaloisDef_1322]

theorem CombinatoricsGraphNs232.abs_le_lem_1328 {x : w.W.M.F} {R B e δ : ℝ} (hx : w.ConvexMeasureNs14 x R B e) (hδ : 0 < δ) :
    ∃ y : w.W.M.F, w.ConvexMeasureReductionNs2 y ∧ ConvexMeasureNs1194 y δ (R + 2 * δ) ∧ w.height_2 y ≤ B ∧ dist y x ≤ e + 2 * δ ∧
      |y.integrable_integral_eq_of_tendsto_lem| ≤ 2 * δ := by
  obtain ⟨y₀, hy₀, hd⟩ := hx
  obtain ⟨y, hf, hm, hD, hdy, h_eq_hyp_8354⟩ := hy₀.convex_measure_prop_lem hδ le_rfl
  refine ⟨y, hf, ?_, hD, ?_, h_eq_hyp_8354⟩
  · obtain ⟨h1, h2, h3⟩ := hm
    unfold ConvexMeasureNs1194
    exact ⟨h1, h2, h3⟩
  · calc dist y x ≤ dist y y₀ + dist y₀ x := dist_triangle _ _ _
      _ ≤ 2 * δ + e := add_le_add hdy hd
      _ = e + 2 * δ := by ring

theorem CombinatoricsGraphNs232.artin_galois_le_of_log_sum_lem_2 {y z : w.W.M.F} {δ S : ℝ} (hδ : 0 < δ) (hS : δ ≤ S) (polynomial_rings_eq_lem_7266 : w.ConvexMeasureReductionNs2 y)
    (abelianHeightsDef_16 : w.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs1194 y δ S) (hz : ConvexMeasureNs1194 z δ S) :
    w.height_2 (y ⊞₂ z) ≤ w.height_2 y + w.height_2 z + w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) ∧
      (∀ s : Finset (CoreArithmeticNs226 L), ∑ p ∈ s, w.artinGaloisDef_154 p y z S * w.galoisLogCardDef p ≤
        w.height_2 y + w.height_2 z + w.artinGaloisDef_1328 * S * Real.log (2 * S / δ)) ∧
      ∀ p : CoreArithmeticNs226 L, dist (w.primeDef_126 p (y ⊞₂ z)) (w.primeDef_126 p y ⊞₂ w.primeDef_126 p z) ^ 2 ≤ 8 * S * w.artinGaloisDef_154 p y z S := by
  have hS0 : 0 < S := hδ.trans_le hS
  have h_step_hyp_28838 : ∀ s : Finset (CoreArithmeticNs226 L), w.height_2 (y ⊞₂ z) + ∑ p ∈ s, w.galoisLogCardDef p * w.artinGaloisDef_154 p y z S ≤
      w.height_2 y + w.height_2 z + w.artinGaloisDef_1328 * S * Real.log (2 * S / δ) := by
    intro s
    have h := w.val_fld_6436.box y z δ S hδ hS polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hy hz (artinGaloisDef_1322 w) s (fun _ _ q hq => by simp [artinGaloisDef_1322] at hq)
    simpa only [abs_exists_lem_338] using h
  refine ⟨?_, fun s => ?_, fun p => ?_⟩
  · simpa using h_step_hyp_28838 ∅
  · have h0 := Ext.sum_le_lem_770 w.toExt (Ext.abs_le_lem_2318 w.toExt polynomial_rings_eq_lem_7266 abelianHeightsDef_16)
    have h1 := h_step_hyp_28838 s
    have h2 : ∑ p ∈ s, w.artinGaloisDef_154 p y z S * w.galoisLogCardDef p = ∑ p ∈ s, w.galoisLogCardDef p * w.artinGaloisDef_154 p y z S :=
      Finset.sum_congr rfl fun p _ => mul_comm _ _
    linarith
  · have e := ConvexMeasureReductionNs.artin_galois_eq_lem_6914 w.toConvexMeasureReductionNs p polynomial_rings_eq_lem_7266 abelianHeightsDef_16 hS0
    have i := ConvexMeasureReductionNs.combinatorics_graph_le_of_prime_lem_58 w.toConvexMeasureReductionNs p y z
    linarith

end AnalyticZeroFree.Field.Quantitative
