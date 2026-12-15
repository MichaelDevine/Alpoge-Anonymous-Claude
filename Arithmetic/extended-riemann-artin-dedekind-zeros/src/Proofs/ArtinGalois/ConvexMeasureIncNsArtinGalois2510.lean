module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisStruct10
import Proofs.ConvexMeasure.FieldIntegrableLe2
import Proofs.ArtinGalois.FieldConvexMeasureEqPart2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt}

namespace ArtinGaloisNs1848

theorem artin_galois_prop_lem_2510 {I : Finset CombinatoricsGraphNs16} {y z : h.W.M.F} (hy : ConvexMeasureConeNs26 I y) (hz : ConvexMeasureConeNs26 I z) :
    ConvexMeasureConeNs26 I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e e' ⊢
  rw [ConvexMeasureNs210.convex_measure_eq_lem_4974, e, e']

theorem artin_galois_prop_lem_1116 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {y : h.W.M.F} {δ R : ℝ} (hy : ConvexMeasureNs1194 y δ R) : ConvexMeasureNs1194 (g • y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14]
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, ConvexMeasureNs210.convex_measure_eq_lem_2926, h1 a]
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, h2, map_top]
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, h3 a ha, map_bot]

theorem convex_measure_lt_lem_70 (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {y : h.W.M.F} (hy : h.ConvexMeasureReductionNs2 y) : h.ConvexMeasureReductionNs2 (g • y) := by
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14]
  exact Ext.convex_measure_eq_lem_7216 h.toExt g hy

end ArtinGaloisNs1848

theorem log_le_lem_1364 {S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p} (ν : ArtinGaloisNs296 S) {artinGaloisDef_1328 : ℝ} (hB : h.IsLogLePred24 artinGaloisDef_1328) {y z : h.W.M.F}
    {δ R : ℝ} (hδ : 0 < δ) (h_le_hyp_14022 : δ ≤ R) (hy : h.ConvexMeasureReductionNs2 y) (hz : h.ConvexMeasureReductionNs2 z) (h_step_hyp_10622 : ConvexMeasureNs1194 y δ R)
    (h_step_hyp_58938 : ConvexMeasureNs1194 z δ R) : ν.CoreArithmeticNs3580 (y ⊞₂ z) ≤ ν.CoreArithmeticNs3580 y + ν.CoreArithmeticNs3580 z + artinGaloisDef_1328 * R * Real.log (2 * R / δ) := by
  obtain ⟨I, hI⟩ := Ext.ConvexMeasureReductionNs2.convex_measure_eq_lem_4508 hy
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := Ext.ConvexMeasureReductionNs2.convex_measure_eq_lem_4508 hz
  obtain ⟨g, hg⟩ := c.spec (I ∪ J)
  have hyI : ConvexMeasureConeNs26 (I ∪ J) y := hI.mono Finset.subset_union_left
  have hzI : ConvexMeasureConeNs26 (I ∪ J) z := matrix_eq_zero_lem_168.mono Finset.subset_union_right
  choose n core_arithmetic_le_lem_1142 hnb using fun p => (S p).link (ν.n p) (ν.convex_measure_eq_lem_7024 p)
  let τ : h.ConvexMeasureNs := ⟨ν.supp, n, core_arithmetic_le_lem_1142⟩
  have key : ∀ w : h.W.M.F, h.ConvexMeasureReductionNs2 w → ConvexMeasureConeNs26 (I ∪ J) w → h.logSumDef_14 τ (g • w) = ν.CoreArithmeticNs3580 w := by
    intro w hw hwI
    have hh : h.height_2 (g • w) = h.height_2 w := by
      rw [ConvexMeasureNs210.convex_measure_eq_lem_14]; exact Ext.convex_measure_eq_lem_6412 h.toExt g hw
    have hφ : c.φ w = g • w := hg w hwI
    unfold AnalyticZeroFree.Field.ConvexMeasureReductionNs.logSumDef_14 ArtinGaloisNs296.CoreArithmeticNs3580
    rw [hh]
    congr 1
    refine Finset.sum_congr rfl fun p _ => ?_
    show h.galoisLogCardDef p * (h.norm_iff_lem p).b (g • w) (n p) = _
    rw [← hφ]
    exact congrArg (h.galoisLogCardDef p * ·) (hnb p w)
  have hB' := hB (g • y) (g • z) δ R hδ h_le_hyp_14022 (ArtinGaloisNs1848.convex_measure_lt_lem_70 g hy) (ArtinGaloisNs1848.convex_measure_lt_lem_70 g hz)
    (ArtinGaloisNs1848.artin_galois_prop_lem_1116 g h_step_hyp_10622) (ArtinGaloisNs1848.artin_galois_prop_lem_1116 g h_step_hyp_58938) τ ∅ (by simp)
  rw [Finset.sum_empty, add_zero] at hB'
  have prod_prop_lem : g • y ⊞₂ g • z = g • (y ⊞₂ z) := by
    simp only [ConvexMeasureNs210.convex_measure_eq_lem_14, ConvexMeasureNs210.convex_measure_eq_lem_4974]
  rw [prod_prop_lem, key _ (Ext.abs_le_lem_2318 h.toExt hy hz) (ArtinGaloisNs1848.artin_galois_prop_lem_2510 hyI hzI), key y hy hyI,
    key z hz hzI] at hB'
  exact hB'

end ArtinDedekindLSeries.ConvexMeasureIncNs
