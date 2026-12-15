module

public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGalois2510
import Proofs.ConvexMeasure.FieldIntegrableLe2
import Proofs.ArtinGalois.FieldArtinGaloisEqPart21
import Proofs.ArtinGalois.FieldArtinGaloisEqPart15
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureIffPart5
import Proofs.ConvexMeasure.MatrixLinearNs370ConeConvexMeasureConePart3
import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs1954
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1774

theorem convex_measure_eq_lem_1128 (h : Ext L) (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {y : h.W.M.F} {δ R : ℝ} (hy : ConvexMeasureNs1194 y δ R) :
    ConvexMeasureNs1194 (h.W.matrix_linear_eq_lem_120 g y) δ R := by
  obtain ⟨h1, h2, h3⟩ := hy
  refine ⟨fun a => ?_, ?_, fun a ha => ?_⟩
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, ConvexMeasureNs210.convex_measure_eq_lem_2926, ← h1 a]
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, h2]; simp
  · rw [ConvexMeasureNs210.convex_measure_eq_lem_2926, h3 a ha]; simp

theorem artin_galois_prop_lem_2510 {h : Ext L} {I : Finset CombinatoricsGraphNs16} {y z : h.W.M.F} (hy : ConvexMeasureConeNs26 I y) (hz : ConvexMeasureConeNs26 I z) :
    ConvexMeasureConeNs26 I (y ⊞₂ z) := by
  intro g I' hg hd
  have e := hy g I' hg hd
  have e' := hz g I' hg hd
  rw [ConvexMeasureNs210.convex_measure_eq_lem_14] at e e' ⊢
  rw [ConvexMeasureNs210.convex_measure_eq_lem_4974, e, e']

def IsArtinGaloisEqPred790 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L)) : ArtinGaloisNs296 S :=
  ⟨s, fun _ => Chain2.o, fun p => (S p).norm_iff_lem.convex_measure_eq_zero_lem_570⟩

theorem artin_galois_eq_lem_2334 {h : ConvexMeasureReductionNs L} {c : ArtinGaloisStruct10 h.toExt} (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p) (s : Finset (CoreArithmeticNs226 L))
    (y : h.W.M.F) : (IsArtinGaloisEqPred790 S s).CoreArithmeticNs3580 y = CoreArithmeticNs1650 S s y := by
  simp only [ArtinGaloisNs296.CoreArithmeticNs3580, CoreArithmeticNs1650, IsArtinGaloisEqPred790]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have e : (S p).b y Chain2.o = 0 := (S p).norm_iff_lem.convex_measure_eq_zero_lem_268 y
  rw [e, add_zero]

end ArtinGaloisNs1774

theorem convex_measure_eventually_lem_2 {h : ConvexMeasureReductionNs L} {artinGaloisDef_1328 : ℝ} (hB : h.IsLogLePred24 artinGaloisDef_1328) {c : ArtinGaloisStruct10 h.toExt} (S : ∀ p : CoreArithmeticNs226 L, ConvexMeasureIncNs h c p)
    (s : Finset (CoreArithmeticNs226 L)) {w : h.W.M.F} {I : Finset CombinatoricsGraphNs16} {δ r : ℝ} (hδ : 0 < δ) (hδr : δ ≤ r)
    (hw : h.ConvexMeasureReductionNs2 w) (hI : ConvexMeasureConeNs26 I w) (hM : ConvexMeasureNs1194 w δ r) :
    ∃ (w' : h.W.M.F) (I' : Finset CombinatoricsGraphNs16), h.ConvexMeasureReductionNs2 w' ∧ ConvexMeasureConeNs26 I' w' ∧ ConvexMeasureNs1194 w' δ (2 * r) ∧
      CoreArithmeticNs1650 S s w' ≤ 2 * CoreArithmeticNs1650 S s w + artinGaloisDef_1328 * r * Real.log (2 * r / δ) ∧
      norm_integral_eq_of_measurable_lem (absDef_564 w') ≤ 2 * norm_integral_eq_of_measurable_lem (absDef_564 w) ∧ norm_integral_eq_of_measurable_lem w' ^ 2 ≤ 2 * norm_integral_eq_of_measurable_lem w ^ 2 + 2 * norm_integral_eq_of_measurable_lem (absDef_564 w) ^ 2 := by
  classical
  obtain ⟨g, I₂, hI₂, hex⟩ := disjoint_exists_lem_6 I I
  have hud : g • w = h.W.matrix_linear_eq_lem_120 g w := ConvexMeasureNs210.convex_measure_eq_lem_14 h.W g w
  have huF : h.ConvexMeasureReductionNs2 (g • w) := hud ▸ h.toExt.convex_measure_eq_lem_7216 g hw
  have h_mem_hyp_1978 : ConvexMeasureNs1194 (g • w) δ r := hud ▸ ArtinGaloisNs1774.convex_measure_eq_lem_1128 h.toExt g hM
  have h_mem_hyp_2442 : ConvexMeasureConeNs26 I₂ (g • w) := by
    have e := ConvexMeasureConeNs26.convex_measure_eq_lem_6174 (I := ∅) (by simpa using hI) hex (by simp)
    simpa using e
  have h_step_hyp_5394 : Disjoint I I₂ := (hI₂.mono_right Finset.subset_union_left).symm
  have hpu : absDef_564 (g • w) = absDef_564 w := (h.toExt.artin_galois_eq_lem_348 w w 0 g).2.2.2
  refine ⟨w ⊞₂ g • w, I ∪ I₂, h.toExt.abs_le_lem_2318 hw huF, ?_, ?_, ?_, ?_, ?_⟩
  · exact ArtinGaloisNs1774.artin_galois_prop_lem_2510 (hI.mono Finset.subset_union_left) (h_mem_hyp_2442.mono Finset.subset_union_right)
  · rw [two_mul]
    exact ConvexMeasureNs1194.box hδ hM h_mem_hyp_1978
  · have prod_prop_lem := ConvexMeasureIncNs.log_le_lem_1364 (ArtinGaloisNs1774.IsArtinGaloisEqPred790 S s) hB hδ hδr hw huF hM h_mem_hyp_1978
    rw [ArtinGaloisNs1774.artin_galois_eq_lem_2334, ArtinGaloisNs1774.artin_galois_eq_lem_2334, ArtinGaloisNs1774.artin_galois_eq_lem_2334] at prod_prop_lem
    have hh : h.height_2 (g • w) = h.height_2 w := by rw [hud]; exact h.toExt.convex_measure_eq_lem_6412 g hw
    have hu : CoreArithmeticNs1650 S s (g • w) = CoreArithmeticNs1650 S s w := by
      simp only [CoreArithmeticNs1650, hh, (S _).artin_galois_eq_lem_9852]
    linarith
  · rw [(h.toExt.artin_galois_eq_lem_348 w (g • w) 1 g).2.1, hpu]
    have e := convex_measure_le_lem_3988 (absDef_564 w) (absDef_564 w)
    rw [convex_measure_eq_zero_lem_266] at e
    nlinarith [convex_measure_eq_zero_lem_728 (absDef_564 w ⊞₂ absDef_564 w), convex_measure_eq_zero_lem_728 (absDef_564 w)]
  · have mvpoly_poly_tot_deg_le_lem_206 := h.toExt.artin_galois_prop_lem_18 I I₂ h_step_hyp_5394 w w (g • w) (g • w) hI hI h_mem_hyp_2442 h_mem_hyp_2442
    have h_eq_hyp_2426 : norm_integral_eq_of_measurable_lem (g • w) ^ 2 = norm_integral_eq_of_measurable_lem w ^ 2 := by
      rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, hud, ConvexMeasureNs210.convex_measure_eq_lem_6266]
    have hip : tensorLiouvilleDef_126 w (g • w) = norm_integral_eq_of_measurable_lem (absDef_564 w) ^ 2 := by rw [mvpoly_poly_tot_deg_le_lem_206.2.1, hpu, convex_measure_eq_zero_lem_266]
    rw [convex_measure_le_lem_3988, h_eq_hyp_2426, hip]
    linarith

end ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs1954
