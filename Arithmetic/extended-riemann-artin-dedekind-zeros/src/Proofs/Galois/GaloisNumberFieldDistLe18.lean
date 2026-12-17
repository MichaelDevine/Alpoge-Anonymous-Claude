module

public import Proofs.Galois.GaloisNumberFieldMatrix14
import Proofs.Galois.GaloisNumberFieldDistEq3
import Proofs.Galois.GaloisNumberFieldDistEq2
import Proofs.Measure.MeasurableMeasureIntegralIff3
import Proofs.Measure.MeasurableMeasureIntegral71
import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.GaloisNumberFieldNs102

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_29105 (h : Ext L) {z : h.W.M.F} (hz : z.aux_sym_181 = 0) {J : Finset aux_sym_247} (aux_sym_5952 : AuxNs6681 J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, auxDef_1821 z' ∧ auxDef_9217 z' ∧ AuxNs6681 J z' ∧ dist z z' ≤ ε := by
  have hm : aux_sym_4249.aux_sym_127 (h.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, dist z (z.aux_decl_133 A) < ε := by
    obtain ⟨A, hA⟩ :=
      ((aux_sym_4249.aux_sym_6440.AuxNs6457.tendsto_nhds_lem_256 z).eventually (Metric.ball_mem_nhds z hε)).exists
    exact ⟨A, by rw [dist_comm]; exact hA⟩
  refine ⟨(z.aux_decl_133 A).aux_sym_2728, aux_sym_6440.aux_eq_zero_lem_991 hm _, ⟨A + |(z.aux_decl_133 A).aux_sym_181|, ?_⟩, ?_, ?_⟩
  · have hr := (aux_sym_4249.aux_sym_1256.of_nnreal_lem_88 A z).aux_sym_366 (-(z.aux_decl_133 A).aux_sym_181)
    rw [abs_neg] at hr
    exact hr
  · exact aux_sym_9833.Field.GaloisNumberFieldNs22.of_finset_lem_85 (aux_sym_9833.Field.AuxNs2229.GaloisNumberFieldNs83.of_nnreal_finset_lem_5 aux_sym_5952 A)
  · have h1 := aux_sym_6440.dist_eq_lem_100 hm z (z.aux_decl_133 A).aux_sym_2728
    have h2 := aux_sym_6440.dist_eq_lem_100 hm z (z.aux_decl_133 A)
    rw [aux_sym_6440.aux_eq_lem_9342 hm, aux_sym_6440.aux_eq_zero_lem_991 hm, hz, sub_zero] at h1
    rw [hz] at h2
    have hle : dist z (z.aux_decl_133 A).aux_sym_2728 ^ 2 ≤ dist z (z.aux_decl_133 A) ^ 2 := by
      rw [h1, h2]; nlinarith [sq_nonneg ((0:ℝ) - (z.aux_decl_133 A).aux_sym_181)]
    nlinarith [dist_nonneg (x := z) (y := (z.aux_decl_133 A).aux_sym_2728), dist_nonneg (x := z) (y := z.aux_decl_133 A)]

end aux_sym_10207.AuxNs1824.GaloisNumberFieldNs102
