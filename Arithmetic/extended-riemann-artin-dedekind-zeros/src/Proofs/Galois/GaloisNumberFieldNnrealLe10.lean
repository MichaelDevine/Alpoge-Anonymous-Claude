module

public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Metric.DistNnrealEq8
public import Proofs.Galois.GaloisNumberFieldNnreal12

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824.AuxNs5669

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824 aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_finset_lem_82 (h : Ext L) {I J : Finset aux_sym_247} {y z : h.W.M.F} (hy : AuxNs6681 I y)
    (aux_sym_5952 : AuxNs3832 J) (hz : AuxNs6681 J z) : |aux_sym_6129 ((auxDef_8594 h).φ y) z| ≤ aux_sym_2804 (aux_sym_10645 y) * aux_sym_2804 z := by
  haveI := h.aux_lem_6289
  obtain ⟨g, hg⟩ := eq_of_finset_lem_406 (aux_lem_7224 h) I
  have hc : (auxDef_8594 h).φ y = g • y := hg y hy
  have h_step_21010 : AuxNs6681 (I.image (aux_sym_247.aux_sym_240 0)) ((auxDef_8594 h).φ y) := of_finset_lem_69 (aux_lem_7224 h) hy
  have hd : Disjoint (I.image (aux_sym_247.aux_sym_240 0)) J := by
    rw [Finset.disjoint_left]
    intro n hn hn'
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    exact aux_sym_5952 _ hn' m rfl
  have hip := (h.aux_decl_263 _ _ hd _ _ _ _ h_step_21010 h_step_21010 hz hz).2.1
  rw [hip, hc, (aux_eq_lem_6955 g y).1]
  calc |aux_sym_6129 (aux_sym_10645 y) (aux_sym_10645 z)| ≤ aux_sym_2804 (aux_sym_10645 y) * aux_sym_2804 (aux_sym_10645 z) := aux_sym_10020.aux_le_lem_2748 _ _
    _ ≤ aux_sym_2804 (aux_sym_10645 y) * aux_sym_2804 z :=
      mul_le_mul_of_nonneg_left (AuxNs57.aux_le_lem_3648 (aux_lem_2902 (X := h.W.M.F)).1 (aux_lem_2902 (X := h.W.M.F)).2 z)
        dist_nonneg

theorem aux_eq_zero_lem_1237 (h : Ext L) : aux_sym_2804 (aux_sym_10645 (0 : h.W.M.F)) = 0 :=
  le_antisymm ((AuxNs57.aux_le_lem_3648 (aux_lem_2902 (X := h.W.M.F)).1 (aux_lem_2902 (X := h.W.M.F)).2 0).trans
    (le_of_eq (dist_self _))) dist_nonneg

end aux_sym_10207.AuxNs1824.AuxNs5669
