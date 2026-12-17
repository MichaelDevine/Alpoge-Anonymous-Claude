import Proofs.General.AuxLemmas296
import Proofs.Measure.MeasureMatrixDet9
import Proofs.Measure.MeasureFilterDistEqZero2

namespace aux_sym_5167.E.aux_sym_96.aux_sym_8188.DistNs
open aux_sym_4249 aux_sym_5167.E aux_sym_5167.E.aux_sym_96

theorem aux_sym_8747 : auxDef_6257 := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP h_step_55255 E hE => (h P hP h_step_55255 E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem aux_sym_7457 : auxDef_11776 := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  rw [aux_sym_4249.aux_sym_1256.Lift.aux_eq_lem_12875]
  exact (aux_sym_6440.dist_le_lem_184 (show aux_sym_4249.aux_sym_127 ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans
      (h P hP h_step_55255 E hE)

theorem aux_sym_10275 (hV : auxDef_14202) : auxDef_5861 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, aux_sym_2714, _, _, _, _, _, aux_sym_10699,
      _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => h P hP h_step_55255 E ?_⟩
  have := aux_sym_2714 _ Z' Z E (p - π) π hE (aux_sym_10699 Z Z' π hoff)
  rwa [sub_add_cancel] at this

theorem aux_sym_7574 : distDef_13 := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  have h1 : dist (A.auxDef_6224 P y') (A.auxDef_6224 P y) ≤ dist y' y := by
    simpa using (aux_sym_279.aux_lem_20003 (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.auxDef_6224 P y') (A.auxDef_6224 P y) (w P E), h P hP h_step_55255 E hE]

theorem aux_sym_8955 : distDef_16 := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP h_step_55255 E hE => ?_⟩
  linarith [dist_triangle (A.auxDef_6224 P y) (w P E) (w' P E), h P hP h_step_55255 E hE, hw P hP E hE.1]

theorem aux_lem_11824 : auxDef_1358 := fun _ _ => aux_sym_8747
theorem aux_lem_8543 : auxDef_3925 := fun _ _ => aux_sym_7457
theorem aux_lem_1215 : auxDef_13740 := fun hV _ => aux_sym_10275 hV
theorem aux_lem_30222 : auxDef_10236 := fun _ _ => aux_sym_7574
theorem aux_lem_28928 : auxDef_10353 := fun _ _ => aux_sym_8955

end aux_sym_5167.E.aux_sym_96.aux_sym_8188.DistNs
