module
public import Proofs.Matrix.MatrixDetTraceNeZero4
public import Proofs.Matrix.MatrixDetTraceIff2
public import Proofs.Polynomial.PolyMatrixZmodLe

@[expose] public section

namespace AuxNs3019.AuxNs273

open Matrix
open scoped Classical

theorem aux_lem_4999 : matrixDetTraceDef := by
  intro p _ J d aux_sym_5952 hp hd
  have hp2 : p ≠ 2 := by omega
  obtain ⟨K, h_step_6135, h_step_24797, h_step_49863, h_step_14427, h_step_1565, h_step_25595⟩ := AuxNs6298.matrix_det_ne_zero_lem_6 aux_sym_5952 hp
  refine ⟨⟨K, h_step_6135, h_step_24797⟩, ?_⟩
  set T : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧
    ∃ m ∈ Finset.Icc 1 d, matrixZmodDef_25 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) with hT
  refine ⟨{1 + J, 1 + K} ∪ T.image (fun t => (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J), ?_, ?_, ?_⟩
  · have hTcard : T.card ≤ d * (6 * d) := by
      have hsub : T ⊆ (Finset.Icc 1 d).biUnion (fun m => Finset.univ.filter fun t : ZMod p =>
          matrixZmodDef_25 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) := by
        intro t ht
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨_, m, hm, hs⟩ := ht
        exact Finset.mem_biUnion.2 ⟨m, hm, by simpa using hs⟩
      have aux_sym_11019 : ∀ m ∈ Finset.Icc 1 d, (Finset.univ.filter fun t : ZMod p =>
          matrixZmodDef_25 ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))).card ≤ 6 * d := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        exact (AuxNs6298.matrix_zmod_le_lem_2 aux_sym_5952 hp2 (by omega) (by omega)).trans (by omega)
      calc T.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Finset.Icc 1 d, 6 * d := Finset.sum_le_sum aux_sym_11019
        _ = d * (6 * d) := by simp
    calc _ ≤ ({1 + J, 1 + K} : Finset _).card + (T.image _).card := Finset.card_union_le _ _
      _ ≤ 2 + T.card := add_le_add Finset.card_le_two Finset.card_image_le
      _ ≤ 6 * d ^ 2 + 2 := by nlinarith
  · intro φ hφ
    rcases Finset.mem_union.1 hφ with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact AuxNs6298.aux_lem_337 aux_sym_5952 hp2
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨h_step_49863, h_step_14427, h_step_1565⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact AuxNs6298.matrix_det_ne_zero_lem_41 aux_sym_5952 hp2 (Finset.mem_filter.1 ht).2.1
  · intro α m _ hcomm hns hm1 h_step_23904 aux_sym_9897
    rcases hcomm with hc | ha
    · obtain ⟨x, y, rfl⟩ := AuxNs6298.zmod_eq_of_matrix_lem_2 aux_sym_5952 hc
      have hy : y ≠ 0 := by
        rintro rfl
        exact hns ⟨x, by simp⟩
      by_cases hx : x = 0
      · subst hx
        refine ⟨1 + K, by simp, ?_⟩
        simpa using h_step_25595 y
      · refine ⟨(-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + (x / y) • J,
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨x / y, ?_, rfl⟩),
          AuxNs6298.matrix_det_eq_zero_lem_14 aux_sym_5952 hy⟩
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨div_ne_zero hx hy, m, Finset.mem_Icc.2 ⟨hm1, h_step_23904⟩, (AuxNs6298.matrix_zmod_iff_lem hy _).1 aux_sym_9897⟩
    · exact ⟨1 + J, by simp, AuxNs6298.matrix_trace_eq_zero_of_zmod_lem aux_sym_5952 ha⟩

end AuxNs3019.AuxNs273
