module
public import Proofs.MatrixLinear.ConvexMeasureNs62PolynomialRingsNe
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearIff
public import Proofs.CombinatoricsGraph.ConvexMeasureNs62MatrixCardZmod

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Matrix
open scoped Classical

theorem combinatorics_graph_ne_lem_16 : IsMatrixDetPrimeExistsPred := by
  intro p _ J d matrix_eq_zero_lem_168 hp hd
  have hp2 : p ≠ 2 := by omega
  obtain ⟨K, h_det_ne_zero_hyp_10, h_step_hyp_28052, h_step_hyp_56346, h_step_hyp_16386, h_step_hyp_1804, h_step_hyp_28968⟩ := MatrixLinearNs2686.zmod_eq_zero_of_matrix_det_lem matrix_eq_zero_lem_168 hp
  refine ⟨⟨K, h_det_ne_zero_hyp_10, h_step_hyp_28052⟩, ?_⟩
  set T : Finset (ZMod p) := Finset.univ.filter (fun t : ZMod p => t ≠ 0 ∧
    ∃ m ∈ Finset.Icc 1 d, IsZmodMatrixZmodExistsPred ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) with hT
  refine ⟨{1 + J, 1 + K} ∪ T.image (fun t => (-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + t • J), ?_, ?_, ?_⟩
  · have hTcard : T.card ≤ d * (6 * d) := by
      have hsub : T ⊆ (Finset.Icc 1 d).biUnion (fun m => Finset.univ.filter fun t : ZMod p =>
          IsZmodMatrixZmodExistsPred ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))) := by
        intro t ht
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and] at ht
        obtain ⟨_, m, hm, hs⟩ := ht
        exact Finset.mem_biUnion.2 ⟨m, hm, by simpa using hs⟩
      have core_arithmetic_le_lem_6836 : ∀ m ∈ Finset.Icc 1 d, (Finset.univ.filter fun t : ZMod p =>
          IsZmodMatrixZmodExistsPred ((t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ (6 * m))).card ≤ 6 * d := by
        intro m hm
        rw [Finset.mem_Icc] at hm
        exact (MatrixLinearNs2686.matrix_card_zmod_le_lem matrix_eq_zero_lem_168 hp2 (by omega) (by omega)).trans (by omega)
      calc T.card ≤ _ := Finset.card_le_card hsub
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ Finset.Icc 1 d, 6 * d := Finset.sum_le_sum core_arithmetic_le_lem_6836
        _ = d * (6 * d) := by simp
    calc _ ≤ ({1 + J, 1 + K} : Finset _).card + (T.image _).card := Finset.card_union_le _ _
      _ ≤ 2 + T.card := add_le_add Finset.card_le_two Finset.card_image_le
      _ ≤ 6 * d ^ 2 + 2 := by nlinarith
  · intro φ hφ
    rcases Finset.mem_union.1 hφ with h | h
    · rcases Finset.mem_insert.1 h with rfl | h
      · exact MatrixLinearNs2686.det_ne_zero_lem matrix_eq_zero_lem_168 hp2
      · rw [Finset.mem_singleton] at h
        subst h
        exact ⟨h_step_hyp_56346, h_step_hyp_16386, h_step_hyp_1804⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      exact MatrixLinearNs2686.matrix_det_zmod_ne_zero_lem_16 matrix_eq_zero_lem_168 hp2 (Finset.mem_filter.1 ht).2.1
  · intro α m _ hcomm hns hm1 h_finrank_le_hyp_74 mvpoly_poly_supp_mem_lem_114
    rcases hcomm with hc | ha
    · obtain ⟨x, y, rfl⟩ := MatrixLinearNs2686.zmod_eq_of_matrix_lem matrix_eq_zero_lem_168 hc
      have hy : y ≠ 0 := by
        rintro rfl
        exact hns ⟨x, by simp⟩
      by_cases hx : x = 0
      · subst hx
        refine ⟨1 + K, by simp, ?_⟩
        simpa using h_step_hyp_28968 y
      · refine ⟨(-J.det) • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + (x / y) • J,
          Finset.mem_union_right _ (Finset.mem_image.2 ⟨x / y, ?_, rfl⟩),
          MatrixLinearNs2686.matrix_det_zmod_eq_zero_lem_4 matrix_eq_zero_lem_168 hy⟩
        simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨div_ne_zero hx hy, m, Finset.mem_Icc.2 ⟨hm1, h_finrank_le_hyp_74⟩, (MatrixLinearNs2686.matrix_zmod_iff_lem_26 hy _).1 mvpoly_poly_supp_mem_lem_114⟩
    · exact ⟨1 + J, by simp, MatrixLinearNs2686.matrix_linear_eq_zero_of_matrix_zmod_lem_4 matrix_eq_zero_lem_168 ha⟩

end Corollaries.ConvexMeasureNs62
