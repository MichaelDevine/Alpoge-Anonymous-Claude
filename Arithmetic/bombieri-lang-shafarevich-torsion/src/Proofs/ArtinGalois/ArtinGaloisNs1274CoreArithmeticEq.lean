import Proofs.ArtinGalois.UniformPoints2ArtinGaloisNs2372

set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs1274
open MvPolynomial IntermediateField Set

theorem core_arithmetic_eq_of_matrix_lem_476 {σ σ' : ℕ} (h : σ ≤ σ') {k K : Type} [Field k] [Field K] [Algebra k K] (l : CoreArithmeticNs172 σ k K) : CoreArithmeticNs172 σ' k K := by
  obtain ⟨n, z, D, m, g, a, b, c, d, e⟩ := l
  exact ⟨n, z, D, m, g, a, b, c, d.trans h, e⟩

theorem core_arithmetic_prop_lem_2 {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : UniformBounds.GeneralPosition.CutOutInWeight δ X) : UniformBounds.GeneralPosition.CutOutInWeight δ' X :=
  Exists.imp (fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩) c

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {k : Type} [Field k] {N δ : ℕ} (σ : ℕ) {X : Set (Fin N → k)} (c : UniformPoints2.Dominates δ X) : UniformPoints2.Dominates (δ + σ) X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := c
  have l := Nat.le_add_right δ σ
  refine ⟨L, inferInstance, inferInstance, ξ, Fin.append a fun _ => 0, b, W, h1, fun i => ?_, h3.trans l, h4.trans (le_antisymm ?_ ?_), h5, core_arithmetic_eq_of_matrix_lem_476 l core_arithmetic_eq_lem_23628⟩
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact (h2 j).trans l
    · rw [Fin.append_right, totalDegree_zero]
      exact Nat.zero_le _
  · exact adjoin.mono _ _ _ (range_subset_iff.2 fun j => ⟨Fin.castAdd σ j, by simp only [Fin.append_left]⟩)
  · refine adjoin_le_iff.2 (range_subset_iff.2 fun i => ?_)
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
      exact subset_adjoin _ _ ⟨j, rfl⟩
    · rw [Fin.append_right, map_zero, zero_div]
      exact IntermediateField.zero_mem _

theorem artin_galois_eq_lem_7742 : UniformPoints2.IsArtinGaloisEqPred1722 := by
  rintro ⟨c, cc, bne⟩ ⟨G, cG, un⟩ core_arithmetic_iff_lem_956
  obtain ⟨G', h_computable_hyp_64, IsNormLePred22⟩ := core_arithmetic_iff_lem_956 c cc
  refine ⟨⟨fun σ => G (c σ + σ), cG.comp (Primrec.nat_add.to_comp.comp cc Computable.id), fun k _ _ _ σ N hN t ht K hK X hX on => ?_⟩,
    G', h_computable_hyp_64, fun k _ _ _ σ N hN t ht K hK X hX => ?_⟩
  · have l := Nat.le_add_left σ (c σ)
    exact un k (c σ + σ) N (hN.trans l) t ht K (hK.trans (Nat.cast_le.2 l)) X (core_arithmetic_prop_lem_2 l hX) (matrix_linear_prop_of_mvpoly_poly_lem_2 σ (bne σ k N hN X hX on))
  · obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ := IsNormLePred22 k σ N hN t ht K hK X hX
    refine ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, fun Y hY => ?_⟩
    obtain ⟨i, e, l, l', u, n⟩ := matrix_linear_mem_lem_616 Y hY
    refine ⟨i, core_arithmetic_prop_lem_2 l u, fun o => ?_⟩
    obtain ⟨L, _, _, ξ, W, a, b, d, v⟩ := o
    exact n (bne e k N (hN.trans l') Y u ⟨L, inferInstance, inferInstance, ξ, W, a, b, d, core_arithmetic_eq_of_matrix_lem_476 l' v⟩)
end UniformPoints2.ArtinGaloisNs1274
