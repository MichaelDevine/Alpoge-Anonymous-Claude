import Proofs.IntermediateField.IntermediateFieldMvpolyComplex3

set_option autoImplicit false
namespace AuxNs2186.AuxNs2934
open MvPolynomial IntermediateField Set

theorem aux_sym_5807 {σ σ' : ℕ} (h : σ ≤ σ') {k K : Type} [Field k] [Field K] [Algebra k K] (l : AuxNs345 σ k K) : AuxNs345 σ' k K := by
  obtain ⟨n, z, D, m, g, a, b, c, d, e⟩ := l
  exact ⟨n, z, D, m, g, a, b, c, d.trans h, e⟩

theorem aux_sym_23 {k : Type} [Field k] {N δ δ' : ℕ} (h : δ ≤ δ') {X : Set (Fin N → k)} (c : aux_sym_9017.AuxStruct27.AuxNs200 δ X) : aux_sym_9017.AuxStruct27.AuxNs200 δ' X :=
  Exists.imp (fun _ c => ⟨fun A hA => (c.1 A hA).trans h, c.2⟩) c

theorem aux_sym_94 {k : Type} [Field k] {N δ : ℕ} (σ : ℕ) {X : Set (Fin N → k)} (c : AuxNs2186.AuxNs4911 δ X) : AuxNs2186.AuxNs4911 (δ + σ) X := by
  obtain ⟨L, _, _, ξ, a, b, W, h1, h2, h3, h4, h5, aux_sym_10106⟩ := c
  have l := Nat.le_add_right δ σ
  refine ⟨L, inferInstance, inferInstance, ξ, Fin.append a fun _ => 0, b, W, h1, fun i => ?_, h3.trans l, h4.trans (le_antisymm ?_ ?_), h5, aux_sym_5807 l aux_sym_10106⟩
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

theorem aux_sym_8229 : AuxNs2186.auxDef_11075 := by
  rintro ⟨c, cc, bne⟩ ⟨G, cG, un⟩ aux_sym_10061
  obtain ⟨G', h_step_37611, aux_sym_3836⟩ := aux_sym_10061 c cc
  refine ⟨⟨fun σ => G (c σ + σ), cG.comp (Primrec.nat_add.to_comp.comp cc Computable.id), fun k _ _ _ σ N hN t ht K hK X hX on => ?_⟩,
    G', h_step_37611, fun k _ _ _ σ N hN t ht K hK X hX => ?_⟩
  · have l := Nat.le_add_left σ (c σ)
    exact un k (c σ + σ) N (hN.trans l) t ht K (hK.trans (Nat.cast_le.2 l)) X (aux_sym_23 l hX) (aux_sym_94 σ (bne σ k N hN X hX on))
  · obtain ⟨Z, aux_sym_7014, aux_sym_619, aux_sym_2634⟩ := aux_sym_3836 k σ N hN t ht K hK X hX
    refine ⟨Z, aux_sym_7014, aux_sym_619, fun Y hY => ?_⟩
    obtain ⟨i, e, l, l', u, n⟩ := aux_sym_2634 Y hY
    refine ⟨i, aux_sym_23 l u, fun o => ?_⟩
    obtain ⟨L, _, _, ξ, W, a, b, d, v⟩ := o
    exact n (bne e k N (hN.trans l') Y u ⟨L, inferInstance, inferInstance, ξ, W, a, b, d, aux_sym_5807 l' v⟩)
end AuxNs2186.AuxNs2934
