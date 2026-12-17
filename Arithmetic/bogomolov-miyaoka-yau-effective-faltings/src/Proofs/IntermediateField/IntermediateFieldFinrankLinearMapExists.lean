import Proofs.IntermediateField.IntermediateFieldValuationMatrix4
import Proofs.IntermediateField.IntermediateFieldValuationNnreal

noncomputable section

namespace aux_sym_5167.AuxNs6225.Inter

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ] {t : Ω}

omit [Fintype ι] in
theorem AuxNs295.mono {Φ Φ' : Finset F} {s : ι → F} (h : AuxNs295 Φ s) (hΦ : Φ ⊆ Φ') : AuxNs295 Φ' s :=
  ⟨h.1, fun i j => hΦ (h.2 i j)⟩

theorem aux_lem_18817 {s : ι → F} (hs : s ≠ 0) : ∃ Φ, AuxNs295 Φ s :=
  ⟨Finset.univ.image fun p : ι × ι => s p.1 / s p.2, hs,
    fun i j => Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩

theorem aux_exists_lem_14 {s : ι → F} {s' : κ → F} (hs : s ≠ 0) (hs' : s' ≠ 0) : ∃ Φ, AuxNs295 Φ s ∧ AuxNs295 Φ s' := by
  obtain ⟨Φ, h⟩ := aux_lem_18817 hs
  obtain ⟨Φ', h'⟩ := aux_lem_18817 hs'
  exact ⟨Φ ∪ Φ', h.mono Finset.subset_union_left, h'.mono Finset.subset_union_right⟩

theorem aux_sym_8606.mono {Φ Φ' : Finset F} {s : ι → F} {σ : F} (h : aux_sym_8606 L t Φ' s σ) (hΦ : Φ ⊆ Φ') : aux_sym_8606 L t Φ s σ :=
  ⟨h.1, h.2.1, fun b => let ⟨S, M, r, h₁, h₂, h₃⟩ := h.2.2 b; ⟨S, M, r, h₁, h₂.mono hΦ, h₃⟩⟩

variable {K : Type} [Field K] [Algebra Ω K] {x : K} {B : AuxNs190 K →ₗ[ℚ] AuxNs190 K →ₗ[ℚ] ℝ}

theorem aux_lem_29859 {s : ι → K} (hs : s ≠ 0) : ∃ T : aux_sym_10109 K, T.1 = Finset.univ.image s ∧ aux_sym_205 s = Finsupp.single T 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  have h : ∃ a ∈ Finset.univ.image s, a ≠ 0 := ⟨s i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
  exact ⟨⟨_, h⟩, rfl, dif_pos h⟩

omit [Fintype ι] in
theorem ne_zero_of_ring_hom_lem_4 {F' : Type} [Field F'] (j : F →+* F') {s : ι → F} (hs : s ≠ 0) : j ∘ s ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  exact Function.ne_iff.2 ⟨i, (map_ne_zero j).2 hi⟩

theorem AuxNs2025.aux_sym_373 (h : AuxNs2025 L t x B) (C : Sub Ω x) {s : ι → C.F} {s' : κ → C.F} {Φ : Finset C.F} {σ : C.F}
    (hs : AuxNs295 Φ s) (hs' : AuxNs295 Φ s') (hσ : aux_sym_8606 L t Φ s σ) : finrank Ω⟮C.y⟯ C.F *
      B (aux_sym_205 (algebraMap C.F K ∘ s')) (aux_sym_205 (algebraMap C.F K ∘ s)) = Inter.aux_sym_373 L t s' s σ := by
  obtain ⟨T, hT, e⟩ := aux_lem_29859 (ne_zero_of_ring_hom_lem_4 (algebraMap C.F K) hs.1)
  obtain ⟨T', hT', e'⟩ := aux_lem_29859 (ne_zero_of_ring_hom_lem_4 (algebraMap C.F K) hs'.1)
  rw [e, e']
  exact h T' T C ι κ s s' Φ σ hT.symm hT'.symm hs hs' hσ

end aux_sym_5167.AuxNs6225.Inter
