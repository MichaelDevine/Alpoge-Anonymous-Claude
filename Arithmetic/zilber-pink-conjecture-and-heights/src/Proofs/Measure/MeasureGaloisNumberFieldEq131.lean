module
public import Proofs.Measure.MeasureGaloisNumberField339
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero9
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Finset.NnrealFinsetCardEq5
public import Proofs.Measure.MeasureZmodPrimeEq66
public import Proofs.Finset.NnrealFinsetCard19

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem AuxStruct302.finset_sum_eq_of_alg_hom_lem_5 {w : AuxNs1686 L} {sc : AuxStruct286} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {aux_sym_4014 : κ ⊕ ι → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.AuxStruct302 sc (κ ⊕ ι) aux_sym_4014 a o) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (hX : AuxNs2909 (fun t γ => X γ t)) :
    Λ.aux_sym_283 X = aux_sym_4518 Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ⊞₂
        aux_sym_4518 Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      AuxNs3846 (aux_sym_4518 Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∧
      aux_sym_2804 (aux_sym_4518 Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 =
        ∑ i, aux_sym_2804 (Λ.part (Sum.inr i) (X (Sum.inr i))) ^ 2 ∧
      aux_sym_2804 (Λ.aux_sym_283 X) ^ 2 = ∑ γ, aux_sym_2804 (Λ.part γ (X γ)) ^ 2 := by
  classical
  have hU := aux_iff_lem_1763.1 hX
  have hx : ∀ γ, AuxNs3846 (Λ.part γ (X γ)) ∧ aux_sym_34 (X γ) (Λ.part γ (X γ)) :=
    fun γ => ⟨Λ.aux_sym_3123 γ _ (hU.1 γ), Λ.fix γ _ (hU.1 γ)⟩
  haveI : w.W.IsDense := aux_sym_9833.Field.Ext.aux_lem_6289 w.toExt
  obtain ⟨𝒦, h_step_11735, hmem, hN⟩ := aux_mem_lem_1470 hU.2 hx
  have hA : aux_sym_4518 Finset.univ (fun α => Λ.part (Sum.inl α) (X (Sum.inl α))) ∈ 𝒦 :=
    h_step_11735.aux_mem_lem_868 fun α _ => hmem _
  have hB : aux_sym_4518 Finset.univ (fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) ∈ 𝒦 :=
    h_step_11735.aux_mem_lem_868 fun i _ => hmem _
  have hP : Λ.aux_sym_283 X ∈ 𝒦 := h_step_11735.aux_mem_lem_868 fun γ _ => hmem γ
  refine ⟨?_, hN _ hB, ?_, (aux_sym_9833.Field.AuxNs305.aux_sym_2044 (h := w.toAuxStruct6) hU.2 hx hx).2.1⟩
  · refine h_step_11735.ext hP (h_step_11735.box _ hA _ hB) fun z hz => ?_
    rw [h_step_11735.add _ hA _ hB z hz, aux_sym_9833.Field.AuxNs305.AuxNs1686.AuxStruct302.aux_sym_283, h_step_11735.sum_lem_175 hz fun γ _ => hmem γ, h_step_11735.sum_lem_175 hz fun α _ => hmem _,
      h_step_11735.sum_lem_175 hz fun i _ => hmem _, Fintype.sum_sum_type]
  · let v : κ ⊕ ι → w.W.M.F := Sum.elim (fun _ => 0) fun i => Λ.part (Sum.inr i) (X (Sum.inr i))
    have aux_sym_6589 : ∀ γ, AuxNs3846 (v γ) ∧ aux_sym_34 (X γ) (v γ) := by
      rintro (α | i)
      · exact ⟨aux_sym_4366.aux_sym_610, AuxNs423.aux_sym_10174 _⟩
      · exact hx _
    have h_step_6579 : ∀ γ, v γ ∈ 𝒦 := by
      rintro (α | i)
      · exact h_step_11735.zero
      · exact hmem _
    have h_step_13798 : aux_sym_4518 Finset.univ v = aux_sym_4518 Finset.univ (v ∘ Function.Embedding.inr) :=
      h_step_11735.finset_eq_lem_158 Function.Embedding.inr h_step_6579 (by
        rintro (α | i) h
        · rfl
        · exact absurd ⟨i, rfl⟩ h)
    have hr := (aux_sym_9833.Field.AuxNs305.aux_sym_2044 (h := w.toAuxStruct6) hU.2 aux_sym_6589 aux_sym_6589).2.1
    rw [h_step_13798, Fintype.sum_sum_type] at hr
    refine Eq.trans hr ?_
    simp [v, aux_sym_2804]

theorem AuxStruct302.finset_of_alg_hom_nnreal_lem {w : AuxNs1686 L} {sc : AuxStruct286} {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι]
    [DecidableEq ι] {aux_sym_4014 : κ ⊕ ι → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : (κ ⊕ ι) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {o : ℝ}
    (Λ : w.AuxStruct302 sc (κ ⊕ ι) aux_sym_4014 a o) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (hX : AuxNs2909 (fun t γ => X γ t))
    {aux_sym_2771 : Type} (Z : aux_sym_1797 → aux_sym_2771) (aux_sym_5944 : ∀ i, ∃ f : aux_sym_2771 → aux_sym_8728 w.D (aux_sym_4014 (Sum.inr i)), ∀ t, X (Sum.inr i) t = f (Z t)) :
    aux_sym_34 Z (aux_sym_4518 Finset.univ fun i => Λ.part (Sum.inr i) (X (Sum.inr i))) := by
  classical
  have hU := aux_iff_lem_1763.1 hX
  refine (aux_lem_5172 Z).1.aux_sym_4518 fun i _ => ?_
  obtain ⟨f, hf⟩ := aux_sym_5944 i
  exact (Λ.fix _ _ (hU.1 _)).mono fun t t' h => by rw [hf t, hf t', h]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs896
