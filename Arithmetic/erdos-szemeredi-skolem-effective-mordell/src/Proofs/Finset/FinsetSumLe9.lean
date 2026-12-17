module
public import Proofs.NumberField.NumberFieldPlaceFinrankDefs2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6261.FinsetSumNs3
open Finset Real
open scoped Classical

variable {Ω α γ : Type}

theorem aux_le_lem_9748 [Nonempty α] (μ : aux_sym_4778 Ω) (hμ : μ.sumDef_69) (X : Ω → α) (W : Ω → γ) :
    ∃ m : γ → α, μ.aux_sym_10912 (fun ω => X ω ≠ m (W ω)) ≤ (μ.aux_decl_2 W).aux_sym_10912 (fun p => X p.1 ≠ X p.2) := by
  have hw := hμ.1
  obtain ⟨aux_sym_1448, h_step_42658⟩ : ∃ aux_sym_1448 : γ → ℝ, ∀ b, aux_sym_1448 b = μ.aux_sym_10912 fun ω => W ω = b := ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_19702, h_step_46505⟩ : ∃ h_step_19702 : α → γ → ℝ, ∀ a b, h_step_19702 a b = μ.aux_sym_10912 fun ω => X ω = a ∧ W ω = b :=
    ⟨_, fun _ _ => rfl⟩
  have hex : ∀ b, ∃ a : α, ∀ ω ∈ μ.supp, W ω = b → h_step_19702 (X ω) b ≤ h_step_19702 a b := by
    intro b
    by_cases h : ((μ.supp.filter fun ω => W ω = b).image X).Nonempty
    · obtain ⟨a, -, ha⟩ := Finset.exists_max_image _ (fun a => h_step_19702 a b) h
      exact ⟨a, fun ω hω hb => ha _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩))⟩
    · exact ⟨Classical.arbitrary α, fun ω hω hb =>
        absurd ⟨X ω, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩)⟩ h⟩
  choose m hm using hex
  refine ⟨m, ?_⟩
  have h_step_599 : ∀ a b, h_step_19702 a b ≤ aux_sym_1448 b := fun a b => by
    rw [h_step_46505, h_step_42658]; unfold aux_sym_4778.aux_sym_10912
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun ω h => by
      simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) fun ω _ _ => hw ω
  have h_step_44468 : ∀ a b, 0 ≤ h_step_19702 a b := fun a b => by
    rw [h_step_46505]; exact Finset.sum_nonneg fun ω _ => hw ω
  have hinner : ∀ a b, (∑ ω' ∈ μ.supp, if W ω' = b ∧ X ω' ≠ a then μ.w ω' else 0) = aux_sym_1448 b - h_step_19702 a b := by
    intro a b
    rw [h_step_42658, h_step_46505, aux_sym_4778.aux_sym_10912, aux_sym_4778.aux_sym_10912, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases h1 : W ω' = b <;> by_cases h2 : X ω' = a <;> simp [h1, h2]
  have h_step_17527 : (μ.aux_decl_2 W).aux_sym_10912 (fun p => X p.1 ≠ X p.2) =
      ∑ ω ∈ μ.supp, μ.w ω / aux_sym_1448 (W ω) * (aux_sym_1448 (W ω) - h_step_19702 (X ω) (W ω)) := by
    unfold aux_sym_4778.aux_sym_10912 aux_sym_4778.aux_decl_2
    simp only
    rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [h_step_42658]
    simp only [eq_comm (a := W ω'), ne_comm (a := X ω')]
    split_ifs <;> ring
  rw [h_step_17527]
  calc μ.aux_sym_10912 (fun ω => X ω ≠ m (W ω))
      = ∑ b ∈ μ.supp.image W, (aux_sym_1448 b - h_step_19702 (m b) b) := by
        rw [aux_sym_4778.aux_sym_10912, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := W)
          (t := μ.supp.image W) (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hinner]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h1 : W ω = b
        · subst h1; simp
        · simp [h1]
    _ ≤ ∑ b ∈ μ.supp.image W, ∑ ω ∈ μ.supp with W ω = b, μ.w ω / aux_sym_1448 b * (aux_sym_1448 b - h_step_19702 (m b) b) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have aux_sym_8090 : ∑ ω ∈ μ.supp with W ω = b, μ.w ω = aux_sym_1448 b := by rw [h_step_42658, aux_sym_4778.aux_sym_10912]
        rw [aux_sym_8090]
        rcases (h_step_44468 (m b) b).trans (h_step_599 (m b) b) |>.eq_or_lt with h0 | h0
        · have := h_step_599 (m b) b
          rw [← h0] at this ⊢
          have h' : h_step_19702 (m b) b = 0 := le_antisymm this (h_step_44468 _ _)
          rw [h']; simp
        · rw [div_self h0.ne', one_mul]
    _ = ∑ ω ∈ μ.supp, μ.w ω / aux_sym_1448 (W ω) * (aux_sym_1448 (W ω) - h_step_19702 (m (W ω)) (W ω)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := W) (t := μ.supp.image W)
          (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ω hω => ?_
        rw [(Finset.mem_filter.mp hω).2]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun ω hω => ?_
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw ω) ((h_step_44468 (X ω) (W ω)).trans (h_step_599 _ _)))
        linarith [hm (W ω) ω hω rfl]

end AuxNs3019.AuxNs6261.FinsetSumNs3
