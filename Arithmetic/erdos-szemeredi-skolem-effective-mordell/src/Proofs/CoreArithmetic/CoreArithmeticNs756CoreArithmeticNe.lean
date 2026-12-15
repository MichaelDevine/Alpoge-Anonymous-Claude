module
public import Proofs.AbelianHeights.SumProductFieldCoreArithmeticNs1810

@[expose] public section

noncomputable section
namespace Corollaries.SumProduct.CoreArithmeticNs756
open Finset Real
open scoped Classical

variable {Ω α γ : Type}

theorem core_arithmetic_ne_lem_216 [Nonempty α] (μ : CoreArithmeticNs1810 Ω) (hμ : μ.IsSumLePred20) (X : Ω → α) (W : Ω → γ) :
    ∃ m : γ → α, μ.normDef_24 (fun ω => X ω ≠ m (W ω)) ≤ (μ.IsSumEqPred W).normDef_24 (fun p => X p.1 ≠ X p.2) := by
  have hw := hμ.1
  obtain ⟨ArtinGaloisNs444, h_step_hyp_48220⟩ : ∃ ArtinGaloisNs444 : γ → ℝ, ∀ b, ArtinGaloisNs444 b = μ.normDef_24 fun ω => W ω = b := ⟨_, fun _ => rfl⟩
  obtain ⟨h_step_hyp_22276, h_step_hyp_52538⟩ : ∃ h_step_hyp_22276 : α → γ → ℝ, ∀ a b, h_step_hyp_22276 a b = μ.normDef_24 fun ω => X ω = a ∧ W ω = b :=
    ⟨_, fun _ _ => rfl⟩
  have hex : ∀ b, ∃ a : α, ∀ ω ∈ μ.supp, W ω = b → h_step_hyp_22276 (X ω) b ≤ h_step_hyp_22276 a b := by
    intro b
    by_cases h : ((μ.supp.filter fun ω => W ω = b).image X).Nonempty
    · obtain ⟨a, -, ha⟩ := Finset.exists_max_image _ (fun a => h_step_hyp_22276 a b) h
      exact ⟨a, fun ω hω hb => ha _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩))⟩
    · exact ⟨Classical.arbitrary α, fun ω hω hb =>
        absurd ⟨X ω, Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hω, hb⟩)⟩ h⟩
  choose m hm using hex
  refine ⟨m, ?_⟩
  have h_le_hyp_158 : ∀ a b, h_step_hyp_22276 a b ≤ ArtinGaloisNs444 b := fun a b => by
    rw [h_step_hyp_52538, h_step_hyp_48220]; unfold CoreArithmeticNs1810.normDef_24
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun ω h => by
      simp only [Finset.mem_filter] at h ⊢; exact ⟨h.1, h.2.2⟩) fun ω _ _ => hw ω
  have h_le_hyp_12392 : ∀ a b, 0 ≤ h_step_hyp_22276 a b := fun a b => by
    rw [h_step_hyp_52538]; exact Finset.sum_nonneg fun ω _ => hw ω
  have hinner : ∀ a b, (∑ ω' ∈ μ.supp, if W ω' = b ∧ X ω' ≠ a then μ.w ω' else 0) = ArtinGaloisNs444 b - h_step_hyp_22276 a b := by
    intro a b
    rw [h_step_hyp_48220, h_step_hyp_52538, CoreArithmeticNs1810.normDef_24, CoreArithmeticNs1810.normDef_24, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    by_cases h1 : W ω' = b <;> by_cases h2 : X ω' = a <;> simp [h1, h2]
  have h_step_hyp_19802 : (μ.IsSumEqPred W).normDef_24 (fun p => X p.1 ≠ X p.2) =
      ∑ ω ∈ μ.supp, μ.w ω / ArtinGaloisNs444 (W ω) * (ArtinGaloisNs444 (W ω) - h_step_hyp_22276 (X ω) (W ω)) := by
    unfold CoreArithmeticNs1810.normDef_24 CoreArithmeticNs1810.IsSumEqPred
    simp only
    rw [Finset.filter_filter, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [← hinner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω' _ => ?_
    rw [h_step_hyp_48220]
    simp only [eq_comm (a := W ω'), ne_comm (a := X ω')]
    split_ifs <;> ring
  rw [h_step_hyp_19802]
  calc μ.normDef_24 (fun ω => X ω ≠ m (W ω))
      = ∑ b ∈ μ.supp.image W, (ArtinGaloisNs444 b - h_step_hyp_22276 (m b) b) := by
        rw [CoreArithmeticNs1810.normDef_24, Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to (g := W)
          (t := μ.supp.image W) (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← hinner]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun ω _ => ?_
        by_cases h1 : W ω = b
        · subst h1; simp
        · simp [h1]
    _ ≤ ∑ b ∈ μ.supp.image W, ∑ ω ∈ μ.supp with W ω = b, μ.w ω / ArtinGaloisNs444 b * (ArtinGaloisNs444 b - h_step_hyp_22276 (m b) b) := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [← Finset.sum_mul, ← Finset.sum_div]
        have finrank_le_lem_260 : ∑ ω ∈ μ.supp with W ω = b, μ.w ω = ArtinGaloisNs444 b := by rw [h_step_hyp_48220, CoreArithmeticNs1810.normDef_24]
        rw [finrank_le_lem_260]
        rcases (h_le_hyp_12392 (m b) b).trans (h_le_hyp_158 (m b) b) |>.eq_or_lt with h0 | h0
        · have := h_le_hyp_158 (m b) b
          rw [← h0] at this ⊢
          have h' : h_step_hyp_22276 (m b) b = 0 := le_antisymm this (h_le_hyp_12392 _ _)
          rw [h']; simp
        · rw [div_self h0.ne', one_mul]
    _ = ∑ ω ∈ μ.supp, μ.w ω / ArtinGaloisNs444 (W ω) * (ArtinGaloisNs444 (W ω) - h_step_hyp_22276 (m (W ω)) (W ω)) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := W) (t := μ.supp.image W)
          (fun ω hω => Finset.mem_image_of_mem W hω)]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun ω hω => ?_
        rw [(Finset.mem_filter.mp hω).2]
    _ ≤ _ := by
        refine Finset.sum_le_sum fun ω hω => ?_
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw ω) ((h_le_hyp_12392 (X ω) (W ω)).trans (h_le_hyp_158 _ _)))
        linarith [hm (W ω) ω hω rfl]

end Corollaries.SumProduct.CoreArithmeticNs756
