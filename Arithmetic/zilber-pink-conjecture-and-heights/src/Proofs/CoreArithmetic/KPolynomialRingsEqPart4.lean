import Mathlib
import Proofs.ComplexAnalytic.OptimalSubvarietiesComplexAnalytic96

set_option autoImplicit false

namespace OptimalSubvarieties.K

open Topology Filter

theorem polynomial_rings_eq_lem_5622 : OptimalSubvarieties.IsConvexMeasureExistsPred102 := by
  intro κ _ D 𝓕 h_step_hyp_48892 h_step_hyp_3686 h𝓕 hA
  classical
  let W : ((κ → ℂ) → ℂ) → Set (κ → ℂ) := fun f =>
    if ∀ w ∈ D, f w = 0 then Set.univ else (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ
  have h_eq_hyp_8942 : ∀ f ∈ 𝓕, IsOpen (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact isOpen_univ
    · simp only [W, if_neg h]
      exact ((hA f hf).continuousOn.isOpen_inter_preimage h_step_hyp_48892 isOpen_compl_singleton).union
        isClosed_closure.isOpen_compl
  have h_nat_deg_eq_hyp : ∀ f ∈ 𝓕, Dense (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact dense_univ
    · simp only [W, if_neg h]
      rw [dense_iff_inter_open]
      intro V hVo h_nonempty_hyp_18
      by_cases hV : (V ∩ (closure D)ᶜ).Nonempty
      · obtain ⟨v, hv1, matrix_linear_eq_lem_4296⟩ := hV
        exact ⟨v, hv1, Or.inr matrix_linear_eq_lem_4296⟩
      · obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h_nonempty_hyp_18
        have hvc : v ∈ closure D := by
          by_contra hc
          exact hV ⟨v, core_arithmetic_eq_lem_15176, hc⟩
        obtain ⟨z, hzV, h_step_hyp_12788⟩ := (mem_closure_iff.mp hvc) V hVo core_arithmetic_eq_lem_15176
        by_contra hno
        have h_val_hyp_210 : ∀ x ∈ V, x ∉ (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ := fun x hx hx' => hno ⟨x, hx, hx'⟩
        have witt_subspace_eq_zero_lem_174 : f =ᶠ[𝓝 z] 0 := by
          filter_upwards [(hVo.inter h_step_hyp_48892).mem_nhds ⟨hzV, h_step_hyp_12788⟩] with w hw
          by_contra hfw
          exact h_val_hyp_210 w hw.1 (Or.inl ⟨hw.2, hfw⟩)
        exact h fun w hw => (hA f hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_step_hyp_3686.isPreconnected h_step_hyp_12788 witt_subspace_eq_zero_lem_174 hw
  have hS : (W '' 𝓕).Countable := h𝓕.image _
  have hden := dense_sInter_of_isOpen (S := W '' 𝓕) (by rintro _ ⟨f, hf, rfl⟩; exact h_eq_hyp_8942 f hf) hS
    (by rintro _ ⟨f, hf, rfl⟩; exact h_nat_deg_eq_hyp f hf)
  obtain ⟨w, h_mem_hyp_2902, h_step_hyp_60128⟩ := hden.inter_open_nonempty D h_step_hyp_48892 h_step_hyp_3686.nonempty
  refine ⟨w, h_mem_hyp_2902, fun f hf hfw w' hw' => ?_⟩
  have h_le_hyp_4532 : w ∈ W f := Set.mem_sInter.mp h_step_hyp_60128 _ ⟨f, hf, rfl⟩
  by_contra coeff_ne_zero_of_val_lem
  have h : ¬ ∀ w ∈ D, f w = 0 := fun h => coeff_ne_zero_of_val_lem (h w' hw')
  simp only [W, if_neg h] at h_le_hyp_4532
  rcases h_le_hyp_4532 with ⟨_, hfne⟩ | hc
  · exact hfne hfw
  · exact hc (subset_closure h_mem_hyp_2902)

end OptimalSubvarieties.K
