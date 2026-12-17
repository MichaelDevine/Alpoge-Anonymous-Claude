import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixDet114

set_option autoImplicit false

namespace aux_sym_2832.K

open Topology Filter

theorem aux_sym_8372 : aux_sym_2832.auxDef_8819 := by
  intro κ _ D 𝓕 h_step_43265 h_step_3241 h𝓕 hA
  classical
  let W : ((κ → ℂ) → ℂ) → Set (κ → ℂ) := fun f =>
    if ∀ w ∈ D, f w = 0 then Set.univ else (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ
  have h_step_51250 : ∀ f ∈ 𝓕, IsOpen (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact isOpen_univ
    · simp only [W, if_neg h]
      exact ((hA f hf).continuousOn.isOpen_inter_preimage h_step_43265 isOpen_compl_singleton).union
        isClosed_closure.isOpen_compl
  have h_step_2235 : ∀ f ∈ 𝓕, Dense (W f) := by
    intro f hf
    by_cases h : ∀ w ∈ D, f w = 0
    · simp only [W, if_pos h]
      exact dense_univ
    · simp only [W, if_neg h]
      rw [dense_iff_inter_open]
      intro V hVo h_step_30291
      by_cases hV : (V ∩ (closure D)ᶜ).Nonempty
      · obtain ⟨v, hv1, aux_sym_3543⟩ := hV
        exact ⟨v, hv1, Or.inr aux_sym_3543⟩
      · obtain ⟨v, aux_sym_6589⟩ := h_step_30291
        have hvc : v ∈ closure D := by
          by_contra hc
          exact hV ⟨v, aux_sym_6589, hc⟩
        obtain ⟨z, hzV, h_step_11302⟩ := (mem_closure_iff.mp hvc) V hVo aux_sym_6589
        by_contra hno
        have h_step_37749 : ∀ x ∈ V, x ∉ (D ∩ f ⁻¹' {0}ᶜ) ∪ (closure D)ᶜ := fun x hx hx' => hno ⟨x, hx, hx'⟩
        have aux_sym_6647 : f =ᶠ[𝓝 z] 0 := by
          filter_upwards [(hVo.inter h_step_43265).mem_nhds ⟨hzV, h_step_11302⟩] with w hw
          by_contra hfw
          exact h_step_37749 w hw.1 (Or.inl ⟨hw.2, hfw⟩)
        exact h fun w hw => (hA f hf).eqOn_zero_of_preconnected_of_eventuallyEq_zero h_step_3241.isPreconnected h_step_11302 aux_sym_6647 hw
  have hS : (W '' 𝓕).Countable := h𝓕.image _
  have hden := dense_sInter_of_isOpen (S := W '' 𝓕) (by rintro _ ⟨f, hf, rfl⟩; exact h_step_51250 f hf) hS
    (by rintro _ ⟨f, hf, rfl⟩; exact h_step_2235 f hf)
  obtain ⟨w, h_step_37703, h_step_53232⟩ := hden.inter_open_nonempty D h_step_43265 h_step_3241.nonempty
  refine ⟨w, h_step_37703, fun f hf hfw w' hw' => ?_⟩
  have h_step_16462 : w ∈ W f := Set.mem_sInter.mp h_step_53232 _ ⟨f, hf, rfl⟩
  by_contra aux_sym_8036
  have h : ¬ ∀ w ∈ D, f w = 0 := fun h => aux_sym_8036 (h w' hw')
  simp only [W, if_neg h] at h_step_16462
  rcases h_step_16462 with ⟨_, hfne⟩ | hc
  · exact hfne hfw
  · exact hc (subset_closure h_step_37703)

end aux_sym_2832.K
