import Mathlib
import Proofs.Topology.ComplexFilterDistLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_1422.P

open Filter Topology UpperHalfPlane Metric AuxNs1651
open scoped MatrixGroups Modular

theorem aux_lem_4037 (hJ1 : aux_sym_6704) (hJ2 : aux_sym_2033) (h_step_20804 : aux_sym_2948) : aux_sym_2651 := by
  classical
  intro n V ⟨i, hi⟩
  obtain ⟨Y, aux_sym_9057, h_step_38856, h_step_9288, h_step_30529, -⟩ := h_step_20804.2 n V i hi
  choose h_step_55824 h_step_7135 aux_sym_5171 h_step_47046 h_step_45936 h_step_56111 h_step_31489 using h_step_20804.1 n V i hi
  let U : ℂ → Set ℂ := fun z0 => if h : z0 ∈ AuxNs14 then ball z0 (h_step_55824 z0 h) else Set.univ
  let K : Set ℂ := UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain Y
  have hK : IsCompact K :=
    (ModularGroup.isCompact_truncatedFundamentalDomain Y).image UpperHalfPlane.continuous_coe
  have h_step_31753 : K ⊆ AuxNs14 := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  obtain ⟨t, aux_sym_9582, hcov⟩ := hK.elim_nhds_subcover U (fun z0 h_step_18726 => by
    have h := h_step_31753 h_step_18726
    simp only [U, dif_pos h]
    exact ball_mem_nhds z0 (h_step_7135 z0 h))
  let aux_sym_3305 : ℂ → Set (AuxStruct203 n) := fun z0 => if h : z0 ∈ AuxNs14 then aux_sym_5171 z0 h else ∅
  refine ⟨aux_sym_9057 ∪ ⋃ z0 ∈ t, aux_sym_3305 z0, ?_, ?_, ⋃ z0 ∈ t, {x | x ∈ V.V ∧ x i = aux_sym_5590 z0}, ?_, ?_⟩
  · refine h_step_38856.union (t.finite_toSet.biUnion fun z0 _ => ?_)
    simp only [aux_sym_3305]
    split_ifs with h
    exacts [h_step_47046 z0 h, Set.finite_empty]
  · intro β hβ
    rcases hβ with hβ | hβ
    · exact (h_step_9288 β hβ).1
    · simp only [Set.mem_iUnion] at hβ
      obtain ⟨z0, -, hβ⟩ := hβ
      simp only [aux_sym_3305] at hβ
      split_ifs at hβ with h
      · exact h_step_45936 z0 h β hβ
      · exact absurd hβ (Set.notMem_empty _)
  · exact t.finite_toSet.biUnion fun z0 _ => V.fibre i hi (aux_sym_5590 z0)
  · intro x hx
    obtain ⟨h_step_23458, h_step_31128⟩ := hJ2 (x i)
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd h_step_23458
    have hτ : aux_sym_8934 (g • h_step_23458) = x i := by rw [(hJ1.2.1 g h_step_23458).1, h_step_31128]
    let z : Fin n → ℂ := fun k =>
      if k = i then ((g • h_step_23458 : ℍ) : ℂ) else ((Classical.choose (hJ2 (x k)) : ℍ) : ℂ)
    have h_step_44395 : ∀ k, z k ∈ AuxNs14 := by
      intro k
      simp only [z]
      split_ifs
      exacts [(g • h_step_23458).im_pos, (Classical.choose (hJ2 (x k))).im_pos]
    have h_step_14654 : aux_sym_3524 z = x := by
      funext k
      simp only [aux_sym_3524, z]
      split_ifs with hk
      · subst hk
        rw [complex_eq_lem_22, hτ]
      · rw [complex_eq_lem_22, Classical.choose_spec (hJ2 (x k))]
    have hzi : z i = ((g • h_step_23458 : ℍ) : ℂ) := by simp [z]
    have hxV : aux_sym_3524 z ∈ V.V := h_step_14654 ▸ hx
    have key : ∀ β : AuxStruct203 n, ∀ u ∈ R, ∀ γ : Fin n → SL(2, ℤ), z = aux_sym_47 γ (β.β u) →
        x ∈ aux_sym_3524 '' (β.β '' R) := by
      intro β u hu γ h
      refine ⟨β.β u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← h_step_14654, h, eq_of_complex_lem_811 hJ1 γ (fun k => mem_of_complex_lem_175 β (aux_subset_lem_185 hu) k)]
    by_cases hY : Y < (g • h_step_23458).im
    · obtain ⟨β, hβ, u, hu, γ, -, h⟩ := h_step_30529 z h_step_44395 hxV (by rw [hzi]; exact hY)
      exact Or.inr (Set.mem_biUnion (Or.inl hβ) (key β u hu γ h))
    · have h_step_48269 : ((g • h_step_23458 : ℍ) : ℂ) ∈ K := ⟨g • h_step_23458, ⟨hg, not_lt.mp hY⟩, rfl⟩
      have h0 := hcov h_step_48269
      simp only [Set.mem_iUnion] at h0
      obtain ⟨z0, h_step_10775, h_step_18726⟩ := h0
      have h_step_43521 := h_step_31753 (aux_sym_9582 z0 h_step_10775)
      simp only [U, dif_pos h_step_43521] at h_step_18726
      by_cases heq : ((g • h_step_23458 : ℍ) : ℂ) = z0
      · left
        exact Set.mem_biUnion h_step_10775 ⟨hx, by rw [← heq, complex_eq_lem_22, hτ]⟩
      · have h1 : 0 < ‖z i - z0‖ := by
          rw [hzi]
          exact norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        have h2 : ‖z i - z0‖ < h_step_55824 z0 h_step_43521 := by
          rw [hzi, ← dist_eq_norm]
          exact h_step_18726
        obtain ⟨β, hβ, u, hu, γ, -, h⟩ := h_step_56111 z0 h_step_43521 z h_step_44395 hxV h1 h2
        refine Or.inr (Set.mem_biUnion (Or.inr ?_) (key β u hu γ h))
        exact Set.mem_biUnion h_step_10775 (by simp only [aux_sym_3305, dif_pos h_step_43521]; exact hβ)

end aux_sym_1422.P
