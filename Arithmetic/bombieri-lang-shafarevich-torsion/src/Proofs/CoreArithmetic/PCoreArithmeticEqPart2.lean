import Mathlib
import Proofs.CoreArithmetic.CoreArithmeticNs888ExpNormLt

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PolynomialRingsNs360.P

open Filter Topology UpperHalfPlane Metric CoreArithmeticNs888
open scoped MatrixGroups Modular

theorem core_arithmetic_eq_lem_3058 (hJ1 : ConvexMeasureNs1344) (hJ2 : CoreArithmeticNs820) (h_step_hyp_23492 : CoreArithmeticNs1156) : PolynomialRingsNs612 := by
  classical
  intro n V ⟨i, hi⟩
  obtain ⟨Y, matrixDetMatrixDef_18, h_step_hyp_43980, h_step_hyp_10572, h_step_hyp_34638, -⟩ := h_step_hyp_23492.2 n V i hi
  choose h_step_hyp_63054 h_step_hyp_8116 ArtinGaloisNs1484 h_step_hyp_53140 h_step_hyp_51878 h_step_hyp_63360 h_step_hyp_35694 using h_step_hyp_23492.1 n V i hi
  let U : ℂ → Set ℂ := fun z0 => if h : z0 ∈ MatrixLinearNs4 then ball z0 (h_step_hyp_63054 z0 h) else Set.univ
  let K : Set ℂ := UpperHalfPlane.coe '' ModularGroup.truncatedFundamentalDomain Y
  have hK : IsCompact K :=
    (ModularGroup.isCompact_truncatedFundamentalDomain Y).image UpperHalfPlane.continuous_coe
  have h_step_hyp_35992 : K ⊆ MatrixLinearNs4 := by
    rintro _ ⟨τ, -, rfl⟩
    exact τ.im_pos
  obtain ⟨t, cardSumDef_10, hcov⟩ := hK.elim_nhds_subcover U (fun z0 h_step_hyp_21172 => by
    have h := h_step_hyp_35992 h_step_hyp_21172
    simp only [U, dif_pos h]
    exact ball_mem_nhds z0 (h_step_hyp_8116 z0 h))
  let CoreArithmeticNs1276 : ℂ → Set (ArtinGaloisNs1844 n) := fun z0 => if h : z0 ∈ MatrixLinearNs4 then ArtinGaloisNs1484 z0 h else ∅
  refine ⟨matrixDetMatrixDef_18 ∪ ⋃ z0 ∈ t, CoreArithmeticNs1276 z0, ?_, ?_, ⋃ z0 ∈ t, {x | x ∈ V.V ∧ x i = artinGaloisDef_834 z0}, ?_, ?_⟩
  · refine h_step_hyp_43980.union (t.finite_toSet.biUnion fun z0 _ => ?_)
    simp only [CoreArithmeticNs1276]
    split_ifs with h
    exacts [h_step_hyp_53140 z0 h, Set.finite_empty]
  · intro β hβ
    rcases hβ with hβ | hβ
    · exact (h_step_hyp_10572 β hβ).1
    · simp only [Set.mem_iUnion] at hβ
      obtain ⟨z0, -, hβ⟩ := hβ
      simp only [CoreArithmeticNs1276] at hβ
      split_ifs at hβ with h
      · exact h_step_hyp_51878 z0 h β hβ
      · exact absurd hβ (Set.notMem_empty _)
  · exact t.finite_toSet.biUnion fun z0 _ => V.fibre i hi (artinGaloisDef_834 z0)
  · intro x hx
    obtain ⟨h_lt_hyp_930, h_le_hyp_8702⟩ := hJ2 (x i)
    obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd h_lt_hyp_930
    have hτ : discrDef_12 (g • h_lt_hyp_930) = x i := by rw [(hJ1.2.1 g h_lt_hyp_930).1, h_le_hyp_8702]
    let z : Fin n → ℂ := fun k =>
      if k = i then ((g • h_lt_hyp_930 : ℍ) : ℂ) else ((Classical.choose (hJ2 (x k)) : ℍ) : ℂ)
    have h_mem_hyp_3410 : ∀ k, z k ∈ MatrixLinearNs4 := by
      intro k
      simp only [z]
      split_ifs
      exacts [(g • h_lt_hyp_930).im_pos, (Classical.choose (hJ2 (x k))).im_pos]
    have h_step_hyp_16642 : artinGaloisDef_534 z = x := by
      funext k
      simp only [artinGaloisDef_534, z]
      split_ifs with hk
      · subst hk
        rw [norm_iff_lem_6, hτ]
      · rw [norm_iff_lem_6, Classical.choose_spec (hJ2 (x k))]
    have hzi : z i = ((g • h_lt_hyp_930 : ℍ) : ℂ) := by simp [z]
    have hxV : artinGaloisDef_534 z ∈ V.V := h_step_hyp_16642 ▸ hx
    have key : ∀ β : ArtinGaloisNs1844 n, ∀ u ∈ R, ∀ γ : Fin n → SL(2, ℤ), z = arithmeticAction γ (β.β u) →
        x ∈ artinGaloisDef_534 '' (β.β '' R) := by
      intro β u hu γ h
      refine ⟨β.β u, ⟨u, hu, rfl⟩, ?_⟩
      rw [← h_step_hyp_16642, h, core_arithmetic_eq_lem_19118 hJ1 γ (fun k => core_arithmetic_mem_lem_1152 β (artin_galois_le_lem_3008 hu) k)]
    by_cases hY : Y < (g • h_lt_hyp_930).im
    · obtain ⟨β, hβ, u, hu, γ, -, h⟩ := h_step_hyp_34638 z h_mem_hyp_3410 hxV (by rw [hzi]; exact hY)
      exact Or.inr (Set.mem_biUnion (Or.inl hβ) (key β u hu γ h))
    · have h_mem_hyp_3770 : ((g • h_lt_hyp_930 : ℍ) : ℂ) ∈ K := ⟨g • h_lt_hyp_930, ⟨hg, not_lt.mp hY⟩, rfl⟩
      have h0 := hcov h_mem_hyp_3770
      simp only [Set.mem_iUnion] at h0
      obtain ⟨z0, h_step_hyp_12224, h_step_hyp_21172⟩ := h0
      have h_eq_hyp_7592 := h_step_hyp_35992 (cardSumDef_10 z0 h_step_hyp_12224)
      simp only [U, dif_pos h_eq_hyp_7592] at h_step_hyp_21172
      by_cases heq : ((g • h_lt_hyp_930 : ℍ) : ℂ) = z0
      · left
        exact Set.mem_biUnion h_step_hyp_12224 ⟨hx, by rw [← heq, norm_iff_lem_6, hτ]⟩
      · have h1 : 0 < ‖z i - z0‖ := by
          rw [hzi]
          exact norm_pos_iff.mpr (sub_ne_zero.mpr heq)
        have h2 : ‖z i - z0‖ < h_step_hyp_63054 z0 h_eq_hyp_7592 := by
          rw [hzi, ← dist_eq_norm]
          exact h_step_hyp_21172
        obtain ⟨β, hβ, u, hu, γ, -, h⟩ := h_step_hyp_63360 z0 h_eq_hyp_7592 z h_mem_hyp_3410 hxV h1 h2
        refine Or.inr (Set.mem_biUnion (Or.inr ?_) (key β u hu γ h))
        exact Set.mem_biUnion h_step_hyp_12224 (by simp only [CoreArithmeticNs1276, dif_pos h_eq_hyp_7592]; exact hβ)

end PolynomialRingsNs360.P
