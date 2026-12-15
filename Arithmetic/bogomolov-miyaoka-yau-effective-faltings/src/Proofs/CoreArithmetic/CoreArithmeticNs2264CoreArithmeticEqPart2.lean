import Proofs.MatrixLinear.CoreArithmeticNs2264FinrankLinIndep
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264

open Module Finset
open scoped NNReal Classical

theorem core_arithmetic_eq_lem_23590 : IsMatrixLinearEqPred1372 := by
  intro hA hM hSt h_det_hyp_42 hR hP h_val_hyp_196 hQ hT h_step_hyp_58844 hD h_step_hyp_52054 L Ω F _ _ _ _ _ _ t hb hg C h_eq_hyp_6070 b r q c hq
  have matrixLinearDef_444 := hA.mean L Ω t hb
  obtain ⟨S, M, hm, h_step_hyp_22738, hk⟩ := hSt L Ω F t hb hg C b
  obtain ⟨N₀, h0⟩ := hQ L Ω F t hb hg C b S M hm h_step_hyp_22738 hk
  have hc : ∀ β : S.CoreArithmeticNs3758, ∃ x : Ω, β ∈ S.convexMeasureDef_14 → M.par β * M.par (S.matrix_linear_eq_lem_3368 β) = algebraMap Ω F x := fun β => by
    by_cases h : β ∈ S.convexMeasureDef_14
    · obtain ⟨x, -, -, hx⟩ := (hm.par β).2.2 h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose x hx using hc
  obtain ⟨N', hle, hmem, -⟩ := matrixLinearDef_444.level N₀ (univ.image c ∪ S.convexMeasureDef_14.image x)
  have hq' : IsMatrixLinearLePred32 C b M N' := fun γ h1 h2 => h0 γ h1 fun a ha => h2 a (hle ha)
  obtain ⟨e, u, ζ, γ, ht⟩ := (hT L Ω t hb C.N N' b).1
  obtain ⟨G, h_step_hyp_26672, hlen⟩ := h_step_hyp_58844 L Ω F t hb hg C b S M hm h_step_hyp_22738 hk γ ht.core_arithmetic_exists_lem_1016
  obtain ⟨⟨lam, D, hch⟩, h_step_hyp_58940⟩ := hD L Ω F t hb hg C b S M hm h_step_hyp_22738 hk N' e u ζ γ G hq' ht h_step_hyp_26672 hlen fun β hβ =>
    ⟨x β, hmem _ (mem_union_right _ (mem_image_of_mem _ hβ)), hx β hβ⟩
  obtain ⟨e1, e2⟩ := h_step_hyp_52054 L Ω F t hb hg C b S M hm h_step_hyp_22738 hk N' e u ζ γ G r q c ht (by simpa using h_step_hyp_26672 1)
    (hR L S G e ζ lam D).1 hq fun j => hmem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
  have hu := (matrixLinearDef_444.deriv_norm_eventually_lem C.N b).1
  have hδ := (h_det_hyp_42 L Ω F t hb hg C).2.1 b S M hm h_step_hyp_22738
  have hl : ∀ β ∈ S.convexMeasureDef_14, 0 ≤ M.mvpolyPolySuppDef β := fun β hβ =>
    ((hM.coord L Ω F t hb C.X b S M hm.pre β).2.2.2 hβ).1.le
  have prop_fld_1244 : 0 ≤ delta L C.X b.1 := hδ ▸ div_nonneg (sum_nonneg hl) zero_le_two
  have h_cont_hyp_126 := (hP L S G e ζ lam D).1
  refine ⟨fun p hp => ⟨S, M, hm, h_step_hyp_22738, .inl ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun i => ?_, by simpa using hp⟩⟩, prop_fld_1244,
    ?_, fun h_step_hyp_23802 => ?_⟩
  · simpa using (h_step_hyp_22738.1 i).1
  · rw [← e1, ← e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h_cont_hyp_126 hu.le
  have IsPolyCoeffNatDegLePred6 : ∑ i, S.d i = 2 * genus Ω F - 2 := hM.degree L Ω F t hb C.X b S M hm.pre
  obtain ⟨h_eq_hyp_8302, h2⟩ := h_val_hyp_196 L S G e ζ lam D (by rw [IsPolyCoeffNatDegLePred6]; omega) (by
    by_contra h
    push Not at h
    exact h_step_hyp_23802 (h_step_hyp_58940 h.1 h.2))
  rw [← e1]
  refine ⟨fun p hp => ⟨S, M, hm, h_step_hyp_22738, ?_⟩, ?_⟩
  · rcases h_eq_hyp_8302 with ⟨τ, h1, h3, h4⟩ | ⟨β, hβ, h1, h3, h4⟩
    · refine .inl ⟨τ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [sum_mul] at h5
      rw [sum_congr rfl fun β hβ => show (2 * τ β - τ β ^ 2) * M.log_card_sum_le_lem β / 2 =
        (2 * τ β - τ β ^ 2) * coeffAbsSumDef S e lam β / 2 * b.tensor_liouville_prop_lem_2 C.N by rw [hch β hβ]; ring]
      linarith
    · refine .inr ⟨β, hβ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [hch β hβ]
      linarith
  · have h_ne_zero_hyp_1368 : 0 ≤ G.A e ζ := by
      unfold MatrixLinearNs34.A submoduleSumSubmoduleDef
      positivity
    rcases h2 with h | ⟨β, hβ, h⟩
    · have := mul_le_mul_of_nonneg_right h hu.le
      linarith
    · have hn := (mem_filter.1 hβ).1
      have hf := (mem_filter.1 (((hM.skel L S).2.2.2.2.1 h_step_hyp_22738 β hn).2 hβ).2).1
      have h1 := single_le_sum hl hn
      have h3 := single_le_sum hl hf
      have h4 := mul_le_mul_of_nonneg_right h hu.le
      have h5 := mul_nonneg h_ne_zero_hyp_1368 hu.le
      rw [← hch β hβ, ComplexAnalyticNs64.log_card_sum_le_lem] at h4
      rw [hδ, ComplexAnalyticNs64.matrix_linear_eq_lem_60]
      linarith

end Arithmetic2.CoreArithmeticNs3662.CoreArithmeticNs2264
