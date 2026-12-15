import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem combinatorics_graph_eq_lem_6264 : IsArtinGaloisEqPred1756 := by
  intro G K hT hP L Ω F _ _ _ _ _ _ t hB X b S M hM T hL
  let s := S.convexMeasureDef_14.filter fun β => (S.matrix_linear_eq_lem_3368 β).1 ∈ T ∧ S.val (S.matrix_linear_eq_lem_3368 β).1 = 2
  have log_eventually_lem_8 : ∀ β ∈ s, S.log_eventually_lem_8 β ∈ s ∧ S.log_eventually_lem_8 β ≠ β ∧ S.log_eventually_lem_8 (S.log_eventually_lem_8 β) = β := by
    intro β hβ
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hβ
    obtain ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836⟩ := (K.skel L S).2.2.2.1 β h1 h2.2
    exact ⟨Finset.mem_filter.mpr ⟨f1, by rwa [(linear_recurrence_eq_lem_836 _ (S.artin_galois_ne_zero_lem_92.mpr f1)).mpr (.inr rfl)]⟩, f2, linear_recurrence_eq_lem_228⟩
  obtain ⟨r, hr, r1, -⟩ := coreArithmeticDef_2784 S.log_eventually_lem_8 s (fun β h => (log_eventually_lem_8 β h).1) (fun β h => (log_eventually_lem_8 β h).2.2)
    (fun β h => (log_eventually_lem_8 β h).2.1) (fun _ => True) fun _ _ => .inl trivial
  have A : ∀ β ∈ s, ∃ (p p' : F) (c : Ω), M.CoreArithmeticNs2844 β p ∧ M.CoreArithmeticNs2844 (S.log_eventually_lem_8 β) p' ∧ c ≠ 0 ∧ matrixLinearDef_900 (b.1 c) = M.log_card_sum_le_lem β ∧
      p * p' = algebraMap Ω F c := fun β hβ =>
    have h := Finset.mem_filter.mp hβ
    hP L Ω F t hB X b S M hM β h.1 h.2.2 (hL.small _ h.2.1).1 (hL.coreArithmeticDef_324 β h.1 h.2.1 (log_eventually_lem_8 β hβ).2.1)
  have B : ∀ β ∈ S.convexMeasureDef_14, (S.matrix_linear_eq_lem_3368 β).1 ∈ T → ∃ p, M.CoreArithmeticNs2844 β p := fun β hβ h =>
    (hT L Ω F t hB X b S M hM β hβ).1 (hL.small _ h).1
  choose! p p' c h1 h2 h3 h4 h5 using A
  choose! q hq using B
  have lt : ∀ β ∈ s, b.1 (c β) < 1 := fun β hβ => (log_iff_lem_10 ((map_ne_zero _).mpr (h3 β hβ))).mp (by
    rw [h4 β hβ]
    exact add_pos ((K.coord L Ω F t hB X b S M hM β).2.2.2 (Finset.mem_filter.mp hβ).1).1
      ((K.coord L Ω F t hB X b S M hM _).2.2.2 (Finset.mem_filter.mp (log_eventually_lem_8 β hβ).1).1).1)
  refine ⟨fun β => if β ∈ r then p β else if β ∈ s then p' (S.log_eventually_lem_8 β) else q β, fun β hβ h_mem_hyp_3552 => ?_⟩
  by_cases hs : β ∈ s
  · obtain ⟨f1, -, linear_recurrence_eq_lem_228⟩ := log_eventually_lem_8 β hs
    by_cases h : β ∈ r
    · simp only [if_pos h, if_neg ((r1 β hs).mp h), if_pos f1, linear_recurrence_eq_lem_228]
      exact ⟨h1 β hs, fun _ => ⟨c β, h3 β hs, lt β hs, h4 β hs, h5 β hs⟩⟩
    · simp only [if_neg h, if_pos hs, if_pos (not_not.mp ((r1 β hs).not.mp h))]
      refine ⟨by simpa only [linear_recurrence_eq_lem_228] using h2 _ f1, fun _ => ⟨c _, h3 _ f1, lt _ f1, ?_, (mul_comm _ _).trans (h5 _ f1)⟩⟩
      rw [h4 _ f1, ComplexAnalyticNs64.log_card_sum_le_lem, ComplexAnalyticNs64.log_card_sum_le_lem, linear_recurrence_eq_lem_228, add_comm]
  · simp only [if_neg hs, if_neg fun h => hs (hr h)]
    refine ⟨hq β hβ h_mem_hyp_3552, fun hf => (hs (Finset.mem_filter.mpr ⟨hβ, h_mem_hyp_3552, ((hL.small _ h_mem_hyp_3552).2.resolve_left ?_)⟩)).elim⟩
    intro h1
    unfold MatrixLinearNs2202.log_eventually_lem_8 at hf
    split_ifs at hf with h
    · obtain ⟨γ, g1, g2, coreArithmeticDef_2204⟩ := h
      exact g2 (S.inj_bij_eq_lem_2 (Finset.card_le_one.mp h1.le _ (Finset.mem_filter.mpr ⟨S.artin_galois_ne_zero_lem_92.mpr g1, coreArithmeticDef_2204⟩) _
        (Finset.mem_filter.mpr ⟨S.artin_galois_ne_zero_lem_92.mpr hβ, rfl⟩)))
    · exact hf rfl

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
