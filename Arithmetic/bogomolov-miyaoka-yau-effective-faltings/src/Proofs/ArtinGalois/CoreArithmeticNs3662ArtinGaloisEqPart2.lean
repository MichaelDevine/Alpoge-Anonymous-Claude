import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

theorem SchemesCurvesNs8.artin_galois_eq_lem_8208 {k F : Type} [Field k] [Field F] [Algebra k F] (D : SchemesCurvesNs8 k F) :
    D.deg_ne_lem = (-D).artinGaloisDef_748 - D.artinGaloisDef_748 := by
  unfold SchemesCurvesNs8.deg_ne_lem SchemesCurvesNs8.artinGaloisDef_748
  rw [Finsupp.sum_neg_index (fun _ => by simp)]
  unfold Finsupp.sum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro P _
  rcases le_total 0 (D P) with h | h
  · simp only [neg_neg]
    rw [max_eq_right h, max_eq_left (by omega)]; ring
  · simp only [neg_neg]
    rw [max_eq_left h, max_eq_right (by omega)]; ring

theorem artin_galois_exists_lem_516 : IsArtinGaloisEqPred2050 := by
  intro h_step_hyp_56208 IsConvexMeasureExistsPred82 hM hA hC hR k F _ _ _ _ a ha
  by_cases hcst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    have h0 : core_arithmetic_eq_lem_300 k (algebraMap k F c) = 0 := by
      ext P
      rw [supp_eq_lem IsConvexMeasureExistsPred82 ha, hC k F P c hc]
      rfl
    rw [h0]
    rfl
  push_neg at hcst
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hcst c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  have hneg : core_arithmetic_eq_lem_300 k a⁻¹ = -core_arithmetic_eq_lem_300 k a := by
    ext P
    rw [supp_eq_lem IsConvexMeasureExistsPred82 (inv_ne_zero ha), Finsupp.neg_apply, supp_eq_lem IsConvexMeasureExistsPred82 ha, P.artin_galois_eq_lem_9850 hM ha]
  have hadj : IntermediateField.adjoin k {a⁻¹} = IntermediateField.adjoin k {a} := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact inv_mem (IntermediateField.mem_adjoin_simple_self k a)
    · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      have := inv_mem (IntermediateField.mem_adjoin_simple_self k a⁻¹)
      rwa [inv_inv] at this
  rw [SchemesCurvesNs8.artin_galois_eq_lem_8208, ← hneg, (h_step_hyp_56208 k F a⁻¹ hinv).2, (h_step_hyp_56208 k F a hcst).2, hadj]
  ring

end Arithmetic2.CoreArithmeticNs3662
