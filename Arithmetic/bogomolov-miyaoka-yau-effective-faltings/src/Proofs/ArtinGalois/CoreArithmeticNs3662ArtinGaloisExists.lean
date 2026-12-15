import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

theorem artin_galois_exists_lem_456 : IsArtinGaloisEqPred472 := by
  intro hB hM hC k F _ _ _ _ a ha
  by_cases hcst : ∃ c : k, a = algebraMap k F c
  · obtain ⟨c, rfl⟩ := hcst
    have hc : c ≠ 0 := by rintro rfl; simp at ha
    convert Set.finite_empty
    ext P
    simp [hC k F P c hc]
  push_neg at hcst
  have h_step_hyp_61362 : ∀ b : F, (∀ c : k, b ≠ algebraMap k F c) → {P : Place k F | 0 < P.nat_deg_exists_lem b}.Finite := by
    intro b hb
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf
      (Module.finrank (IntermediateField.adjoin k {b}) F + 1)
    have h1 := hB k F b S hb
    have h2 : (S.card : ℤ) ≤ ∑ P ∈ S, max 0 (P.nat_deg_exists_lem b) := by
      rw [Finset.card_eq_sum_ones, Nat.cast_sum]
      apply Finset.sum_le_sum
      intro P h_step_hyp_36616
      have := hS h_step_hyp_36616
      simp only [Set.mem_setOf_eq] at this
      push_cast
      omega
    rw [hcard] at h2
    push_cast at h2
    omega
  have hinv : ∀ c : k, a⁻¹ ≠ algebraMap k F c := by
    intro c hc
    apply hcst c⁻¹
    rw [map_inv₀, ← hc, inv_inv]
  have ha0 : a ≠ 0 := ha
  apply ((h_step_hyp_61362 a hcst).union (h_step_hyp_61362 a⁻¹ hinv)).subset
  intro P hP
  simp only [Set.mem_setOf_eq, Set.mem_union] at hP ⊢
  rw [P.artin_galois_eq_lem_9850 hM ha0]
  omega

end Arithmetic2.CoreArithmeticNs3662
