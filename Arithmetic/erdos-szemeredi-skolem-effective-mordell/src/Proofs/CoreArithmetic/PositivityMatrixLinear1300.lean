import Proofs.CoreArithmetic.PositivityInjNeZero

noncomputable section

namespace Arithmetic2.Roth.Positivity

open Arithmetic2.Roth.Subspace2 Polynomial

open scoped Classical in
def matrixLinearDef_1300 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (b : ℂ) : ℂ[X] :=
  ∑ i, if β i = b then Q i else 0

theorem core_arithmetic_eq_of_inj_lem_106 {s : ℕ} {β : Fin s → ℂ} (Q : Fin s → ℂ[X]) (hβ : Function.Injective β)
    (j : Fin s) : matrixLinearDef_1300 β Q (β j) = Q j := by
  unfold matrixLinearDef_1300
  rw [Finset.sum_eq_single j (fun i _ hij => ite_eq_right fun h => hij (hβ h))
    (fun h => absurd (Finset.mem_univ j) h), ite_eq_left rfl]

theorem core_arithmetic_eq_zero_lem_254 {s : ℕ} {β : Fin s → ℂ} (Q : Fin s → ℂ[X]) {b : ℂ}
    (hb : ¬ ∃ i, β i = b) : matrixLinearDef_1300 β Q b = 0 :=
  Finset.sum_eq_zero fun i _ => ite_eq_right fun h => hb ⟨i, h⟩

theorem sum_mem_lem_1570 {s : ℕ} (β : Fin s → ℂ) (Q : Fin s → ℂ[X]) (S : Finset ℂ)
    (hS : ∀ i, β i ∈ S) (m : ℕ) :
    ∑ b ∈ S, (matrixLinearDef_1300 β Q b).eval (m : ℂ) * b ^ m = expPolySum β Q m := by
  classical
  unfold matrixLinearDef_1300 expPolySum
  simp_rw [Polynomial.eval_finsetSum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp_rw [apply_ite (Polynomial.eval (m : ℂ)), Polynomial.eval_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, ite_eq_left (hS i)]

theorem witt_subspace_eq_zero_of_sum_lem (h_step_hyp_26658 : IsInjNeZeroPred4) (S : Finset ℂ) (hS : (0 : ℂ) ∉ S)
    (R : ℂ → ℂ[X]) (h : ∀ m : ℕ, ∑ b ∈ S, (R b).eval (m : ℂ) * b ^ m = 0) :
    ∀ b ∈ S, R b = 0 := by
  intro b hb
  let e : S ≃ Fin S.card := S.equivFin
  have key := h_step_hyp_26658 S.card (fun i => (e.symm i : ℂ)) (fun i => R (e.symm i))
    (Subtype.val_injective.comp e.symm.injective)
    (fun i hi => hS (by rw [← hi]; exact (e.symm i).2))
    (fun m => by
      show ∑ i, (R (e.symm i : ℂ)).eval (m : ℂ) * ((e.symm i : ℂ)) ^ m = 0
      rw [Equiv.sum_comp e.symm (fun x : S => (R x).eval (m : ℂ) * (x : ℂ) ^ m),
        Finset.sum_coe_sort S (fun b => (R b).eval (m : ℂ) * b ^ m)]
      exact h m)
  simpa using key (e ⟨b, hb⟩)

theorem core_arithmetic_exists_lem_44 (h_step_hyp_26658 : IsInjNeZeroPred4) {u : ℕ → ℤ} {L r s s' : ℕ}
    {β : Fin s → ℂ} {Q : Fin s → ℂ[X]} {β' : Fin s' → ℂ} {Q' : Fin s' → ℂ[X]}
    (h : IsClassForm u L r β Q) (h' : IsClassForm u L r β' Q') (i : Fin s) :
    ∃ j, β' j = β i ∧ Q' j = Q i := by
  classical
  let S : Finset ℂ := Finset.univ.image β ∪ Finset.univ.image β'
  have hmem : ∀ j, β j ∈ S := fun j =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem β (Finset.mem_univ j))
  have h_mem_hyp_2002 : ∀ j, β' j ∈ S := fun j =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem β' (Finset.mem_univ j))
  have h0 : (0 : ℂ) ∉ S := by
    simp only [S, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, not_or,
      not_exists]
    exact ⟨h.2.1, h'.2.1⟩
  have hz := witt_subspace_eq_zero_of_sum_lem h_step_hyp_26658 S h0 (fun b => matrixLinearDef_1300 β Q b - matrixLinearDef_1300 β' Q' b)
    (fun m => by
      simp_rw [Polynomial.eval_sub, sub_mul, Finset.sum_sub_distrib, sum_mem_lem_1570 β Q S hmem,
        sum_mem_lem_1570 β' Q' S h_mem_hyp_2002, ← h.2.2.2 m, ← h'.2.2.2 m, sub_self])
    (β i) (hmem i)
  have heq : matrixLinearDef_1300 β' Q' (β i) = Q i := by
    rw [← core_arithmetic_eq_of_inj_lem_106 Q h.1 i]
    exact (sub_eq_zero.mp hz).symm
  by_cases hb : ∃ j, β' j = β i
  · obtain ⟨j, hj⟩ := hb
    exact ⟨j, hj, by rw [← core_arithmetic_eq_of_inj_lem_106 Q' h'.1 j, hj, heq]⟩
  · exact absurd (heq.symm.trans (core_arithmetic_eq_zero_lem_254 Q' hb)) (h.2.2.1 i)

theorem core_arithmetic_eq_lem_9380 : IsCoreArithmeticEqPred1128 := by
  intro h_step_hyp_26658 h_step_hyp_16512 k H a u hu r hr s β Q sumDef_264
  obtain ⟨s', β', Q', h_step_hyp_15798, IsPolyCoeffNatDegLePred6, witt_subspace_prop_of_mvpoly_poly_lem_138, hconj⟩ := h_step_hyp_16512 k H a u hu r hr
  have back : ∀ j, ∃ i, β i = β' j ∧ Q i = Q' j := core_arithmetic_exists_lem_44 h_step_hyp_26658 h_step_hyp_15798 sumDef_264
  choose f hf1 hf2 using core_arithmetic_exists_lem_44 h_step_hyp_26658 sumDef_264 h_step_hyp_15798
  have finj : Function.Injective f := fun i i' hii => sumDef_264.1 (by rw [← hf1 i, ← hf1 i', hii])
  refine ⟨?_, ⟨sumDef_264.2.1, fun i j hij m hm => ?_⟩, fun i => ?_⟩
  · calc ∑ i, ((Q i).natDegree + 1)
          = ∑ j ∈ Finset.univ.image f, ((Q' j).natDegree + 1) := by
            rw [Finset.sum_image fun x _ y _ hxy => finj hxy]
            simp_rw [hf2]
      _ ≤ ∑ j, ((Q' j).natDegree + 1) := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      _ ≤ k := IsPolyCoeffNatDegLePred6
  · rw [← hf1 i, ← hf1 j]
    exact witt_subspace_prop_of_mvpoly_poly_lem_138.2 (f i) (f j) (fun h => hij (finj h)) m hm
  · obtain ⟨j', h_step_hyp_5460, h_step_hyp_48262⟩ := hconj (f i)
    obtain ⟨j, hj1, hj2⟩ := back j'
    exact ⟨j, by rw [hj1, h_step_hyp_5460, hf1], by rw [hj2, h_step_hyp_48262, hf2]⟩

end Arithmetic2.Roth.Positivity
