import Proofs.CoreArithmetic.OrderCoreArithmeticEq

namespace Arithmetic2.MilnorWood.Order

variable {d : ℕ}

private noncomputable def coreArithmeticDef_214 (i : Fin d) : CoreArithmeticNs212 d →* ℤˣ :=
  PresentedGroup.toGroup (f := fun k => if k = i then -1 else 1) (by
    rintro _ ⟨k, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem core_arithmetic_eq_lem_8776 (i k : Fin d) : coreArithmeticDef_214 i (gen k) = if k = i then -1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem core_arithmetic_eq_lem_20044 (i : Fin d) (l : List (Fin d)) :
    coreArithmeticDef_214 i (abs_sum_exists_of_deg_lem l) = (-1) ^ l.count i := by
  induction l with
  | nil => simp [abs_sum_exists_of_deg_lem]
  | cons a l ih =>
    have hw : abs_sum_exists_of_deg_lem (a :: l) = gen a * abs_sum_exists_of_deg_lem l := by simp [abs_sum_exists_of_deg_lem]
    rw [hw, map_mul, ih, core_arithmetic_eq_lem_8776, List.count_cons]
    by_cases h : a = i
    · subst h; simp [pow_succ, mul_comm]
    · simp [h]

private theorem core_arithmetic_mem_lem_234 (i : Fin d) (P : Finset (Fin d)) :
    coreArithmeticDef_214 i (coreArithmeticDef_36 P) = if i ∈ P then -1 else 1 := by
  rw [coreArithmeticDef_36, core_arithmetic_eq_lem_20044]
  by_cases h : i ∈ P
  · rw [List.count_filter (by simpa using h), List.count_eq_one_of_mem (List.nodup_finRange d)
      (List.mem_finRange i)]
    simp [h]
  · rw [List.count_eq_zero_of_not_mem (by simp [h])]
    simp [h]

theorem core_arithmetic_eq_lem_9500 : IsCoreArithmeticNePred12 := by
  intro d P
  refine ⟨fun coeff_ne_zero_of_val_lem huniv hmem => ?_, fun polynomial_rings_le_of_mvpoly_poly_lem_152 => ?_⟩
  · obtain ⟨i, hi⟩ := coeff_ne_zero_of_val_lem
    obtain ⟨j, hj⟩ : ∃ j, j ∉ P := by
      by_contra h
      exact huniv (Finset.eq_univ_iff_forall.mpr fun j => not_not.mp (not_exists.mp h j))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hi' := congrArg (coreArithmeticDef_214 i) hn
    have hj' := congrArg (coreArithmeticDef_214 j) hn
    rw [map_zpow, core_arithmetic_mem_lem_234, core_arithmetic_mem_lem_234] at hi' hj'
    simp only [hi, hj, Finset.mem_univ, ↓reduceIte] at hi' hj'
    rw [hi'] at hj'
    exact absurd hj' (by decide)
  · have hsplit : (List.finRange d).filter (· ∈ P) ++ (List.finRange d).filter (· ∈ Pᶜ) =
        List.finRange d := by
      have h_step_hyp_4030 := List.filter_append_perm (fun x => decide (x ∈ P)) (List.finRange d)
      have hc : (List.finRange d).filter (· ∈ Pᶜ) =
          (List.finRange d).filter (fun x => !decide (x ∈ P)) :=
        List.filter_congr (by simp)
      rw [hc]
      refine h_step_hyp_4030.eq_of_pairwise' ?_ (List.pairwise_lt_finRange d)
      rw [List.pairwise_append]
      refine ⟨(List.pairwise_lt_finRange d).filter _, (List.pairwise_lt_finRange d).filter _, ?_⟩
      intro a ha b hb
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
      exact polynomial_rings_le_of_mvpoly_poly_lem_152 a ha b hb
    have core_arithmetic_eq_lem_7230 : (List.finRange d).filter (· ∈ (Finset.univ : Finset (Fin d))) = List.finRange d :=
      List.filter_eq_self.mpr (by simp)
    rw [coreArithmeticDef_36, coreArithmeticDef_36, coreArithmeticDef_36, abs_sum_exists_of_deg_lem, abs_sum_exists_of_deg_lem, abs_sum_exists_of_deg_lem, core_arithmetic_eq_lem_7230, ← List.prod_append, ← List.map_append,
      hsplit]

end Arithmetic2.MilnorWood.Order
