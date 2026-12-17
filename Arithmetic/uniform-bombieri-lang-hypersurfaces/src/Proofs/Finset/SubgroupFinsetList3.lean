import Proofs.General.AuxLemmas772

namespace aux_sym_5167.aux_sym_7962.Order

variable {d : ℕ}

private noncomputable def auxDef_772 (i : Fin d) : aux_sym_348 d →* ℤˣ :=
  PresentedGroup.toGroup (f := fun k => if k = i then -1 else 1) (by
    rintro _ ⟨k, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    split_ifs <;> decide)

private theorem aux_eq_lem_5642 (i k : Fin d) : auxDef_772 i (gen k) = if k = i then -1 else 1 :=
  PresentedGroup.toGroup.of _

private theorem eq_of_list_lem_115 (i : Fin d) (l : List (Fin d)) :
    auxDef_772 i (aux_sym_133 l) = (-1) ^ l.count i := by
  induction l with
  | nil => simp [aux_sym_133]
  | cons a l ih =>
    have hw : aux_sym_133 (a :: l) = gen a * aux_sym_133 l := by simp [aux_sym_133]
    rw [hw, map_mul, ih, aux_eq_lem_5642, List.count_cons]
    by_cases h : a = i
    · subst h; simp [pow_succ, mul_comm]
    · simp [h]

private theorem eq_of_finset_lem_80 (i : Fin d) (P : Finset (Fin d)) :
    auxDef_772 i (aux_sym_160 P) = if i ∈ P then -1 else 1 := by
  rw [aux_sym_160, eq_of_list_lem_115]
  by_cases h : i ∈ P
  · rw [List.count_filter (by simpa using h), List.count_eq_one_of_mem (List.nodup_finRange d)
      (List.mem_finRange i)]
    simp [h]
  · rw [List.count_eq_zero_of_not_mem (by simp [h])]
    simp [h]

theorem aux_lem_12278 : subgroupFinsetDef_6 := by
  intro d P
  refine ⟨fun aux_sym_8036 huniv hmem => ?_, fun aux_sym_8976 => ?_⟩
  · obtain ⟨i, hi⟩ := aux_sym_8036
    obtain ⟨j, hj⟩ : ∃ j, j ∉ P := by
      by_contra h
      exact huniv (Finset.eq_univ_iff_forall.mpr fun j => not_not.mp (not_exists.mp h j))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp hmem
    have hi' := congrArg (auxDef_772 i) hn
    have hj' := congrArg (auxDef_772 j) hn
    rw [map_zpow, eq_of_finset_lem_80, eq_of_finset_lem_80] at hi' hj'
    simp only [hi, hj, Finset.mem_univ, ↓reduceIte] at hi' hj'
    rw [hi'] at hj'
    exact absurd hj' (by decide)
  · have hsplit : (List.finRange d).filter (· ∈ P) ++ (List.finRange d).filter (· ∈ Pᶜ) =
        List.finRange d := by
      have h_step_3546 := List.filter_append_perm (fun x => decide (x ∈ P)) (List.finRange d)
      have hc : (List.finRange d).filter (· ∈ Pᶜ) =
          (List.finRange d).filter (fun x => !decide (x ∈ P)) :=
        List.filter_congr (by simp)
      rw [hc]
      refine h_step_3546.eq_of_pairwise' ?_ (List.pairwise_lt_finRange d)
      rw [List.pairwise_append]
      refine ⟨(List.pairwise_lt_finRange d).filter _, (List.pairwise_lt_finRange d).filter _, ?_⟩
      intro a ha b hb
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not] at ha hb
      exact aux_sym_8976 a ha b hb
    have aux_sym_3246 : (List.finRange d).filter (· ∈ (Finset.univ : Finset (Fin d))) = List.finRange d :=
      List.filter_eq_self.mpr (by simp)
    rw [aux_sym_160, aux_sym_160, aux_sym_160, aux_sym_133, aux_sym_133, aux_sym_133, aux_sym_3246, ← List.prod_append, ← List.map_append,
      hsplit]

end aux_sym_5167.aux_sym_7962.Order
