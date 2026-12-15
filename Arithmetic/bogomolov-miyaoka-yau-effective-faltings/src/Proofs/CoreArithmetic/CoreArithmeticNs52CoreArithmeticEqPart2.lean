import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

open Arithmetic2.MilnorWood.Order

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma core_arithmetic_eq_of_abs_lem_10 (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (sum_eq_lem_1714 ε v l).2.Sublist l
  | _, [] => by simp [sum_eq_lem_1714]
  | v, i :: l => by
    unfold sum_eq_lem_1714
    split_ifs
    · exact (core_arithmetic_eq_of_abs_lem_10 ε _ l).cons_cons i
    · exact (core_arithmetic_eq_of_abs_lem_10 ε v l).cons i

private lemma core_arithmetic_mem_of_abs_lem_6 (ε : Fin d → Sym2 V) : ∀ (v : V) (u w : List (Fin d)),
    sum_eq_lem_1714 ε v (u ++ w) = ((sum_eq_lem_1714 ε (sum_eq_lem_1714 ε v u).1 w).1, (sum_eq_lem_1714 ε v u).2 ++ (sum_eq_lem_1714 ε (sum_eq_lem_1714 ε v u).1 w).2)
  | _, [], _ => by simp [sum_eq_lem_1714]
  | v, i :: u, w => by
    simp only [List.cons_append, sum_eq_lem_1714]
    split_ifs <;> simp [core_arithmetic_mem_of_abs_lem_6 ε _ u w]

private lemma core_arithmetic_mem_lem_1006 (ε : Fin d → Sym2 V) (v : V) (u w : List (Fin d)) (c : Fin d)
    (h : (sum_eq_lem_1714 ε v (u ++ c :: w)).2 = u ++ c :: w) : (sum_eq_lem_1714 ε v u).1 ∈ ε c := by
  rw [core_arithmetic_mem_of_abs_lem_6] at h
  have h1 := (core_arithmetic_eq_of_abs_lem_10 ε v u).length_le
  have h2 := (core_arithmetic_eq_of_abs_lem_10 ε (sum_eq_lem_1714 ε v u).1 (c :: w)).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have hc : (sum_eq_lem_1714 ε (sum_eq_lem_1714 ε v u).1 (c :: w)).2.length = (c :: w).length := by omega
  by_contra hx
  have h3 := (core_arithmetic_eq_of_abs_lem_10 ε (sum_eq_lem_1714 ε v u).1 w).length_le
  simp only [sum_eq_lem_1714, hx, ↓reduceIte, List.length_cons] at hc
  omega

private lemma core_arithmetic_lt_of_abs_lem_16 (ε : Fin d → Sym2 V) : ∀ (L : List (Fin d)), L.Pairwise (· < ·) →
    ∀ (v : V) (u IsCombinatoricsGraphLtPred14 : List (Fin d)), (sum_eq_lem_1714 ε v L).2 = u ++ IsCombinatoricsGraphLtPred14 → ∀ j ∈ L, (sum_eq_lem_1714 ε v u).1 ∈ ε j →
      (∀ a ∈ u.getLast?, a < j) → ∃ b, IsCombinatoricsGraphLtPred14.head? = some b ∧ b ≤ j
  | [], _, v, u, IsCombinatoricsGraphLtPred14, _, j, hj, _, _ => by simp at hj
  | i :: L, hL, v, u, IsCombinatoricsGraphLtPred14, hK, j, hj, hx, ha => by
    rw [List.pairwise_cons] at hL
    have hsub : ∀ w, ∀ a ∈ (sum_eq_lem_1714 ε w L).2, i < a := fun w a ha => hL.1 a ((core_arithmetic_eq_of_abs_lem_10 ε w L).subset ha)
    by_cases core_arithmetic_eq_lem_15176 : v ∈ ε i
    · simp only [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, ↓reduceIte] at hK
      rcases u with _ | ⟨i', u'⟩
      · simp only [List.nil_append] at hK
        refine ⟨i, by rw [← hK]; rfl, ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact le_rfl
        · exact (hL.1 j hj).le
      · simp only [List.cons_append, List.cons.injEq] at hK
        obtain ⟨hii, hK⟩ := hK
        subst hii
        have hx' : (sum_eq_lem_1714 ε (matrix_lt_lem (ε i) v) u').1 ∈ ε j := by simpa [sum_eq_lem_1714, core_arithmetic_eq_lem_15176] using hx
        rcases List.mem_cons.1 hj with hji | hj
        · exfalso
          subst hji
          rcases u' with _ | ⟨a, u''⟩
          · exact lt_irrefl _ (ha _ (by simp))
          · have hlast : (a :: u'').getLast (by simp) ∈ (sum_eq_lem_1714 ε (matrix_lt_lem (ε j) v) L).2 := by
              rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
            have h1 := hsub _ _ hlast
            have h2 := ha ((a :: u'').getLast (by simp)) (by
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]; rfl)
            exact lt_asymm h1 h2
        · refine core_arithmetic_lt_of_abs_lem_16 ε L hL.2 _ u' IsCombinatoricsGraphLtPred14 hK j hj hx' ?_
          intro a prop_fld_1970
          rcases u' with _ | ⟨b, u''⟩
          · simp at prop_fld_1970
          · exact ha a (by rw [List.getLast?_cons_cons]; exact prop_fld_1970)
    · simp only [sum_eq_lem_1714, core_arithmetic_eq_lem_15176, ↓reduceIte] at hK
      rcases List.mem_cons.1 hj with hji | hj
      · exfalso
        subst hji
        rcases u with _ | ⟨a, u'⟩
        · exact core_arithmetic_eq_lem_15176 (by simpa [sum_eq_lem_1714] using hx)
        · have hlast : (a :: u').getLast (by simp) ∈ (sum_eq_lem_1714 ε v L).2 := by
            rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
          have h1 := hsub _ _ hlast
          have h2 := ha ((a :: u').getLast (by simp)) (by rw [List.getLast?_eq_some_getLast (by simp)]; rfl)
          exact lt_asymm h1 h2
      · exact core_arithmetic_lt_of_abs_lem_16 ε L hL.2 v u IsCombinatoricsGraphLtPred14 hK j hj hx ha

private lemma core_arithmetic_eq_lem_2616 {a b : Fin d} (h : a < b) : matrix_linear_eq_lem_192 (some a) (some b) = 1 := by
  simp only [matrix_linear_eq_lem_192]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma core_arithmetic_eq_lem_18606 {a b : Fin d} (h : b < a) : matrix_linear_eq_lem_192 (some a) (some b) = -1 := by
  simp only [matrix_linear_eq_lem_192]
  exact Int.sign_eq_neg_one_of_neg (by have := Fin.lt_def.1 h; omega)

theorem core_arithmetic_eq_lem_1758 : IsCoreArithmeticEqPred1910 := by
  intro hNF h_subset_hyp_210 hW d V _ _ ε S v h hh hp1 hpd
  obtain ⟨hwl, -, -, -, hg⟩ := hW d V ε v
  obtain ⟨-, -, -, val_fld_3474, val_fld_2448⟩ := h_subset_hyp_210 (d + 2)
  have h_le_hyp_1048 : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hKs : (sum_eq_lem_1714 ε v ((List.finRange (d + 2)).filter (· ∈ S))).2.Pairwise (· < ·) :=
    h_le_hyp_1048.sublist (core_arithmetic_eq_of_abs_lem_10 ε v _)
  have hδ : derivDef_8 ε v (coreArithmeticDef_36 S) = abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 := (hwl _).2
  have hr : PolynomialRingsNs6 (sum_exists_of_lin_indep_lem (derivDef_8 ε v h)) ∧ abs_sum_exists_of_deg_lem (sum_exists_of_lin_indep_lem (derivDef_8 ε v h)) = derivDef_8 ε v h := by
    unfold sum_exists_of_lin_indep_lem
    exact Classical.epsilon_spec (p := fun l => PolynomialRingsNs6 l ∧ abs_sum_exists_of_deg_lem l = derivDef_8 ε v h) (hNF _ _).exists
  have h_witt_le_hyp := (hg h).2.2.2.1
  have hpS := ((hg h).2.2.2.2.2 S hh).1
  have hrS : ∀ i ∈ sum_exists_of_lin_indep_lem (derivDef_8 ε v h), i ∈ S := ((hW d V ε v).2.2.2.2 (derivDef_8 ε v h)).2.2.2.2.2 S hpS |>.2
  obtain ⟨u, v', w', hK, hr', coeff_ne_zero_of_val_lem⟩ := val_fld_3474 (sum_eq_lem_1714 ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 (sum_exists_of_lin_indep_lem (derivDef_8 ε v h))
  rw [hδ, ← hr.2, hK, hr', val_fld_2448 u v' w' (hK ▸ hKs.imp ne_of_lt |>.isChain) (hr' ▸ hr.1) coeff_ne_zero_of_val_lem]
  have h_eq_hyp_1436 := core_arithmetic_lt_of_abs_lem_16 ε _ h_le_hyp_1048 v u v' hK
  have h_step_hyp_30152 : ∀ a ∈ u.getLast?, ∀ b ∈ v'.head?, a < b := by
    rw [hK, List.pairwise_append] at hKs
    intro a ha b hb
    exact hKs.2.2 a (List.mem_of_getLast? ha) b (List.mem_of_mem_head? hb)
  rcases w' with _ | ⟨c, w''⟩
  · rcases v' with _ | ⟨b, v''⟩
    · exact absurd (by rw [← hr.2, hr', ← hK, hδ]) hpd
    · rcases hu : u.getLast? with _ | a
      · rw [List.getLast?_eq_none_iff] at hu
        subst hu
        exact absurd (by rw [← hr.2, hr']; rfl) hp1
      · simp only [List.head?_cons, List.head?_nil]
        rw [core_arithmetic_eq_lem_2616 (h_step_hyp_30152 a (by simp [hu]) b rfl)]
        simp [matrix_linear_eq_lem_192]
  · have hx : (sum_eq_lem_1714 ε v u).1 ∈ ε c := core_arithmetic_mem_lem_1006 ε v u w'' c (by rw [← hr']; exact h_witt_le_hyp)
    have prop_fld_2202 : c ∈ (List.finRange (d + 2)).filter (· ∈ S) := by
      simpa using hrS c (by rw [hr']; simp)
    have hbc : ∀ b, v'.head? = some b → b ≠ c := fun b hb hbc => coeff_ne_zero_of_val_lem b hb (by simp [hbc])
    rcases hu : u.getLast? with _ | a
    · obtain ⟨b, hb, h_step_hyp_28420⟩ := h_eq_hyp_1436 c prop_fld_2202 hx (by simp [hu])
      rw [hb, List.head?_cons, core_arithmetic_eq_lem_2616 (lt_of_le_of_ne h_step_hyp_28420 (hbc b hb))]
      simp [matrix_linear_eq_lem_192]
    · have hac : a ≠ c := by
        have := (hr' ▸ hr.1 : PolynomialRingsNs6 (u ++ c :: w''))
        rw [PolynomialRingsNs6, List.isChain_append] at this
        exact this.2.2 a (by simp [hu]) c rfl
      rcases lt_or_gt_of_ne hac with hlt | hlt
      · obtain ⟨b, hb, h_step_hyp_28420⟩ := h_eq_hyp_1436 c prop_fld_2202 hx (by simpa [hu] using hlt)
        rw [hb, List.head?_cons, core_arithmetic_eq_lem_2616 (h_step_hyp_30152 a (by simp [hu]) b (by simp [hb])),
          core_arithmetic_eq_lem_2616 (lt_of_le_of_ne h_step_hyp_28420 (hbc b hb)), core_arithmetic_eq_lem_2616 hlt]
        norm_num
      · rcases core_arithmetic_eq_lem_15176 : v'.head? with _ | b
        · rw [List.head?_cons, core_arithmetic_eq_lem_18606 hlt]
          simp [matrix_linear_eq_lem_192]
        · have hab := h_step_hyp_30152 a (by simp [hu]) b (by simp [core_arithmetic_eq_lem_15176])
          rw [List.head?_cons, core_arithmetic_eq_lem_2616 hab, core_arithmetic_eq_lem_18606 (hlt.trans hab), core_arithmetic_eq_lem_18606 hlt]
          norm_num

end Arithmetic2.MilnorWood.CoreArithmeticNs52
