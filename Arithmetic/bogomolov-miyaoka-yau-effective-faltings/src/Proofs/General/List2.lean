import Proofs.General.AuxLemmas866

open aux_sym_5167.aux_sym_7962.Order

namespace aux_sym_5167.aux_sym_7962.AuxNs102

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma list_lem_3 (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (aux_sym_7360 ε v l).2.Sublist l
  | _, [] => by simp [aux_sym_7360]
  | v, i :: l => by
    unfold aux_sym_7360
    split_ifs
    · exact (list_lem_3 ε _ l).cons_cons i
    · exact (list_lem_3 ε v l).cons i

private lemma aux_lem_26732 (ε : Fin d → Sym2 V) : ∀ (v : V) (u w : List (Fin d)),
    aux_sym_7360 ε v (u ++ w) = ((aux_sym_7360 ε (aux_sym_7360 ε v u).1 w).1, (aux_sym_7360 ε v u).2 ++ (aux_sym_7360 ε (aux_sym_7360 ε v u).1 w).2)
  | _, [], _ => by simp [aux_sym_7360]
  | v, i :: u, w => by
    simp only [List.cons_append, aux_sym_7360]
    split_ifs <;> simp [aux_lem_26732 ε _ u w]

private lemma mem_of_list_lem_54 (ε : Fin d → Sym2 V) (v : V) (u w : List (Fin d)) (c : Fin d)
    (h : (aux_sym_7360 ε v (u ++ c :: w)).2 = u ++ c :: w) : (aux_sym_7360 ε v u).1 ∈ ε c := by
  rw [aux_lem_26732] at h
  have h1 := (list_lem_3 ε v u).length_le
  have h2 := (list_lem_3 ε (aux_sym_7360 ε v u).1 (c :: w)).length_le
  have hl := congrArg List.length h
  simp only [List.length_append] at hl
  have hc : (aux_sym_7360 ε (aux_sym_7360 ε v u).1 (c :: w)).2.length = (c :: w).length := by omega
  by_contra hx
  have h3 := (list_lem_3 ε (aux_sym_7360 ε v u).1 w).length_le
  simp only [aux_sym_7360, hx, ↓reduceIte, List.length_cons] at hc
  omega

private lemma list_le_lem_16 (ε : Fin d → Sym2 V) : ∀ (L : List (Fin d)), L.Pairwise (· < ·) →
    ∀ (v : V) (u aux_sym_5108 : List (Fin d)), (aux_sym_7360 ε v L).2 = u ++ aux_sym_5108 → ∀ j ∈ L, (aux_sym_7360 ε v u).1 ∈ ε j →
      (∀ a ∈ u.getLast?, a < j) → ∃ b, aux_sym_5108.head? = some b ∧ b ≤ j
  | [], _, v, u, aux_sym_5108, _, j, hj, _, _ => by simp at hj
  | i :: L, hL, v, u, aux_sym_5108, hK, j, hj, hx, ha => by
    rw [List.pairwise_cons] at hL
    have hsub : ∀ w, ∀ a ∈ (aux_sym_7360 ε w L).2, i < a := fun w a ha => hL.1 a ((list_lem_3 ε w L).subset ha)
    by_cases aux_sym_6589 : v ∈ ε i
    · simp only [aux_sym_7360, aux_sym_6589, ↓reduceIte] at hK
      rcases u with _ | ⟨i', u'⟩
      · simp only [List.nil_append] at hK
        refine ⟨i, by rw [← hK]; rfl, ?_⟩
        rcases List.mem_cons.1 hj with rfl | hj
        · exact le_rfl
        · exact (hL.1 j hj).le
      · simp only [List.cons_append, List.cons.injEq] at hK
        obtain ⟨hii, hK⟩ := hK
        subst hii
        have hx' : (aux_sym_7360 ε (aux_sym_159 (ε i) v) u').1 ∈ ε j := by simpa [aux_sym_7360, aux_sym_6589] using hx
        rcases List.mem_cons.1 hj with hji | hj
        · exfalso
          subst hji
          rcases u' with _ | ⟨a, u''⟩
          · exact lt_irrefl _ (ha _ (by simp))
          · have hlast : (a :: u'').getLast (by simp) ∈ (aux_sym_7360 ε (aux_sym_159 (ε j) v) L).2 := by
              rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
            have h1 := hsub _ _ hlast
            have h2 := ha ((a :: u'').getLast (by simp)) (by
              rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (by simp)]; rfl)
            exact lt_asymm h1 h2
        · refine list_le_lem_16 ε L hL.2 _ u' aux_sym_5108 hK j hj hx' ?_
          intro a aux_sym_9233
          rcases u' with _ | ⟨b, u''⟩
          · simp at aux_sym_9233
          · exact ha a (by rw [List.getLast?_cons_cons]; exact aux_sym_9233)
    · simp only [aux_sym_7360, aux_sym_6589, ↓reduceIte] at hK
      rcases List.mem_cons.1 hj with hji | hj
      · exfalso
        subst hji
        rcases u with _ | ⟨a, u'⟩
        · exact aux_sym_6589 (by simpa [aux_sym_7360] using hx)
        · have hlast : (a :: u').getLast (by simp) ∈ (aux_sym_7360 ε v L).2 := by
            rw [hK]; exact List.mem_append_left _ (List.getLast_mem _)
          have h1 := hsub _ _ hlast
          have h2 := ha ((a :: u').getLast (by simp)) (by rw [List.getLast?_eq_some_getLast (by simp)]; rfl)
          exact lt_asymm h1 h2
      · exact list_le_lem_16 ε L hL.2 v u aux_sym_5108 hK j hj hx ha

private lemma aux_eq_lem_1813 {a b : Fin d} (h : a < b) : aux_sym_302 (some a) (some b) = 1 := by
  simp only [aux_sym_302]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma aux_eq_lem_12017 {a b : Fin d} (h : b < a) : aux_sym_302 (some a) (some b) = -1 := by
  simp only [aux_sym_302]
  exact Int.sign_eq_neg_one_of_neg (by have := Fin.lt_def.1 h; omega)

theorem aux_lem_2431 : auxDef_8997 := by
  intro hNF h_step_46061 hW d V _ _ ε S v h hh hp1 hpd
  obtain ⟨hwl, -, -, -, hg⟩ := hW d V ε v
  obtain ⟨-, -, -, aux_sym_5852, aux_sym_4132⟩ := h_step_46061 (d + 2)
  have h_step_3799 : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hKs : (aux_sym_7360 ε v ((List.finRange (d + 2)).filter (· ∈ S))).2.Pairwise (· < ·) :=
    h_step_3799.sublist (list_lem_3 ε v _)
  have hδ : aux_sym_310 ε v (aux_sym_160 S) = aux_sym_133 (aux_sym_7360 ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 := (hwl _).2
  have hr : aux_sym_22 (aux_sym_1319 (aux_sym_310 ε v h)) ∧ aux_sym_133 (aux_sym_1319 (aux_sym_310 ε v h)) = aux_sym_310 ε v h := by
    unfold aux_sym_1319
    exact Classical.epsilon_spec (p := fun l => aux_sym_22 l ∧ aux_sym_133 l = aux_sym_310 ε v h) (hNF _ _).exists
  have h_step_1592 := (hg h).2.2.2.1
  have hpS := ((hg h).2.2.2.2.2 S hh).1
  have hrS : ∀ i ∈ aux_sym_1319 (aux_sym_310 ε v h), i ∈ S := ((hW d V ε v).2.2.2.2 (aux_sym_310 ε v h)).2.2.2.2.2 S hpS |>.2
  obtain ⟨u, v', w', hK, hr', aux_sym_8036⟩ := aux_sym_5852 (aux_sym_7360 ε v ((List.finRange (d + 2)).filter (· ∈ S))).2 (aux_sym_1319 (aux_sym_310 ε v h))
  rw [hδ, ← hr.2, hK, hr', aux_sym_4132 u v' w' (hK ▸ hKs.imp ne_of_lt |>.isChain) (hr' ▸ hr.1) aux_sym_8036]
  have h_step_8330 := list_le_lem_16 ε _ h_step_3799 v u v' hK
  have h_step_26621 : ∀ a ∈ u.getLast?, ∀ b ∈ v'.head?, a < b := by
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
        rw [aux_eq_lem_1813 (h_step_26621 a (by simp [hu]) b rfl)]
        simp [aux_sym_302]
  · have hx : (aux_sym_7360 ε v u).1 ∈ ε c := mem_of_list_lem_54 ε v u w'' c (by rw [← hr']; exact h_step_1592)
    have aux_sym_10160 : c ∈ (List.finRange (d + 2)).filter (· ∈ S) := by
      simpa using hrS c (by rw [hr']; simp)
    have hbc : ∀ b, v'.head? = some b → b ≠ c := fun b hb hbc => aux_sym_8036 b hb (by simp [hbc])
    rcases hu : u.getLast? with _ | a
    · obtain ⟨b, hb, h_step_25127⟩ := h_step_8330 c aux_sym_10160 hx (by simp [hu])
      rw [hb, List.head?_cons, aux_eq_lem_1813 (lt_of_le_of_ne h_step_25127 (hbc b hb))]
      simp [aux_sym_302]
    · have hac : a ≠ c := by
        have := (hr' ▸ hr.1 : aux_sym_22 (u ++ c :: w''))
        rw [aux_sym_22, List.isChain_append] at this
        exact this.2.2 a (by simp [hu]) c rfl
      rcases lt_or_gt_of_ne hac with hlt | hlt
      · obtain ⟨b, hb, h_step_25127⟩ := h_step_8330 c aux_sym_10160 hx (by simpa [hu] using hlt)
        rw [hb, List.head?_cons, aux_eq_lem_1813 (h_step_26621 a (by simp [hu]) b (by simp [hb])),
          aux_eq_lem_1813 (lt_of_le_of_ne h_step_25127 (hbc b hb)), aux_eq_lem_1813 hlt]
        norm_num
      · rcases aux_sym_6589 : v'.head? with _ | b
        · rw [List.head?_cons, aux_eq_lem_12017 hlt]
          simp [aux_sym_302]
        · have hab := h_step_26621 a (by simp [hu]) b (by simp [aux_sym_6589])
          rw [List.head?_cons, aux_eq_lem_1813 hab, aux_eq_lem_12017 (hlt.trans hab), aux_eq_lem_12017 hlt]
          norm_num

end aux_sym_5167.aux_sym_7962.AuxNs102
