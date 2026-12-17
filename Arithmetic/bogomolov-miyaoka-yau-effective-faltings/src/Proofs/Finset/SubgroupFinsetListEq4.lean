import Proofs.General.AuxLemmas866

namespace aux_sym_5167.aux_sym_7962.AuxNs102
open aux_sym_5167.aux_sym_7962.Order Equiv MulOpposite

variable {d : ℕ} {V : Type} [DecidableEq V]

private theorem aux_sym_2502 (i : Fin d) : gen i * gen i = (1 : aux_sym_348 d) := by
  have h := PresentedGroup.one_of_mem
    (rels := Set.range fun i : Fin d => FreeGroup.of i * FreeGroup.of i) (Set.mem_range_self i)
  rwa [map_mul] at h

private theorem aux_eq_lem_7166 (i : Fin d) : (gen i)⁻¹ = (gen i : aux_sym_348 d) :=
  inv_eq_of_mul_eq_one_right (aux_sym_2502 i)

private theorem aux_lem_4608 (i : Fin d) (l : List (Fin d)) : aux_sym_133 (i :: l) = gen i * aux_sym_133 l := by
  simp [aux_sym_133]

private theorem eq_of_list_lem_117 (l m : List (Fin d)) : aux_sym_133 (l ++ m) = aux_sym_133 l * aux_sym_133 m := by
  simp [aux_sym_133]

private theorem eq_of_list_lem_81 (l : List (Fin d)) : aux_sym_133 l.reverse = (aux_sym_133 l)⁻¹ := by
  induction l with
  | nil => simp [aux_sym_133]
  | cons i l ih =>
    rw [List.reverse_cons, eq_of_list_lem_117, ih, aux_lem_4608 i l, mul_inv_rev, aux_eq_lem_7166]
    simp [aux_sym_133]

private theorem aux_eq_lem_15542 (e : Sym2 V) : aux_sym_159 e * aux_sym_159 e = 1 := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [aux_sym_159, Sym2.lift_mk]
  exact swap_mul_self p q

private theorem aux_eq_lem_1107 {e : Sym2 V} {v : V} (h : v ∉ e) : aux_sym_159 e v = v := by
  revert h
  refine Sym2.ind (fun p q h => ?_) e
  rw [Sym2.mem_iff, not_or] at h
  simp only [aux_sym_159, Sym2.lift_mk]
  exact swap_apply_of_ne_of_ne h.1 h.2

private theorem aux_iff_lem_103 (e : Sym2 V) (v : V) : aux_sym_159 e v ∈ e ↔ v ∈ e := by
  refine Sym2.ind (fun p q => ?_) e
  simp only [aux_sym_159, Sym2.lift_mk, Sym2.mem_iff]
  by_cases hp : v = p
  · subst hp
    simp [swap_apply_left]
  · by_cases hq : v = q
    · subst hq
      simp [swap_apply_right]
    · simp [swap_apply_of_ne_of_ne hp hq, hp, hq]

private def auxDef_1754 (ε : Fin d → Sym2 V) (i : Fin d) (v : V) : aux_sym_348 d := if v ∈ ε i then gen i else 1

private def aux_sym_302 (ε : Fin d → Sym2 V) (i : Fin d) (x : V × aux_sym_348 d) : V × aux_sym_348 d :=
  (aux_sym_159 (ε i) x.1, x.2 * auxDef_1754 ε i x.1)

private theorem aux_lem_19430 (ε : Fin d → Sym2 V) (i : Fin d) : Function.Involutive (aux_sym_302 ε i) := by
  rintro ⟨v, w⟩
  have h1 : aux_sym_159 (ε i) (aux_sym_159 (ε i) v) = v := by
    rw [← Perm.mul_apply, aux_eq_lem_15542, Perm.one_apply]
  have h2 : auxDef_1754 ε i (aux_sym_159 (ε i) v) = auxDef_1754 ε i v := by
    simp only [auxDef_1754, aux_iff_lem_103]
  have h3 : auxDef_1754 ε i v * auxDef_1754 ε i v = 1 := by
    unfold auxDef_1754
    split_ifs <;> simp [aux_sym_2502]
  show (aux_sym_159 (ε i) (aux_sym_159 (ε i) v), w * auxDef_1754 ε i v * auxDef_1754 ε i (aux_sym_159 (ε i) v)) = (v, w)
  rw [h1, h2, mul_assoc, h3, mul_one]

private def auxDef_13570 (ε : Fin d → Sym2 V) (i : Fin d) : Perm (V × aux_sym_348 d) :=
  Function.Involutive.toPerm (aux_sym_302 ε i) (aux_lem_19430 ε i)

private theorem aux_eq_lem_14623 (ε : Fin d → Sym2 V) (i : Fin d) : auxDef_13570 ε i * auxDef_13570 ε i = 1 := by
  ext1 x
  rw [Perm.mul_apply, Perm.one_apply]
  exact aux_lem_19430 ε i x

private def auxDef_7403 (ε : Fin d → Sym2 V) : aux_sym_348 d →* (Perm V)ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (aux_sym_159 (ε i))) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, aux_eq_lem_15542, op_one])

private def auxDef_12444 (ε : Fin d → Sym2 V) : aux_sym_348 d →* (Perm (V × aux_sym_348 d))ᵐᵒᵖ :=
  PresentedGroup.toGroup (f := fun i => op (auxDef_13570 ε i)) (by
    rintro _ ⟨i, rfl⟩
    simp only [map_mul, FreeGroup.lift_apply_of]
    rw [← op_mul, aux_eq_lem_14623, op_one])

private theorem aux_eq_lem_629 (ε : Fin d → Sym2 V) (i : Fin d) : auxDef_7403 ε (gen i) = op (aux_sym_159 (ε i)) :=
  PresentedGroup.toGroup.of _

private theorem aux_eq_lem_6206 (ε : Fin d → Sym2 V) (i : Fin d) : auxDef_12444 ε (gen i) = op (auxDef_13570 ε i) :=
  PresentedGroup.toGroup.of _

private theorem eq_of_list_lem_99 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    (auxDef_7403 ε (aux_sym_133 l)).unop v = (aux_sym_7360 ε v l).1 := by
  induction l generalizing v with
  | nil => simp [aux_sym_133, aux_sym_7360]
  | cons i l ih =>
    rw [aux_lem_4608, map_mul, unop_mul, Perm.mul_apply, aux_eq_lem_629, unop_op, ih]
    by_cases aux_sym_6589 : v ∈ ε i
    · simp [aux_sym_7360, aux_sym_6589]
    · simp [aux_sym_7360, aux_sym_6589, aux_eq_lem_1107 aux_sym_6589]

private theorem eq_of_list_lem_106 (ε : Fin d → Sym2 V) (v : V) (w : aux_sym_348 d) (l : List (Fin d)) :
    (auxDef_12444 ε (aux_sym_133 l)).unop (v, w) = ((aux_sym_7360 ε v l).1, w * aux_sym_133 (aux_sym_7360 ε v l).2) := by
  induction l generalizing v w with
  | nil => simp [aux_sym_133, aux_sym_7360]
  | cons i l ih =>
    rw [aux_lem_4608, map_mul, unop_mul, Perm.mul_apply, aux_eq_lem_6206, unop_op]
    show (auxDef_12444 ε (aux_sym_133 l)).unop (aux_sym_159 (ε i) v, w * auxDef_1754 ε i v) = _
    rw [ih]
    by_cases aux_sym_6589 : v ∈ ε i
    · simp [aux_sym_7360, aux_sym_6589, auxDef_1754, aux_lem_4608, mul_assoc]
    · simp [aux_sym_7360, aux_sym_6589, auxDef_1754, aux_eq_lem_1107 aux_sym_6589]

private theorem list_lem_3 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    List.Sublist (aux_sym_7360 ε v l).2 l := by
  induction l generalizing v with
  | nil => simp [aux_sym_7360]
  | cons i l ih =>
    by_cases aux_sym_6589 : v ∈ ε i
    · simp only [aux_sym_7360, aux_sym_6589, ↓reduceIte]
      exact List.Sublist.cons_cons i (ih _)
    · simp only [aux_sym_7360, aux_sym_6589, ↓reduceIte]
      exact List.Sublist.cons i (ih v)

private theorem eq_of_list_lem_41 (ε : Fin d → Sym2 V) (v : V) (l : List (Fin d)) :
    aux_sym_7360 ε v (aux_sym_7360 ε v l).2 = aux_sym_7360 ε v l := by
  induction l generalizing v with
  | nil => simp [aux_sym_7360]
  | cons i l ih =>
    by_cases aux_sym_6589 : v ∈ ε i
    · simp only [aux_sym_7360, aux_sym_6589, ↓reduceIte, ih]
    · simp only [aux_sym_7360, aux_sym_6589, ↓reduceIte, ih]

private theorem aux_lem_19153 (l : List (Fin d)) :
    ∃ l', aux_sym_22 l' ∧ aux_sym_133 l' = aux_sym_133 l ∧ l'.length ≤ l.length ∧ ∀ i ∈ l', i ∈ l := by
  induction l with
  | nil => exact ⟨[], List.isChain_nil, rfl, le_rfl, fun _ h => h⟩
  | cons i l ih =>
    obtain ⟨l', hr, hw, hlen, hmem⟩ := ih
    rcases l' with _ | ⟨j, r⟩
    · refine ⟨[i], List.isChain_singleton i, ?_, by simp, by simp⟩
      rw [aux_lem_4608, aux_lem_4608, ← hw]
    · by_cases hij : i = j
      · subst hij
        refine ⟨r, hr.tail, ?_, ?_, ?_⟩
        · rw [aux_lem_4608, ← hw, aux_lem_4608, ← mul_assoc, aux_sym_2502, one_mul]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          exact List.mem_cons_of_mem _ (hmem x (List.mem_cons_of_mem _ hx))
      · refine ⟨i :: j :: r, List.isChain_cons_cons.2 ⟨hij, hr⟩, ?_, ?_, ?_⟩
        · rw [aux_lem_4608, hw, aux_lem_4608]
        · simp only [List.length_cons] at hlen ⊢
          omega
        · intro x hx
          rcases List.mem_cons.1 hx with rfl | hx
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hmem x hx)

private theorem aux_lem_4664 {S : Finset (Fin d)} {l : List (Fin d)} (h : ∀ i ∈ l, i ∈ S) :
    aux_sym_133 l ∈ aux_sym_60 S := by
  induction l with
  | nil => simp [aux_sym_133, (aux_sym_60 S).one_mem]
  | cons i l ih =>
    rw [aux_lem_4608]
    exact mul_mem (Subgroup.subset_closure ⟨i, h i (by simp), rfl⟩)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private theorem list_eq_of_finset_lem_2 {S : Finset (Fin d)} {g : aux_sym_348 d} (hg : g ∈ aux_sym_60 S) :
    ∃ l : List (Fin d), (∀ i ∈ l, i ∈ S) ∧ aux_sym_133 l = g := by
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact ⟨[i], by simpa using hi, by simp [aux_sym_133]⟩
  | one => exact ⟨[], by simp, by simp [aux_sym_133]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨l, hl, rfl⟩ := hx
    obtain ⟨m, hm, rfl⟩ := hy
    exact ⟨l ++ m, fun i hi => (List.mem_append.1 hi).elim (hl i) (hm i), eq_of_list_lem_117 l m⟩
  | inv x _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    exact ⟨l.reverse, fun i hi => hl i (List.mem_reverse.1 hi), eq_of_list_lem_81 l⟩

private theorem aux_eq_lem_12661 (hn : AuxNs40) (g : aux_sym_348 d) : aux_sym_22 (aux_sym_1319 g) ∧ aux_sym_133 (aux_sym_1319 g) = g :=
  Classical.epsilon_spec (p := fun l => aux_sym_22 l ∧ aux_sym_133 l = g) (hn d g).exists

private theorem eq_of_list_lem_131 (hn : AuxNs40) {l : List (Fin d)} (hl : aux_sym_22 l) : aux_sym_1319 (aux_sym_133 l) = l :=
  (hn d (aux_sym_133 l)).unique (aux_eq_lem_12661 hn (aux_sym_133 l)) ⟨hl, rfl⟩

private theorem aux_eq_lem_2549 (hn : AuxNs40) (ε : Fin d → Sym2 V) (v : V) (g : aux_sym_348 d) :
    auxDef_106 ε v g = (auxDef_7403 ε g).unop v := by
  have h := eq_of_list_lem_99 ε v (aux_sym_1319 g)
  rw [(aux_eq_lem_12661 hn g).2] at h
  exact h.symm

private theorem aux_eq_lem_14534 (hn : AuxNs40) (ε : Fin d → Sym2 V) (v : V) (w g : aux_sym_348 d) :
    (auxDef_12444 ε g).unop (v, w) = (auxDef_106 ε v g, w * aux_sym_310 ε v g) := by
  have h := eq_of_list_lem_106 ε v w (aux_sym_1319 g)
  rw [(aux_eq_lem_12661 hn g).2] at h
  exact h

theorem aux_lem_29081 : auxDef_12032 := by
  intro hn
  unfold cardDef_3 AuxNs366
  intro d V _ _ ε v
  have h_step_33896 : ∀ l, auxDef_106 ε v (aux_sym_133 l) = (aux_sym_7360 ε v l).1 ∧ aux_sym_310 ε v (aux_sym_133 l) = aux_sym_133 (aux_sym_7360 ε v l).2 := by
    intro l
    have h := (aux_eq_lem_14534 hn ε v 1 (aux_sym_133 l)).symm.trans (eq_of_list_lem_106 ε v 1 l)
    simp only [Prod.mk.injEq, one_mul] at h
    exact h
  have aux_sym_3753 := aux_eq_lem_14534 hn ε v 1 1
  simp only [map_one, unop_one, Perm.one_apply, one_mul, Prod.mk.injEq] at aux_sym_3753
  have h_step_12493 : ∀ g, aux_sym_310 ε v (aux_sym_310 ε v g) = aux_sym_310 ε v g := by
    intro g
    show aux_sym_310 ε v (aux_sym_133 (aux_sym_7360 ε v (aux_sym_1319 g)).2) = aux_sym_133 (aux_sym_7360 ε v (aux_sym_1319 g)).2
    rw [(h_step_33896 _).2, eq_of_list_lem_41]
  refine ⟨h_step_33896, aux_sym_3753.1.symm, aux_sym_3753.2.symm, fun i => ?_, fun g => ⟨fun h => ?_, ?_, h_step_12493 g, ?_, ?_, fun S hg => ?_⟩⟩
  · have hi : aux_sym_133 [i] = gen i := by simp [aux_sym_133]
    obtain ⟨h1, h2⟩ := h_step_33896 [i]
    rw [hi] at h1 h2
    rw [h1, h2]
    by_cases aux_sym_6589 : v ∈ ε i
    · simp [aux_sym_7360, aux_sym_6589, aux_sym_133]
    · simp [aux_sym_7360, aux_sym_6589, aux_sym_133, aux_eq_lem_1107 aux_sym_6589]
  · have h3 := aux_eq_lem_14534 hn ε v 1 (g * h)
    rw [map_mul, unop_mul, Perm.mul_apply, aux_eq_lem_14534 hn, aux_eq_lem_14534 hn] at h3
    simp only [one_mul, Prod.mk.injEq] at h3
    exact ⟨h3.1.symm, h3.2.symm⟩
  · show auxDef_106 ε v (aux_sym_133 (aux_sym_7360 ε v (aux_sym_1319 g)).2) = (aux_sym_7360 ε v (aux_sym_1319 g)).1
    rw [(h_step_33896 _).1, eq_of_list_lem_41]
  · have hsub := list_lem_3 ε v (aux_sym_1319 (aux_sym_310 ε v g))
    have hw : aux_sym_133 (aux_sym_7360 ε v (aux_sym_1319 (aux_sym_310 ε v g))).2 = aux_sym_310 ε v g := h_step_12493 g
    obtain ⟨l', hl', h_step_44282, hlen, -⟩ := aux_lem_19153 (aux_sym_7360 ε v (aux_sym_1319 (aux_sym_310 ε v g))).2
    have aux_sym_6672 : aux_sym_1319 (aux_sym_310 ε v g) = l' := by rw [← hw, ← h_step_44282, eq_of_list_lem_131 hn hl']
    exact hsub.eq_of_length_le ((congrArg List.length aux_sym_6672).trans_le hlen)
  · rw [aux_eq_lem_2549 hn, map_pow, unop_pow, ← Fintype.card_perm, pow_card_eq_one, Perm.one_apply]
  · obtain ⟨l, h_step_34078, rfl⟩ := list_eq_of_finset_lem_2 hg
    obtain ⟨l', hl', h_step_44282, -, hmem⟩ := aux_lem_19153 l
    have aux_sym_6672 : aux_sym_1319 (aux_sym_133 l) = l' := by rw [← h_step_44282, eq_of_list_lem_131 hn hl']
    have hS : ∀ i ∈ aux_sym_1319 (aux_sym_133 l), i ∈ S := by
      rw [aux_sym_6672]
      exact fun i hi => h_step_34078 i (hmem i hi)
    exact ⟨aux_lem_4664 (l := (aux_sym_7360 ε v (aux_sym_1319 (aux_sym_133 l))).2) fun i hi => hS i ((list_lem_3 ε v _).subset hi), hS⟩

end aux_sym_5167.aux_sym_7962.AuxNs102
