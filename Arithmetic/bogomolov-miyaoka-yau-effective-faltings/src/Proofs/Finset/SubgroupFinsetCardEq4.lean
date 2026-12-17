import Proofs.General.AuxLemmas866

open aux_sym_5167.aux_sym_7962.Order

namespace aux_sym_5167.aux_sym_7962.AuxNs102

private theorem aux_eq_lem_1107 {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) (h : v ∉ e) :
    aux_sym_159 e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    simp only [aux_sym_159, Sym2.lift_mk]
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private theorem aux_eq_lem_236 {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) : aux_sym_159 e (aux_sym_159 e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [aux_sym_159, Sym2.lift_mk]

private theorem mem_of_list_lem_52 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (v : V) (i : Fin d)
    (l : List (Fin d)) : (aux_sym_7360 ε v (i :: l)).2.length =
      (if v ∈ ε i then 1 else 0) + (aux_sym_7360 ε (aux_sym_159 (ε i) v) l).2.length := by
  by_cases h : v ∈ ε i
  · simp [aux_sym_7360, h, Nat.add_comm]
  · simp [aux_sym_7360, h, aux_eq_lem_1107 _ _ h]

private theorem list_lem_3 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) :
    ∀ (l : List (Fin d)) (v : V), (aux_sym_7360 ε v l).2.Sublist l
  | [], v => by simp [aux_sym_7360]
  | i :: l, v => by
    by_cases h : v ∈ ε i
    · simp only [aux_sym_7360, h, ite_true]
      exact (list_lem_3 ε l _).cons_cons i
    · simp only [aux_sym_7360, h, ite_false]
      exact (list_lem_3 ε l v).cons i

private theorem finset_card_eq_lem_17 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (A : Finset V) :
    ∀ l : List (Fin d), (∀ i ∈ l, ∀ v ∈ A, aux_sym_159 (ε i) v ∈ A) →
      ∑ v ∈ A, (aux_sym_7360 ε v l).2.length = (l.map fun i => Finset.card {v ∈ A | v ∈ ε i}).sum
  | [], _ => by simp [aux_sym_7360]
  | i :: l, hA => by
    have hl : ∀ j ∈ l, ∀ v ∈ A, aux_sym_159 (ε j) v ∈ A := fun j hj => hA j (List.mem_cons_of_mem i hj)
    have hi : ∀ v ∈ A, aux_sym_159 (ε i) v ∈ A := hA i List.mem_cons_self
    have hsum : ∑ v ∈ A, (aux_sym_7360 ε (aux_sym_159 (ε i) v) l).2.length = ∑ v ∈ A, (aux_sym_7360 ε v l).2.length :=
      Finset.sum_nbij' (fun v => aux_sym_159 (ε i) v) (fun v => aux_sym_159 (ε i) v) hi hi
        (fun v _ => aux_eq_lem_236 _ v) (fun v _ => aux_eq_lem_236 _ v) (fun _ _ => rfl)
    simp only [mem_of_list_lem_52, Finset.sum_add_distrib, hsum, finset_card_eq_lem_17 ε A l hl, List.map_cons,
      List.sum_cons, Finset.sum_boole, Nat.cast_id]

private theorem finset_card_eq_lem_3 {V : Type} [DecidableEq V] (e : Sym2 V) (he : ¬e.IsDiag) (A : Finset V)
    (hA : ∀ v ∈ A, aux_sym_159 e v ∈ A) :
    Finset.card {v ∈ A | v ∈ e} = if ∃ v ∈ A, v ∈ e then 2 else 0 := by
  induction e using Sym2.ind with
  | h p q =>
    rw [Sym2.mk_isDiag_iff] at he
    have hp : p ∈ A → q ∈ A := fun h => by simpa [aux_sym_159, Sym2.lift_mk] using hA p h
    have hq : q ∈ A → p ∈ A := fun h => by simpa [aux_sym_159, Sym2.lift_mk] using hA q h
    split_ifs with h
    · obtain ⟨v, aux_sym_6589, h_step_45439⟩ := h
      have h_step_47421 : p ∈ A := by
        rcases Sym2.mem_iff.1 h_step_45439 with rfl | rfl
        · exact aux_sym_6589
        · exact hq aux_sym_6589
      have : ({v ∈ A | v ∈ s(p, q)} : Finset V) = {p, q} := by
        ext w
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨h_step_47421, Or.inl rfl⟩
          · exact ⟨hp h_step_47421, Or.inr rfl⟩
      rw [this, Finset.card_pair he]
    · simp only [not_exists, not_and] at h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v aux_sym_6589 => h v aux_sym_6589

private theorem eq_of_list_lem_131 {d : ℕ} (normalForm : AuxNs40) (l : List (Fin d)) (hl : aux_sym_22 l) : aux_sym_1319 (aux_sym_133 l) = l := by
  have hex : ∃ l', aux_sym_22 l' ∧ aux_sym_133 l' = aux_sym_133 l := ⟨l, hl, rfl⟩
  have hspec := Classical.epsilon_spec hex
  exact (normalForm d (aux_sym_133 l)).unique hspec ⟨hl, rfl⟩

private theorem list_sum_eq_of_finset_lem {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℕ) :
    (((List.finRange n).filter (· ∈ S)).map f).sum = ∑ i ∈ S, f i := by
  have key : ∀ l : List (Fin n),
      ((l.filter (· ∈ S)).map f).sum = (l.map fun i => if i ∈ S then f i else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => by_cases h : a ∈ S <;> simp [h, ih]
  rw [key, ← Fin.sum_univ_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]


private theorem list_eq_of_finset_lem_3 (normalForm : AuxNs40) {d : ℕ} (S : Finset (Fin d)) :
    aux_sym_1319 (aux_sym_160 S) = (List.finRange d).filter (· ∈ S) :=
  eq_of_list_lem_131 normalForm _ ((((List.pairwise_lt_finRange _).filter _).imp ne_of_lt).isChain)

private theorem list_lt_lem_15 {d : ℕ} :
    ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → aux_sym_7863 l = l.length - 1
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp [aux_sym_7863]
  | a :: b :: l, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl List.mem_cons_self
    have aux_sym_5024 : aux_sym_302 (some a) (some b) = 1 :=
      Int.sign_eq_one_of_pos (by have : (a : ℕ) < b := hab; omega)
    rw [aux_sym_7863, aux_sym_5024, list_lt_lem_15 (b :: l) hl.of_cons (List.cons_ne_nil _ _)]
    simp only [List.length_cons]
    push_cast
    ring

private theorem eq_of_finset_lem_356 (normalForm : AuxNs40) (branch : AuxNs364) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (h : aux_sym_310 ε v (aux_sym_160 S) ≠ 1) :
    aux_decl_501 (aux_sym_310 ε v (aux_sym_160 S)) = ((aux_sym_1319 (aux_sym_310 ε v (aux_sym_160 S))).length : ℤ) - 1 := by
  have h_step_3314 : ((aux_sym_7360 ε v ((List.finRange d).filter (· ∈ S))).2).Pairwise (· < ·) :=
    ((List.pairwise_lt_finRange _).filter _).sublist (list_lem_3 ε _ v)
  have h_step_25383 : aux_sym_310 ε v (aux_sym_160 S) = aux_sym_133 (aux_sym_7360 ε v ((List.finRange d).filter (· ∈ S))).2 := by
    rw [aux_sym_310, list_eq_of_finset_lem_3 normalForm]
  have aux_sym_8036 : (aux_sym_7360 ε v ((List.finRange d).filter (· ∈ S))).2 ≠ [] := by
    intro h0
    exact h (by rw [h_step_25383, h0]; rfl)
  rw [h_step_25383, eq_of_list_lem_131 normalForm _ (h_step_3314.imp ne_of_lt).isChain, (branch d).1 _ (h_step_3314.imp ne_of_lt).isChain]
  exact list_lt_lem_15 _ h_step_3314 aux_sym_8036

private theorem aux_sym_5626 {d : ℕ} (S : Finset (Fin d)) : aux_sym_160 S ∈ aux_sym_60 S := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem aux_eq_lem_5680 (aux_sym_7177 : cardDef_3) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (g : Order.aux_sym_348 (d + 2)) (v : V) (j : ℕ)
    (h : aux_sym_310 ε (auxDef_106 ε v g) (g ^ j) = 1) : aux_sym_310 ε v (g ^ j) = 1 := by
  have hW := aux_sym_7177 d V ε
  have hmul : ∀ u a b, auxDef_106 ε u (a * b) = auxDef_106 ε (auxDef_106 ε u a) b ∧
      aux_sym_310 ε u (a * b) = aux_sym_310 ε u a * aux_sym_310 ε (auxDef_106 ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  have h_step_14939 : ∀ u, auxDef_106 ε (auxDef_106 ε u g) g⁻¹ = u := fun u => by
    rw [← (hmul u g g⁻¹).1, mul_inv_cancel, (hW u).2.1]
  have hfix : auxDef_106 ε (auxDef_106 ε v g) (g ^ j) = auxDef_106 ε v g := by
    rw [← ((hW _).2.2.2.2 (g ^ j)).2.1, h, (hW _).2.1]
  have aux_sym_9899 : auxDef_106 ε (auxDef_106 ε v (g ^ j)) g = auxDef_106 ε v g := by
    rw [← (hmul v (g ^ j) g).1, ← pow_succ, pow_succ', (hmul v g (g ^ j)).1, hfix]
  have aux_sym_6589 : auxDef_106 ε v (g ^ j) = v := by
    rw [← h_step_14939 (auxDef_106 ε v (g ^ j)), aux_sym_9899, h_step_14939]
  have h1 : aux_sym_310 ε v (g ^ (j + 1)) = aux_sym_310 ε v g := by
    rw [pow_succ', (hmul v g (g ^ j)).2, h, mul_one]
  have h2 : aux_sym_310 ε v (g ^ (j + 1)) = aux_sym_310 ε v (g ^ j) * aux_sym_310 ε v g := by
    rw [pow_succ, (hmul v (g ^ j) g).2, aux_sym_6589]
  exact mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)

private theorem finset_sum_ne_lem (normalForm : AuxNs40) (branch : AuxNs364) (aux_sym_7177 : cardDef_3) (least : AuxNs3908)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (n : ℕ) : ∀ v : V, (∀ j ∈ Set.Icc 1 (n + 1), aux_sym_310 ε v (aux_sym_160 S ^ j) ≠ 1) →
      aux_decl_501 (aux_sym_310 ε v (aux_sym_160 S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
        ((aux_sym_1319 (aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ j)) (aux_sym_160 S))).length : ℤ) - 2 * n - 1 := by
  have hW := aux_sym_7177 d V ε
  have hmul : ∀ u a b, auxDef_106 ε u (a * b) = auxDef_106 ε (auxDef_106 ε u a) b ∧
      aux_sym_310 ε u (a * b) = aux_sym_310 ε u a * aux_sym_310 ε (auxDef_106 ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  induction n with
  | zero =>
    intro v aux_sym_8036
    have h1 := aux_sym_8036 1 ⟨le_rfl, le_rfl⟩
    rw [pow_one] at h1
    simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, (hW v).2.1, CharP.cast_eq_zero,
      mul_zero, sub_zero]
    exact eq_of_finset_lem_356 normalForm branch ε S v h1
  | succ n ih =>
    intro v aux_sym_8036
    set c := aux_sym_160 S with hc
    set w := auxDef_106 ε v c with hw
    have hne' : ∀ j ∈ Set.Icc 1 (n + 1), aux_sym_310 ε w (c ^ j) ≠ 1 := fun j hj h0 =>
      aux_sym_8036 j ⟨hj.1, by have := hj.2; omega⟩ (aux_eq_lem_5680 aux_sym_7177 ε c v j h0)
    have hP : aux_sym_310 ε v (c ^ (n + 1 + 1)) = aux_sym_310 ε v c * aux_sym_310 ε w (c ^ (n + 1)) := by
      rw [pow_succ' c (n + 1), (hmul v c _).2]
    have hneq : aux_sym_310 ε v (c ^ (n + 1 + 1)) ≠ aux_sym_310 ε v c := by
      intro h
      rw [hP] at h
      exact aux_sym_8036 (n + 1) ⟨by omega, by omega⟩
        (aux_eq_lem_5680 aux_sym_7177 ε c v (n + 1) (mul_left_cancel (h.trans (mul_one _).symm)))
    have hl := least d V ε S v (c ^ (n + 1 + 1)) (Subgroup.pow_mem _ (aux_sym_5626 S) _)
      (aux_sym_8036 (n + 1 + 1) ⟨by omega, le_rfl⟩) hneq
    rw [aux_decl_989, hP, inv_mul_cancel_left] at hl
    have h1 := aux_sym_8036 1 ⟨le_rfl, by omega⟩
    rw [pow_one] at h1
    have hbase := eq_of_finset_lem_356 normalForm branch ε S v h1
    have hsum : ∑ j ∈ Finset.range (n + 1 + 1), ((aux_sym_1319 (aux_sym_310 ε (auxDef_106 ε v (c ^ j)) c)).length : ℤ) =
        ∑ j ∈ Finset.range (n + 1), ((aux_sym_1319 (aux_sym_310 ε (auxDef_106 ε w (c ^ j)) c)).length : ℤ) +
          ((aux_sym_1319 (aux_sym_310 ε v c)).length : ℤ) := by
      rw [Finset.sum_range_succ', pow_zero, (hW v).2.1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', (hmul v c _).1]
    rw [hP, hsum]
    have := ih w hne'
    push_cast
    linarith

private theorem finset_card_eq_lem_23 (normalForm : AuxNs40) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (hε : ∀ i, ¬(ε i).IsDiag) (A : Finset V)
    (hA : ∀ i ∈ S, ∀ v ∈ A, aux_sym_159 (ε i) v ∈ A) :
    ∑ v ∈ A, (aux_sym_1319 (aux_sym_310 ε v (aux_sym_160 S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i} := by
  set L := (List.finRange (d + 2)).filter (· ∈ S) with hL
  have h_step_23154 : L.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have h_step_16961 : aux_sym_1319 (aux_sym_160 S) = L := eq_of_list_lem_131 normalForm L (h_step_23154.imp ne_of_lt).isChain
  have aux_sym_6672 : ∀ v, aux_sym_1319 (aux_sym_310 ε v (aux_sym_160 S)) = (aux_sym_7360 ε v L).2 := fun v => by
    rw [aux_sym_310, h_step_16961]
    exact eq_of_list_lem_131 normalForm _ (((h_step_23154.sublist (list_lem_3 ε L v)).imp ne_of_lt).isChain)
  have h_step_42221 : ∀ i ∈ L, ∀ v ∈ A, aux_sym_159 (ε i) v ∈ A := fun i hi => hA i (by simpa [hL] using hi)
  simp only [aux_sym_6672]
  rw [finset_card_eq_lem_17 ε A L h_step_42221, hL, list_sum_eq_of_finset_lem,
    Finset.sum_congr rfl fun i _ => finset_card_eq_lem_3 (ε i) (hε i) A (hA i ‹_›)]
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem aux_lem_24533 : auxDef_5441 := by
  intro normalForm branch aux_sym_7177 least d V _ _ ε S
  exact ⟨fun v n aux_sym_8036 => finset_sum_ne_lem normalForm branch aux_sym_7177 least ε S n v aux_sym_8036,
    fun hε A hA => finset_card_eq_lem_23 normalForm ε S hε A hA⟩

end aux_sym_5167.aux_sym_7962.AuxNs102
