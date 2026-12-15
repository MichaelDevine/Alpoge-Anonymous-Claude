import Proofs.CoreArithmetic.CoreArithmeticNs52CoreArithmeticEqPart5

open Arithmetic2.MilnorWood.Order

namespace Arithmetic2.MilnorWood.CoreArithmeticNs52

private theorem combinatorics_graph_eq_lem_326 {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) (h : v ∉ e) :
    matrix_lt_lem e v = v := by
  induction e using Sym2.ind with
  | h p q =>
    simp only [Sym2.mem_iff, not_or] at h
    simp only [matrix_lt_lem, Sym2.lift_mk]
    exact Equiv.swap_apply_of_ne_of_ne h.1 h.2

private theorem tensor_liouville_eq_lem_16 {V : Type} [DecidableEq V] (e : Sym2 V) (v : V) : matrix_lt_lem e (matrix_lt_lem e v) = v := by
  induction e using Sym2.ind with
  | h p q => simp [matrix_lt_lem, Sym2.lift_mk]

private theorem combinatorics_graph_mem_lem_302 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (v : V) (i : Fin d)
    (l : List (Fin d)) : (sum_eq_lem_1714 ε v (i :: l)).2.length =
      (if v ∈ ε i then 1 else 0) + (sum_eq_lem_1714 ε (matrix_lt_lem (ε i) v) l).2.length := by
  by_cases h : v ∈ ε i
  · simp [sum_eq_lem_1714, h, Nat.add_comm]
  · simp [sum_eq_lem_1714, h, combinatorics_graph_eq_lem_326 _ _ h]

private theorem core_arithmetic_eq_of_abs_lem_10 {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) :
    ∀ (l : List (Fin d)) (v : V), (sum_eq_lem_1714 ε v l).2.Sublist l
  | [], v => by simp [sum_eq_lem_1714]
  | i :: l, v => by
    by_cases h : v ∈ ε i
    · simp only [sum_eq_lem_1714, h, ite_true]
      exact (core_arithmetic_eq_of_abs_lem_10 ε l _).cons_cons i
    · simp only [sum_eq_lem_1714, h, ite_false]
      exact (core_arithmetic_eq_of_abs_lem_10 ε l v).cons i

private theorem combinatorics_graph_mem_of_card_abs_lem {d : ℕ} {V : Type} [DecidableEq V] (ε : Fin d → Sym2 V) (A : Finset V) :
    ∀ l : List (Fin d), (∀ i ∈ l, ∀ v ∈ A, matrix_lt_lem (ε i) v ∈ A) →
      ∑ v ∈ A, (sum_eq_lem_1714 ε v l).2.length = (l.map fun i => Finset.card {v ∈ A | v ∈ ε i}).sum
  | [], _ => by simp [sum_eq_lem_1714]
  | i :: l, hA => by
    have hl : ∀ j ∈ l, ∀ v ∈ A, matrix_lt_lem (ε j) v ∈ A := fun j hj => hA j (List.mem_cons_of_mem i hj)
    have hi : ∀ v ∈ A, matrix_lt_lem (ε i) v ∈ A := hA i List.mem_cons_self
    have hsum : ∑ v ∈ A, (sum_eq_lem_1714 ε (matrix_lt_lem (ε i) v) l).2.length = ∑ v ∈ A, (sum_eq_lem_1714 ε v l).2.length :=
      Finset.sum_nbij' (fun v => matrix_lt_lem (ε i) v) (fun v => matrix_lt_lem (ε i) v) hi hi
        (fun v _ => tensor_liouville_eq_lem_16 _ v) (fun v _ => tensor_liouville_eq_lem_16 _ v) (fun _ _ => rfl)
    simp only [combinatorics_graph_mem_lem_302, Finset.sum_add_distrib, hsum, combinatorics_graph_mem_of_card_abs_lem ε A l hl, List.map_cons,
      List.sum_cons, Finset.sum_boole, Nat.cast_id]

private theorem card_abs_exists_lem {V : Type} [DecidableEq V] (e : Sym2 V) (he : ¬e.IsDiag) (A : Finset V)
    (hA : ∀ v ∈ A, matrix_lt_lem e v ∈ A) :
    Finset.card {v ∈ A | v ∈ e} = if ∃ v ∈ A, v ∈ e then 2 else 0 := by
  induction e using Sym2.ind with
  | h p q =>
    rw [Sym2.mk_isDiag_iff] at he
    have hp : p ∈ A → q ∈ A := fun h => by simpa [matrix_lt_lem, Sym2.lift_mk] using hA p h
    have hq : q ∈ A → p ∈ A := fun h => by simpa [matrix_lt_lem, Sym2.lift_mk] using hA q h
    split_ifs with h
    · obtain ⟨v, core_arithmetic_eq_lem_15176, h_eq_hyp_7886⟩ := h
      have h_step_hyp_53576 : p ∈ A := by
        rcases Sym2.mem_iff.1 h_eq_hyp_7886 with rfl | rfl
        · exact core_arithmetic_eq_lem_15176
        · exact hq core_arithmetic_eq_lem_15176
      have : ({v ∈ A | v ∈ s(p, q)} : Finset V) = {p, q} := by
        ext w
        simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun h => h.2
        · rintro (rfl | rfl)
          · exact ⟨h_step_hyp_53576, Or.inl rfl⟩
          · exact ⟨hp h_step_hyp_53576, Or.inr rfl⟩
      rw [this, Finset.card_pair he]
    · simp only [not_exists, not_and] at h
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun v core_arithmetic_eq_lem_15176 => h v core_arithmetic_eq_lem_15176

private theorem core_arithmetic_eq_lem_22442 {d : ℕ} (normalForm : DyadicSignedPlaquetteExpansion) (l : List (Fin d)) (hl : PolynomialRingsNs6 l) : sum_exists_of_lin_indep_lem (abs_sum_exists_of_deg_lem l) = l := by
  have hex : ∃ l', PolynomialRingsNs6 l' ∧ abs_sum_exists_of_deg_lem l' = abs_sum_exists_of_deg_lem l := ⟨l, hl, rfl⟩
  have hspec := Classical.epsilon_spec hex
  exact (normalForm d (abs_sum_exists_of_deg_lem l)).unique hspec ⟨hl, rfl⟩

private theorem sum_mem_lem_598 {n : ℕ} (S : Finset (Fin n)) (f : Fin n → ℕ) :
    (((List.finRange n).filter (· ∈ S)).map f).sum = ∑ i ∈ S, f i := by
  have key : ∀ l : List (Fin n),
      ((l.filter (· ∈ S)).map f).sum = (l.map fun i => if i ∈ S then f i else 0).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih => by_cases h : a ∈ S <;> simp [h, ih]
  rw [key, ← Fin.sum_univ_def, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]


private theorem combinatorics_graph_mem_lem_156 (normalForm : DyadicSignedPlaquetteExpansion) {d : ℕ} (S : Finset (Fin d)) :
    sum_exists_of_lin_indep_lem (coreArithmeticDef_36 S) = (List.finRange d).filter (· ∈ S) :=
  core_arithmetic_eq_lem_22442 normalForm _ ((((List.pairwise_lt_finRange _).filter _).imp ne_of_lt).isChain)

private theorem combinatorics_graph_lt_of_abs_lem_8 {d : ℕ} :
    ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → coreArithmeticDef_2112 l = l.length - 1
  | [], _, h => absurd rfl h
  | [_], _, _ => by simp [coreArithmeticDef_2112]
  | a :: b :: l, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl List.mem_cons_self
    have core_arithmetic_exists_lem_630 : matrix_linear_eq_lem_192 (some a) (some b) = 1 :=
      Int.sign_eq_one_of_pos (by have : (a : ℕ) < b := hab; omega)
    rw [coreArithmeticDef_2112, core_arithmetic_exists_lem_630, combinatorics_graph_lt_of_abs_lem_8 (b :: l) hl.of_cons (List.cons_ne_nil _ _)]
    simp only [List.length_cons]
    push_cast
    ring

private theorem combinatorics_graph_eq_lem_5088 (normalForm : DyadicSignedPlaquetteExpansion) (branch : MatrixLinearNs118) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin d → Sym2 V) (S : Finset (Fin d)) (v : V) (h : derivDef_8 ε v (coreArithmeticDef_36 S) ≠ 1) :
    coreArithmeticDef_330 (derivDef_8 ε v (coreArithmeticDef_36 S)) = ((sum_exists_of_lin_indep_lem (derivDef_8 ε v (coreArithmeticDef_36 S))).length : ℤ) - 1 := by
  have h_eq_hyp_534 : ((sum_eq_lem_1714 ε v ((List.finRange d).filter (· ∈ S))).2).Pairwise (· < ·) :=
    ((List.pairwise_lt_finRange _).filter _).sublist (core_arithmetic_eq_of_abs_lem_10 ε _ v)
  have h_step_hyp_28732 : derivDef_8 ε v (coreArithmeticDef_36 S) = abs_sum_exists_of_deg_lem (sum_eq_lem_1714 ε v ((List.finRange d).filter (· ∈ S))).2 := by
    rw [derivDef_8, combinatorics_graph_mem_lem_156 normalForm]
  have coeff_ne_zero_of_val_lem : (sum_eq_lem_1714 ε v ((List.finRange d).filter (· ∈ S))).2 ≠ [] := by
    intro h0
    exact h (by rw [h_step_hyp_28732, h0]; rfl)
  rw [h_step_hyp_28732, core_arithmetic_eq_lem_22442 normalForm _ (h_eq_hyp_534.imp ne_of_lt).isChain, (branch d).1 _ (h_eq_hyp_534.imp ne_of_lt).isChain]
  exact combinatorics_graph_lt_of_abs_lem_8 _ h_eq_hyp_534 coeff_ne_zero_of_val_lem

private theorem core_arithmetic_mem_lem_654 {d : ℕ} (S : Finset (Fin d)) : coreArithmeticDef_36 S ∈ core_arithmetic_prop_lem_12 S := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

private theorem abs_eq_lem_552 (val_fld_4346 : IsCombinatoricsGraphMemPred) {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (g : Order.CoreArithmeticNs212 (d + 2)) (v : V) (j : ℕ)
    (h : derivDef_8 ε (combinatoricsGraphDef_16 ε v g) (g ^ j) = 1) : derivDef_8 ε v (g ^ j) = 1 := by
  have hW := val_fld_4346 d V ε
  have hmul : ∀ u a b, combinatoricsGraphDef_16 ε u (a * b) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε u a) b ∧
      derivDef_8 ε u (a * b) = derivDef_8 ε u a * derivDef_8 ε (combinatoricsGraphDef_16 ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  have h_step_hyp_16948 : ∀ u, combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε u g) g⁻¹ = u := fun u => by
    rw [← (hmul u g g⁻¹).1, mul_inv_cancel, (hW u).2.1]
  have hfix : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v g) (g ^ j) = combinatoricsGraphDef_16 ε v g := by
    rw [← ((hW _).2.2.2.2 (g ^ j)).2.1, h, (hW _).2.1]
  have IsTensorLiouvillePropPred10 : combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε v (g ^ j)) g = combinatoricsGraphDef_16 ε v g := by
    rw [← (hmul v (g ^ j) g).1, ← pow_succ, pow_succ', (hmul v g (g ^ j)).1, hfix]
  have core_arithmetic_eq_lem_15176 : combinatoricsGraphDef_16 ε v (g ^ j) = v := by
    rw [← h_step_hyp_16948 (combinatoricsGraphDef_16 ε v (g ^ j)), IsTensorLiouvillePropPred10, h_step_hyp_16948]
  have h1 : derivDef_8 ε v (g ^ (j + 1)) = derivDef_8 ε v g := by
    rw [pow_succ', (hmul v g (g ^ j)).2, h, mul_one]
  have h2 : derivDef_8 ε v (g ^ (j + 1)) = derivDef_8 ε v (g ^ j) * derivDef_8 ε v g := by
    rw [pow_succ, (hmul v (g ^ j) g).2, core_arithmetic_eq_lem_15176]
  exact mul_right_cancel ((h2.symm.trans h1).trans (one_mul _).symm)

private theorem sum_ne_lem_12 (normalForm : DyadicSignedPlaquetteExpansion) (branch : MatrixLinearNs118) (val_fld_4346 : IsCombinatoricsGraphMemPred) (least : MatrixLinearNs1578)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (n : ℕ) : ∀ v : V, (∀ j ∈ Set.Icc 1 (n + 1), derivDef_8 ε v (coreArithmeticDef_36 S ^ j) ≠ 1) →
      coreArithmeticDef_330 (derivDef_8 ε v (coreArithmeticDef_36 S ^ (n + 1))) = ∑ j ∈ Finset.range (n + 1),
        ((sum_exists_of_lin_indep_lem (derivDef_8 ε (combinatoricsGraphDef_16 ε v (coreArithmeticDef_36 S ^ j)) (coreArithmeticDef_36 S))).length : ℤ) - 2 * n - 1 := by
  have hW := val_fld_4346 d V ε
  have hmul : ∀ u a b, combinatoricsGraphDef_16 ε u (a * b) = combinatoricsGraphDef_16 ε (combinatoricsGraphDef_16 ε u a) b ∧
      derivDef_8 ε u (a * b) = derivDef_8 ε u a * derivDef_8 ε (combinatoricsGraphDef_16 ε u a) b := fun u a b => ((hW u).2.2.2.2 a).1 b
  induction n with
  | zero =>
    intro v coeff_ne_zero_of_val_lem
    have h1 := coeff_ne_zero_of_val_lem 1 ⟨le_rfl, le_rfl⟩
    rw [pow_one] at h1
    simp only [zero_add, pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, (hW v).2.1, CharP.cast_eq_zero,
      mul_zero, sub_zero]
    exact combinatorics_graph_eq_lem_5088 normalForm branch ε S v h1
  | succ n ih =>
    intro v coeff_ne_zero_of_val_lem
    set c := coreArithmeticDef_36 S with hc
    set w := combinatoricsGraphDef_16 ε v c with hw
    have hne' : ∀ j ∈ Set.Icc 1 (n + 1), derivDef_8 ε w (c ^ j) ≠ 1 := fun j hj h0 =>
      coeff_ne_zero_of_val_lem j ⟨hj.1, by have := hj.2; omega⟩ (abs_eq_lem_552 val_fld_4346 ε c v j h0)
    have hP : derivDef_8 ε v (c ^ (n + 1 + 1)) = derivDef_8 ε v c * derivDef_8 ε w (c ^ (n + 1)) := by
      rw [pow_succ' c (n + 1), (hmul v c _).2]
    have hneq : derivDef_8 ε v (c ^ (n + 1 + 1)) ≠ derivDef_8 ε v c := by
      intro h
      rw [hP] at h
      exact coeff_ne_zero_of_val_lem (n + 1) ⟨by omega, by omega⟩
        (abs_eq_lem_552 val_fld_4346 ε c v (n + 1) (mul_left_cancel (h.trans (mul_one _).symm)))
    have hl := least d V ε S v (c ^ (n + 1 + 1)) (Subgroup.pow_mem _ (core_arithmetic_mem_lem_654 S) _)
      (coeff_ne_zero_of_val_lem (n + 1 + 1) ⟨by omega, le_rfl⟩) hneq
    rw [coreArithmeticDef_2784, hP, inv_mul_cancel_left] at hl
    have h1 := coeff_ne_zero_of_val_lem 1 ⟨le_rfl, by omega⟩
    rw [pow_one] at h1
    have hbase := combinatorics_graph_eq_lem_5088 normalForm branch ε S v h1
    have hsum : ∑ j ∈ Finset.range (n + 1 + 1), ((sum_exists_of_lin_indep_lem (derivDef_8 ε (combinatoricsGraphDef_16 ε v (c ^ j)) c)).length : ℤ) =
        ∑ j ∈ Finset.range (n + 1), ((sum_exists_of_lin_indep_lem (derivDef_8 ε (combinatoricsGraphDef_16 ε w (c ^ j)) c)).length : ℤ) +
          ((sum_exists_of_lin_indep_lem (derivDef_8 ε v c)).length : ℤ) := by
      rw [Finset.sum_range_succ', pow_zero, (hW v).2.1]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ', (hmul v c _).1]
    rw [hP, hsum]
    have := ih w hne'
    push_cast
    linarith

private theorem card_abs_sum_exists_lem_4 (normalForm : DyadicSignedPlaquetteExpansion) {d : ℕ} {V : Type} [DecidableEq V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (hε : ∀ i, ¬(ε i).IsDiag) (A : Finset V)
    (hA : ∀ i ∈ S, ∀ v ∈ A, matrix_lt_lem (ε i) v ∈ A) :
    ∑ v ∈ A, (sum_exists_of_lin_indep_lem (derivDef_8 ε v (coreArithmeticDef_36 S))).length = 2 * Finset.card {i ∈ S | ∃ v ∈ A, v ∈ ε i} := by
  set L := (List.finRange (d + 2)).filter (· ∈ S) with hL
  have h_step_hyp_26192 : L.Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have h_step_hyp_19178 : sum_exists_of_lin_indep_lem (coreArithmeticDef_36 S) = L := core_arithmetic_eq_lem_22442 normalForm L (h_step_hyp_26192.imp ne_of_lt).isChain
  have submodule_le_lem_172 : ∀ v, sum_exists_of_lin_indep_lem (derivDef_8 ε v (coreArithmeticDef_36 S)) = (sum_eq_lem_1714 ε v L).2 := fun v => by
    rw [derivDef_8, h_step_hyp_19178]
    exact core_arithmetic_eq_lem_22442 normalForm _ (((h_step_hyp_26192.sublist (core_arithmetic_eq_of_abs_lem_10 ε L v)).imp ne_of_lt).isChain)
  have h_le_hyp_11758 : ∀ i ∈ L, ∀ v ∈ A, matrix_lt_lem (ε i) v ∈ A := fun i hi => hA i (by simpa [hL] using hi)
  simp only [submodule_le_lem_172]
  rw [combinatorics_graph_mem_of_card_abs_lem ε A L h_le_hyp_11758, hL, sum_mem_lem_598,
    Finset.sum_congr rfl fun i _ => card_abs_exists_lem (ε i) (hε i) A (hA i ‹_›)]
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> simp

theorem combinatorics_graph_eq_lem_4618 : IsCoreArithmeticEqPred1150 := by
  intro normalForm branch val_fld_4346 least d V _ _ ε S
  exact ⟨fun v n coeff_ne_zero_of_val_lem => sum_ne_lem_12 normalForm branch val_fld_4346 least ε S n v coeff_ne_zero_of_val_lem,
    fun hε A hA => card_abs_sum_exists_lem_4 normalForm ε S hε A hA⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs52
