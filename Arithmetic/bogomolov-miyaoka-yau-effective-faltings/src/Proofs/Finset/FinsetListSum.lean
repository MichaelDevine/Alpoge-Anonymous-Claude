import Proofs.General.AuxLemmas866

namespace aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetListNs3
open aux_sym_5167.aux_sym_7962.Order aux_sym_5167.aux_sym_7962.AuxNs102

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma list_lem_3 (ε : Fin d → Sym2 V) : ∀ (v : V) (l : List (Fin d)), (aux_sym_7360 ε v l).2.Sublist l
  | _, [] => by simp [aux_sym_7360]
  | v, i :: l => by
    unfold aux_sym_7360
    split_ifs
    · exact (list_lem_3 ε _ l).cons_cons i
    · exact (list_lem_3 ε v l).cons i

private lemma aux_eq_lem_12661 (hN : AuxNs40) (g : Order.aux_sym_348 d) : aux_sym_22 (aux_sym_1319 g) ∧ aux_sym_133 (aux_sym_1319 g) = g :=
  Classical.epsilon_spec (p := fun l => aux_sym_22 l ∧ aux_sym_133 l = g) (hN d g).exists

private lemma eq_of_list_lem_36 (hN : AuxNs40) {g : Order.aux_sym_348 d} {l : List (Fin d)} (hl : aux_sym_22 l) (hw : aux_sym_133 l = g) :
    aux_sym_1319 g = l :=
  (hN d g).unique (aux_eq_lem_12661 hN g) ⟨hl, hw⟩

private lemma aux_eq_lem_1813 {a b : Fin d} (h : a < b) : aux_sym_302 (some a) (some b) = 1 := by
  simp only [aux_sym_302]
  exact Int.sign_eq_one_of_pos (by have := Fin.lt_def.1 h; omega)

private lemma list_lt_lem_7 : ∀ l : List (Fin d), l.Pairwise (· < ·) → l ≠ [] → aux_sym_7863 l + 1 = l.length
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp [aux_sym_7863]
  | a :: b :: t, hl, _ => by
    have hab : a < b := List.rel_of_pairwise_cons hl (by simp)
    have ih := list_lt_lem_7 (b :: t) (List.Pairwise.of_cons hl) (by simp)
    simp only [aux_sym_7863, List.length_cons] at ih ⊢
    rw [aux_eq_lem_1813 hab]
    push_cast at ih ⊢
    omega

private lemma lt_of_finset_lem_17 (hN : AuxNs40) (hW : cardDef_3) {V : Type} [DecidableEq V] [Fintype V]
    (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2))) (w : V) :
    (aux_sym_1319 (aux_sym_310 ε w (aux_sym_160 S))).Pairwise (· < ·) := by
  have hL : ((List.finRange (d + 2)).filter (· ∈ S)).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have hK := hL.sublist (list_lem_3 ε w ((List.finRange (d + 2)).filter (· ∈ S)))
  have h_step_25383 : aux_sym_310 ε w (aux_sym_160 S) = aux_sym_133 (aux_sym_7360 ε w ((List.finRange (d + 2)).filter (· ∈ S))).2 :=
    ((hW d V ε w).1 _).2
  rw [h_step_25383, eq_of_list_lem_36 hN (hK.imp fun h => ne_of_lt h).isChain rfl]
  exact hK

theorem finset_sum_eq_lem_143 (hN : AuxNs40) (hB : AuxNs364) (hW : cardDef_3) (hBC : finsetCardSumDef_19)
    {d : ℕ} {V : Type} [DecidableEq V] [Fintype V] (ε : Fin (d + 2) → Sym2 V) (S : Finset (Fin (d + 2)))
    (v : V) (N : ℕ) (aux_sym_6804 : 0 < N) (h1 : aux_sym_310 ε v (aux_sym_160 S ^ N) = 1)
    (aux_sym_2099 : ∀ j, 0 < j → j < N → aux_sym_310 ε v (aux_sym_160 S ^ j) ≠ 1) :
    ∑ j ∈ Finset.range N, ((aux_sym_1319 (aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ j)) (aux_sym_160 S))).length : ℤ) = 2 * N - 2 := by
  have hmul : ∀ w g h, aux_sym_310 ε w (g * h) = aux_sym_310 ε w g * aux_sym_310 ε (auxDef_106 ε w g) h :=
    fun w g h => (((hW d V ε w).2.2.2.2 g).1 h).2
  have h_step_42214 : aux_sym_1319 (1 : Order.aux_sym_348 (d + 2)) = [] := eq_of_list_lem_36 hN (by simp [aux_sym_22]) (by simp [aux_sym_133])
  have hlen : ∀ w, aux_sym_310 ε w (aux_sym_160 S) ≠ 1 →
      aux_decl_501 (aux_sym_310 ε w (aux_sym_160 S)) = ((aux_sym_1319 (aux_sym_310 ε w (aux_sym_160 S))).length : ℤ) - 1 := by
    intro w hw
    have aux_sym_8036 : aux_sym_1319 (aux_sym_310 ε w (aux_sym_160 S)) ≠ [] := by
      intro h
      apply hw
      rw [← (aux_eq_lem_12661 hN (aux_sym_310 ε w (aux_sym_160 S))).2, h]
      simp [aux_sym_133]
    have := list_lt_lem_7 _ (lt_of_finset_lem_17 hN hW ε S w) aux_sym_8036
    show aux_sym_7863 (aux_sym_1319 _) = _
    omega
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  rcases n with _ | n
  · rw [zero_add, pow_one] at h1
    simp [(hW d V ε v).2.1, h1, h_step_42214]
  · have hbc := (hBC d V ε S).1 v n (by
      intro j hj
      simp only [Set.mem_Icc] at hj
      exact aux_sym_2099 j (by omega) (by omega))
    have hsplit : aux_sym_310 ε v (aux_sym_160 S ^ (n + 1 + 1)) =
        aux_sym_310 ε v (aux_sym_160 S ^ (n + 1)) * aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ (n + 1))) (aux_sym_160 S) := by
      rw [pow_succ]; exact hmul v _ _
    rw [hsplit] at h1
    have hinv := eq_inv_of_mul_eq_one_left h1
    have aux_sym_8036 : aux_sym_310 ε (auxDef_106 ε v (aux_sym_160 S ^ (n + 1))) (aux_sym_160 S) ≠ 1 := by
      intro h
      exact aux_sym_2099 (n + 1) (by omega) (by omega) (by rw [hinv, h, inv_one])
    rw [hinv, (hB (d + 2)).2.2.1, hlen _ aux_sym_8036] at hbc
    rw [Finset.sum_range_succ]
    push_cast
    linarith

end aux_sym_5167.aux_sym_7962.AuxNs102.AuxNs3344.AuxNs704.FinsetListNs3
