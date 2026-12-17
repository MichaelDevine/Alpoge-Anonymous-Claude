module

public import Proofs.Topology.FilterDistFinset2

@[expose] public section

open Finset

namespace aux_sym_4249

namespace AuxNs1051.aux_sym_9507
variable {k : ℕ} {Q : Type} (L : Fin 3 → (aux_sym_7379 → Q) → ℚ)

def aux_sym_133 (w : Fin k → Fin 3) (z : aux_sym_7379 → Fin k → Q) : ℚ := ∏ i, L (w i) fun l => z l i

theorem sum_eq_lem_938 (τ : Fin 3 → ℕ) :
    aux_decl_1013 L k τ = ∑ w : Fin k → Fin 3, if ∀ c, #{i | w i = c} = τ c then aux_sym_133 L w else 0 := by
  ext z
  simp only [aux_decl_1013, aux_sym_133, Finset.sum_apply, ite_apply, Pi.zero_apply]

theorem sum_eq_lem_957 [DecidableEq Q] (h : L 0 + L 1 + L 2 = aux_sym_4875 Q) :
    aux_sym_4875 (Fin k → Q) = ∑ w : Fin k → Fin 3, aux_sym_133 L w := by
  ext z
  have h' y : L 0 y + L 1 y + L 2 y = aux_sym_4875 Q y := by simpa using congrFun h y
  simp only [Finset.sum_apply, aux_sym_133]
  rw [← Fintype.prod_sum fun i c => L c fun l => z l i]
  simp only [Fin.sum_univ_three, h', aux_sym_4875, Fintype.prod_boole, funext_iff]
  congr 1
  exact propext forall_comm

theorem sum_prod_eq_lem_8 [Fintype Q] (w : Fin k → Fin 3) :
    ∑ z, |(aux_sym_133 L w z : ℝ)| = ∏ i, ∑ z, |(L (w i) z : ℝ)| := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => by simp [aux_sym_133, Equiv.piComm, abs_prod]

def AuxNs5134 (w : Fin k → Fin 3) (M : Finset (Fin k)) : Prop :=
  (∀ i ∈ M, w i = 0) ∧ ∀ i ∉ M, w i = 0 → ∀ i' ∈ M, i' < i

theorem aux_eq_lem_8868 (w : Fin k → Fin 3) {μ : ℕ} (hμ : μ ≤ #{i | w i = 0}) :
    ∃ M, #M = μ ∧ AuxNs5134 w M := by
  induction μ with
  | zero => exact ⟨∅, rfl, by simp [AuxNs5134]⟩
  | succ μ ih =>
    obtain ⟨M, hM, h0, h1⟩ := ih (by omega)
    obtain ⟨m, hm, aux_sym_2099⟩ := exists_min_image (({i | w i = 0} : Finset (Fin k)) \ M) id
      (sdiff_nonempty.2 fun hs => by have := card_le_card hs; omega)
    simp only [mem_sdiff, mem_filter_univ] at hm
    refine ⟨insert m M, by rw [card_insert_of_notMem hm.2, hM], ?_, fun i hi hw i' hi' => ?_⟩
    · exact fun i hi => (mem_insert.1 hi).elim (· ▸ hm.1) (h0 i)
    · rw [mem_insert, not_or] at hi
      obtain rfl | hi' := mem_insert.1 hi'
      · exact lt_of_le_of_ne (aux_sym_2099 i (by simp [hw, hi.2])) (Ne.symm hi.1)
      · exact h1 i hi.2 hw i' hi'

theorem AuxNs5134.aux_lem_392 {w : Fin k → Fin 3} {M M' : Finset (Fin k)} (h : AuxNs5134 w M)
    (h' : AuxNs5134 w M') (hc : #M = #M') : M = M' := by
  by_contra aux_sym_8036
  obtain ⟨a, ha, ha'⟩ := not_subset.1 fun hs => aux_sym_8036 (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨b, hb, hb'⟩ := not_subset.1 fun hs => aux_sym_8036 (eq_of_subset_of_card_le hs hc.le).symm
  exact lt_asymm (h'.2 a ha' (h.1 a ha) b hb) (h.2 b hb' (h'.1 b hb) a ha)

theorem sum_prod_eq_lem_30 (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    aux_decl_1013 L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * aux_sym_5108 L k τ M z := by
  simp only [aux_decl_1013, aux_sym_5108, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs with hω
  · obtain ⟨M, hM, hF⟩ := aux_eq_lem_8868 ω (μ := μ) (by rw [hω 0]; exact hμ)
    rw [sum_eq_single_of_mem M (mem_powersetCard.2 ⟨subset_univ _, hM⟩), if_pos ⟨hω, hF⟩,
      ← prod_mul_prod_compl M (fun i => L (ω i) fun l => z l i)]
    · exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hF.1 i hi])
    · intro M' hM' aux_sym_8036
      rw [if_neg fun hc => aux_sym_8036 (AuxNs5134.aux_lem_392 hc.2 hF (by rw [(mem_powersetCard.1 hM').2, hM])),
        mul_zero]
  · exact (sum_eq_zero fun M _ => by rw [if_neg fun hc => hω hc.1, mul_zero]).symm

theorem aux_eq_lem_8920 (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : aux_sym_7379 → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : aux_sym_5108 L k τ M z = aux_sym_5108 L k τ M z' := by
  refine sum_congr rfl fun ω _ => if_congr Iff.rfl ?_ rfl
  exact prod_congr rfl fun i hi => congrArg _ (funext fun l => h l i (mem_compl.1 hi))

end AuxNs1051.aux_sym_9507

end aux_sym_4249
