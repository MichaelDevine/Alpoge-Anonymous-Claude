module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticNs2748

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552.WittSubspaceNs1056
variable {k : ℕ} {Q : Type} (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ)

def abs_sum_exists_of_deg_lem (w : Fin k → Fin 3) (z : CoreArithmeticNs2748 → Fin k → Q) : ℚ := ∏ i, L (w i) fun l => z l i

theorem abs_eq_of_sum_lem_10 (τ : Fin 3 → ℕ) :
    IsSumProdMemPred2 L k τ = ∑ w : Fin k → Fin 3, if ∀ c, #{i | w i = c} = τ c then abs_sum_exists_of_deg_lem L w else 0 := by
  funext z
  rw [Finset.sum_apply]
  refine sum_congr rfl fun w _ => ?_
  split_ifs <;> rfl

theorem core_arithmetic_prop_of_sum_lem_150 [DecidableEq Q] (h : L 0 + L 1 + L 2 = coreArithmeticDef_1280 Q) :
    coreArithmeticDef_1280 (Fin k → Q) = ∑ w : Fin k → Fin 3, abs_sum_exists_of_deg_lem L w := by
  funext z
  have hsum : ∀ y, ∑ c, L c y = coreArithmeticDef_1280 Q y := fun y => by rw [Fin.sum_univ_three, ← h]; rfl
  simp only [Finset.sum_apply, abs_sum_exists_of_deg_lem]
  rw [← Fintype.prod_sum fun (i : Fin k) c => L c fun l => z l i]
  simp only [hsum, coreArithmeticDef_1280, Fintype.prod_boole]
  congr 1
  exact propext ⟨fun H i d => congrFun (H d) i, fun H d => funext fun i => H i d⟩

theorem abs_sum_prod_eq_lem_2 [Fintype Q] (w : Fin k → Fin 3) :
    ∑ z, |(abs_sum_exists_of_deg_lem L w z : ℝ)| = ∏ i, ∑ z, |(L (w i) z : ℝ)| := by
  rw [Fintype.prod_sum fun i z => |(L (w i) z : ℝ)|]
  refine Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => ?_
  rw [abs_sum_exists_of_deg_lem, Rat.cast_prod, abs_prod]
  rfl

def CoreArithmeticNs3010 (w : Fin k → Fin 3) (M : Finset (Fin k)) : Prop :=
  (∀ i ∈ M, w i = 0) ∧ ∀ i ∉ M, w i = 0 → ∀ i' ∈ M, i' < i

theorem abs_exists_lem_306 (w : Fin k → Fin 3) {μ : ℕ} (hμ : μ ≤ #{i | w i = 0}) : ∃ M, #M = μ ∧ CoreArithmeticNs3010 w M := by
  induction μ with
  | zero => exact ⟨∅, rfl, by simp [CoreArithmeticNs3010]⟩
  | succ μ ih =>
    obtain ⟨M, hM, h0, hlt⟩ := ih (by omega)
    have coeff_ne_zero_of_val_lem : (({i | w i = 0} : Finset (Fin k)) \ M).Nonempty := sdiff_nonempty_of_card_lt_card (by omega)
    obtain ⟨a, ha, artin_galois_exists_of_submodule_matrix_lem⟩ := exists_min_image _ id coeff_ne_zero_of_val_lem
    simp only [mem_sdiff, mem_filter, mem_univ, true_and, id, and_imp] at ha artin_galois_exists_of_submodule_matrix_lem
    refine ⟨insert a M, by rw [card_insert_of_notMem ha.2, hM], forall_mem_insert .. |>.2 ⟨ha.1, h0⟩, ?_⟩
    intro i hi hw
    rw [mem_insert, not_or] at hi
    exact forall_mem_insert .. |>.2 ⟨lt_of_le_of_ne (artin_galois_exists_of_submodule_matrix_lem i hw hi.2) (Ne.symm hi.1), hlt i hi.2 hw⟩

theorem CoreArithmeticNs3010.convex_measure_mem_lem_14 {w : Fin k → Fin 3} {M M' : Finset (Fin k)} (h : CoreArithmeticNs3010 w M) (h' : CoreArithmeticNs3010 w M')
    (hc : #M = #M') : M = M' := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨a, ha, ha'⟩ := not_subset.1 fun hs : M ⊆ M' => coeff_ne_zero_of_val_lem (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨b, hb, hb'⟩ := not_subset.1 fun hs : M' ⊆ M => coeff_ne_zero_of_val_lem (eq_of_subset_of_card_le hs hc.le).symm
  exact lt_asymm (h'.2 a ha' (h.1 a ha) b hb) (h.2 b hb' (h'.1 b hb) a ha)

theorem sum_prod_mem_lem_180 (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    IsSumProdMemPred2 L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * IsCombinatoricsGraphLtPred14 L k τ M z := by
  simp only [IsCombinatoricsGraphLtPred14, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  split_ifs with hw
  · obtain ⟨M, hM, hf⟩ := abs_exists_lem_306 w (hμ.trans_eq (hw 0).symm)
    rw [sum_eq_single_of_mem M (mem_powersetCard_univ.2 hM), ite_eq_left ⟨hw, hf⟩, ← prod_mul_prod_compl M]
    · exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hf.1 i hi])
    · intro M' hM' coeff_ne_zero_of_val_lem
      rw [ite_eq_right fun H => coeff_ne_zero_of_val_lem (CoreArithmeticNs3010.convex_measure_mem_lem_14 H.2 hf ((mem_powersetCard_univ.1 hM').trans hM.symm)),
        mul_zero]
  · exact (sum_eq_zero fun M _ => by rw [ite_eq_right fun H => hw H.1, mul_zero]).symm

theorem core_arithmetic_eq_lem_13856 (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : CoreArithmeticNs2748 → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : IsCombinatoricsGraphLtPred14 L k τ M z = IsCombinatoricsGraphLtPred14 L k τ M z' := by
  refine sum_congr rfl fun w _ => if_congr Iff.rfl (prod_congr rfl fun i hi => ?_) rfl
  rw [funext fun l => h l i (mem_compl.1 hi)]

end CoreArithmeticNs552.WittSubspaceNs1056

end PlacedTensorLiouville
