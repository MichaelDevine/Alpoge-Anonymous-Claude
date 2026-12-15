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
  ext z
  simp only [IsSumProdMemPred2, abs_sum_exists_of_deg_lem, Finset.sum_apply, ite_apply, Pi.zero_apply]

theorem core_arithmetic_prop_of_sum_lem_150 [DecidableEq Q] (h : L 0 + L 1 + L 2 = coreArithmeticDef_1280 Q) :
    coreArithmeticDef_1280 (Fin k → Q) = ∑ w : Fin k → Fin 3, abs_sum_exists_of_deg_lem L w := by
  ext z
  have h' y : L 0 y + L 1 y + L 2 y = coreArithmeticDef_1280 Q y := by simpa using congrFun h y
  simp only [Finset.sum_apply, abs_sum_exists_of_deg_lem]
  rw [← Fintype.prod_sum fun i c => L c fun l => z l i]
  simp only [Fin.sum_univ_three, h', coreArithmeticDef_1280, Fintype.prod_boole, funext_iff]
  congr 1
  exact propext forall_comm

theorem abs_sum_prod_eq_lem_2 [Fintype Q] (w : Fin k → Fin 3) :
    ∑ z, |(abs_sum_exists_of_deg_lem L w z : ℝ)| = ∏ i, ∑ z, |(L (w i) z : ℝ)| := by
  rw [Fintype.prod_sum]
  exact Fintype.sum_equiv (Equiv.piComm _) _ _ fun z => by simp [abs_sum_exists_of_deg_lem, Equiv.piComm, abs_prod]

def CoreArithmeticNs3010 (w : Fin k → Fin 3) (M : Finset (Fin k)) : Prop :=
  (∀ i ∈ M, w i = 0) ∧ ∀ i ∉ M, w i = 0 → ∀ i' ∈ M, i' < i

theorem abs_exists_lem_306 (w : Fin k → Fin 3) {μ : ℕ} (hμ : μ ≤ #{i | w i = 0}) :
    ∃ M, #M = μ ∧ CoreArithmeticNs3010 w M := by
  induction μ with
  | zero => exact ⟨∅, rfl, by simp [CoreArithmeticNs3010]⟩
  | succ μ ih =>
    obtain ⟨M, hM, h0, h1⟩ := ih (by omega)
    obtain ⟨m, hm, artin_galois_exists_of_submodule_matrix_lem⟩ := exists_min_image (({i | w i = 0} : Finset (Fin k)) \ M) id
      (sdiff_nonempty.2 fun hs => by have := card_le_card hs; omega)
    simp only [mem_sdiff, mem_filter_univ] at hm
    refine ⟨insert m M, by rw [card_insert_of_notMem hm.2, hM], ?_, fun i hi hw i' hi' => ?_⟩
    · exact fun i hi => (mem_insert.1 hi).elim (· ▸ hm.1) (h0 i)
    · rw [mem_insert, not_or] at hi
      obtain rfl | hi' := mem_insert.1 hi'
      · exact lt_of_le_of_ne (artin_galois_exists_of_submodule_matrix_lem i (by simp [hw, hi.2])) (Ne.symm hi.1)
      · exact h1 i hi.2 hw i' hi'

theorem CoreArithmeticNs3010.convex_measure_mem_lem_14 {w : Fin k → Fin 3} {M M' : Finset (Fin k)} (h : CoreArithmeticNs3010 w M)
    (h' : CoreArithmeticNs3010 w M') (hc : #M = #M') : M = M' := by
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨a, ha, ha'⟩ := not_subset.1 fun hs => coeff_ne_zero_of_val_lem (eq_of_subset_of_card_le hs hc.ge)
  obtain ⟨b, hb, hb'⟩ := not_subset.1 fun hs => coeff_ne_zero_of_val_lem (eq_of_subset_of_card_le hs hc.le).symm
  exact lt_asymm (h'.2 a ha' (h.1 a ha) b hb) (h.2 b hb' (h'.1 b hb) a ha)

theorem sum_prod_mem_lem_180 (τ : Fin 3 → ℕ) {μ : ℕ} (hμ : μ ≤ τ 0) (z) :
    IsSumProdMemPred2 L k τ z = ∑ M ∈ powersetCard μ univ, (∏ i ∈ M, L 0 fun l => z l i) * IsCombinatoricsGraphLtPred14 L k τ M z := by
  simp only [IsSumProdMemPred2, IsCombinatoricsGraphLtPred14, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs with hω
  · obtain ⟨M, hM, hF⟩ := abs_exists_lem_306 ω (μ := μ) (by rw [hω 0]; exact hμ)
    rw [sum_eq_single_of_mem M (mem_powersetCard.2 ⟨subset_univ _, hM⟩), if_pos ⟨hω, hF⟩,
      ← prod_mul_prod_compl M (fun i => L (ω i) fun l => z l i)]
    · exact congrArg (· * _) (prod_congr rfl fun i hi => by rw [hF.1 i hi])
    · intro M' hM' coeff_ne_zero_of_val_lem
      rw [if_neg fun hc => coeff_ne_zero_of_val_lem (CoreArithmeticNs3010.convex_measure_mem_lem_14 hc.2 hF (by rw [(mem_powersetCard.1 hM').2, hM])),
        mul_zero]
  · exact (sum_eq_zero fun M _ => by rw [if_neg fun hc => hω hc.1, mul_zero]).symm

theorem core_arithmetic_eq_lem_13856 (τ : Fin 3 → ℕ) (M : Finset (Fin k)) {z z' : CoreArithmeticNs2748 → Fin k → Q}
    (h : ∀ l, ∀ i ∉ M, z l i = z' l i) : IsCombinatoricsGraphLtPred14 L k τ M z = IsCombinatoricsGraphLtPred14 L k τ M z' := by
  refine sum_congr rfl fun ω _ => if_congr Iff.rfl ?_ rfl
  exact prod_congr rfl fun i hi => congrArg _ (funext fun l => h l i (mem_compl.1 hi))

end CoreArithmeticNs552.WittSubspaceNs1056

end PlacedTensorLiouville
