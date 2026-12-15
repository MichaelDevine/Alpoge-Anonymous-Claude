import Proofs.AbelianHeights.AbelianHeightsNs284AbelianHeights194

noncomputable section
namespace Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284

namespace MatrixLinearNs960

theorem card_sum_le_lem_156 {F ι : Type} [Field F] (v : AbsoluteValue F ℝ) (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (s : Finset ι)
    (f : ι → F) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (core_arithmetic_eq_lem_15176 _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem combinatorics_graph_eq_lem_3380 {F : Type} [Field F] (v : AbsoluteValue F ℝ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    v ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end MatrixLinearNs960

open MatrixLinearNs960 in
theorem matrix_det_prod_le_lem : MatrixLinearNs960 := by
  intro F _ v m M x core_arithmetic_eq_lem_15176 hx hM
  rw [Matrix.det_apply']
  refine card_sum_le_lem_156 v core_arithmetic_eq_lem_15176 _ _ _ (pow_nonneg (zero_le_one.trans hx) m) fun σ _ => ?_
  rw [map_mul, combinatorics_graph_eq_lem_3380, one_mul, map_prod]
  calc ∏ i, v (M (σ i) i) ≤ ∏ _i : Fin m, x := by
        gcongr with i
        exact hM _ _
    _ = x ^ m := by simp

end Arithmetic2.AbelianHeightsStateNs.AbelianHeightsNs284
