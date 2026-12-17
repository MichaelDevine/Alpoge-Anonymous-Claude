import Proofs.NumberField.NumberFieldMvpolyPoly93

noncomputable section
namespace aux_sym_5167.AuxNs409.AuxNs3282

namespace AuxNs2439

theorem sum_le_of_finset_lem_107 {F ι : Type} [Field F] (v : AbsoluteValue F ℝ) (aux_sym_6589 : IsNonarchimedean v) (s : Finset ι)
    (f : ι → F) (c : ℝ) (hc : 0 ≤ c) (hf : ∀ i ∈ s, v (f i) ≤ c) : v (∑ i ∈ s, f i) ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (aux_sym_6589 _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

theorem aux_eq_lem_9167 {F : Type} [Field F] (v : AbsoluteValue F ℝ) {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    v ((Equiv.Perm.sign σ : ℤ) : F) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]

end AuxNs2439

open AuxNs2439 in
theorem aux_lem_13157 : AuxNs2439 := by
  intro F _ v m M x aux_sym_6589 hx hM
  rw [Matrix.det_apply']
  refine sum_le_of_finset_lem_107 v aux_sym_6589 _ _ _ (pow_nonneg (zero_le_one.trans hx) m) fun σ _ => ?_
  rw [map_mul, aux_eq_lem_9167, one_mul, map_prod]
  calc ∏ i, v (M (σ i) i) ≤ ∏ _i : Fin m, x := by
        gcongr with i
        exact hM _ _
    _ = x ^ m := by simp

end aux_sym_5167.AuxNs409.AuxNs3282
