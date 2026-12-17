module
public import Proofs.NumberField.NumberFieldMvpolyFinrank92

@[expose] public section

namespace AuxNs3019.AuxNs4487

open NumberField Height Finset

private lemma le_of_number_field_place_lem_31 {K : Type} [Field K] [NumberField K] (x : K)
    (w : InfinitePlace K) : w x ≤ mulHeight₁ x := by
  classical
  have h_step_12352 : 1 ≤ ∏ v ∈ univ.erase w, max (v x) 1 ^ v.mult :=
    one_le_prod₀ fun v _ ↦ one_le_pow₀ (le_max_right _ _)
  calc w x ≤ max (w x) 1 := le_max_left _ _
    _ ≤ max (w x) 1 ^ w.mult := le_self_pow₀ (le_max_right _ _) w.mult_ne_zero
    _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult := by
      rw [← mul_prod_erase univ _ (mem_univ w)]
      exact le_mul_of_one_le_right (by positivity) h_step_12352
    _ ≤ mulHeight₁ x := by
      rw [NumberField.mulHeight₁_eq]
      exact le_mul_of_one_le_right (prod_nonneg fun v _ ↦ by positivity)
        (one_le_finprod fun _ ↦ le_max_right _ _)

private lemma le_of_number_field_lem_42 {K : Type} [Field K] [NumberField K] (x : K) :
    house x ≤ mulHeight₁ x := by
  obtain ⟨φ, -, hφ⟩ := exists_mem_eq_sup' univ_nonempty (fun φ : K →+* ℂ ↦ ‖φ x‖₊)
  rw [house_eq_sup', hφ, coe_nnnorm, ← InfinitePlace.apply]
  exact le_of_number_field_place_lem_31 x _

theorem aux_lem_26165 : numberFieldDef_134 := by
  intro K _ _ x
  obtain ⟨D, hD, hle, hint⟩ := exists_nat_le_mulHeight₁ x
  exact ⟨le_of_number_field_lem_42 x, D, Nat.pos_of_ne_zero hD, hint, hle⟩

end AuxNs3019.AuxNs4487
