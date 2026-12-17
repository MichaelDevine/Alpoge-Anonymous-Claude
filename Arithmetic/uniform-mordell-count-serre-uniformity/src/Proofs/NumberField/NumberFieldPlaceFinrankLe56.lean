module
public import Proofs.NumberField.NumberFieldPlaceFinrank9

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs1866

open NumberField Real Module

private theorem aux_sym_5597 {F : Type} [Field F] [NumberField F] (w : FinitePlace F)
    (n : ℕ) : w (n : F) ≤ 1 :=
  IsNonarchimedean.apply_natCast_le_one (f := fun x : F => w x) (by simp) (by simp)
    (fun x y => w.add_le x y)

private theorem place_log_eq_zero_of_number_field_lem {F : Type} [Field F] [NumberField F] (n : ℕ) :
    ∑ᶠ w : FinitePlace F, log⁺ (w (n : F)) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun w => (posLog_eq_zero_iff _).mpr ?_
  rw [abs_of_nonneg (apply_nonneg w _)]
  exact aux_sym_5597 w n

private theorem place_finrank_eq_of_number_field_lem_6 {F : Type} [Field F] [NumberField F] {n : ℕ}
    (hn : 0 < n) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * log⁺ (w (n : F)) = finrank ℚ F * log n := by
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
    rw [Nat.abs_cast]
    exact_mod_cast hn
  simp_rw [InfinitePlace.map_natCast, posLog_eq_log h1, ← Finset.sum_mul]
  rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum]

theorem aux_lem_9705 : numberFieldFinrankLogDef_21 := by
  intro F _ _ n hn
  rw [NumberField.logHeight₁_eq, place_finrank_eq_of_number_field_lem_6 hn,
    place_log_eq_zero_of_number_field_lem, add_zero]

end aux_sym_5167.AuxNs1866
