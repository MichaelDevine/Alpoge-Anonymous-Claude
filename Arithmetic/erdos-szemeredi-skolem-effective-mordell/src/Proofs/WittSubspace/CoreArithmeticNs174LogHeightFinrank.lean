module
public import Proofs.WittSubspace.CoreArithmeticNs174WittSubspaceNs76

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs174
open NumberField Module

theorem log_height_finrank_log_le_lem_24 (F : Type) [Field F] [NumberField F] (m : ℕ) (hm : m ≠ 0) :
    Height.logHeight₁ (m : F) ≤ finrank ℚ F * Real.log m := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  rw [NumberField.logHeight₁_eq]
  have hfin : ∑ᶠ w : FinitePlace F, Real.posLog (w (m : F)) = 0 := by
    refine finsum_eq_zero_of_forall_eq_zero fun w => ?_
    rw [Real.posLog_eq_zero_iff, abs_of_nonneg (apply_nonneg w _)]
    exact IsNonarchimedean.apply_natCast_le_one (f := ⇑w) (by simp) (map_one w)
      (fun x y => map_add_le_max w x y)
  have hinf : ∀ w : InfinitePlace F, Real.posLog (w (m : F)) = Real.log m := fun w => by
    rw [InfinitePlace.map_natCast, Real.posLog_eq_log (by rwa [abs_of_nonneg (Nat.cast_nonneg m)])]
  simp only [hinf, hfin, add_zero, ← Finset.sum_mul]
  rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]

theorem finrank_lt_lem_92 : LogStruct2 := by
  intro F _ _ m hm
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := log_height_finrank_log_le_lem_24 F m hm
  refine ⟨?_, ?_⟩ <;> simp only [AbcStatement.ht, Height.logHeight₁_inv] <;> rw [div_le_iff₀ hd] <;> linarith

end Arithmetic2.V.CoreArithmeticNs174
