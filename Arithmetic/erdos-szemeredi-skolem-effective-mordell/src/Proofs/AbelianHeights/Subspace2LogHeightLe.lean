module
public import Proofs.WittSubspace.Subspace2AbsStruct102
public import Proofs.AbelianHeights.Subspace2LogHeightFinrank
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace Arithmetic2.Roth.Subspace2

open Height

private theorem log_height_le_lem_38 {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (m + 1) → K) := by
  have h : (![x i, 1] : Fin 2 → K) = (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![i.succ, 0] := by
    ext j
    fin_cases j <;> rfl
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private theorem log_height_finrank_le_lem_70 {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ (Module.finrank ℚ K : ℝ) * formHeight x := by
  have coeff_ne_zero_of_val_lem : (Fin.cons 1 x : Fin (m + 1) → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [formHeight, abelian_heights_eq_lem_248.2 K _ _ coeff_ne_zero_of_val_lem, mul_div_cancel₀ _ hd.ne']
  exact log_height_le_lem_38 x i

theorem log_height_finrank_abs_le_lem_2 : AbsStruct8 := by
  intro K _ _ m B
  have hfin : (Set.univ.pi fun _ : Fin m =>
      {t : K | logHeight₁ t ≤ (Module.finrank ℚ K : ℝ) * B}).Finite :=
    Set.Finite.pi fun _ => NumberField.finite_setOfPred_logHeight₁_le K _
  refine hfin.subset fun x hx i _ => ?_
  have hd : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  exact (log_height_finrank_le_lem_70 x i).trans (mul_le_mul_of_nonneg_left hx hd)

end Arithmetic2.Roth.Subspace2
