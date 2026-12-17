module
public import Proofs.NumberField.NumberFieldPlaceMvpoly108
public import Proofs.NumberField.NumberFieldFinrankEq
public import Mathlib.NumberTheory.Height.NumberField

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs191.AuxNs380

open Height

private theorem aux_le_lem_2708 {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ logHeight (Fin.cons 1 x : Fin (m + 1) → K) := by
  have h : (![x i, 1] : Fin 2 → K) = (Fin.cons 1 x : Fin (m + 1) → K) ∘ ![i.succ, 0] := by
    ext j
    fin_cases j <;> rfl
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private theorem finrank_le_of_number_field_lem_20 {K : Type} [Field K] [NumberField K] {m : ℕ}
    (x : Fin m → K) (i : Fin m) :
    logHeight₁ (x i) ≤ (Module.finrank ℚ K : ℝ) * aux_sym_9179 x := by
  have aux_sym_8036 : (Fin.cons 1 x : Fin (m + 1) → K) ≠ 0 := fun h => one_ne_zero (congrFun h 0)
  have hd : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  rw [aux_sym_9179, aux_lem_2895.2 K _ _ aux_sym_8036, mul_div_cancel₀ _ hd.ne']
  exact aux_le_lem_2708 x i

theorem aux_lem_18239 : numberFieldDef_22 := by
  intro K _ _ m B
  have hfin : (Set.univ.pi fun _ : Fin m =>
      {t : K | logHeight₁ t ≤ (Module.finrank ℚ K : ℝ) * B}).Finite :=
    Set.Finite.pi fun _ => NumberField.finite_setOfPred_logHeight₁_le K _
  refine hfin.subset fun x hx i _ => ?_
  have hd : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
  exact (finrank_le_of_number_field_lem_20 x i).trans (mul_le_mul_of_nonneg_left hx hd)

end aux_sym_5167.AuxNs191.AuxNs380
