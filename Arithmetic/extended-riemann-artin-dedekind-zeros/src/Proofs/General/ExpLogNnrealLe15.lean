module
public import Proofs.Measure.MeasureZmodNnrealDefs

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Base.ExpLogNs7

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem aux_le_lem_3694 {a T : ℝ} (n : ℕ) (hn : n ≠ 0) (ha : 0 ≤ a) (h : a ^ n ≤ T) : a ≤ T ^ ((n : ℝ)⁻¹) :=
  calc a = (a ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast ha hn).symm
    _ ≤ T ^ ((n : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg ha n) h (by positivity)

theorem aux_eq_lem_15379 {w : aux_sym_9833.AuxNs1686} {Γ Δ Δ' : Type} (X : aux_sym_1797 → Γ) (f : Γ → Δ) (f' : Γ → Δ')
    (h : ∀ a a', f a = f a' ↔ f' a = f' a') :
    aux_sym_9505 w.A.toAuxStruct53 (fun o => f (X o)) = aux_sym_9505 w.A.toAuxStruct53 (fun o => f' (X o)) := by
  unfold aux_sym_9505
  congr 2
  exact Setoid.ext fun o o' => h (X o) (X o')

theorem exp_le_of_log_lem_14 {lo : ℝ} {Q : ℕ} (hQ : 0 < (Q : ℝ)) (h : lo ≤ Real.log Q) : Real.exp lo ≤ Q := by
  rw [← Real.exp_log hQ]
  exact Real.exp_le_exp.2 h

end aux_sym_10207.Base.ExpLogNs7
