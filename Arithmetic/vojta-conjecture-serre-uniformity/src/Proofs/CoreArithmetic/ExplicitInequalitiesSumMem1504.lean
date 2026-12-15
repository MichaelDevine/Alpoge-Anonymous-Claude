import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open Arithmetic2.V.EffectiveForm (jump)

namespace CoreArithmeticNs2112

private theorem sum_mem_lem_1504 (h : ℕ → ℕ) (k : ℕ) :
    ∑ j ∈ Finset.range k, h j = Nat.rec (motive := fun _ => ℕ) 0 (fun y IH => IH + h y) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]

private theorem computable_sum_mem_lem_16 {h : ℕ → ℕ} (hh : Computable h) :
    Computable fun k => ∑ j ∈ Finset.range k, h j := by
  simp only [sum_mem_lem_1504]
  exact Computable.nat_rec Computable.id (Computable.const 0)
    (Primrec.nat_add.to_comp.comp (Computable.snd.comp Computable.snd)
      (hh.comp (Computable.fst.comp Computable.snd))).to₂

private theorem computable_eq_lem_426 {B : ℕ → ℕ} (hB : Computable B) : Computable (baseBound B) := by
  have matrix_linear_le_lem_250 : ∀ m, Computable fun k : ℕ => k + m := fun m =>
    Primrec.nat_add.to_comp.comp Computable.id (Computable.const m)
  have deriv_coeff_nat_deg_le_lem_6 : Computable fun k : ℕ => (k + 2) ^ (k + 2) :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp (matrix_linear_le_lem_250 2) (matrix_linear_le_lem_250 2)
  exact Primrec.nat_add.to_comp.comp deriv_coeff_nat_deg_le_lem_6 ((computable_sum_mem_lem_16 hB).comp (matrix_linear_le_lem_250 1))

private theorem computable_prop_lem_100 (matrix_eq_zero_lem_168 : Arithmetic2.V.EffectiveForm.IsComputableEqPred2) {G : ℕ → ℕ} (hG : Computable G)
    (n : ℕ) : Computable (jump^[n] G) := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact matrix_eq_zero_lem_168 _ ih

end CoreArithmeticNs2112

open CoreArithmeticNs2112 in
theorem core_arithmetic_eq_lem_24484 : CoreArithmeticNs2112 := fun matrix_eq_zero_lem_168 _ hB =>
  computable_prop_lem_100 matrix_eq_zero_lem_168 (computable_eq_lem_426 hB) 7

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
