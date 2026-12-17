import Proofs.General.AuxLemmas1378
import Proofs.Measure.MeasureIntegrableIntegralLe2
import Proofs.Measure.MeasureFilterDistEqZero2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs430.aux_sym_8188.NnrealFinsetNs6
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs430

theorem finset_sum_mem_lem_15 {A : aux_sym_279} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → auxDef_263} {α γ : σ}
    {y : A.M.F}
    {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ} (F : aux_sym_2482 Z α γ y ρ k N H π') (t : ℤ × ℤ)
    (ht : F.E.aux_sym_10349 (aux_sym_154 t)) :
    aux_sym_2804 (F.aux_sym_347 t).aux_sym_2728 ^ 2 =
      2 * ∑ e ∈ Finset.range (2 * F.E.aux_sym_5734), aux_sym_3844.aux_sym_6360 (F.E.aux_decl_973 (e + 1)) -
        (2 * F.E.aux_sym_5734 + 1) * ∑ v, (F.E.z v).aux_sym_181 - F.E.aux_sym_5734 * (F.E.aux_sym_5734 + 1) * A.M.aux_sym_127 -
        (∑ v, (F.E.z v).aux_sym_181) ^ 2 := by
  have a := aux_sym_10033.AuxStruct29.finset_sum_mem_lem_51 F.E.toAuxStruct29 ht.1
  have b := aux_sym_10033.AuxStruct29.sum_eq_lem_765 F.E.toAuxStruct29 ht.1
  rw [aux_sym_10033.AuxStruct29.aux_eq_lem_13012 F.E.toAuxStruct29 ht] at a b
  have hm : aux_sym_127 (A.M.Sub Unit) = 1 := A.mass
  rw [aux_sym_6440.aux_eq_lem_10909 hm, aux_sym_2482.aux_sym_347]
  rw [b]
  linarith

theorem aux_sym_6237 (aux_sym_5603 : auxDef_11220) : auxDef_9424 := by
  intro A σ _ _ Z α γ y ρ k H N π' F s s' hs hs'
  have n1 : 0 ≤ aux_sym_2804 (F.aux_sym_347 s).aux_sym_2728 := dist_nonneg
  have aux_sym_6544 : 0 ≤ aux_sym_2804 (F.aux_sym_347 s').aux_sym_2728 := dist_nonneg
  rw [← Real.sqrt_sq n1, ← Real.sqrt_sq aux_sym_6544, finset_sum_mem_lem_15 F s (aux_sym_5603 F s hs),
      finset_sum_mem_lem_15 F s' (aux_sym_5603 F s' hs')]

theorem aux_lem_11028 : auxDef_11079 := fun _ _ _ aux_sym_5603 => aux_sym_6237 aux_sym_5603

end aux_sym_5167.E.AuxNs430.aux_sym_8188.NnrealFinsetNs6
