module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.General.NnrealNeZero

@[expose] public section

open scoped NNReal

noncomputable section

namespace aux_sym_10207.aux_sym_5838.AuxNs4379

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

theorem eq_of_nnreal_lem_23 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν)
    {pt aux_sym_2431 : ℤ × ℤ} (aux_sym_2202 : auxDef_4804 ν pt) (h_step_32494 : auxDef_4804 ν aux_sym_2431) (t : ℝ≥0) (R : ℕ) (z : Fin k → AuxStruct302 w Γ)
    (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_2804 ((aux_sym_5632 hν pt t R z).Y X) = aux_sym_2804 ((aux_sym_5632 hν aux_sym_2431 t R z).Y X) := by
  change aux_sym_2804 (nnrealDef_80 hν pt t R z X) = aux_sym_2804 (nnrealDef_80 hν aux_sym_2431 t R z X)
  simp only [nnrealDef_80]
  rw [aux_eq_lem_14871, aux_eq_lem_14871, of_nnreal_lem_298 hν aux_sym_2202 h_step_32494 t R z X]

end aux_sym_10207.aux_sym_5838.AuxNs4379
