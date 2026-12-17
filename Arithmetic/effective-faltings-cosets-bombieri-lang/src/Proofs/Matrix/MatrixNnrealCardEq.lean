module

public import Proofs.Measure.MeasureMatrixFilterDefs7
public import Proofs.General.AuxModule7
import Proofs.Measure.MeasureMatrixNnrealLe
import Proofs.Measure.MeasureIntegrableIntegralLe20

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_4249.AuxNs5595
open aux_sym_10020 AuxNs1060
universe u

variable {K : Type} [Field K] {M : aux_sym_3844.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ} {𝒲 h_step_34459 : ∀ (ι : Type) [Fintype ι], Set (M.Sub ι)}

theorem card_eq_lem_123 (hm : M.aux_sym_127 = 1) (aux_sym_6589 : matrixDef_298 v) (h : M.Indep 𝒲 h_step_34459) (c : AuxStruct26.aux_sym_223 𝒲)
    (c' : AuxStruct26.aux_sym_223 h_step_34459) {y : κ → M.F} {z : M.F} (hy : ∀ i a, (y i).step a ∈ 𝒲 Unit) (hz : ∀ a, z.step a ∈ h_step_34459 Unit)
    (β : κ → ℝ) : aux_sym_1282 v (fun i => y i ⊞₂ z) β = aux_sym_1282 v y β + Fintype.card ρ * z.aux_sym_181 := by
  refine le_antisymm (by simpa only [aux_sym_7494 z] using card_le_lem_114 hm aux_sym_6589 z y β) ?_
  rw [aux_eq_lem_1602 hm aux_sym_6589, aux_eq_lem_1602 hm aux_sym_6589, ← AuxNs2672.card_eq_lem_96, ← aux_sym_6440.aux_eq_lem_2289]
  refine aux_sym_6440.aux_le_lem_7189 (aux_sym_6440.aux_le_lem_1601 fun a b => ?_)
  rw [aux_eq_lem_1152, aux_eq_lem_1152, aux_sym_3844.aux_eq_lem_8829, eq_of_matrix_lem_784, ← h.eq_of_matrix_lem_683 c c' _ (fun i => hy i _) (hz b),
    ← eq_of_matrix_lem_784]
  refine mono_of_matrix_lem_2 v fun i => ?_
  rw [add_sub_right_comm]
  exact aux_sym_6440.aux_le_lem_6193 _ _ _ _

end aux_sym_4249.AuxNs5595
