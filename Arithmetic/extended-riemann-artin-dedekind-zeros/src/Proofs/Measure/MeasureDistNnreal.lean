module
public import Proofs.Measure.MeasureZmodDistLe
public import Proofs.Measure.MeasureZmodDistLe25
public import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1923

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_lem_9926 {N : ℕ} {Γ : Type} [Fintype Γ] {F : Fin N → AuxStruct302 w Γ} {S Λ e : ℝ}
    (h : ∀ l, AuxNs462 (F l) S Λ e) : AuxNs462 (AuxStruct302.aux_decl_151 F) S (N * Λ) (N * e) := by
  intro X X' hX hX' τ h_step_31128 hτ1 hpr
  have h_step_9377 : ∀ l, AuxNs2909 fun o => X o l := fun l =>
    ((aux_iff_lem_1763 (E := fun l o => X o l)).mp hX).1 l
  have h_step_45558 : ∀ l, AuxNs2909 fun o => X' o l := fun l =>
    ((aux_iff_lem_1763 (E := fun l o => X' o l)).mp hX').1 l
  have h_step_27202 : ∀ l, aux_sym_297 (fun o => X o l ≠ X' o l) ≤ τ := fun l =>
    le_trans (measureReal_mono fun o (ho : X o l ≠ X' o l) (hc : X o = X' o) => ho (congrFun hc l)) hpr
  have hl : ∀ l, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l) ≤ e + Λ * aux_sym_406 τ S :=
    fun l => h l _ _ (h_step_9377 l) (h_step_45558 l) τ h_step_31128 hτ1 (h_step_27202 l)
  show dist (AuxStruct302.auxDef_6884 F X) (AuxStruct302.auxDef_6884 F X') ≤ N * e + N * Λ * aux_sym_406 τ S
  unfold AuxStruct302.auxDef_6884
  refine (AuxNs4150.dist_sum_le_of_finset_lem_3 _ _ _).trans ?_
  calc ∑ l ∈ Finset.univ, dist ((F l).Y fun o => X o l) ((F l).Y fun o => X' o l)
      ≤ ∑ _l : Fin N, (e + Λ * aux_sym_406 τ S) := Finset.sum_le_sum fun l _ => hl l
    _ = N * e + N * Λ * aux_sym_406 τ S := by simp; ring

end aux_sym_10207.AuxNs200.AuxNs1923
