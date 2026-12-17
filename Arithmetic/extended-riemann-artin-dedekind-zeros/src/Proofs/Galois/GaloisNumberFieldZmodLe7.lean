module

public import Proofs.Measure.MeasureGaloisNumberField201
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureLogFinsetEq2
import Proofs.Measure.MeasurePrimeFilterLe12

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs601.GaloisNumberFieldNs11

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_le_lem_31 (E : AuxNs3964 L) {r q : ℕ} [NeZero q] (σ : ℕ → ℝ) {s : ℝ} (h_step_41279 : ∀ j, 0 ≤ σ j)
    (hσ : ∀ j, σ j ≤ s) (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (hX : AuxNs2909 X) :
    aux_sym_2804 (E.finsetDef_11 σ r X) ≤ r * s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
  have hs0 : 0 ≤ s := (h_step_41279 0).trans (hσ 0)
  have hF : ∀ j : ℕ, aux_sym_2804 (aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X)) ≤ Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    have h_step_55675 : auxDef_10189 (E.aux_sym_81 (j + 1) X) X := by
      intro ω ω' h
      have e1 : E.aux_sym_81 (j + 1) X ω = E.aux_sym_81 (j + 1) (fun _ => X ω) ω := rfl
      have e2 : E.aux_sym_81 (j + 1) X ω' = E.aux_sym_81 (j + 1) (fun _ => X ω') ω := rfl
      rw [e1, e2, h]
    have hsq : aux_sym_2804 (aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X)) ^ 2 ≤ Fintype.card E.w.D * Real.log q := by
      rw [aux_eq_lem_12804 (hX.1.aux_decl_1006 h_step_55675)]
      refine (aux_le_lem_9674 hX.1 h_step_55675).trans_eq ?_
      rw [hX.H, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq)
  have hw : ∀ j : ℕ, (((σ j - σ (j + 1)).toNNReal : ℝ≥0) : ℝ) ≤ s := by
    intro j
    rw [Real.coe_toNNReal']
    exact max_le (by linarith [hσ j, h_step_41279 (j + 1)]) hs0
  have aux_sym_903 : ∀ (l : List ℕ) (u : ℕ → E.w.W.M.F),
      aux_sym_2804 ((l.map u).foldr (· ⊞₂ ·) 0) ≤ (l.map fun j => aux_sym_2804 (u j)).sum := by
    intro l u
    induction l with
    | nil => simp [aux_sym_2804]
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (AuxNs1721.aux_le_lem_3726 _ _).trans (add_le_add le_rfl ih)
  have h_step_12338 : ∀ j : ℕ, aux_sym_2804 ((σ j - σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X)) ≤
      s * Real.sqrt (Fintype.card E.w.D * Real.log q) := by
    intro j
    rw [aux_eq_lem_14871]
    exact mul_le_mul (hw j) (hF j) dist_nonneg hs0
  unfold AuxNs3964.finsetDef_11 aux_sym_4518
  refine (aux_sym_903 _ _).trans ?_
  rw [Finset.sum_map_toList (s := Finset.range r) (f := fun j => aux_sym_2804 ((σ j - σ (j + 1)).toNNReal •
    aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X)))]
  refine (Finset.sum_le_sum fun j _ => h_step_12338 j).trans_eq ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

end aux_sym_10207.AuxNs601.GaloisNumberFieldNs11

end
