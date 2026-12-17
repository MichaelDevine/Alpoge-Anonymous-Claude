module

public import Proofs.Measure.MeasureZmodNnrealDefs
import Proofs.Measure.MeasureLinIndepZmodEq2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Finset.SubgroupFinsetIff
import Proofs.Metric.DistNnrealEq8
import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxStruct302

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

open Classical in
def aux_sym_7293 (y : AuxStruct302 w (Γ × Δ)) (X : aux_sym_1797 → Δ) : w.A.M.F :=
  if h : ∃ C : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 C X) then aux_decl_921 X (y.Y (aux_sym_352 h.choose X)) else 0

theorem aux_eq_lem_9817 (y : AuxStruct302 w (Γ × Δ)) (C : aux_sym_1797 → Γ) (X : aux_sym_1797 → Δ) (h : AuxNs2909 (aux_sym_352 C X)) :
    aux_sym_7293 y X = aux_decl_921 X (y.Y (aux_sym_352 C X)) := by
  have hex : ∃ C : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 C X) := ⟨C, h⟩
  rw [aux_sym_7293, dif_pos hex]
  obtain ⟨g, h_step_46364, h_step_40088⟩ := AuxNs2909.aux_lem_2523 hex.choose_spec h
  have hfix : aux_sym_34 X (aux_decl_921 X (y.Y (aux_sym_352 hex.choose X))) := AuxNs57.aux_lem_12094 X _
  have hp : aux_decl_574 g (aux_sym_352 hex.choose X) = aux_sym_352 (aux_decl_574 g hex.choose) (aux_decl_574 g X) := rfl
  calc aux_decl_921 X (y.Y (aux_sym_352 hex.choose X))
      = g • aux_decl_921 X (y.Y (aux_sym_352 hex.choose X)) := (hfix g h_step_40088).symm
    _ = aux_decl_921 (aux_decl_574 g X) (g • y.Y (aux_sym_352 hex.choose X)) := aux_eq_lem_10587 g X _
    _ = aux_decl_921 X (y.Y (aux_sym_352 C X)) := by rw [y.eqv g _ hex.choose_spec, hp, h_step_46364, h_step_40088]

theorem aux_lem_16719 (y : AuxStruct302 w (Γ × Δ)) : Eqv (aux_sym_7293 y) := by
  intro g X hX
  by_cases hex : ∃ C : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 C X)
  · obtain ⟨C, hC⟩ := hex
    have hp : aux_decl_574 g (aux_sym_352 C X) = aux_sym_352 (aux_decl_574 g C) (aux_decl_574 g X) := rfl
    have hC' : AuxNs2909 (aux_sym_352 (aux_decl_574 g C) (aux_decl_574 g X)) := by rw [← hp]; exact hC.aux_decl_574 g
    rw [aux_eq_lem_9817 y C X hC, aux_eq_lem_9817 y _ _ hC', aux_eq_lem_10587, y.eqv g _ hC, hp]
  · have hex' : ¬ ∃ C : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 C (aux_decl_574 g X)) := by
      rintro ⟨C', hC'⟩
      apply hex
      refine ⟨aux_decl_574 g⁻¹ C', ?_⟩
      have hu := hC'.aux_decl_574 g⁻¹
      have hp : aux_decl_574 g⁻¹ (aux_sym_352 C' (aux_decl_574 g X)) = aux_sym_352 (aux_decl_574 g⁻¹ C') (aux_decl_574 g⁻¹ (aux_decl_574 g X)) := rfl
      rwa [hp, AuxNs811.aux_eq_lem_7773] at hu
    rw [aux_sym_7293, dif_neg hex, aux_sym_7293, dif_neg hex', aux_sym_9332]

theorem aux_eq_zero_lem_1119 (y : AuxStruct302 w (Γ × Δ)) (X : aux_sym_1797 → Δ) (hX : AuxNs2909 X) : (aux_sym_7293 y X).aux_sym_181 = 0 := by
  by_cases hex : ∃ C : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 C X)
  · obtain ⟨C, hC⟩ := hex
    rw [aux_eq_lem_9817 y C X hC]
    exact AuxNs57.aux_eq_zero_lem_1052 X (y.mean _ hC)
  · rw [aux_sym_7293, dif_neg hex]
    exact aux_sym_6440.aux_sym_8397

theorem aux_lem_22326 (y : AuxStruct302 w (Γ × Δ)) (X : aux_sym_1797 → Δ) (hX : AuxNs2909 X) : aux_sym_34 X (aux_sym_7293 y X) := by
  by_cases hex : ∃ C : aux_sym_1797 → Γ, AuxNs2909 (aux_sym_352 C X)
  · obtain ⟨C, hC⟩ := hex
    rw [aux_eq_lem_9817 y C X hC]
    exact AuxNs57.aux_lem_12094 X _
  · rw [aux_sym_7293, dif_neg hex]
    intro g _
    exact aux_sym_9332 g

def proj (y : AuxStruct302 w (Γ × Δ)) : AuxStruct302 w Δ where
  Y := aux_sym_7293 y
  eqv := aux_lem_16719 y
  mean := aux_eq_zero_lem_1119 y
  fix := aux_lem_22326 y

theorem aux_eq_lem_10801 (y : AuxStruct302 w (Γ × Δ)) (C : aux_sym_1797 → Γ) (X : aux_sym_1797 → Δ) (h : AuxNs2909 (aux_sym_352 C X)) :
    (proj y).Y X = aux_decl_921 X (y.Y (aux_sym_352 C X)) :=
  aux_eq_lem_9817 y C X h

end AuxStruct302

end aux_sym_10207
