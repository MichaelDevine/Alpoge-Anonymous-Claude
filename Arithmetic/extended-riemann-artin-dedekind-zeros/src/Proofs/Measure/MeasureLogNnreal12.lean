module
public import Proofs.Measure.MeasureExpLog14
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodDistLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829

variable {w : aux_sym_9833.AuxNs1686} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ}

theorem aux_lem_33314 : auxDef_4804 auxDef_8627 (0, 1) := by
  unfold auxDef_4804 auxDef_8627
  decide

theorem of_log_prod_lem {q q' : ℕ} [NeZero q] [NeZero q'] {h : ℝ} (hh : 0 < h) (hr : 1 ≤ r) (R₀ : ℕ)
    (Y : AuxStruct302 w (aux_sym_5838.Box fun _ : aux_sym_4585 Φ β r => q)) {S' : ℝ}
    (hS : Real.log (∏ _x : aux_sym_4585 Φ β r, (q : ℝ)) ≤ S') :
    AuxNs462 (auxDef_9483 h q' R₀ Y) S' 2 (2 / (aux_sym_9400 h * aux_sym_3513 β r)) := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hρ : (0 : ℝ) < (aux_sym_637 β r : ℝ) + 2 * r := by positivity
  have ht : 0 < aux_sym_9400 h * aux_sym_3513 β r := by
    unfold aux_sym_9400 aux_sym_3513
    push_cast
    positivity
  have h_step_3829 : ∀ v : Fin 3, AuxNs462 (aux_sym_9018 (some (auxDef_8627 v)) q' Y) S' 2 0 := by
    intro v
    have h1 := aux_sym_86.of_zmod_log_lem_3 (q' := fun _ : aux_sym_4585 Φ β r => q') (some (auxDef_8627 v)) (2 * r : ℝ≥0)
      (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) Y) hS
    have h2 := AuxNs207.of_nnreal_lem_76 ((aux_sym_3513 β r : ℝ≥0)⁻¹) h1
    unfold aux_sym_9018
    convert h2 using 1
    · unfold aux_sym_3513
      push_cast
      field_simp
    · simp
  have hc := AuxNs207.of_nnreal_lem_179 aux_injective_lem_52 aux_lem_33314 (by norm_num)
    (t := Real.toNNReal (aux_sym_9400 h * aux_sym_3513 β r)) (by simpa using ht) R₀ h_step_3829
  unfold auxDef_9483
  convert hc using 1
  rw [Real.coe_toNNReal _ ht.le]
  ring

end aux_sym_10207.AuxNs200
