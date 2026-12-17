module

public import Proofs.Measure.MeasureExpLogDefs
public import Proofs.Measure.MeasureDistSqrt2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.MeasureSqrtNs2

open aux_sym_9833 aux_sym_4249 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

theorem aux_le_lem_9314 {β : ℝ} {r : ℕ} (l : Fin (aux_sym_637 β r + 1)) : nnrealDef_89 β r l ≤ 1 := by
  unfold nnrealDef_89
  have hle : aux_sym_637 β r - (l : ℕ) + r ≤ aux_sym_3513 β r := by unfold aux_sym_3513; omega
  rcases Nat.eq_zero_or_pos (aux_sym_3513 β r) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast hle

theorem aux_lem_8460 {Φ : Type} [Fintype Φ] [DecidableEq Φ] {β : ℝ} {r : ℕ} {Q q : ℕ} [NeZero Q] [NeZero q]
    {ξ : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => Q)} {y : AuxStruct302 w (aux_sym_5838.Box fun _ : Φ × Fin (r + 1) => q)}
    {δ : ℝ} (hδ : 0 ≤ δ) (h : Le zmodDef_292 ξ y δ) :
    Le zmodDef_292 (aux_decl_291 (β := β) ξ) (aux_decl_291 (β := β) y) (δ * Real.sqrt (aux_sym_637 β r + 1)) := by
  have hl : ∀ l : Fin (aux_sym_637 β r + 1), Le zmodDef_292 (ξ.smul (nnrealDef_89 β r l)) (y.smul (nnrealDef_89 β r l)) δ := by
    intro l
    refine AuxNs207.aux_lem_29511 (AuxNs207.aux_lem_6993 h _) ?_
    have h1 : ((nnrealDef_89 β r l : ℝ≥0) : ℝ) ≤ 1 := by exact_mod_cast aux_le_lem_9314 l
    have h0 : (0 : ℝ) ≤ nnrealDef_89 β r l := (nnrealDef_89 β r l).2
    nlinarith
  have hc := AuxNs207.aux_lem_17874 (AuxNs207.aux_lem_28672 (AuxNs207.sqrt_sum_lem_2 hl) (AuxNs207.aux_lem_18682 (auxDef_5671 (Φ := Φ) (β := β) (r := r) q)))
    (auxDef_5671 (Φ := Φ) (β := β) (r := r) Q)
  refine AuxNs207.aux_lem_29511 hc (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Real.sqrt_mul' _ (sq_nonneg δ),
    Real.sqrt_sq hδ, mul_comm]
  push_cast
  ring_nf


end aux_sym_10207.AuxNs200.MeasureSqrtNs2
