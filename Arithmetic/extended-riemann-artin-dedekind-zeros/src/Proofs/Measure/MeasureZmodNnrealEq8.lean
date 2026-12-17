module

public import Proofs.Measure.MeasureIntegralZmodDefs
public import Proofs.Measure.MeasureZmodNnrealDefs
public import Proofs.Measure.MeasureZmodCoprimeEq2
public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs3689.MeasureZmodNs5

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

variable {w : AuxNs1686}

theorem aux_sym_670 {σ : Type} (c : ℝ≥0) (s : Finset σ) (x : σ → w.A.M.F) :
    c • aux_sym_4518 s x = aux_sym_4518 s fun k => c • x k := by
  show c • (s.toList.map x).foldr (· ⊞₂ ·) 0 = (s.toList.map fun k => c • x k).foldr (· ⊞₂ ·) 0
  induction s.toList with
  | nil => exact aux_sym_10020.eq_zero_of_nnreal_lem c
  | cons i l ih =>
    show c • (x i ⊞₂ (l.map x).foldr (· ⊞₂ ·) 0) = c • x i ⊞₂ (l.map fun k => c • x k).foldr (· ⊞₂ ·) 0
    rw [aux_sym_10020.aux_sym_7451, ih]

end aux_sym_10207.AuxNs3689.MeasureZmodNs5

namespace aux_sym_10207.AuxNs3689

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207

variable {w : AuxNs1686} {sc : AuxStruct286} {N : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {ch : Finset σ}
  {q q' aux_sym_9563 : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] [∀ α, NeZero (aux_sym_9563 α)]

theorem finset_eq_of_zmod_nnreal_lem_3 (X₁ : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (q k.1)) (E : ∀ k : σ × Fin N, aux_sym_1797 → ZMod (aux_sym_9563 k.1))
    (hU : AuxNs2909 (fun ω k => (X₁ k ω, E k ω))) (ρ : ℝ≥0) :
    ρ • w.zmodFinsetDef_3 ch X₁ E = aux_sym_4518 Finset.univ fun k : σ × Fin N =>
      if k.1 ∈ ch then ρ • aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k)) else (0 : w.A.M.F) := by
  have h_step_23585 : AuxNs2970 (fun k : σ × Fin N => aux_sym_352 (X₁ k) (E k)) :=
    (aux_iff_lem_1763 (E := fun k ω => (X₁ k ω, E k ω)).1 hU).2
  have hL : ∀ k, Loc (aux_sym_352 (X₁ k) (E k)) := h_step_23585.1
  obtain ⟨𝒦, h_step_11735, hmem, -⟩ := aux_mem_lem_1470 (W := w.A.toAuxStruct53) h_step_23585
    (x := fun k => aux_sym_9505 w.A.toAuxStruct53 (aux_sym_352 (X₁ k) (E k))) fun k => ⟨aux_lem_13361 (hL k), aux_sym_9660 (hL k)⟩
  unfold AuxNs1686.zmodFinsetDef_3
  rw [MeasureZmodNs5.aux_sym_670,
    MeasureZmodNs28.finset_eq_lem_82 h_step_11735 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => h_step_11735.smul ρ _ (hmem k)]

end aux_sym_10207.AuxNs3689
