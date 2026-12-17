module

public import Proofs.Measure.MeasureFilterNnreal12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_86.MeasureDistNs15

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs77.MeasureFilterNs20 aux_sym_10207.aux_sym_86

variable {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ]

theorem nnreal_eq_lem_16 {Θ : Type} (f : Γ → Θ) (n : ℕ) (X : aux_sym_1797 → Γ) :
    (aux_decl_49 (fun _ => nnrealDef_50 (w := w) 1 f) n).Y X = (n : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => f (X o)) := by
  induction n with
  | zero =>
    show (0 : w.A.M.F) = ((0 : ℕ) : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 (fun o => f (X o))
    rw [Nat.cast_zero, aux_sym_10020.zero_smul']
  | succ n ih =>
    show (aux_decl_49 (fun _ => nnrealDef_50 (w := w) 1 f) n).Y X ⊞₂ (nnrealDef_50 (w := w) 1 f).Y X = _
    rw [ih, eq_of_nnreal_lem_482, aux_sym_4249.aux_sym_10020.aux_sym_2792]
    push_cast
    rfl

theorem nnreal_lem_48 {Θ : Type} (T : Γ → Θ) (r : ℕ) (ρ₀ : ℝ≥0) :
    aux_sym_7087 (add (aux_decl_49 (fun _ => nnrealDef_50 (w := w) 1 T) r) (nnrealDef_50 ρ₀ T)) (nnrealDef_222 ((r : ℝ≥0) + ρ₀) T) 0 := by
  intro X _
  show dist ((aux_decl_49 (fun _ => nnrealDef_50 (w := w) 1 T) r).Y X ⊞₂ (nnrealDef_50 (w := w) ρ₀ T).Y X)
    (((r : ℝ≥0) + ρ₀) • aux_sym_9505 w.A.toAuxStruct53 fun o => T (X o)) ≤ 0
  rw [nnreal_eq_lem_16, eq_of_nnreal_lem_482, aux_sym_4249.aux_sym_10020.aux_sym_2792, dist_self]

end aux_sym_10207.aux_sym_86.MeasureDistNs15
