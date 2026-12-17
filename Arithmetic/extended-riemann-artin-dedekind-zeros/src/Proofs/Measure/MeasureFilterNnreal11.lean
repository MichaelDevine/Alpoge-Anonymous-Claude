module

public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureMatrixZmod11
import Proofs.Metric.DistLogNnrealEq5
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureLinIndepZmodEq2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

variable {w : aux_sym_9833.AuxNs1686}

def auxDef_22 {m : ℕ} : AuxNs269 → (Fin (m + 1) → ℤ) → Fin (m + 1) → ℤ
  | none, Z => Z ∘ Fin.rev
  | some v, Z => aux_sym_8814 v Z

def auxDef_10052 {Φ : Type} {m : ℕ} (v : AuxNs269) (i : ℕ) (x : Φ × Fin (m + 1) → ℤ) :
    Φ × {l : Fin (m + 1) // (l : ℕ) ≤ i} → ℤ :=
  fun p => auxDef_22 v (fun l => x (p.1, l)) p.2

section AuxNs4757

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def finsetDef_102 (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : aux_sym_1797 → Γ) : w.A.M.F :=
  aux_sym_4518 (Finset.range m) fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o))

theorem aux_lem_31791 (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) : Eqv (finsetDef_102 (w := w) v T) := by
  intro g X hX
  simp only [finsetDef_102]
  rw [eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun i _ => aux_sym_7913 g (hX.1.comp fun x => auxDef_10052 v i (T x))

theorem aux_eq_zero_lem_1354 (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    (finsetDef_102 (w := w) v T X).aux_sym_181 = 0 := by
  simp only [finsetDef_102]
  rw [aux_sym_9833.of_finset_lem_230]
  exact Finset.sum_eq_zero fun i _ =>
    (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 (hX.1.comp fun x => auxDef_10052 v i (T x)))).1

theorem of_finset_lem_213 {Δ τ : Type} {Z : aux_sym_1797 → Δ} (s : Finset τ) {u : τ → w.A.M.F}
    (hu : ∀ i ∈ s, aux_sym_34 Z (u i)) : aux_sym_34 Z (aux_sym_4518 s u) := by
  intro g hg
  rw [eq_of_finset_lem_52]
  exact aux_eq_lem_11186 fun i hi => hu i hi g hg

theorem aux_lem_3104 (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_34 X (finsetDef_102 (w := w) v T X) := by
  simp only [finsetDef_102]
  exact of_finset_lem_213 _ fun i _ => (aux_sym_9660 (hX.1.comp fun x => auxDef_10052 v i (T x))).mono
    fun ω ω' h => congrArg (fun x => auxDef_10052 v i (T x)) h

def auxDef_66 (m : ℕ) (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ) : AuxStruct302 w Γ where
  Y := finsetDef_102 v T
  eqv := aux_lem_31791 v T
  mean := aux_eq_zero_lem_1354 v T
  fix := aux_lem_3104 v T

end AuxNs4757

section h_step_36742

variable {Γ : Type} [Fintype Γ]

def aux_sym_1160 : Fin 3 → AuxNs269 := ![none, some (-2), some (-1)]

def aux_sym_4323 : AuxNs269 → ℝ≥0
  | none => 4
  | some _ => 3

theorem aux_sym_11033 : Function.Injective (![0, 1, 2] : Fin 3 → ℤ) := by
  unfold Function.Injective
  decide

def nnrealDef_221 (ϖ : ℝ≥0) (R : ℕ) (z : AuxNs269 → AuxStruct302 w Γ) : AuxStruct302 w Γ :=
  AuxStruct302.smul 3 (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) ϖ R fun i => AuxStruct302.smul (aux_sym_4323 (aux_sym_1160 i)) (z (aux_sym_1160 i)))

end h_step_36742

end aux_sym_10207.Filter
