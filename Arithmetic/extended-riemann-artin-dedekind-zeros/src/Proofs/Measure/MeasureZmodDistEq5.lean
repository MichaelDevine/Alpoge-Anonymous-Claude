module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistSqrt
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Metric.DistNnrealEq8
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFilterDistLe15

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.AuxNs1747

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686}

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem dist_eq_lem_53 (x : w.A.M.F) : dist x 0 = aux_sym_2804 x := by
  have h := aux_sym_10020.dist_lem x (0 : w.A.M.F)
  rw [aux_iff_lem_479.2 rfl, aux_eq_zero_lem_235] at h
  have h' : dist x 0 ^ 2 = aux_sym_2804 x ^ 2 := by rw [h]; ring
  exact (pow_left_inj₀ dist_nonneg (aux_sym_6881 _) two_ne_zero).1 h'

theorem le_of_zmod_lem_26 {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]
    (y : AuxStruct302 w (∀ α, ZMod (q α))) {M : ℝ} (hy : ∀ X : aux_sym_1797 → ∀ α, ZMod (q α), AuxNs2909 X → aux_sym_2804 (y.Y X) ≤ M)
    {X : aux_sym_1797 → ∀ α, ZMod (q' α)} (hX : AuxNs2909 X) : aux_sym_2804 ((aux_decl_105 1 q' y).Y X) ≤ M := by
  obtain ⟨A, hA, h_step_34477⟩ := aux_lem_9289 (∀ α, ZMod (q α)) hX.1
  have h_step_27813 : AuxNs2909 (aux_sym_352 X A) := aux_sym_3104.2 ⟨hX, hA, h_step_34477.symm⟩
  have h_step_50664 : AuxNs2909 (aux_sym_352 A X) := aux_sym_3104.2 ⟨hA, hX, h_step_34477⟩
  have h_step_45126 : AuxNs2909 (aux_sym_352 (fun o => zmodDef_292 (A o) (X o)) X) :=
    AuxNs2909.aux_sym_4519 h_step_50664 (fun d => Equiv.addRight (fun α => ((d α).val : ZMod (q α))))
  have hB : AuxNs2909 (fun o => zmodDef_292 (A o) (X o)) := (aux_sym_3104.1 h_step_45126).1
  have h_step_36715 : aux_decl_921 X ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 A) = 0 :=
    aux_sym_10207.AuxNs204.eq_of_nnreal_lem_279 w.A.toAuxStruct53 hX.1 hA.1 h_step_34477.symm (aux_lem_17726 (A := w.A) aux_eq_zero_lem_312) (aux_sym_7504.aux_sym_10174 X) 1
  have aux_sym_6589 : (aux_decl_105 1 q' y).Y X =
      aux_decl_921 X (y.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 A) := by
    show (push (zmodNnrealDef_24 1 q' y)).Y X = _
    rw [aux_eq_lem_14559 _ X A h_step_27813]
    rfl
  have aux_sym_903 : dist (y.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 A)
      ((0 : w.A.M.F) ⊞₂ (1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 A) ≤ dist (y.Y (fun o => zmodDef_292 (A o) (X o))) 0 := by
    have h := aux_sym_4249.aux_sym_10020.dist_lem_19 (y.Y (fun o => zmodDef_292 (A o) (X o))) ((1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 A)
      (0 : w.A.M.F) ((1 : ℝ≥0) • aux_sym_9505 w.A.toAuxStruct53 A)
    rwa [dist_self, add_zero] at h
  have hd : dist ((aux_decl_105 1 q' y).Y X) 0 ≤ aux_sym_2804 (y.Y (fun o => zmodDef_292 (A o) (X o))) := by
    rw [aux_sym_6589, ← h_step_36715]
    refine (AuxNs57.dist_le_lem_256 X _ _).trans (aux_sym_903.trans (le_of_eq ?_))
    exact dist_eq_lem_53 _
  rw [← dist_eq_lem_53]
  exact hd.trans (hy _ hB)

end aux_sym_10207.aux_sym_7357.AuxNs1747
