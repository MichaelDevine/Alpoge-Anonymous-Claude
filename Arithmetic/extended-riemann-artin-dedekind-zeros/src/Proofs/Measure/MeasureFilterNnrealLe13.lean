module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasurableMeasureIntegrableEq28
import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureFilterDist22
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.ZMod.ZmodPrimeNnreal25

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureFilterNs5

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.AuxNs207

theorem aux_le_lem_4386 {w : aux_sym_9833.AuxNs1686} {Γ : Type} [Fintype Γ] (y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) :
    aux_sym_2804 ((AuxNs207.aux_sym_1960 1 y).Y X) ^ 2 ≤ aux_sym_6129 (y.Y X) ((AuxNs207.aux_sym_1960 1 y).Y X) := by
  show aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 1 (y.Y X)) ^ 2 ≤ aux_sym_6129 (y.Y X) (aux_sym_23 w.A.toAuxStruct53 1 (y.Y X))
  have hfX : aux_sym_34 X (y.Y X) := y.fix X hX
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 hX
  have hfw : aux_sym_34 X (aux_sym_23 w.A.toAuxStruct53 1 (y.Y X)) := of_nnreal_lem_120 hX.1 hfX 1
  have h_step_34222 : AuxNs3134 (aux_sym_23 w.A.toAuxStruct53 1 (y.Y X)) := aux_sym_34.aux_lem_32935 hfw hX.1
  have hpc := dist_le_lem_121 (aux_lem_5172 X).1 (aux_lem_5172 X).2 (y.Y X ⊞₂ (1 : ℝ≥0) • B.aux_sym_191 w.A.toAuxStruct53)
  have aux_sym_5848 : aux_sym_6129 (y.Y X ⊞₂ (1 : ℝ≥0) • B.aux_sym_191 w.A.toAuxStruct53) (aux_sym_23 w.A.toAuxStruct53 1 (y.Y X)) =
      aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 1 (y.Y X)) ^ 2 := by
    rw [aux_eq_lem_11924 hB hfX 1]
    exact hpc.2.1
  have aux_sym_9255 : B.aux_sym_191 w.A.toAuxStruct53 ⊞₂ B.top w.A.toAuxStruct53 = 0 := by
    rw [aux_sym_7494]
    exact aux_sym_788.aux_sym_2786 B
  have hp : aux_sym_5591 (B.aux_sym_191 w.A.toAuxStruct53) (B.top w.A.toAuxStruct53) (y.Y X) := by
    have h := AuxNs2796.aux_lem_2025 (W := w.A.toAuxStruct53) (AuxNs2796.aux_lem_19688 hB hfX)
    show _ + _ = 0
    exact (add_comm _ _).trans h
  have hsplit := (aux_sym_5591.eq_of_nnreal_lem_505 aux_sym_9255 hp 0 1).2
  rw [zero_add, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274] at hsplit
  have h_step_52744 : 0 ≤ aux_sym_6129 (aux_sym_9505 w.A.toAuxStruct53 X) (aux_sym_23 w.A.toAuxStruct53 1 (y.Y X)) := by
    haveI : Nonempty Γ := ⟨X (Classical.arbitrary aux_sym_1797)⟩
    haveI : NeZero (Fintype.card Γ) := ⟨Fintype.card_ne_zero⟩
    let e : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin Γ
    have hX' : AuxNs2909 (e ∘ X) := AuxNs2909.comp hX (aux_sym_1256.aux_lem_18682 e)
    have hF : aux_sym_9505 w.A.toAuxStruct53 X = aux_sym_9505 w.A.toAuxStruct53 (e ∘ X) :=
      aux_eq_lem_12077 (fun ω ω' h => e.injective h) (fun ω ω' h => by simp only [Function.comp_apply, h])
    rw [hF]
    exact aux_le_lem_4315 aux_lem_8376 aux_lem_10197 hX' h_step_34222
  have hb := aux_lem_27896 (aux_sym_23 w.A.toAuxStruct53 1 (y.Y X)) (y.Y X ⊞₂ (1 : ℝ≥0) • B.aux_sym_191 w.A.toAuxStruct53)
    ((1 : ℝ≥0) • B.top w.A.toAuxStruct53)
  rw [hsplit, aux_sym_876 _ (y.Y X ⊞₂ (1 : ℝ≥0) • B.aux_sym_191 w.A.toAuxStruct53), aux_sym_5848,
    aux_sym_876 _ ((1 : ℝ≥0) • B.top w.A.toAuxStruct53), aux_sym_1725, aux_sym_788.Is.top (W := w.A.toAuxStruct53) hB,
    aux_sym_876 _ (y.Y X)] at hb
  nlinarith [mul_nonneg (1 : ℝ≥0).coe_nonneg h_step_52744]

end aux_sym_10207.Filter.MeasureFilterNs5
