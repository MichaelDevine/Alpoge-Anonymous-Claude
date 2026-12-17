module
public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.ZMod.ZmodPrimeNnreal25
import Proofs.Measure.MeasureFilterDist22
import Proofs.Topology.SubgroupFilterDistLe
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs2086

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

private theorem eq_of_nnreal_lem_154 {Γ : Type} (X : aux_sym_1797 → Γ) (K : ℝ≥0) (z : w.A.M.F) :
    aux_decl_921 X (K • z) = K • aux_decl_921 X z := by
  have hc := aux_lem_5172 (X := w.A.M.F) X
  have hp := dist_le_lem_121 hc.1 hc.2 z
  refine AuxNs6234.aux_eq_lem_5884 hc.1 hc.2 (hc.1.smul K _ hp.1) (fun y hy => ?_) ?_
  · rw [aux_sym_1725, aux_sym_1725]
    exact mul_le_mul_of_nonneg_left (hp.2.2.1 y hy) K.2
  · rw [aux_eq_lem_14871, aux_sym_3973, show aux_decl_921 X z = AuxNs355.proj {y | aux_sym_34 X y} z from rfl, hp.2.1]
    apply le_of_eq
    ring

private theorem eq_of_nnreal_lem_464 {Γ : Type} [Fintype Γ] {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X) {v : w.A.M.F}
    (aux_sym_6589 : aux_sym_34 X v) (K : ℝ≥0) :
    aux_sym_23 w.A.toAuxStruct53 K (K • v) = K • aux_sym_23 w.A.toAuxStruct53 1 v := by
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 hX
  have h_step_15930 : aux_sym_34 X (K • v) := (aux_lem_5172 X).1.smul K _ aux_sym_6589
  rw [aux_eq_lem_11924 hB h_step_15930 K, aux_eq_lem_11924 hB aux_sym_6589 1, one_smul, ← aux_sym_7451, eq_of_nnreal_lem_154]

private theorem aux_eq_lem_1349 {Γ : Type} [Fintype Γ] {X : aux_sym_1797 → Γ} {B : aux_sym_788} (hB : B.Is X) {u : w.A.M.F}
    (hu : aux_sym_34 X u) : aux_sym_6129 u (B.aux_sym_191 w.A.toAuxStruct53) = -aux_sym_6129 u (aux_sym_9505 w.A.toAuxStruct53 X) := by
  have hk := aux_sym_788.aux_lem_21342 (W := w.A.toAuxStruct53) (AuxNs2796.aux_lem_19688 hB hu)
  have h := (aux_sym_6440.aux_sym_9799.aux_sym_6701 (aux_sym_788.aux_sym_2786 (W := w.A.toAuxStruct53) B) u).1 hk
  rw [aux_sym_788.Is.top hB] at h
  linarith

theorem of_nnreal_lem_360 {Γ : Type} [Fintype Γ] (u v : AuxStruct302 w Γ) (K : ℝ≥0) {δ₃ h_step_565 : ℝ}
    (h₃ : AuxNs207.aux_sym_1607 (AuxNs207.aux_sym_1960 1 v) ≤ δ₃)
    (h₄ : ∀ X : aux_sym_1797 → Γ, AuxNs2909 X → aux_sym_6129 (u.Y X) (aux_sym_9505 w.A.toAuxStruct53 X) - h_step_565 ≤ aux_sym_6129 (u.Y X) (v.Y X)) :
    AuxNs207.aux_sym_7087 (AuxNs207.aux_sym_1960 K (AuxNs207.add (v.smul K) u)) u
      (√(2 * K * h_step_565 + 2 * K * δ₃ * AuxNs207.aux_sym_1607 u + (K : ℝ) ^ 2 * δ₃ ^ 2)) := by
  intro X hX
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 hX
  have hu : aux_sym_34 X (u.Y X) := u.fix X hX
  have aux_sym_6589 : aux_sym_34 X (v.Y X) := v.fix X hX
  have h_step_15930 : aux_sym_34 X (K • v.Y X) := (aux_lem_5172 X).1.smul K _ aux_sym_6589
  have hy : aux_sym_34 X (K • v.Y X ⊞₂ u.Y X) := (aux_lem_5172 X).1.box _ h_step_15930 _ hu
  show dist (aux_sym_23 w.A.toAuxStruct53 K (K • v.Y X ⊞₂ u.Y X)) (u.Y X) ≤ _
  set c := aux_sym_23 w.A.toAuxStruct53 K (K • v.Y X ⊞₂ u.Y X)
  have h_step_13830 : AuxNs207.aux_sym_1607 u = aux_sym_2804 (u.Y X) := AuxNs207.aux_eq_lem_14495 u X hX
  have hn1 : AuxNs207.aux_sym_1607 (AuxNs207.aux_sym_1960 1 v) = aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 1 (v.Y X)) :=
    AuxNs207.aux_eq_lem_14495 (AuxNs207.aux_sym_1960 1 v) X hX
  have hd : dist c (aux_sym_23 w.A.toAuxStruct53 K (K • v.Y X)) ≤ aux_sym_2804 (u.Y X) := by
    refine (dist_le_of_nnreal_lem_42 (hy.aux_lem_32935 hX.1) (h_step_15930.aux_lem_32935 hX.1) K).trans (le_of_eq ?_)
    rw [dist_comm, dist_eq_lem_127]
  have hK0 : (0 : ℝ) ≤ K := K.2
  have h_step_53006 : aux_sym_2804 (aux_sym_23 w.A.toAuxStruct53 K (K • v.Y X)) ≤ K * δ₃ := by
    rw [eq_of_nnreal_lem_464 hX aux_sym_6589 K, aux_eq_lem_14871]
    exact mul_le_mul_of_nonneg_left (hn1 ▸ h₃) hK0
  have hnc : aux_sym_2804 c ≤ aux_sym_2804 (u.Y X) + K * δ₃ := by
    have e : ∀ x : w.A.M.F, aux_sym_2804 x = dist 0 x := fun x => by
      rw [← dist_eq_lem_127 (0 : w.A.M.F) x, aux_sym_3680]
    rw [e, e] at *
    have := dist_triangle (0 : w.A.M.F) (aux_sym_23 w.A.toAuxStruct53 K (K • v.Y X)) c
    rw [dist_comm (aux_sym_23 w.A.toAuxStruct53 K (K • v.Y X)) c] at this
    linarith
  have hip : aux_sym_2804 (u.Y X) ^ 2 - K * h_step_565 ≤ aux_sym_6129 c (u.Y X) := by
    have h1 := (dist_le_lem_121 (aux_lem_5172 (X := w.A.M.F) X).1 (aux_lem_5172 X).2
      (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.aux_sym_191 w.A.toAuxStruct53)).2.2.1 _ hu
    have hce : c = aux_decl_921 X (K • v.Y X ⊞₂ u.Y X ⊞₂ K • B.aux_sym_191 w.A.toAuxStruct53) := aux_eq_lem_11924 hB hy K
    rw [hce]
    refine le_trans ?_ h1
    rw [aux_sym_876]
    have h2 := aux_lem_27896 (u.Y X) (K • v.Y X ⊞₂ u.Y X) (K • B.aux_sym_191 w.A.toAuxStruct53)
    have h3 := aux_lem_27896 (u.Y X) (K • v.Y X) (u.Y X)
    rw [eq_of_nnreal_lem_359] at h2 h3
    rw [aux_sym_2604] at h3
    rw [aux_eq_lem_1349 hB hu] at h2
    have h5 := h₄ X hX
    nlinarith [mul_le_mul_of_nonneg_left h5 hK0]
  have h_step_53348 : 0 ≤ aux_sym_2804 c := aux_sym_6881 c
  have hsq : aux_sym_2804 c ^ 2 ≤ (aux_sym_2804 (u.Y X) + K * δ₃) ^ 2 := pow_le_pow_left₀ h_step_53348 hnc 2
  have hds := dist_lem c (u.Y X)
  have h_step_7688 : dist c (u.Y X) ^ 2 ≤
      2 * K * h_step_565 + 2 * K * δ₃ * AuxNs207.aux_sym_1607 u + (K : ℝ) ^ 2 * δ₃ ^ 2 := by
    rw [hds, h_step_13830]
    nlinarith
  exact Real.le_sqrt_of_sq_le h_step_7688

end aux_sym_10207.Filter.AuxNs2086
