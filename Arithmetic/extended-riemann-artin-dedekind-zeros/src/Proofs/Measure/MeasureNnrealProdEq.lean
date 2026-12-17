module

public import Proofs.Measure.MeasureMatrixDet16
import Proofs.Measure.MeasureFilterDist21
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.ZMod.ZmodPrimeNnreal25
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureFilterDist22
import Proofs.Topology.SubgroupFilterDistLe
import Proofs.Measure.MeasureFilterDistLe16
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasurableMeasureIntegrableEq41

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686}

namespace AuxNs207

variable {Γ Θ aux_sym_2771 : Type} [Fintype Γ] [Fintype Θ] [Fintype aux_sym_2771]

private theorem eq_of_nnreal_lem_60 (Z : aux_sym_1797 → Γ) (c : ℝ≥0) (z : w.A.M.F) : aux_decl_921 Z (c • z) = c • aux_decl_921 Z z := by
  have hp := dist_le_lem_121 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 z
  have hp1 : aux_sym_34 Z (aux_decl_921 Z z) := hp.1
  have hp2 : aux_sym_6129 z (aux_decl_921 Z z) = aux_sym_2804 (aux_decl_921 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, aux_sym_34 Z u → aux_sym_6129 z u ≤ aux_sym_6129 (aux_decl_921 Z z) u := fun u hu => hp.2.2.1 u hu
  refine AuxNs6234.aux_eq_lem_5884 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 ((aux_lem_5172 Z).1.smul c _ hp1)
    (fun v aux_sym_6589 => ?_) ?_
  · rw [aux_sym_10020.aux_sym_1725, aux_sym_10020.aux_sym_1725]
    exact mul_le_mul_of_nonneg_left (hp3 v aux_sym_6589) (NNReal.coe_nonneg c)
  · rw [aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_sym_3973, hp2]
    exact le_of_eq (by ring)

private theorem eq_of_nnreal_lem_185 {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X) {u : w.A.M.F} (hu : aux_sym_34 X u) (θ c : ℝ≥0) :
    aux_sym_23 w.A.toAuxStruct53 (c * θ) (c • u) = c • aux_sym_23 w.A.toAuxStruct53 θ u := by
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 hX
  have hcu : aux_sym_34 X (c • u) := (aux_lem_5172 X).1.smul c _ hu
  rw [aux_eq_lem_11924 hB hcu (c * θ), aux_eq_lem_11924 hB hu θ, mul_smul, ← aux_sym_10020.aux_sym_7451, eq_of_nnreal_lem_60]

private theorem eq_of_nnreal_lem_272 (θ : ℝ≥0) {X : aux_sym_1797 → Γ} (hX : AuxNs2909 X) {v : w.A.M.F} (aux_sym_6589 : aux_sym_34 X v) :
    aux_sym_23 w.A.toAuxStruct53 θ (v ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X) = v := by
  obtain ⟨B, hB⟩ := aux_sym_4366.aux_exists_lem_448 hX
  have h_step_20863 : aux_sym_34 X (θ • aux_sym_9505 w.A.toAuxStruct53 X) := (aux_lem_5172 X).1.smul θ _ (aux_sym_9660 hX.1)
  have hu : aux_sym_34 X (v ⊞₂ θ • aux_sym_9505 w.A.toAuxStruct53 X) := (aux_lem_5172 X).1.box _ aux_sym_6589 _ h_step_20863
  rw [aux_eq_lem_11924 hB hu θ, ← aux_sym_788.Is.top (W := w.A.toAuxStruct53) hB]
  have aux_sym_9255 : B.top w.A.toAuxStruct53 ⊞₂ B.aux_sym_191 w.A.toAuxStruct53 = 0 := aux_sym_788.aux_sym_2786 B
  have hp : aux_sym_5591 (B.top w.A.toAuxStruct53) (B.aux_sym_191 w.A.toAuxStruct53) v :=
    AuxNs2796.aux_lem_2025 (AuxNs2796.aux_lem_19688 hB aux_sym_6589)
  have h1 := (aux_sym_5591.eq_of_nnreal_lem_505 aux_sym_9255 hp 0 θ).2
  rw [zero_add, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.aux_sym_4274] at h1
  rw [h1]
  exact AuxNs6234.aux_eq_lem_5884 (aux_lem_5172 X).1 (aux_lem_5172 X).2 aux_sym_6589 (fun v _ => le_rfl) (aux_sym_2604 _).ge

private theorem aux_lem_8897 {φ : Γ → Θ} {ψ : Γ → aux_sym_2771} (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : aux_sym_1797 → Γ) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    aux_sym_9505 w.A.toAuxStruct53 (fun o => φ (X o)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 (fun o => ψ (X o)) =
      aux_sym_9505 w.A.toAuxStruct53 X := by
  rw [← (aux_sym_9780 (W := w.A.toAuxStruct53) hI).1]
  exact aux_eq_lem_12077
    (fun ω ω' e => by
      show (φ (X ω), ψ (X ω)) = (φ (X ω'), ψ (X ω'))
      rw [e])
    (fun ω ω' e => hinj e)

theorem eq_of_nnreal_lem_395 (ρ : ℝ≥0) {φ : Γ → Θ} {ψ : Γ → aux_sym_2771} (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o)))
    {x x' : w.A.M.F} (hx : aux_sym_34 (fun o => φ (X o)) x) (hx' : aux_sym_34 (fun o => ψ (X o)) x') (hm : x.aux_sym_181 = 0)
    (hm' : x'.aux_sym_181 = 0) (hy : y.Y X = x ⊞₂ x') : (aux_sym_314 ρ φ ψ y).Y X = y.Y X := by
  have aux_sym_5944 := hI.1
  have hZ' := hI.2.1
  have hF : aux_sym_34 (fun o => φ (X o)) (ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) :=
    (aux_lem_5172 _).1.smul ρ _ (aux_sym_9660 aux_sym_5944)
  have hF' : aux_sym_34 (fun o => ψ (X o)) (ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => ψ (X o)) :=
    (aux_lem_5172 _).1.smul ρ _ (aux_sym_9660 hZ')
  have aux_sym_1617 : AuxNs3846 (ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) :=
    (aux_lem_25551 w.A.prod (aux_eq_zero_lem_1193 _ aux_sym_5944)).smul ρ
  have hnx : AuxNs3846 x := aux_lem_25551 w.A.prod hm
  have h_step_6221 : AuxNs3846 (x ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) :=
    aux_lem_25551 w.A.prod (by rw [aux_sym_6440.aux_eq_lem_2289, hm, aux_sym_1617.aux_sym_181, add_zero])
  have aux_sym_1930 : AuxNs3846 (0 : w.A.M.F) := aux_lem_25551 w.A.prod aux_eq_zero_lem_312
  have h_step_31146 : AuxNs3846 ((x ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) ⊞₂ 0) := by
    rw [aux_sym_10020.aux_sym_4274]; exact h_step_6221
  have e1 := (dist_eq_lem_155 hI hnx aux_sym_1617 h_step_6221 hx hF hx' (aux_lem_5172 _).1.zero).2.2
  simp only [aux_sym_10020.aux_sym_4274] at e1
  have e2 := (dist_eq_lem_155 hI h_step_6221 aux_sym_1930 h_step_31146 ((aux_lem_5172 _).1.box _ hx _ hF) (aux_lem_5172 _).1.zero hx'
    hF').2.2
  simp only [aux_sym_10020.aux_sym_3680, aux_sym_10020.aux_sym_4274] at e2
  have aux_sym_7858 := (dist_eq_lem_155 hI hnx aux_sym_1617 h_step_6221 hx hF hx' hF').2.2
  have aux_sym_6589 : aux_sym_34 X (x ⊞₂ x') := by rw [← hy]; exact y.fix X hX
  show aux_sym_23 w.A.toAuxStruct53 ρ ((y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) ⊞₂
    ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => ψ (X o)) = y.Y X
  rw [hy, e1, e2, ← aux_sym_7858, ← aux_sym_10020.aux_sym_7451, aux_lem_8897 hinj X hI]
  exact eq_of_nnreal_lem_272 ρ hX aux_sym_6589

theorem eq_zero_of_nnreal_lem_55 (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → aux_sym_2771) (hinj : Function.Injective fun a => (φ a, ψ a))
    (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    (aux_sym_314 ρ φ ψ (aux_sym_256 : AuxStruct302 w Γ)).Y X = 0 := by
  show aux_sym_23 w.A.toAuxStruct53 ρ (((0 : w.A.M.F) ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) ⊞₂
    ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => ψ (X o)) = 0
  rw [aux_sym_10020.aux_sym_3680, ← aux_sym_10020.aux_sym_7451, aux_lem_8897 hinj X hI]
  have h := eq_of_nnreal_lem_272 ρ hX ((aux_lem_5172 X).1.zero : aux_sym_34 X (0 : w.A.M.F))
  rwa [aux_sym_10020.aux_sym_3680] at h

theorem le_of_nnreal_lem_21 (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Γ → aux_sym_2771) (hinj : Function.Injective fun a => (φ a, ψ a))
    (y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ) (hX : AuxNs2909 X) (hI : Indep (fun o => φ (X o)) (fun o => ψ (X o))) :
    aux_sym_2804 ((aux_sym_314 ρ φ ψ y).Y X) ≤ aux_sym_2804 (y.Y X) := by
  set a := ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)
  set b := ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => ψ (X o)
  have hu : aux_sym_34 X ((y.Y X ⊞₂ a) ⊞₂ b) := (nnreal_aux ρ ψ (nnreal_aux ρ φ y)).fix X hX
  have hu0 : aux_sym_34 X (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) := (nnreal_aux ρ ψ (nnreal_aux ρ φ (aux_sym_256 : AuxStruct302 w Γ))).fix X hX
  have h0 : aux_sym_23 w.A.toAuxStruct53 ρ (((0 : w.A.M.F) ⊞₂ a) ⊞₂ b) = 0 := eq_zero_of_nnreal_lem_55 ρ φ ψ hinj X hX hI
  have hl := dist_le_of_nnreal_lem_42 (W := w.A.toAuxStruct53) (hu.aux_lem_32935 hX.1) (hu0.aux_lem_32935 hX.1) ρ
  rw [h0] at hl
  have aux_sym_1538 := aux_sym_10020.dist_lem_19 (y.Y X ⊞₂ a) b ((0 : w.A.M.F) ⊞₂ a) b
  have aux_sym_5488 := aux_sym_10020.dist_lem_19 (y.Y X) a 0 a
  rw [dist_self, add_zero] at aux_sym_1538 aux_sym_5488
  exact hl.trans (aux_sym_1538.trans aux_sym_5488)

theorem eq_of_nnreal_lem_332 (ρ c : ℝ≥0) (hc : 0 < c) (φ : Γ → Θ) (ψ : Γ → aux_sym_2771) (y : AuxStruct302 w Γ) (X : aux_sym_1797 → Γ)
    (hX : AuxNs2909 X) : (aux_sym_314 (c * ρ) φ ψ (y.smul c)).Y X = c • (aux_sym_314 ρ φ ψ y).Y X := by
  show aux_sym_23 w.A.toAuxStruct53 (c * ρ) ((c • y.Y X ⊞₂ (c * ρ) • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) ⊞₂
      (c * ρ) • aux_sym_9505 w.A.toAuxStruct53 fun o => ψ (X o)) =
    c • aux_sym_23 w.A.toAuxStruct53 ρ ((y.Y X ⊞₂ ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => φ (X o)) ⊞₂
      ρ • aux_sym_9505 w.A.toAuxStruct53 fun o => ψ (X o))
  rw [mul_smul, mul_smul, ← aux_sym_10020.aux_sym_7451, ← aux_sym_10020.aux_sym_7451]
  exact eq_of_nnreal_lem_185 hX ((nnreal_aux ρ ψ (nnreal_aux ρ φ y)).fix X hX) ρ c

end AuxNs207

end aux_sym_10207
