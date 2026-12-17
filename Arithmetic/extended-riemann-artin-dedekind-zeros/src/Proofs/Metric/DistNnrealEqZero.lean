module

public import Proofs.Measure.MeasureIntegrableIntegralEq68
public import Proofs.Measure.MeasureZmodFilter
public import Proofs.Measure.MeasureFilterDistDefs2
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureFilterDist22
import Proofs.ZMod.ZmodPrimeNnreal25
import Proofs.General.Nnreal45
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.General.NnrealEq8

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_10207.aux_sym_305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ : Type}

private theorem aux_eq_zero_lem_442 {B : aux_sym_788} {X : aux_sym_1797 → Γ} (hB : B.Is X) : aux_sym_9505 W X ⊞₂ B.aux_sym_191 W = 0 := by
  rw [← aux_sym_788.Is.top (W := W) hB, aux_sym_7494]
  exact AuxNs2796.aux_eq_zero_lem_9 B

theorem aux_lem_27129 {B : aux_sym_788} {X : aux_sym_1797 → Γ} (hB : B.Is X) {y : W.M.F} (hy : aux_sym_34 X y) :
    aux_sym_5591 (aux_sym_9505 W X) (B.aux_sym_191 W) y := by
  have h := AuxNs2796.aux_lem_2025 (W := W) (AuxNs2796.aux_lem_19688 hB hy)
  rwa [aux_sym_788.Is.top (W := W) hB] at h

theorem aux_lem_4975 {B : aux_sym_788} {X : aux_sym_1797 → Γ} (hB : B.Is X) {y : W.M.F} (hy : B.aux_sym_10349 W y) :
    aux_sym_5591 (aux_sym_9505 W X) (B.aux_sym_191 W) y := by
  have h := (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 (aux_sym_788.aux_sym_2786 (W := W) B)).1 (aux_sym_788.aux_lem_1993 hy)
  rwa [aux_sym_788.Is.top (W := W) hB] at h

theorem aux_lem_17363 {B : aux_sym_788} {X : aux_sym_1797 → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : aux_sym_5591 (aux_sym_9505 W X) (B.aux_sym_191 W) α) (hβ : aux_sym_5591 (aux_sym_9505 W X) (B.aux_sym_191 W) β) :
    aux_sym_5591 (aux_sym_9505 W X) (B.aux_sym_191 W) (α ⊞₂ β) := by
  exact aux_sym_5591.box (aux_eq_zero_lem_442 hB) hα hβ

theorem eq_of_nnreal_lem_479 {B : aux_sym_788} {X : aux_sym_1797 → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : aux_sym_5591 (aux_sym_9505 W X) (B.aux_sym_191 W) α) (hβ : aux_sym_5591 (aux_sym_9505 W X) (B.aux_sym_191 W) β) (t : ℝ≥0) :
    aux_sym_6129 α (β ⊞₂ t • aux_sym_9505 W X) = aux_sym_6129 α β + t * aux_sym_6129 α (aux_sym_9505 W X) := by
  exact aux_sym_5591.eq_of_nnreal_lem_403 (aux_eq_zero_lem_442 hB) hβ hα t

theorem dist_eq_of_nnreal_lem_8 {B : aux_sym_788} {X : aux_sym_1797 → Γ} (hB : B.Is X) (hX : Loc X) {α β : W.M.F}
    (hα : aux_sym_5591 (aux_sym_9505 W X) (B.aux_sym_191 W) α) (hβ : aux_sym_5591 (aux_sym_9505 W X) (B.aux_sym_191 W) β) (t : ℝ≥0) :
    dist (α ⊞₂ t • aux_sym_9505 W X) (β ⊞₂ t • aux_sym_9505 W X) = dist α β := by
  exact aux_sym_5591.dist_lem_19 (aux_lem_20007 (aux_eq_zero_lem_442 hB) t) (hα.aux_lem_238 t) (hβ.aux_lem_238 t)

end aux_sym_10207.aux_sym_305
