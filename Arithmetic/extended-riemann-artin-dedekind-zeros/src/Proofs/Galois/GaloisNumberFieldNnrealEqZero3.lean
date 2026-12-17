module

public import Proofs.Measure.MeasureGaloisNumberField218
public import Proofs.Galois.GaloisNumberFieldDist3
public import Proofs.Measure.MeasureIntegrableGaloisEq
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero26

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206.GaloisNumberFieldNs45
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem aux_eq_zero_lem_826 {x : h.W.M.F} (hx : AuxNs3846 x) : x.aux_sym_181 = 0 := by
  have hc : aux_sym_6945 ((0 : h.W.M.F).aux_sym_366 1) := fun g => by
    rw [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_2644, ← AuxStruct53.aux_eq_lem_22, aux_sym_9332]
  have e := aux_sym_6440.aux_eq_lem_12527 x 0 1
  have e0 := (h.aux_iff_lem_2107 _).1 hx _ hc
  rw [aux_eq_zero_lem_235] at e
  linarith

theorem aux_eq_lem_1889 {x : h.W.M.F} (hx : x.aux_sym_181 = 0) (y : h.W.M.F) : aux_sym_6129 x.aux_sym_2728 y.aux_sym_2728 = aux_sym_6129 x y := by
  have hm := aux_sym_9833.Field.MeasureIntegrableNs25.aux_sym_1852 h
  rw [aux_sym_9833.Field.AuxNs5846.MeasureGaloisNs64.aux_eq_lem_15565 hm, aux_sym_9833.Field.AuxNs5846.MeasureGaloisNs64.aux_eq_lem_14458 hm, hx, zero_mul, sub_zero]

end aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206.GaloisNumberFieldNs45

end
