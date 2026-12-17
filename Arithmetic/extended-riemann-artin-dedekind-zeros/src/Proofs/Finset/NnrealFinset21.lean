module

public import Proofs.Topology.ZmodPrimeFilter18
public import Proofs.Measure.MeasurableMeasureIntegrableEq40
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Measure.MeasureFilterDist26
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Matrix.MatrixSubmoduleRingHom6
public import Proofs.Measure.MeasureFilterNnrealLe7
public import Proofs.Measure.MeasureFilterDistEq14
public import Proofs.Measure.MeasurableMeasureIntegrableEq43
public import Proofs.Measure.MeasureMatrixSubmoduleLe3
public import Proofs.Submodule.SubmoduleZmodPrime8
public import Proofs.Measure.MeasureIntegrableIntegralEq60

@[expose] public section

open scoped NNReal
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_10207.AuxNs2450
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs1272
open aux_sym_1256
variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense]

private theorem aux_lem_14808 {I : Finset aux_sym_247} {x x' : W.M.F} (h : aux_sym_6440.aux_sym_9799 x x') (hx : AuxNs6681 I x)
    (hx' : AuxNs6681 I x') {U : W.M.Sub Unit} (hU : U ∈ finsetDef_246 W I) : aux_sym_6440.AuxNs6352 x x' U := by
  obtain ⟨I', hd, hU⟩ := hU
  have indep : ∀ {y : W.M.F}, AuxNs6681 I y → ∀ a, aux_sym_3844.aux_sym_6360 (U ⊓ y.step a) = aux_sym_3844.aux_sym_6360 U * aux_sym_3844.aux_sym_6360 (y.step a) := fun hy a => by
    have := eq_of_finset_lem_389 hU (hy.aux_sym_90 hd.symm a)
    rwa [AuxStruct26.Sub.aux_eq_lem_16223, inf_comm, mul_comm] at this
  rw [aux_sym_6440.AuxNs6352, aux_eq_lem_5841 (indep hx), aux_eq_lem_5841 (indep hx'), h.aux_sym_181]
  ring

private theorem aux_lem_19155 {I : Finset aux_sym_247} {x x' : W.M.F} (h : aux_sym_6440.aux_sym_9799 x x') (hx : AuxNs6681 I x)
    (hx' : AuxNs6681 I x') {S : W.M.Sub Unit} (hS : AuxNs5562 W I S) : aux_sym_6440.AuxNs6352 x x' S := by
  have shift : ∀ {U : W.M.Sub Unit},
      aux_sym_6440.AuxNs6352 x x' U ↔ aux_sym_6440.AuxNs6352 (x.aux_sym_366 (-x.aux_sym_181)) (x'.aux_sym_366 (-(-x.aux_sym_181))) U := fun {U} => by
    rw [aux_sym_6440.AuxNs6352, aux_sym_6440.AuxNs6352, aux_sym_6440.aux_eq_lem_12527, aux_sym_6440.aux_eq_lem_12527]
    constructor <;> intro e <;> linarith
  have mass : aux_sym_127 (W.M.Sub Unit) = 1 := W.mass
  refine shift.2 (aux_sym_3844.aux_lem_3654 (h.aux_sym_366 _) ?_ (fun U hU => shift.1 (aux_lem_14808 h hx hx' hU)) hS)
  rw [aux_sym_6440.aux_eq_lem_11344, mass]
  ring

end AuxNs1272

theorem aux_lem_1036 : AuxNs1272 := by
  intro p _ _ W _ D S U lam m _ _ ok ι Ω κ X φ hφ hζ i y n hy up aux_sym_9054
  refine hy W.M φ hφ n fun N hN => ?_
  rw [hζ N hN.aux_sym_2611]
  obtain ⟨d, on⟩ := S.aux_exists_lem_318 ok hN
  exact fun t => AuxNs1272.aux_lem_19155 n.aux_sym_2786 up aux_sym_9054 (on.aux_sym_90 aux_lem_20689 t)

end aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs36
