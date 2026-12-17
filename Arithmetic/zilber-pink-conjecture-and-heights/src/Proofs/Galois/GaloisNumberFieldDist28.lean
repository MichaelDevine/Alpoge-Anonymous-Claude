module
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureIntegralGalois19
import Proofs.Galois.GaloisNumberFieldDist19
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Finset.NnrealFinsetCard19
import Proofs.Measure.MeasureFilterDist32
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasurableMeasureIntegrableEq41
import Proofs.Metric.DistNnrealFinsetEq12
import Proofs.Measure.MeasureZmodPrimeEq66
import Proofs.Measure.MeasurePrimeFilterLe15
import Proofs.Measure.MeasurableMeasureFinsetLe2
import Proofs.Measure.MeasurableMeasureEnnreal3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : AuxStruct6 L)

def auxDef_11741 {Γ : Type} (Z : aux_sym_1797 → Γ) : Set h.W.M.F := {x | aux_sym_34 Z x ∧ AuxNs3846 x}

theorem aux_lem_16178 {Γ : Type} (Z : aux_sym_1797 → Γ) : AuxNs5943 (auxDef_11741 h Z) := by
  refine ⟨⟨AuxNs423.aux_sym_10174 Z, aux_sym_4366.aux_sym_610⟩, fun c x hx => ⟨AuxNs1721.of_nnreal_lem_478 hx.1 c,
    h.aux_lem_1820.2.2 c x hx.2⟩, fun x hx y hy => ⟨AuxNs1721.aux_sym_459 hx.1 hy.1, h.aux_lem_1820.2.1 x y hx.2 hy.2⟩⟩

theorem dist_finset_eq_lem_6 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_step_54834 : ∀ k, aux_sym_1797 → Γ k} (hX : AuxNs2970 h_step_54834)
    {x x' : κ → h.W.M.F} (hx : ∀ k, x k ∈ auxDef_11741 h (h_step_54834 k)) (hx' : ∀ k, x' k ∈ auxDef_11741 h (h_step_54834 k)) :
    dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ x' = aux_sym_4518 Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.aux_lem_6289
  obtain ⟨-, hd, -, hb⟩ := dist_finset_eq_lem_9 (W := h.W) (Z' := fun _ : aux_sym_1797 => ()) hX
    (AuxNs325.aux_lem_29309 (Loc.aux_decl_151 hX.1)) (fun k => aux_lem_16178 h (h_step_54834 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (AuxNs423.aux_sym_10174 _) (AuxNs423.aux_sym_10174 _)
  refine ⟨?_, hb⟩
  simpa using hd

end aux_sym_9833.Field.AuxNs305
