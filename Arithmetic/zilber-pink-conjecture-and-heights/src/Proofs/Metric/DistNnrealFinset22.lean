module
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Metric.DistSqrtNnrealLe2
import Proofs.Measure.MeasureFilterDistEqZero3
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
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020

variable (A : aux_sym_279)

def auxDef_11741 {Γ : Type} (Z : aux_sym_1797 → Γ) : Set A.M.F := {x | aux_sym_34 Z x ∧ x.aux_sym_181 = 0}

theorem aux_lem_16178 {Γ : Type} (Z : aux_sym_1797 → Γ) : AuxNs5943 (auxDef_11741 A Z) := by
  refine ⟨⟨AuxNs423.aux_sym_10174 Z, aux_sym_6440.aux_sym_8397⟩, fun c x hx => ⟨AuxNs1721.of_nnreal_lem_478 hx.1 c, ?_⟩,
    fun x hx y hy => ⟨AuxNs1721.aux_sym_459 hx.1 hy.1, ?_⟩⟩
  · rw [aux_sym_6440.aux_sym_1080, hx.2, mul_zero]
  · rw [aux_sym_6440.aux_eq_lem_2289, hx.2, hy.2, add_zero]

theorem dist_finset_eq_lem_6 {κ : Type} [Fintype κ] {Γ : κ → Type} {h_step_54834 : ∀ k, aux_sym_1797 → Γ k} (hX : AuxNs2970 h_step_54834)
    {x x' : κ → A.M.F} (hx : ∀ k, x k ∈ auxDef_11741 A (h_step_54834 k)) (hx' : ∀ k, x' k ∈ auxDef_11741 A (h_step_54834 k)) :
    dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ x' = aux_sym_4518 Finset.univ fun k => x k ⊞₂ x' k := by
  obtain ⟨-, hd, -, hb⟩ := dist_finset_eq_lem_9 (W := A.toAuxStruct53) (Z' := fun _ : aux_sym_1797 => ()) hX
    (AuxNs325.aux_lem_29309 (Loc.aux_decl_151 hX.1)) (fun k => aux_lem_16178 A (h_step_54834 k))
    (fun k y hy => ⟨aux_lem_17726 hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (AuxNs423.aux_sym_10174 _) (AuxNs423.aux_sym_10174 _)
  refine ⟨?_, hb⟩
  simpa using hd

end aux_sym_9833
