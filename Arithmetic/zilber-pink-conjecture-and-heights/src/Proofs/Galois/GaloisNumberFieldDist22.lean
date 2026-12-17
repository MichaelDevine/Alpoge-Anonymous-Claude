module
public import Proofs.Measure.MeasureDistLogLe22
public import Proofs.Galois.GaloisNumberFieldFinrankLt3
public import Proofs.Measure.MeasureIntegralGalois19
public import Proofs.Galois.GaloisNumberFieldDist19
import Proofs.Measure.MeasureFilterDistEqZero3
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
variable {κ : Type} [Fintype κ] {Γ : κ → Type} {h_step_54834 : ∀ k, aux_sym_1797 → Γ k}

namespace GaloisNumberFieldNs99

theorem aux_lem_5474 {Γ' : Type} (Z : aux_sym_1797 → Γ') : AuxNs5943 {x : h.W.M.F | aux_sym_34 Z x ∧ AuxNs3846 x} := by
  refine ⟨⟨AuxNs423.aux_sym_10174 Z, ?_⟩, fun c x hx => ⟨AuxNs1721.of_nnreal_lem_478 hx.1 c, hx.2.smul c⟩,
    fun x hx y hy => ⟨AuxNs1721.aux_sym_459 hx.1 hy.1, h.toExt.aux_lem_1820.2.1 x y hx.2 hy.2⟩⟩
  exact (aux_iff_lem_2107 (0 : h.W.M.F)).2 (by simpa using (h.toExt.eq_of_nnreal_lem_22 0 0 0 1).2.2.1)

theorem dist_finset_eq_lem_4 (hX : AuxNs2970 h_step_54834) {x x' : κ → h.W.M.F} (hx : ∀ k, aux_sym_34 (h_step_54834 k) (x k) ∧ AuxNs3846 (x k))
    (hx' : ∀ k, aux_sym_34 (h_step_54834 k) (x' k) ∧ AuxNs3846 (x' k)) :
    dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 ∧
      aux_sym_4518 Finset.univ x ⊞₂ aux_sym_4518 Finset.univ x' = aux_sym_4518 Finset.univ fun k => x k ⊞₂ x' k := by
  haveI := h.toExt.aux_lem_6289
  obtain ⟨-, hd, -, hb⟩ := dist_finset_eq_lem_9 (W := h.W) (Z' := fun _ : aux_sym_1797 => ()) hX
    (AuxNs325.aux_lem_29309 (Loc.aux_decl_151 hX.1)) (fun k => aux_lem_5474 h (h_step_54834 k))
    (fun k y hy => ⟨hy.2, hy.1⟩) hx hx' (y := 0) (y' := 0) (AuxNs423.aux_sym_10174 _) (AuxNs423.aux_sym_10174 _)
  exact ⟨by simpa using hd, hb⟩

end GaloisNumberFieldNs99

open GaloisNumberFieldNs99

theorem finset_eq_lem_91 (hX : AuxNs2970 h_step_54834) (a b : κ → h.W.M.F) (ha : ∀ k, aux_sym_34 (h_step_54834 k) (a k) ∧ AuxNs3846 (a k))
    (hb : ∀ k, aux_sym_34 (h_step_54834 k) (b k) ∧ AuxNs3846 (b k)) :
    aux_sym_4518 Finset.univ a ⊞₂ aux_sym_4518 Finset.univ b = aux_sym_4518 Finset.univ fun k => a k ⊞₂ b k := by
  exact (dist_finset_eq_lem_4 h hX ha hb).2

theorem dist_finset_eq_lem_8 (hX : AuxNs2970 h_step_54834) (x x' : κ → h.W.M.F) (hx : ∀ k, aux_sym_34 (h_step_54834 k) (x k) ∧ AuxNs3846 (x k))
    (hx' : ∀ k, aux_sym_34 (h_step_54834 k) (x' k) ∧ AuxNs3846 (x' k)) :
    dist (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ x') ^ 2 = ∑ k, dist (x k) (x' k) ^ 2 := by
  exact (dist_finset_eq_lem_4 h hX hx hx').1

theorem finset_eq_lem_162 {Δ : κ → Type} {V : ∀ k, aux_sym_1797 → Δ k} (hV : AuxNs2970 V) (hL : ∀ k, Loc (V k)) :
    aux_sym_4518 Finset.univ (fun k => aux_sym_9505 h.W (V k)) = aux_sym_9505 h.W (fun ω k => V k ω) := by
  rw [← aux_eq_lem_4154 h.W hV hL]
  simp [aux_sym_4646]

end aux_sym_9833.Field.AuxNs305
