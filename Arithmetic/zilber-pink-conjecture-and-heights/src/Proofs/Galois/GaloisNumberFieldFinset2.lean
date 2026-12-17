module
public import Proofs.Galois.GaloisNumberFieldSum2
public import Proofs.Measure.MeasureGaloisNumberField363

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L}

open Classical in
def finsetDef_274 (Ps : Finset (aux_sym_360 L)) (x : aux_sym_360 L → h.W.M.F) : h.AuxNs3 where
  supp := Ps
  n := fun p => (h.aux_sym_195 p).aux_sym_344 (if p ∈ Ps then x p else 0)
  aux_sym_10069 := fun p => ((h.aux_sym_195 p).dist_nnreal_eq_zero_lem _ 0).2.1

theorem eq_of_finset_lem_71 (Ps : Finset (aux_sym_360 L)) (x : aux_sym_360 L → h.W.M.F) : (finsetDef_274 Ps x).supp = Ps := rfl

theorem eq_of_finset_lem_337 {Ps : Finset (aux_sym_360 L)} (x : aux_sym_360 L → h.W.M.F) {p : aux_sym_360 L} (hp : p ∈ Ps) :
    (finsetDef_274 Ps x).n p = (h.aux_sym_195 p).aux_sym_344 (x p) := by
  simp [finsetDef_274, hp]

theorem sum_le_of_finset_lem_30 {Ps : Finset (aux_sym_360 L)} (x : aux_sym_360 L → h.W.M.F) (M : aux_sym_360 L → ℝ)
    (hM : ∀ p ∈ Ps, aux_sym_2804 (x p).aux_sym_2728 ≤ M p) : h.distSumDef (finsetDef_274 Ps x) ≤ ∑ p ∈ Ps, h.logCardDef_9 p * M p := by
  unfold AuxStruct6.distSumDef
  rw [eq_of_finset_lem_71]
  refine Finset.sum_le_sum fun p hp => ?_
  rw [eq_of_finset_lem_337 x hp, (h.aux_sym_195 p).dist_eq_lem_21]
  refine mul_le_mul_of_nonneg_left (hM p hp) (div_nonneg (Real.log_nonneg ?_) (Nat.cast_nonneg _))
  exact_mod_cast (p.1.P).2.one_lt.le

end aux_sym_9833.Field.AuxNs305
