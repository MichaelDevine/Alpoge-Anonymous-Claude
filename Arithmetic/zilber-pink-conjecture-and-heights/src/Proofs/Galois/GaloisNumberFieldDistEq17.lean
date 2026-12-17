module
public import Proofs.Galois.GaloisNumberFieldMatrix39
public import Proofs.Metric.DistLogNnreal11
public import Proofs.Finset.LogNnrealFinsetEq4
import Proofs.Measure.MeasureFilterDistLe14

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem sum_eq_of_finset_lem_105 {h : AuxStruct6 L} {σ : Type} (s : Finset σ) (p : σ → h.W.M.F) :
    (aux_sym_4518 s p).aux_sym_181 = ∑ i ∈ s, (p i).aux_sym_181 := by
  have key : ∀ l : List h.W.M.F, (l.foldr (· ⊞₂ ·) 0).aux_sym_181 = (l.map aux_sym_6440.aux_sym_181).sum := by
    intro l
    induction l with
    | nil => simpa using aux_sym_6440.aux_sym_8397
    | cons x l ih => simp only [List.foldr_cons, List.map_cons, List.sum_cons, aux_sym_6440.aux_eq_lem_2289, ih]
  unfold aux_sym_4518
  rw [key, List.map_map]
  exact Finset.sum_map_toList s _

theorem aux_eq_lem_9758 {h : AuxStruct6 L} {y : h.W.M.F} (hm : y.aux_sym_181 = 0) : y.aux_sym_2728 = y := by
  have h1 : dist y.aux_sym_2728 y = |y.aux_sym_181| := by
    rw [dist_comm]
    exact AuxNs1028.AuxNs2793.dist_eq_lem_154 (by rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass) y
  rw [hm, abs_zero] at h1
  exact dist_eq_zero.1 h1

theorem eq_zero_of_nnreal_lem_7 {h : AuxStruct6 L} {ι : Type} [Fintype ι] {Γ : ι → Type} {Z : ∀ j, aux_sym_1797 → Γ j} (hL : ∀ j, Loc (Z j))
    (t : ι → ℝ≥0) : (aux_sym_9833.aux_sym_4646 h.W Z t).aux_sym_181 = 0 := by
  unfold aux_sym_9833.aux_sym_4646
  rw [sum_eq_of_finset_lem_105]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [aux_sym_6440.aux_sym_1080, aux_sym_9833.aux_eq_zero_lem_1234 h.W (hL j), mul_zero]

end aux_sym_9833.Field.AuxNs305
