module
public import Proofs.Measure.MeasureIntegrableIntegralEqZero11
public import Proofs.Measure.MeasurableMeasureIntegrable63

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace MeasureIntegralNs20
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem sum_eq_lem_216 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.SumStruct4 k A) (x : h.W.M.F) :
    ∑ j, aux_sym_6129 x (aux_sym_6440.aux_sym_294 (A j)) = x.aux_sym_181 := by
  have hj : ∀ j, aux_sym_6129 x (aux_sym_6440.aux_sym_294 (A j)) =
      ∫ a, (aux_sym_4249.AuxStruct315.val (A j ⊓ x.step a) - if a ≤ 0 then aux_sym_4249.AuxStruct315.val (A j) else 0) := by
    intro j
    rw [aux_sym_10020.aux_sym_876]
    exact aux_sym_4249.aux_sym_6440.AuxNs820.integral_le_lem_47 (A j) x
  simp_rw [hj]
  rw [← MeasureTheory.integral_finset_sum _
    (fun j _ => aux_sym_4249.aux_sym_6440.AuxNs820.integrable_le_lem_2 (A j) x)]
  rw [← aux_sym_4249.aux_sym_6440.AuxNs820.aux_eq_lem_4633 x, aux_sym_4249.aux_sym_6440.AuxNs820.integral_le_lem_47]
  congr 1
  funext a
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ j, aux_sym_4249.AuxStruct315.val (A j ⊓ x.step a) = aux_sym_4249.AuxStruct315.val ((⊤ : h.W.M.Sub Unit) ⊓ x.step a) := by
    simp only [aux_sym_3844.aux_eq_lem_4150, top_inf_eq]
    rw [← hA.sum (x.step a)]
    exact Finset.sum_congr rfl fun j _ => by rw [inf_comm]
  have h2 : ∑ j, aux_sym_4249.AuxStruct315.val (A j) = aux_sym_4249.AuxStruct315.val (⊤ : h.W.M.Sub Unit) := by
    simp only [aux_sym_3844.aux_eq_lem_4150]
    rw [← hA.sum ⊤]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  rw [h1]
  split_ifs with ha
  · rw [h2]
  · simp

end MeasureIntegralNs20

end aux_sym_9833.Field
