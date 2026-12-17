module
public import Proofs.Measure.MeasurableMeasureZmod55
public import Proofs.Measure.MeasurableMeasureIntegral124
public import Proofs.Measure.MeasureSubgroupZmodEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs5678
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

theorem of_zmod_nnreal_lem_39 (w : aux_sym_9833.AuxNs1686) (P : Nat.Primes) {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a)
    {E : aux_sym_1797 → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) : AuxNs3846 (w.aux_decl_194 P n a E) := by
  unfold AuxNs1686.aux_decl_194
  split_ifs with h
  · have hN : AuxNs3846 (zmodPrimeNnrealDef_6 (w.sys P h) n a E) := (aux_sym_9833.Cone.aux_sym_460 (w.sys P h) ha).aux_sym_3123 E hE
    rw [aux_iff_lem_2107] at hN ⊢
    rw [← aux_sym_9833.aux_eq_lem_5036, hN, Core.aux_eq_zero_lem_633]
  · intro q _
    simp

end aux_sym_9833.Field.AuxNs305.AuxNs5678
