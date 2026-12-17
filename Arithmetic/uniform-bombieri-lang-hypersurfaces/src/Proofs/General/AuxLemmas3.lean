module
public import Proofs.NumberField.NumberFieldFinrankSubmodule4
public import Proofs.IntermediateField.IntermediateFieldNumberFieldNeZero
public import Proofs.Finset.FinsetSumProdMem

@[expose] public section

namespace aux_sym_5167.AuxNs416
open AuxNs4790

theorem aux_lem_12052 : AuxNs2915 := by
  intro hP hE hD hC k _ _ V A hA
  by_cases h : Algebra.IsAlgebraic (AuxNs2915.intermediateFieldDef_55 A) V.K
  · obtain ⟨m, s, s', hs, hind⟩ := AuxNs2915.aux_ne_zero_lem_650 hE hD A h
    obtain ⟨m₀, hm₀, f₀, hf₀, hs₀⟩ := AuxNs2915.aux_ne_zero_lem_487 A hA
    exact AuxNs2915.aux_exists_lem_364 A m s s' (fun i => (hs i).2) hind hm₀ hf₀ hs₀
  · rw [Algebra.isAlgebraic_def] at h
    simp only [not_forall] at h
    obtain ⟨y, hy⟩ := h
    exact absurd hA (AuxNs2915.aux_lem_16026 hP hE hD hC A hy)

end aux_sym_5167.AuxNs416
