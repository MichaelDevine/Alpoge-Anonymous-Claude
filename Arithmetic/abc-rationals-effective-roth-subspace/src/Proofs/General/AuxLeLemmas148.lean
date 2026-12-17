import Proofs.ZMod.ZmodPrimeFinset3

namespace aux_sym_4781.AuxNs2484

theorem aux_le_lem_3378 (T : aux_sym_5167.AuxNs4834) (Q : ℕ) (J : ℝ) (q : ℕ)
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (hT : T.AuxNs406) (aux_sym_5952 : 0 < J)
    (hV : aux_sym_5167.E.LogStruct3 T Q J q y e) (r : aux_sym_5167.AuxNs441 T.ι T.V) (hr : r ∈ T.rules)
    (f : aux_sym_5167.AuxNs5604 T.ι T.V) (hf : f ∈ r.pl) :
    0 ≤ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J ∧ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) / J ≤ 1 := by
  have aux_sym_2101 : 0 ≤ aux_sym_5167.aux_sym_17 (y r.z f.ϖ) := Real.log_nonneg (le_max_left _ _)
  have h_step_12597 := ((hV.aux_sym_734 r hr).1 f hf).2.2
  have hτ := (hT.tau f.ϖ).2
  have hk : (0 : ℝ) ≤ 1 / T.k := by positivity
  refine ⟨div_nonneg aux_sym_2101 aux_sym_5952.le, (div_le_one aux_sym_5952).2 ?_⟩
  nlinarith

end aux_sym_4781.AuxNs2484
