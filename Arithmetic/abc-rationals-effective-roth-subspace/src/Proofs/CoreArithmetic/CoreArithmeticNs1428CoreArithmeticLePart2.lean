import Proofs.CoreArithmetic.CoreArithmeticNs1428CoreArithmeticStruct68

namespace ExplicitBounds.CoreArithmeticNs1428

theorem core_arithmetic_le_lem_2228 (T : Arithmetic2.WittSubspaceNs848) (Q : ℕ) (J : ℝ) (q : ℕ)
    (y : T.V → T.ι → ℤ) (e : T.V → T.ι → ℕ) (hT : T.MatrixLinearNs126) (matrix_eq_zero_lem_168 : 0 < J)
    (hV : Arithmetic2.E.CoprimeLogStruct T Q J q y e) (r : Arithmetic2.WittSubspaceNs74 T.ι T.V) (hr : r ∈ T.rules)
    (f : Arithmetic2.ArtinGaloisNs2550 T.ι T.V) (hf : f ∈ r.pl) :
    0 ≤ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J ∧ Arithmetic2.artinGaloisDef (y r.z f.ϖ) / J ≤ 1 := by
  have combinatorics_graph_ne_zero_lem_98 : 0 ≤ Arithmetic2.artinGaloisDef (y r.z f.ϖ) := Real.log_nonneg (le_max_left _ _)
  have h_step_hyp_14294 := ((hV.norm_lt_of_prime_lem r hr).1 f hf).2.2
  have hτ := (hT.tau f.ϖ).2
  have hk : (0 : ℝ) ≤ 1 / T.k := by positivity
  refine ⟨div_nonneg combinatorics_graph_ne_zero_lem_98 matrix_eq_zero_lem_168.le, (div_le_one matrix_eq_zero_lem_168).2 ?_⟩
  nlinarith

end ExplicitBounds.CoreArithmeticNs1428
