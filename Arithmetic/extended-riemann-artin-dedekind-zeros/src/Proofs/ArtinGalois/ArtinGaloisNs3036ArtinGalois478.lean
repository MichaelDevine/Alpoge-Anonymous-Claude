module

public import Proofs.CoreArithmetic.ArtinGaloisNs3036CoreArithmetic1700

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs3036

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_478 {w : AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232 L} {c₁ c c' : ℕ} (h : IsExpLePred32 L w c₁ c) (hc : c ≤ c') :
    IsExpLePred32 L w c₁ c' := by
  intro β sc g hW a q polynomial_rings_eq_lem_1442 hst hon polynomial_rings_lt_lem_106 hq h_step_hyp_43328
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_cont_hyp_88 : w.ArtinGaloisNs2642 c sc g sc.T := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs2642.convex_measure_prop_lem_1146 w hW hT hc
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans hW.1.2.2.1
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hβ hT
  have hS : sc.ω.S.Nonempty := by
    by_contra coeff_ne_zero_of_val_lem
    rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
    have h1 := sc.ω.artin_galois_eq_of_sum_lem_26
    rw [coeff_ne_zero_of_val_lem, Finset.sum_empty] at h1
    norm_num at h1
  obtain ⟨P, hP⟩ := hS
  have hY : 0 ≤ sc.Y := (Nat.cast_nonneg _).trans (sc.computable_exists_lem_38 P hP).2
  have hq' : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ q :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_3552 hc) (pow_nonneg hY _)) hq
  obtain ⟨J⟩ := h β sc g h_cont_hyp_88 a q hst hon polynomial_rings_lt_lem_106 hq' h_step_hyp_43328
  have h_mem_hyp_1064 : sc.T ^ c ≤ sc.T ^ c' := pow_le_pow_right₀ hT hc
  refine ⟨⟨J.Y, J.eqv, J.coreArithmeticDef_824, J.fix, fun X hX => ?_, J.names⟩⟩
  obtain ⟨y, hy, hd⟩ := J.approx X hX
  exact ⟨y, ⟨hy.fin, hy.mean, hy.range.mono h_mem_hyp_1064,
    hy.ht.trans (mul_le_mul_of_nonneg_left h_mem_hyp_1064 (by linarith))⟩, hd⟩

end ArtinDedekindLSeries.ArtinGaloisNs3036
