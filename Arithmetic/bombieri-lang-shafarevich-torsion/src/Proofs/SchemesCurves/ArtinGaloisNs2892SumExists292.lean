module
public import Proofs.AbelianHeights.ArtinGaloisNs2892AbelianHeights132

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892

theorem sum_exists_lem_292 : SumStruct150 := by
  intro L K _ _ _ g O T h_mem_hyp_2074 h_step_hyp_30842 c ω ⟨n, a, u, ha, hω⟩
  classical
  have h_step_hyp_59736 : ∀ v : Kˣ, ∃ b : Fin g → K, (∀ i, b i ∈ O) ∧
      (v : K)⁻¹ • KaehlerDifferential.D L K (v : K) = ∑ i, b i • KaehlerDifferential.D L K (T i) := by
    intro v
    obtain ⟨c₀, hc₀, h1, h2⟩ := h_step_hyp_30842 v v.ne_zero
    obtain ⟨b, hb, hD⟩ := h_mem_hyp_2074 _ h1
    refine ⟨fun i => algebraMap L K c₀ / v * b i, fun i => mul_mem h2 (hb i), ?_⟩
    have core_arithmetic_eq_lem_15176 : (v : K) = algebraMap L K c₀ * ((v : K) / algebraMap L K c₀) := (mul_div_cancel₀ _ hc₀).symm
    have h_step_hyp_43102 : KaehlerDifferential.D L K (v : K) =
        algebraMap L K c₀ • KaehlerDifferential.D L K ((v : K) / algebraMap L K c₀) := by
      conv_lhs => rw [core_arithmetic_eq_lem_15176]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
    rw [h_step_hyp_43102, hD, smul_smul, Finset.smul_sum]
    simp only [smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_comm (algebraMap L K c₀)]
  choose B hB h_eq_hyp_9552 using fun j i => h_step_hyp_59736 (u j i)
  have diff_det_eq_of_matrix_lem_6 : ∀ j, (Matrix.of (B j)).det ∈ O := by
    intro j
    rw [Matrix.det_apply]
    exact sum_mem fun σ _ => by
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun i _ => hB j (σ i) i) _
  refine ⟨∑ j, a j * (Matrix.of (B j)).det, sum_mem fun j _ => mul_mem (ha j) (diff_det_eq_of_matrix_lem_6 j), ?_⟩
  rw [hω]
  congr 1
  simp_rw [h_eq_hyp_9552, matrix_det_sum_eq_lem_38, smul_smul, Finset.sum_smul]

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs2892
