module
public import Proofs.NumberField.NumberFieldValuationKaehler

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6285

theorem aux_lem_28037 : kaehlerAlgHomSumDef_2 := by
  intro L K _ _ _ g O T h_step_26873 h_step_27226 c ω ⟨n, a, u, ha, hω⟩
  classical
  have h_step_52855 : ∀ v : Kˣ, ∃ b : Fin g → K, (∀ i, b i ∈ O) ∧
      (v : K)⁻¹ • KaehlerDifferential.D L K (v : K) = ∑ i, b i • KaehlerDifferential.D L K (T i) := by
    intro v
    obtain ⟨c₀, hc₀, h1, h2⟩ := h_step_27226 v v.ne_zero
    obtain ⟨b, hb, hD⟩ := h_step_26873 _ h1
    refine ⟨fun i => algebraMap L K c₀ / v * b i, fun i => mul_mem h2 (hb i), ?_⟩
    have aux_sym_6589 : (v : K) = algebraMap L K c₀ * ((v : K) / algebraMap L K c₀) := (mul_div_cancel₀ _ hc₀).symm
    have h_step_38058 : KaehlerDifferential.D L K (v : K) =
        algebraMap L K c₀ • KaehlerDifferential.D L K ((v : K) / algebraMap L K c₀) := by
      conv_lhs => rw [aux_sym_6589]
      rw [Derivation.leibniz, Derivation.map_algebraMap, smul_zero, add_zero]
    rw [h_step_38058, hD, smul_smul, Finset.smul_sum]
    simp only [smul_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [div_eq_mul_inv, mul_comm (algebraMap L K c₀)]
  choose B hB h_step_54538 using fun j i => h_step_52855 (u j i)
  have aux_sym_6395 : ∀ j, (Matrix.of (B j)).det ∈ O := by
    intro j
    rw [Matrix.det_apply]
    exact sum_mem fun σ _ => by
      rw [Units.smul_def]
      exact zsmul_mem (prod_mem fun i _ => hB j (σ i) i) _
  refine ⟨∑ j, a j * (Matrix.of (B j)).det, sum_mem fun j _ => mul_mem (ha j) (aux_sym_6395 j), ?_⟩
  rw [hω]
  congr 1
  simp_rw [h_step_54538, det_sum_lem_6, smul_smul, Finset.sum_smul]

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs6285
