import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
open MvPolynomial NumberField Module Matrix Arithmetic2.V.SharpForm

theorem polynomial_rings_prop_lem_1396 (dim : AbelianHeightsStruct220) (coord : CoreArithmeticNs3290) (basis : IsSurjLePred) (ext : CoreArithmeticNs566)
    (val : MvpolyPolyStruct404) (matrixDef_584 : AbelianHeightsNs154) (ready : CoreArithmeticNs1704) (lift : IsFinrankSurjLePred) (level : IsMvpolyPolyLogHeightLePred2)
    (short : IsLinIndepExpLePred) (combinatoricsGraphDef_72 : IsMatrixLogExpExistsPred) (reindex : ConvexMeasureNs36) (mono : MatrixStruct126) (core_arithmetic_le_lem_6802 : IsLogLePred74) :
    IsWittSubspaceEqPred140 := by
  intro hreg schemes_curves_eq_lem_3492 h_step_hyp_6248 hph hra hll hfb hpr F σ _ _ _ a β X L r J 𝒢 𝒢' ε c ξ hcard h_le_hyp_13234 hT hc hsurj h_ideal_le_hyp_8 halg
  obtain ⟨hs, hγ⟩ := dim ℚ 𝒢 σ (finrank ℚ F) a c hcard hT
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have ha : 1 ≤ a := by omega
  have hX : 2 ≤ X := h_le_hyp_13234.2.2.2.1
  have h_le_hyp_11758 : absDef_278 a β ≤ L := h_le_hyp_13234.2.1
  obtain ⟨m, hm, -⟩ := h_le_hyp_13234.2.2.2.2
  obtain ⟨matrix_eq_zero_lem_168, h_log_le_hyp_632, hΛ⟩ := core_arithmetic_le_lem_6802 h_step_hyp_6248 a β X L m (finrank ℚ F) J ha (by omega) hX h_le_hyp_11758 hm
  obtain ⟨h_step_hyp_41618, h_step_hyp_50556⟩ := ready hreg h_step_hyp_6248 𝒢 a β X L J hs h_le_hyp_13234
  obtain ⟨N, τ, hτ, hU, hli, hlifts⟩ := lift hll hra hreg schemes_curves_eq_lem_3492 coord basis F σ a β X L r 𝒢 𝒢' ε c ξ hX hs hγ
    h_step_hyp_41618 hT (fun k => (hc k).1) hsurj h_ideal_le_hyp_8 halg
  obtain ⟨h_step_hyp_33556, h_step_hyp_34582, zmodDef_48, hrows⟩ := level hreg matrixDef_584 ext val F σ a β X L N J 𝒢 𝒢' ε c τ hph matrix_eq_zero_lem_168 hs hγ h_le_hyp_11758
    h_step_hyp_50556 hc hτ hU hli
  obtain ⟨e₀, diff_det_eq_of_matrix_lem_6, hball⟩ := short hreg hfb 𝒢 a β X L N J _ ha hs h_le_hyp_13234 h_step_hyp_33556 h_step_hyp_34582
  obtain ⟨e, h_step_hyp_47872, he⟩ := reindex F 𝒢.s 𝒢'.s (σ ⊕ Fin r) ε.e (𝒢'.polynomial_rings_eq_lem_4394 𝒢'.D ξ) e₀ ⟨ε.e.injective, hsurj⟩ diff_det_eq_of_matrix_lem_6
  refine ⟨e, h_step_hyp_47872, fun s I => ?_⟩
  obtain ⟨I₀, hI⟩ := he s I
  have hM : 2 ≤ X ^ size (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 6) :=
    hX.trans (Nat.le_self_pow (by unfold size; positivity) X)
  obtain ⟨N', hN', diff_on_diff_exists_lem_8, h_step_hyp_59630⟩ := combinatoricsGraphDef_72 hpr F 𝒢' (σ ⊕ Fin r) 𝒢.s N (absDef_278 a β) _ _ ξ _ (𝒢'.D ∘ ε.e) _ _ e₀ hM
    hlifts (fun l => ⟨(h_step_hyp_33556.1.2 l).2, zmodDef_48 l⟩) hrows hball s I₀
  refine ⟨N', hN', diff_on_diff_exists_lem_8.trans h_log_le_hyp_632, ?_⟩
  rw [hI]
  exact mono F s (σ ⊕ Fin r) N' _ _ _ _ hΛ h_step_hyp_59630

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
