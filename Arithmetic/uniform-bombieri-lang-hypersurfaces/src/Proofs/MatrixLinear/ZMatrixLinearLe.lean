import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs272MatrixLinearPoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.Z

open MvPowerSeries AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs272

theorem matrix_linear_le_lem_868 : ArtinGaloisNs1022 := by
  intro hinj l Λ D T' c σ J m u Γ p1 L hT' hm hσ hu hli h_mem_hyp_1376 hdist hp1 h2 hL hI
  have hw1 : ∀ j : Fin m, 1 ≤ wt σ T' j := fun j => by
    rw [wt]
    split_ifs <;> omega
  have h_le_hyp_3382 : m ≤ 4 := by
    rw [hm]
    exact (Finset.card_le_univ J).trans (by simp)
  have h_mem_hyp_1736 : ∀ γ ∈ Γ, ∀ b ∈ L, MatrixLinearNs1182 Λ u (p1 + γ) b ∈ CoreArithmeticNs2044 (wt σ T') T' := by
    intro γ hγ b hb μ hμ
    have hf := (hI γ hγ).1 (MatrixLinearNs1182 Λ u (p1 + γ) b) (Ideal.subset_span ⟨b, hb, rfl⟩)
    exact coeff_eq_zero_of_lt_weightedOrder _ (lt_of_lt_of_le (by exact_mod_cast hμ) hf)
  have h_mem_hyp_2336 : ∀ γ ∈ Γ, ∀ i ∈ J,
      MatrixLinearNs1182 Λ u (p1 + γ) (artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) = 0 :=
    fun γ hγ i hi => poly_eq_zero_lem_12 Λ u _ i (abelian_heights_eq_lem_166 _ _ (h2 γ hγ i hi))
  have hbase := card_exists_of_lin_indep_lem Λ hinj J u hu hli Γ p1 h_mem_hyp_1376 hdist h2 (4 * c)
  obtain ⟨K0, hK0⟩ : ∃ K0, K0 = 2 * (4 * c) + 3 * (4 * c) * Γ.card := ⟨_, rfl⟩
  rw [← hK0] at hbase
  have h_step_hyp_55074 : ∀ s : ℕ, ∀ t : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ,
      IsMatrixLinearPropPred Λ u p1 Γ J (K0 + 36 * D * s) (wt σ T') (s * T') t := by
    classical
    intro s
    induction s with
    | zero =>
      intro t
      exact ⟨0, Submodule.zero_mem _, fun γ _ μ hμ => absurd hμ (by simp)⟩
    | succ s ih =>
      have h_step_hyp_57350 : ∀ (r : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) (b : MatrixLinearNs2040), b ∈ L →
          IsMatrixLinearPropPred Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
            (fun γ => r γ * MatrixLinearNs1182 Λ u (p1 + γ) b) := by
        intro r b hb
        obtain ⟨q, hq, hqr⟩ := ih r
        refine ⟨q * b, ?_, fun γ hγ => ?_⟩
        · have := matrix_linear_mem_lem_1446 J _ _ q b hq (matrix_linear_mem_of_mvpoly_poly_lem_122 J (12 * D) b (hL b hb).1 (hL b hb).2)
          rwa [show K0 + 36 * D * s + 3 * (12 * D) = K0 + 36 * D * (s + 1) by ring] at this
        · rw [map_mul, ← sub_mul]
          have := ideal_coeff_le_lem_2 (wt σ T') (s * T') T' (Ideal.mul_mem_mul (hqr γ hγ) (h_mem_hyp_1736 γ hγ b hb))
          rwa [show s * T' + T' = (s + 1) * T' by ring] at this
      have h_ideal_mem_hyp_10 : ∀ h_det_ne_zero_hyp_26 ∈ Γ, ∀ y ∈ Ideal.span (mvpolyPolyIdealDef_64 Λ u (p1 + h_det_ne_zero_hyp_26) '' L),
          IsMatrixLinearPropPred Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') (Pi.single h_det_ne_zero_hyp_26 y) := by
        intro h_det_ne_zero_hyp_26 _ y hy
        obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp hy
        have hg : ∀ i, ∃ b ∈ L, MatrixLinearNs1182 Λ u (p1 + h_det_ne_zero_hyp_26) b = ↑(g i) := fun i => (g i).2
        choose matrix_det_ne_zero_of_lin_indep_lem_4 h_step_hyp_27052 h_ne_zero_hyp_1932 using hg
        have hsplit : Pi.single h_det_ne_zero_hyp_26 y =
            ∑ i, fun γ => (Pi.single h_det_ne_zero_hyp_26 (f i) : (Fin 4 → ℂ) → MvPowerSeries (Fin m) ℂ) γ *
              MatrixLinearNs1182 Λ u (p1 + γ) (matrix_det_ne_zero_of_lin_indep_lem_4 i) := by
          funext γ
          rw [← hfg, Finset.sum_apply]
          by_cases hγ : γ = h_det_ne_zero_hyp_26
          · subst hγ
            simp [h_ne_zero_hyp_1932, smul_eq_mul]
          · simp [hγ]
        rw [hsplit]
        exact sum_mem_lem_1674 Λ u p1 Γ J _ (wt σ T') _ Finset.univ _ fun i _ => h_step_hyp_57350 _ (matrix_det_ne_zero_of_lin_indep_lem_4 i) (h_step_hyp_27052 i)
      intro t
      obtain ⟨q0, polynomial_rings_eq_lem_1442, h_step_hyp_60882⟩ := hbase t
      have h_exists_hyp_268 : ∀ γ, ∃ y z, γ ∈ Γ → (y ∈ Ideal.span (mvpolyPolyIdealDef_64 Λ u (p1 + γ) '' L) ∧
          z ∈ idealDef_180 m ^ ((s + 1) * T') ∧ t γ - MatrixLinearNs1182 Λ u (p1 + γ) q0 = y + z) := by
        intro γ
        by_cases hγ : γ ∈ Γ
        · obtain ⟨y, hy, z, hz, hyz⟩ :=
            Submodule.mem_sup.mp ((hI γ hγ).2 ((s + 1) * T') (h_step_hyp_60882 γ hγ))
          exact ⟨y, z, fun _ => ⟨hy, hz, hyz.symm⟩⟩
        · exact ⟨0, 0, fun h => absurd h hγ⟩
      choose Y Z h_step_hyp_5020 using h_exists_hyp_268
      have g1 : IsMatrixLinearPropPred Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (fun γ => MatrixLinearNs1182 Λ u (p1 + γ) q0) :=
        ⟨q0, submodule_mono_mem_lem_2 J (by omega) polynomial_rings_eq_lem_1442, fun γ _ => by rw [sub_self]; exact Submodule.zero_mem _⟩
      have g2 : IsMatrixLinearPropPred Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T')
          (∑ h_det_ne_zero_hyp_26 ∈ Γ, Pi.single h_det_ne_zero_hyp_26 (Y h_det_ne_zero_hyp_26)) :=
        sum_mem_lem_1674 Λ u p1 Γ J _ (wt σ T') _ Γ _ fun h_det_ne_zero_hyp_26 h_le_hyp_8336 => h_ideal_mem_hyp_10 h_det_ne_zero_hyp_26 h_le_hyp_8336 (Y h_det_ne_zero_hyp_26) (h_step_hyp_5020 h_det_ne_zero_hyp_26 h_le_hyp_8336).1
      have coreArithmeticDef_2204 : IsMatrixLinearPropPred Λ u p1 Γ J (K0 + 36 * D * (s + 1)) (wt σ T') ((s + 1) * T') Z :=
        ⟨0, Submodule.zero_mem _, fun γ hγ => by
          rw [map_zero, sub_zero]
          exact ideal_abs_le_lem_8 (wt σ T') hw1 _ (h_step_hyp_5020 γ hγ).2.1⟩
      refine matrix_linear_prop_lem_86 Λ u p1 Γ J _ (wt σ T') _ t _ (matrix_linear_prop_lem_166 Λ u p1 Γ J _ (wt σ T') _ _ _
        (matrix_linear_prop_lem_166 Λ u p1 Γ J _ (wt σ T') _ _ _ g1 g2) coreArithmeticDef_2204) fun γ hγ => ?_
      have hsum : (∑ h_det_ne_zero_hyp_26 ∈ Γ, Pi.single h_det_ne_zero_hyp_26 (Y h_det_ne_zero_hyp_26)) γ = Y γ := by
        rw [Finset.sum_apply, Finset.sum_eq_single γ]
        · simp
        · intro b _ hb
          simp [Ne.symm hb]
        · intro h
          exact absurd hγ h
      simp only [Pi.add_apply]
      rw [hsum]
      have := (h_step_hyp_5020 γ hγ).2.2
      linear_combination this
  have h_card_le_hyp_212 : ∀ k, 1 ≤ k → Γ.card * T' ^ σ * k ^ m ≤ (144 * D * k + (K0 + 1)) ^ m := by
    intro k hk
    have h_card_hyp_132 : Fintype.card ↥Γ * Fintype.card ((j : Fin m) → Fin (IsMatrixLinearLtPred30 σ T' k j)) ≤
        (K0 + 36 * D * (4 * k) + 1) ^ J.card := by
      refine matrix_linear_prop_of_poly_inj_lem Λ J (K0 + 36 * D * (4 * k)) (4 * k * T') (fun x : ↥Γ => MatrixLinearNs1182 Λ u (p1 + ↑x))
        ?_ ?_ (matrixLinearDef_522 (IsMatrixLinearLtPred30 σ T' k)) (inj_le_lem_40 _) (wt σ T') ?_ ?_
      · intro x c q
        exact abelian_heights_eq_lem_800 Λ u _ c q
      · intro x i hi
        exact h_mem_hyp_2336 x.1 x.2 i hi
      · exact matrix_linear_lt_lem_408 σ T' k h_le_hyp_3382 hk hT'
      · intro t
        classical
        obtain ⟨q, hq, hqt⟩ := h_step_hyp_55074 (4 * k)
          (fun γ => if h : γ ∈ Γ then t ⟨γ, h⟩ else 0)
        refine ⟨q, hq, fun x => ?_⟩
        simpa [dif_pos x.2] using hqt x.1 x.2
    rw [Fintype.card_coe, card_eq_lem_240 σ T' k hσ, ← hm,
      show K0 + 36 * D * (4 * k) + 1 = 144 * D * k + (K0 + 1) by ring] at h_card_hyp_132
    calc Γ.card * T' ^ σ * k ^ m = Γ.card * (k ^ m * T' ^ σ) := by ring
      _ ≤ _ := h_card_hyp_132
  exact matrix_linear_le_lem_1952 _ (144 * D) (K0 + 1) m (by omega) h_card_le_hyp_212
