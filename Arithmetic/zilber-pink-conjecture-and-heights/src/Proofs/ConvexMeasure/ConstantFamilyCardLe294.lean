import Proofs.ConvexMeasure.ConstantFamilyAbs

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConstantFamily
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650 PlacedTensorLiouville.MatrixLinearNs1650.ConvexMeasureNs1770
open ConvexMeasureNs826 CoreArithmeticNs170

section h_step_hyp_44626
variable {B : Type} [Fintype B]

theorem card_le_lem_294 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (MatrixLinearNs2330 τ c' N') ≤ volume.real (MatrixLinearNs2330 τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let log_eventually_lem_8 : Set (B → ℝ) := (fun x => x + e) ⁻¹' MatrixLinearNs2330 τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have h_norm_le_hyp_172 : volume log_eventually_lem_8 = volume (MatrixLinearNs2330 τ c N) := measure_preimage_add_right _ _ _
  have h_step_hyp_14172 : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : MatrixLinearNs2330 τ c' N' ⊆ log_eventually_lem_8 ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (convex_measure_ne_lem_108 τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (log_eventually_lem_8 ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (h_norm_le_hyp_172 ▸ convex_measure_ne_lem_70 τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (MatrixLinearNs2330 τ c' N') ≤ volume.real (log_eventually_lem_8 ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real log_eventually_lem_8 + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [h_step_hyp_14172, measureReal_def, h_norm_le_hyp_172, measureReal_def]

theorem card_le_lem_1162 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (primeDef_218 B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have core_arithmetic_eq_lem_15176 := card_le_lem_528 (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

end h_step_hyp_44626

theorem convex_measure_le_lem_630 (b : ℕ) : 0 ≤ coreArithmeticDef_800 b := by unfold coreArithmeticDef_800; positivity

theorem abs_subset_lem_38 : IsConvexMeasureEqPred98 := by
  intro B _ N s hN hs hsN
  unfold coreArithmeticDef_800
  refine ⟨?_, ?_⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : primeDef_218 B (N + s) ⊆ primeDef_218 B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (convex_measure_ne_lem_70 _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := card_le_lem_294 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (card_le_lem_1162 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := card_le_lem_294 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (card_le_lem_1162 hN hs hsN))

theorem convex_measure_eq_lem_2478 : IsConvexMeasureEqPred94 := by
  intro IsSumZmodLePred8 ι _ _ dep S
  have hC := convex_measure_le_lem_630 (absDef dep)
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) := Nat.cast_nonneg _
  refine ⟨ncard_prod_le_lem (ConvexMeasureNs952.convex_measure_le_lem_26 S) (fun _ => le_rfl) 0 _, ?_⟩
  have hN := S.convex_measure_le_lem_744
  have hΔ : 8 ≤ S.P.ε * S.P.N := S.ok.abelian_heights_eq_lem_1160 ▸ S.convex_measure_le_lem_1602
  have h_le_hyp_5800 : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) / S.P.N ≤
      (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * S.P.ε := by
    rw [div_le_iff₀ hN]
    nlinarith
  have h_le_hyp_418 : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) ≤ S.P.N := by
    have := (div_le_iff₀ hN).1 (h_le_hyp_5800.trans (ConvexMeasureNs952.card_le_lem_342 S))
    linarith
  refine (card_ncard_prod_le_lem_2 (ConvexMeasureNs952.convex_measure_le_lem_26 S) (τ := 0) (fun _ => ⟨le_rfl, zero_le_one⟩) 0 _).trans ?_
  rw [ConvexMeasureNs952.convex_measure_le_lem_4266 (by positivity)]
  refine mul_le_mul_of_nonneg_left
    ((IsSumZmodLePred8 (WittSubspaceNs1048.ConvexMeasureNs106 dep) _ _ hN polynomial_rings_eq_lem_496 h_le_hyp_418).1.trans ?_) S.convex_measure_le_lem_4058.le
  unfold coreArithmeticDef_2748
  rw [mul_assoc]
  gcongr

theorem convex_measure_eq_lem_5518 : IsConvexMeasureEqPred124 := by
  intro IsSumZmodLePred8 ι _ _ dep S
  have hC := convex_measure_le_lem_630 (absDef dep)
  have polynomial_rings_eq_lem_496 : (0 : ℝ) ≤ (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) := Nat.cast_nonneg _
  set b : ℝ := ((Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℕ) : ℝ) with h_step_hyp_54758
  set s := 4 * b * S.P.Δ with hs
  have hN := S.convex_measure_le_lem_744
  have hε := S.ok.ε_pos
  have hs' : s = 4 * (b * S.P.ε) * S.P.N := by rw [hs, S.ok.abelian_heights_eq_lem_1160]; ring
  have hs0 : 0 ≤ s := by rw [hs']; positivity
  have hsN : s ≤ S.P.N / 2 := by rw [hs']; nlinarith [ConvexMeasureNs952.card_le_lem_342 S]
  have hN' : 0 < S.P.N - s := by linarith
  have hle : volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) (S.P.N - s)) ≤
      volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) :=
    convex_measure_le_lem_1516 le_rfl (by linarith)
  refine ⟨volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) (S.P.N - s)),
    ncard_prod_le_lem (ConvexMeasureNs952.convex_measure_le_lem_26 S) (fun _ => le_rfl) 0 _, measureReal_nonneg, hle, ?_⟩
  have h := (IsSumZmodLePred8 (WittSubspaceNs1048.ConvexMeasureNs106 dep) _ s hN' hs0 (by linarith)).1
  rw [sub_add_cancel] at h
  have hq : s / (S.P.N - s) ≤ 8 * b * S.P.ε := by
    rw [div_le_iff₀ hN']
    have : 8 * b * S.P.ε * (S.P.N / 2) ≤ 8 * b * S.P.ε * (S.P.N - s) := by gcongr; linarith
    linarith
  have h' : coreArithmeticDef_800 (absDef dep) * (s / (S.P.N - s)) * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) (S.P.N - s)) ≤
      coreArithmeticDef_800 (absDef dep) * (8 * b * S.P.ε) * volume.real (primeDef_218 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N) := by gcongr
  have e : coreArithmeticDef_1834 (absDef dep) = coreArithmeticDef_800 (absDef dep) * (8 * b) := rfl
  rw [e]
  linarith

theorem convex_measure_eq_lem_6050 : IsConvexMeasureEqPred126 := by
  intro IsSumZmodLePred8 ι _ _ dep S τ c hτ
  have hC := convex_measure_le_lem_630 (absDef dep)
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.convex_measure_le_lem_1602]
  have hε := S.ok.ε_pos
  have card_le_lem_910 := (IsSumZmodLePred8 (WittSubspaceNs1048.ConvexMeasureNs106 dep) S.P.N (4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ) S.convex_measure_le_lem_744
    (by positivity) (by linarith [MatrixLinearNs1746.card_le_lem_242 S, S.convex_measure_le_lem_744])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.Δ / S.P.N =
      4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε := by
    rw [S.ok.abelian_heights_eq_lem_1160, div_eq_iff S.convex_measure_le_lem_744.ne']
    ring
  rw [ratio] at card_le_lem_910
  have matrixDef_808 := mul_le_mul_of_nonneg_left card_le_lem_910 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (MatrixLinearNs1746.matrix_linear_le_lem_1240 S)
    (show 0 ≤ coreArithmeticDef_800 (absDef dep) * (4 * Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * S.P.ε) by positivity)
  have e : coreArithmeticDef_188 (absDef dep) = 8 * (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * coreArithmeticDef_800 (absDef dep) := rfl
  rw [e]
  unfold MatrixLinearNs1746.IsMatrixDetNeZeroPred8
  linarith

theorem convex_measure_le_lem_850 : IsConvexMeasureEqPred108 := by
  intro card_le_lem_910 ι _ _ dep C₀ S t h τ c c' hτ hc
  have hC : 0 ≤ coreArithmeticDef_188 (absDef dep) := by
    unfold coreArithmeticDef_188; have := convex_measure_le_lem_630 (absDef dep); positivity
  have hε := S.ok.ε_pos
  have hl := S.convex_measure_lt_lem_122
  have count := mul_le_mul_of_nonneg_right (card_ncard_prod_le_lem_2 (w := fun β : WittSubspaceNs1048.ConvexMeasureNs106 dep => (S.p : ℝ) ^ β.1.2)
    (fun β => ConvexMeasureNs952.convex_measure_le_lem_26 S _) hτ.1 c S.P.N) (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 (S.abelianHeightsDef_4 t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (MatrixLinearNs1746.abs_le_lem_834 h)).2 (measureReal_nonneg (μ := volume)
    (s := MatrixLinearNs2330 τ (c + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) (S.P.N + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))))
  have wide : (Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) : ℝ) * 1 ≤ Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.convex_measure_le_lem_1602]) (Nat.cast_nonneg _)
  have sum_ne_zero_of_abs_lem := (MatrixLinearNs1746.matrix_linear_le_lem_1098 S τ hc (N₁ := S.P.N + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) (by linarith)).trans
    (card_le_lem_910 dep S τ c' hτ)
  have small : coreArithmeticDef_188 (absDef dep) * S.P.ε * S.X.convexMeasureDef_642 S.P ≤ coreArithmeticDef_188 (absDef dep) * 1 * S.X.convexMeasureDef_642 S.P := by
    gcongr; exact MatrixLinearNs1746.convex_measure_le_lem_1378 S
  have bound : MatrixLinearNs1746.IsMatrixDetNeZeroPred8 S τ (c + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep))
      (S.P.N + Fintype.card (WittSubspaceNs1048.ConvexMeasureNs106 dep)) ≤ (2 + coreArithmeticDef_188 (absDef dep)) * S.X.convexMeasureDef_642 S.P := by
    linarith [MatrixLinearNs1746.combinatorics_graph_le_lem_76 S τ c']
  have matrixDef_808 := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold absDef_452
  unfold MatrixLinearNs1746.IsMatrixDetNeZeroPred8 MatrixLinearNs1746.card_le_of_mvpoly_poly_lem_20 ConvexMeasureNs860.prodDef_138 at *
  rw [convex_measure_eq_lem_1920] at count
  linarith

end Arithmetic2.E.ConstantFamily
