module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CombinatoricsGraph.CoreArithmeticNs130Split
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.CoreArithmetic.BaseCoreArithmetic776
public import Proofs.CoreArithmetic.CoreArithmeticNs1444MonoLe54

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs2752

open ArtinDedekindLSeries.Base AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

theorem log_le_lem_122 : ∀ C₀ C ArtinGaloisNs2926 : ℝ, 0 < C₀ → 0 < C → ∃ C' : ℝ, 0 < C' ∧ ∀ ϑ A : ℝ, 0 < ϑ → ∀ K : ℕ,
    ∃ c₀ : ℕ, ∀ (ce : ℕ) (B : ℝ), ∃ x₁ : ℝ,
    ∀ (x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ U β : ℝ) (n κ ArtinGaloisNs2082 N q q₁ : ℕ) [NeZero q] [NeZero q₁],
      x₁ ≤ x → ConvexMeasureNs1532.LogStruct46 ce c₀ B x sc h → ε = (n : ℝ) ^ (-(2 * C₀ + 8)) → κ = ⌈ε⁻¹ ^ 2⌉₊ →
      x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → n ≤ sc.n → sc.n ≤ 2000 * n →
      x ≤ Θ → Θ ^ c₀ ≤ sc.T → Real.log ArtinGaloisNs2082 ≤ ArtinGaloisNs2926 * n * Real.log n →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
      1 ≤ N → Θ ^ (2 * K) ≤ N → (N : ℝ) ≤ Θ ^ (2 * K + 1) →
      CoreArithmeticNs3078 w sc h η β n (Fin κ) q q₁ (fun α => coreArithmeticDef_2620 η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ArtinGaloisNs2082 + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-(max A 0)))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0 →
    Nonempty (CoreArithmeticNs3078 w sc h η β n (Fin κ × Fin N) q q₁
        (coreArithmeticDef_384 η n) ⌊Real.log ε / η⌋
        (C' * h * Fintype.card (CoreArithmeticStruct66 κ N n) * n ^ 2 * Real.log n)
        ((n : ℝ) ^ 2 * Real.sqrt (Fintype.card (CoreArithmeticStruct66 κ N n)))
        (sc.T ^ (-(4 / 5 : ℝ)))
        (Real.sqrt (C' * Fintype.card (CoreArithmeticStruct66 κ N n) * n * Real.log n))
        (3 * sc.n * Real.log sc.Y) U (x ^ (-A)) ((n : ℝ) ^ (-C₀))
        (sc.T ^ (1 / 1000 : ℝ)) (sc.T ^ (1 / 100 : ℝ)) (sc.T ^ (-(1 / 2 : ℝ)))) := by
  intro C₀ C ArtinGaloisNs2926 hC₀ hC
  refine ⟨ArtinDedekindLSeries.Base.CoreArithmeticNs308.coreArithmeticDef_2688 C₀ C ArtinGaloisNs2926, ArtinDedekindLSeries.Base.CoreArithmeticNs308.core_arithmetic_lt_lem_586 hC₀ hC, ?_⟩
  intro ϑ A val_fld_2606 K
  refine ⟨ArtinDedekindLSeries.Base.CoreArithmeticNs308.coreArithmeticDef_2514 C₀ K, ?_⟩
  intro ce B
  refine ⟨ArtinDedekindLSeries.Base.CoreArithmeticNs308.IsCoreArithmeticLePred214 C₀ C ArtinGaloisNs2926 ϑ B, ?_⟩
  intro x w sc h η ε Θ U β n κ ArtinGaloisNs2082 N q q₁ _ _ hx hS hε hκ hxn hnx _ _ prop_fld_1712 prop_fld_1586 log_le_fld_16 _ _ hN1 hN2 prop_fld_854 I
  have H : ArtinDedekindLSeries.Base.CoreArithmeticNs308.CoreArithmeticNs1444 C₀ C ArtinGaloisNs2926 ϑ B K ce x sc h ε Θ n κ ArtinGaloisNs2082 N :=
    ArtinDedekindLSeries.Base.CoreArithmeticNs308.core_arithmetic_lt_lem_560 hC₀ hC val_fld_2606 hx hS hε hκ hxn hnx prop_fld_1712 prop_fld_1586 log_le_fld_16 hN1 hN2 prop_fld_854
  have h_step_hyp_8892 : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = (κ : ℝ) * (n + 1) := by
    simp [Fintype.card_prod, Fintype.card_fin]
  have hM : ((Fintype.card (CoreArithmeticStruct66 κ N n) : ℕ) : ℝ) = (κ : ℝ) * N * (n + 1) := by
    simp [CoreArithmeticStruct66, Fintype.card_prod, Fintype.card_fin]
  rw [h_step_hyp_8892] at I
  rw [hM]
  have hδ : 0 ≤ Θ ^ (-(max A 0)) := Real.rpow_nonneg (by linarith [H.core_arithmetic_le_lem_2222]) _
  have hδ₁ : 0 ≤ (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9) / Real.sqrt ((κ : ℝ) * (n + 1)) :=
    div_nonneg (add_nonneg (mul_nonneg (mul_nonneg hC.le (by positivity)) (Real.sqrt_nonneg _))
      (mul_nonneg hC.le H.convex_measure_le_lem_1566)) (Real.sqrt_nonneg _)
  have h_le_hyp_668 : (Θ ^ K) ^ 2 ≤ (N : ℝ) := by rw [← pow_mul, mul_comm]; exact hN2
  obtain ⟨I₁, -⟩ := ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3078.card_eq_lem_300 H.core_arithmetic_eq_lem_8526 N hN1 H.combinatorics_graph_iff_lem_524 H.core_arithmetic_le_lem_2672 H.log_le_lem_1554 h_le_hyp_668 H.log_sqrt_le_lem_44 hδ hδ₁ I
  obtain ⟨I₂, -⟩ := ArtinDedekindLSeries.Base.CoreArithmeticNs3078.mono I₁ H.polynomial_rings_le_lem H.core_arithmetic_eventually_lem_2 H.core_arithmetic_le_lem_4212 H.exp_norm_le_of_coeff_deg_lem le_rfl le_rfl
    (H.core_arithmetic_le_lem_4006 A) H.sqrt_le_lem_104 H.core_arithmetic_le_lem_4250 H.core_arithmetic_le_lem_4842
  exact ⟨I₂⟩

end ArtinDedekindLSeries.Base.CoreArithmeticNs2752
