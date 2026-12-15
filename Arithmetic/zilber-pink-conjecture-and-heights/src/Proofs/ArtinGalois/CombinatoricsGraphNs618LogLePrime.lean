module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618Sum86
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2216
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois2172
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CombinatoricsGraphLe

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L)

private theorem log_le_of_prime_lem_22 {sc : CoreArithmeticNs3364} {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ injSumDef_2, a i = 0)
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) {P : Nat.Primes} (h_step_hyp_36616 : P ∈ sc.ω.S) (γ : ν)
    (τ' : L ≃ₐ[ℚ] L) : sumIntegralDef sc.n (a (γ, τ')) (a (γ, τ')) ≤ sc.n * Real.log sc.Y := by
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prop_fld_2172 P h_step_hyp_36616
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [(sc.computable_exists_lem_38 P h_step_hyp_36616).2]
  by_cases h : (γ, τ') ∈ injSumDef_2
  · have Ji := J ⟨(γ, τ'), h⟩
    have hs : ∀ m μ, a (γ, τ') m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
      ⟨(Ji.supp m μ h').1, by linarith [(Ji.supp m μ h').2, (sc.computable_exists_lem_38 P h_step_hyp_36616).1, (sc.computable_exists_lem_38 P h_step_hyp_36616).2]⟩
    exact log_le_of_measurable_lem_4 Ji.convex_measure_eq_lem_2594.1 Ji.le_one h_le_hyp_11368 hs
  · rw [ha0 _ h]
    have : sumIntegralDef sc.n (0 : ℕ → ℝ → ℝ≥0) 0 = 0 := by simp [sumIntegralDef]
    rw [this]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_le_hyp_11368)

theorem abs_prop_of_card_lem {sc : CoreArithmeticNs3364} {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ injSumDef_2, a i = 0)
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) (hc : w.artinGaloisDef_1328 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 X) :
    |norm_integral_eq_of_measurable_lem (w.artinGaloisDef_1486 injSumDef_2 J γ X) ^ 2 - CombinatoricsGraphNs232.IsSumEqPred42 sc a γ| ≤ o := by
  classical
  obtain ⟨P, h_step_hyp_36616, s, hs, E, hE, hd⟩ := ArtinGaloisNs2398.zmod_prop_lem_6 w injSumDef_2 ha0 J hc γ hX
  have h7 := sc.ω.prop_fld_2172 P h_step_hyp_36616
  have hlo : sc.lo ≤ (P : ℝ) := (sc.computable_exists_lem_38 P h_step_hyp_36616).1
  have matrix_eq_zero_lem_168 : ∀ τ' ∈ s, (γ, τ') ∈ injSumDef_2 := fun τ' h => (hs τ').1 h
  have hcone := ArtinGaloisNs2398.sum_mem_of_prime_zmod_lem w P h7 s (a := fun τ' => a (γ, τ'))
    (fun τ' h => (J ⟨(γ, τ'), matrix_eq_zero_lem_168 τ' h⟩).convex_measure_eq_lem_2594) hE
  have sumDef_588 : CombinatoricsGraphNs232.IsSumEqPred42 sc a γ = ∑ τ' ∈ s, sumIntegralDef sc.n (a (γ, τ')) (a (γ, τ')) := by
    unfold CombinatoricsGraphNs232.IsSumEqPred42
    refine (Finset.sum_subset (Finset.subset_univ s) fun τ' _ h => ?_).symm
    rw [ha0 _ fun h' => h ((hs τ').2 h')]
    simp [sumIntegralDef]
  have norm_le_lem_26 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s fun τ' => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) (E τ')) ^ 2 = CombinatoricsGraphNs232.IsSumEqPred42 sc a γ := by
    rw [hcone, sumDef_588]
    refine Finset.sum_congr rfl fun τ' h => ?_
    have Ji := J ⟨(γ, τ'), matrix_eq_zero_lem_168 τ' h⟩
    exact artin_galois_eq_of_prime_lem_82 w.matrix_linear_mem_lem_64 hlo Ji.supp Ji.supp
  set c := norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s fun τ' => w.combinatoricsGraphDef_32.cone_2 P sc.n (a (γ, τ')) (E τ')) with h_step_hyp_53444
  set x := norm_integral_eq_of_measurable_lem (w.artinGaloisDef_1486 injSumDef_2 J γ X)
  set D : ℝ := (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) with hD
  have hD1 : 1 ≤ D := by
    rw [hD]; exact_mod_cast Fintype.card_pos
  have hT := sc.artin_galois_le_lem_1846
  have he := sc.polynomial_rings_lt_lem_40
  have h_ideal_eq_hyp_18 : sc.e * sc.T ≤ 1 := by
    have := mul_le_mul_of_nonneg_right sc.tot_deg_le_lem_36 (by linarith : (0 : ℝ) ≤ sc.T)
    rwa [div_mul_cancel₀ 1 (by linarith : sc.T ≠ 0)] at this
  have h_eq_hyp_538 : CombinatoricsGraphNs232.IsSumEqPred42 sc a γ ≤ D * sc.T := by
    unfold CombinatoricsGraphNs232.IsSumEqPred42
    calc ∑ τ', sumIntegralDef sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ h_step_hyp_16500 : L ≃ₐ[ℚ] L, sc.T :=
          Finset.sum_le_sum fun τ' _ => (log_le_of_prime_lem_22 w injSumDef_2 ha0 J h_step_hyp_36616 γ τ').trans sc.log_le_fld_60
      _ = D * sc.T := by simp [hD]
  have hc0 : 0 ≤ c := convex_measure_eq_zero_lem_728 _
  have h_le_hyp_6632 : c ≤ D * sc.T := by
    have h1 : 1 ≤ D * sc.T := by nlinarith
    nlinarith [norm_le_lem_26, h_eq_hyp_538]
  have hx0 : 0 ≤ x := convex_measure_eq_zero_lem_728 _
  set δ := 100 * D * sc.e * sc.T with hδ
  have prop_fld_1244 : 0 ≤ δ := by positivity
  have hδ1 : δ ≤ 100 * D := by
    rw [hδ, mul_assoc (100 * D)]; nlinarith
  have hxc : x ≤ c + δ := by linarith [(abs_le.1 hd).2]
  have hsq : |x ^ 2 - c ^ 2| ≤ δ * (2 * c + δ) := by
    rw [show x ^ 2 - c ^ 2 = (x - c) * (x + c) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ x + c)]
    exact mul_le_mul hd (by linarith) (by linarith) prop_fld_1244
  rw [← norm_le_lem_26]
  refine hsq.trans ?_
  have hk : 0 ≤ D ^ 2 * sc.e * sc.T := by positivity
  calc δ * (2 * c + δ) ≤ δ * (2 * (D * sc.T) + 100 * D) := by gcongr
    _ = 200 * (D ^ 2 * sc.e * sc.T ^ 2) + 10000 * (D ^ 2 * sc.e * sc.T) := by rw [hδ]; ring
    _ ≤ 1000 * D ^ 2 * sc.e * sc.T ^ 2 := by nlinarith [mul_le_mul_of_nonneg_left hT hk]
    _ ≤ o := ho

theorem artin_galois_le_of_card_lem_6 {sc : CoreArithmeticNs3364} {ν : Type} {AlgebraicNumbers : ν → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)]
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (injSumDef_2 : Finset (ν × (L ≃ₐ[ℚ] L))) (ha0 : ∀ i ∉ injSumDef_2, a i = 0)
    (J : ∀ i : injSumDef_2, w.ConvexMeasureNs1206 sc i.1.2 (AlgebraicNumbers i.1.1) (a i.1)) (hc : w.artinGaloisDef_1328 ≤ sc.T) {o : ℝ}
    (ho : 1000 * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * sc.e * sc.T ^ 2 ≤ o) (γ : ν)
    {X : towerBound → convexMeasureDef_696 w.D (AlgebraicNumbers γ)} (hX : MatrixLinearNs1134 X) (h_le_hyp_1830 : o ≤ 1) :
    norm_integral_eq_of_measurable_lem (w.artinGaloisDef_1486 injSumDef_2 J γ X) ^ 2 ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by
  classical
  obtain ⟨P, h_step_hyp_36616, -⟩ := ArtinGaloisNs2398.zmod_prop_lem_6 w injSumDef_2 ha0 J hc γ hX
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.prop_fld_2172 P h_step_hyp_36616
  have h_le_hyp_11368 : 1 ≤ sc.Y := by linarith [(sc.computable_exists_lem_38 P h_step_hyp_36616).2]
  have hg := abs_prop_of_card_lem w injSumDef_2 ha0 J hc ho γ hX
  have hk : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank, w.finrank_card_le_lem_2]
  have schemes_curves_mem_lem_272 : (1 : ℝ) ≤ Fintype.card w.D := by
    rw [← hk]; exact_mod_cast Fintype.card_pos
  have hnl : 0 ≤ (sc.n : ℝ) * Real.log sc.Y := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h_le_hyp_11368)
  have sumDef_588 : CombinatoricsGraphNs232.IsSumEqPred42 sc a γ ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) := by
    unfold CombinatoricsGraphNs232.IsSumEqPred42
    calc ∑ τ', sumIntegralDef sc.n (a (γ, τ')) (a (γ, τ')) ≤ ∑ h_step_hyp_16500 : L ≃ₐ[ℚ] L, (sc.n * Real.log sc.Y) :=
          Finset.sum_le_sum fun τ' _ => log_le_of_prime_lem_22 w injSumDef_2 ha0 J h_step_hyp_36616 γ τ'
      _ = Fintype.card w.D * (sc.n * Real.log sc.Y) := by simp [← hk]
  have h_le_hyp_916 : (Fintype.card w.D : ℝ) ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 := by nlinarith
  have := (abs_le.1 hg).2
  calc norm_integral_eq_of_measurable_lem (w.artinGaloisDef_1486 injSumDef_2 J γ X) ^ 2 ≤ Fintype.card w.D * (sc.n * Real.log sc.Y) + 1 := by linarith
    _ ≤ 2 * (Fintype.card w.D : ℝ) ^ 2 * (sc.n * Real.log sc.Y) + 1 := by gcongr
    _ = 2 * (Fintype.card w.D : ℝ) ^ 2 * sc.n * Real.log sc.Y + 1 := by ring

end AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs104
