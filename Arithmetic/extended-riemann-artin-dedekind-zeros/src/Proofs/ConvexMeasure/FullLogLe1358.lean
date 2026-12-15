module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.ConvexMeasureNs1326ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1602Order
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem log_le_lem_1358 (hTS : MatrixLinearNs28.IsLogExistsPred12) (h_step_hyp_10084 : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →

      sc.ω.ConvexMeasureNs2124 (Θ ^ (-(A : ℝ))) fun P =>
        IsConvexMeasureLePred118 (Θ ^ (-(A : ℝ))) (primeZmodDef_14 (w := w) sc.n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f))) P)
          (primeZmodDef_58 sc.n ϖ r 0 g f P) := by
  obtain ⟨mvpoly_poly_eq_lem_1628, hP⟩ := ConvexMeasureNs1326.log_le_lem_1048 hTS h_step_hyp_10084
  obtain ⟨h_mem_hyp_3274, hO⟩ := ConvexMeasureNs1602.order hTS h_step_hyp_10084
  refine ⟨max mvpoly_poly_eq_lem_1628 h_mem_hyp_3274, fun ce hce A => ?_⟩
  obtain ⟨A', h_step_hyp_58060, h_eq_hyp_4800⟩ := hO ce ((le_max_right _ _).trans hce) A
  obtain ⟨C, h_eq_hyp_2380, hP'⟩ := hP ce ((le_max_left _ _).trans hce) A'
  refine ⟨C, max h_eq_hyp_2380 h_step_hyp_58060, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn h_le_hyp_2382 h_le_hyp_11280 h_eq_hyp_7168 h_le_hyp_15186 hβ hη ϖ i₀ hC hK hϖ f hf ht
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans hW.2.2.1
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_mem_hyp_3552).trans hG
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have coreArithmeticDef_1512 : ∀ c' : ℕ, c' ≤ max h_eq_hyp_2380 h_step_hyp_58060 → ArtinGaloisNs1314 c' sc g sc.T := fun c' hc => ArtinGaloisNs1314.convex_measure_prop_lem_1146 hW val_fld_5822 hc
  have mG : ∀ c' : ℕ, c' ≤ max h_eq_hyp_2380 h_step_hyp_58060 → (g.β * sc.T) ^ c' ≤ sc.G := fun c' hc =>
    (pow_le_pow_right₀ h_mem_hyp_3552 hc).trans hG
  have h_mem_hyp_1864 : ∀ c' : ℕ, c' ≤ max h_eq_hyp_2380 h_step_hyp_58060 → sc.G ^ c' ≤ sc.ω.Λ := fun c' hc =>
    (pow_le_pow_right₀ val_fld_2938 hc).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ max h_eq_hyp_2380 h_step_hyp_58060 → Θ ^ c' ≤ sc.T := fun c' hc =>
    (pow_le_pow_right₀ h_le_hyp_10286 hc).trans h_eq_hyp_7168
  have h_prod_le_hyp_18 := hP' w sc g (ConvexMeasureNs326.mono (le_max_left _ _) hR) (coreArithmeticDef_1512 _ (le_max_left _ _)) (mG _ (le_max_left _ _)) hT
    (h_mem_hyp_1864 _ (le_max_left _ _)) he Θ r k h1 hk hrn h_le_hyp_2382 h_le_hyp_11280 (mΘ _ (le_max_left _ _)) h_le_hyp_15186 hβ hη ϖ i₀ hC hK hϖ f hf ht
  exact h_eq_hyp_4800 w sc g (ConvexMeasureNs326.mono (le_max_right _ _) hR) (coreArithmeticDef_1512 _ (le_max_right _ _)) (mG _ (le_max_right _ _)) hT
    (h_mem_hyp_1864 _ (le_max_right _ _)) he Θ r k h1 hk hrn h_le_hyp_2382 h_le_hyp_11280 (mΘ _ (le_max_right _ _)) h_le_hyp_15186 hβ hη ϖ i₀ hK hϖ f hf ht h_prod_le_hyp_18

end ArtinDedekindLSeries.Full
