module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.FullLogLe1476
public import Proofs.ConvexMeasure.FullConvexMeasureNePart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146
public import Proofs.ConvexMeasure.ConvexMeasureNs1150ConvexMeasure396
public import Proofs.ConvexMeasure.ConvexMeasureNs2016ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs2016DisjointLe14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1326
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

private theorem convex_measure_le_lem_2120 {sc : CoreArithmeticNs3364} {Θ : ℝ} {c : ℕ} (A : ℕ) (hΘ : 1 ≤ Θ) (hc : 729 * (2 * A + 6) ≤ c)
    (h_eq_hyp_7168 : Θ ^ c ≤ sc.T) : ConvexMeasureNs1482.tendstoDef sc 6 ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) := by
  have val_fld_2864 : 0 < sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h1 : Θ ^ (729 * (2 * A + 6)) ≤ sc.T := (pow_le_pow_right₀ hΘ hc).trans h_eq_hyp_7168
  have h2 : Θ ^ ((2 * A + 6 : ℕ) : ℝ) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
    have e : Θ ^ ((2 * A + 6 : ℕ) : ℝ) = (Θ ^ (729 * (2 * A + 6))) ^ ((1 / 3 : ℝ) ^ 6) := by
      rw [← Real.rpow_natCast Θ (729 * (2 * A + 6)), ← Real.rpow_mul h_le_hyp_6660.le]
      congr 1
      push_cast
      ring
    rw [e]
    exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
  unfold ConvexMeasureNs1482.tendstoDef
  rw [Real.rpow_neg val_fld_2864.le, Real.rpow_neg h_le_hyp_6660.le]
  exact inv_anti₀ (by positivity) h2

private theorem convex_measure_le_lem_3940 {Θ G δ : ℝ} (A : ℕ) (hΘ : 100 ≤ Θ) (hG : G ≤ 72 * Θ ^ 4) (prop_fld_1244 : 0 ≤ δ)
    (hδ : δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ))) : √(4 * δ * √G) ≤ Θ ^ (-(A : ℝ)) := by
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have hsG : √G ≤ 9 * Θ ^ 2 := by
    calc √G ≤ √((9 * Θ ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [pow_nonneg h_le_hyp_6660.le 4])
      _ = 9 * Θ ^ 2 := Real.sqrt_sq (by positivity)
  have hu : Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) = (Θ ^ (-(A : ℝ))) ^ 2 * (Θ ^ 6)⁻¹ := by
    rw [← Real.rpow_natCast (Θ ^ (-(A : ℝ))) 2, ← Real.rpow_mul h_le_hyp_6660.le, ← Real.rpow_natCast Θ 6,
      ← Real.rpow_neg h_le_hyp_6660.le, ← Real.rpow_add h_le_hyp_6660]
    congr 1
    push_cast
    ring
  set u := Θ ^ (-(A : ℝ)) with h_step_hyp_42056
  have hu0 : 0 < u := Real.rpow_pos_of_pos h_le_hyp_6660 _
  have prop_fld_1140 : δ ≤ u ^ 2 * (Θ ^ 6)⁻¹ := by rw [← hu]; exact hδ
  have key : 4 * δ * √G ≤ u ^ 2 := by
    have h1 : 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) :=
      mul_le_mul (by linarith) hsG (Real.sqrt_nonneg _) (by positivity)
    have h_le_hyp_2356 : 10000 ≤ Θ ^ 2 := by nlinarith
    have h_le_hyp_7448 : 36 ≤ Θ ^ 4 := by nlinarith
    have h2 : 36 * Θ ^ 2 ≤ Θ ^ 6 := by
      calc 36 * Θ ^ 2 ≤ Θ ^ 4 * Θ ^ 2 := mul_le_mul_of_nonneg_right h_le_hyp_7448 (by positivity)
        _ = Θ ^ 6 := by ring
    have h3 : 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := by
      field_simp
      ring
    have h4 : (36 * Θ ^ 2) / Θ ^ 6 ≤ 1 := (div_le_one (by positivity)).2 h2
    calc 4 * δ * √G ≤ 4 * (u ^ 2 * (Θ ^ 6)⁻¹) * (9 * Θ ^ 2) := h1
      _ = u ^ 2 * ((36 * Θ ^ 2) / Θ ^ 6) := h3
      _ ≤ u ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = u ^ 2 := mul_one _
  calc √(4 * δ * √G) ≤ √(u ^ 2) := Real.sqrt_le_sqrt key
    _ = u := Real.sqrt_sq hu0.le

theorem log_le_lem_1048 (hTS : MatrixLinearNs28.IsLogExistsPred12) (h_step_hyp_10084 : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ C c : ℕ,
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
          (fun E => primeZmodDef_58 sc.n ϖ (r - k) k g f P (zmodPrimeZmodDef_6 k (r - k) E)) := by
  obtain ⟨c₁, h₁⟩ := log_le_lem_1476 hTS h_step_hyp_10084
  obtain ⟨c₂, h₂⟩ := convex_measure_ne_zero_of_log_exp_lem_4
  refine ⟨max c₁ c₂, fun ce hce A => ?_⟩
  obtain ⟨C, c₃, h₃⟩ := h₁ ce ((le_max_left _ _).trans hce) (2 * A + 6)
  refine ⟨C, max (max c₃ c₂) (max 2 (729 * (2 * A + 6))), ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn h_le_hyp_2382 h_le_hyp_11280 h_eq_hyp_7168 h_le_hyp_15186 hβ hη ϖ i₀ hC hK hϖ f hf ht
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans hW.2.2.1
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_mem_hyp_3552).trans hG
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have hc₃ : c₃ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hc₂ : c₂ ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_right _ _) (le_max_left _ _)
  have norm_le_lem_26 : 2 ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_hyp_61688 : 729 * (2 * A + 6) ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have mG : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → (g.β * sc.T) ^ c' ≤ sc.G :=
    fun c' h => (pow_le_pow_right₀ h_mem_hyp_3552 h).trans hG
  have h_mem_hyp_1864 : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → sc.G ^ c' ≤ sc.ω.Λ :=
    fun c' h => (pow_le_pow_right₀ val_fld_2938 h).trans hΛ
  have mΘ : ∀ c', c' ≤ max (max c₃ c₂) (max 2 (729 * (2 * A + 6))) → Θ ^ c' ≤ sc.T :=
    fun c' h => (pow_le_pow_right₀ h_le_hyp_10286 h).trans h_eq_hyp_7168
  have submodule_iff_lem_122 : ∀ c', c' ≤ max c₁ c₂ → ConvexMeasureNs326 c' sc g := fun c' h =>
    ⟨⟨le_trans hR.1.1 (inv_anti₀ (by positivity) (pow_le_pow_right₀ val_fld_5822 h)), hR.1.2⟩, ArtinGaloisNs1314.convex_measure_prop_lem_1146 hR.2 val_fld_5822 h⟩
  have prop_fld_1586 : Θ ≤ sc.T := le_trans (le_self_pow₀ h_le_hyp_10286 (by omega)) h_eq_hyp_7168
  obtain ⟨h_le_hyp_1174, h_ne_zero_hyp_1776, hP⟩ := ConvexMeasureNs2016.convex_measure_le_of_log_exp_lem_4 w.matrix_linear_mem_lem_64 norm_le_lem_26 hW h_le_hyp_2382 prop_fld_1586 h_le_hyp_15186 hK hϖ hf ht
  generalize hm : r - k = m
  have artin_galois_eq_lem_782 : m + k = r := by omega
  obtain ⟨δ, kl, prop_fld_1244, h_mvpoly_poly_ne_zero_hyp_20, h_step_hyp_55342⟩ : ∃ δ : ℝ, ∃ kl : ℕ, 0 ≤ δ ∧ δ ≤ Θ ^ (-((2 * A + 6 : ℕ) : ℝ)) ∧
      sc.ω.ConvexMeasureNs2124 δ fun P => IsConvexMeasureLePred118 δ (primeZmodDef_58 sc.n ϖ m k g f P)
        (primeZmodDef_16 (w := w) r m k sc.n g i₀ kl ⌈Real.log 2 / g.η⌉₊ P) := by
    rcases Nat.eq_zero_or_pos m with h0 | hpos
    · subst h0
      obtain rfl : k = r := by omega
      exact ⟨ConvexMeasureNs1482.tendstoDef sc 6, 0, Real.rpow_nonneg val_fld_2864.le _, convex_measure_le_lem_2120 A h_le_hyp_10286 h_step_hyp_61688 h_eq_hyp_7168,
        h₂ w sc g (submodule_iff_lem_122 c₂ (le_max_right _ _)) (mG c₂ hc₂) hT (h_mem_hyp_1864 c₂ hc₂) Θ _ h1 hrn h_le_hyp_2382 h_le_hyp_11280 (mΘ c₂ hc₂) h_le_hyp_15186 hβ hη
          ϖ i₀ hK hϖ f hf ht i₀ 0 ⌈Real.log 2 / g.η⌉₊⟩
    · exact ⟨Θ ^ (-((2 * A + 6 : ℕ) : ℝ)), ⌈C * Real.log Θ / g.η⌉₊, Real.rpow_nonneg (by linarith) _, le_rfl,
        h₃ w sc g (submodule_iff_lem_122 c₁ (le_max_left _ _)) (ArtinGaloisNs1314.convex_measure_prop_lem_1146 hW val_fld_5822 hc₃) (mG c₃ hc₃) hT (h_mem_hyp_1864 c₃ hc₃) he Θ r m k hpos
          artin_galois_eq_lem_782 hrn h_le_hyp_2382 h_le_hyp_11280 (mΘ c₃ hc₃) h_le_hyp_15186 hβ hη ϖ i₀ hC hK hϖ f hf ht⟩
  have h_step_hyp_37560 : ∀ P ∈ sc.ω.S, primeSumPrimeDef (P : ℕ) sc.n (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)) (IsSaturated.CoreArithmeticNs1482 r m k (absSumZmodDef g f)) ≤
      72 * Θ ^ 4 := by
    intro P h_step_hyp_36616
    obtain ⟨-, hB, -⟩ := hP P h_step_hyp_36616
    refine (ConvexMeasureNs2016.convex_measure_le_of_prime_lem_14 hB artin_galois_eq_lem_782).trans ?_
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
    have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
    have e1 : ((r : ℝ) + 1) * sc.n ≤ (2 * Θ) * Θ := mul_le_mul (by linarith) h_le_hyp_1174 core_arithmetic_le_lem_1142 (by linarith)
    have e2 : (6 * (r : ℝ)) ^ 2 ≤ (6 * Θ) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    calc ((r : ℝ) + 1) * sc.n * (6 * r) ^ 2 ≤ (2 * Θ) * Θ * (6 * Θ) ^ 2 :=
          mul_le_mul e1 e2 (by positivity) (by positivity)
      _ = 72 * Θ ^ 4 := by ring
  unfold ConvexMeasureNs10.ConvexMeasureNs2124 at h_step_hyp_55342 ⊢
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun P _ _ => sc.ω.nonneg P)
    (h_step_hyp_55342.trans (h_mvpoly_poly_ne_zero_hyp_20.trans (Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by push_cast; linarith))))
  intro P h_step_hyp_1450
  simp only [Finset.mem_filter] at h_step_hyp_1450 ⊢
  refine ⟨h_step_hyp_1450.1, fun hQ => h_step_hyp_1450.2 ?_⟩
  obtain ⟨h_poly_hyp_56, hB, h_step_hyp_34514⟩ := hP P h_step_hyp_1450.1
  have hA := ConvexMeasureNs2016.convex_measure_prop_of_prime_lem_28 (w := w) artin_galois_eq_lem_782 hrn (sc.ω.prop_fld_2172 P h_step_hyp_1450.1) h_poly_hyp_56 sc.core_arithmetic_le_lem_838 h_ne_zero_hyp_1776 hB h_step_hyp_34514 prop_fld_1244 hQ
  exact fun E E' hu => (hA E E' hu).trans (convex_measure_le_lem_3940 A h_le_hyp_11280 (h_step_hyp_37560 P h_step_hyp_1450.1) prop_fld_1244 h_mvpoly_poly_ne_zero_hyp_20)

end ArtinDedekindLSeries.Full.ConvexMeasureNs1326
