module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.FullCombinatoricsGraphLe
public import Proofs.ConvexMeasure.FullConvexMeasureNe
public import Proofs.ConvexMeasure.ConvexMeasureNs1868ConvexMeasureLe
public import Proofs.ConvexMeasure.FullConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs282ConvexMeasure994
public import Proofs.CombinatoricsGraph.ConvexMeasureNs1508CombinatoricsGraphEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1530LocalMeasurableLt18
public import Proofs.ConvexMeasure.ConvexMeasureNs2214ConvexMeasureMeasurable
public import Proofs.ConvexMeasure.ConvexMeasureNs1958ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs384CoprimePrime
public import Proofs.ConvexMeasure.ConvexMeasureNs746CardZmodLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1230ConvexMeasurePrime
public import Proofs.CoreArithmetic.AnalyticZeroFreeMono
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasure1146

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1602
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Full

set_option maxHeartbeats 800000 in
theorem order (hTS : MatrixLinearNs28.IsLogExistsPred12) (h_step_hyp_10084 : AnalyticZeroFree.IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ,
    ∃ A' c : ℕ,
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r k : ℕ), 1 ≤ r → k ≤ r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
      (sc.ω.ConvexMeasureNs2124 (Θ ^ (-(A' : ℝ))) fun P =>
        IsConvexMeasureLePred118 (Θ ^ (-(A' : ℝ))) (primeZmodDef_14 (w := w) sc.n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f))) P)
          (fun E => primeZmodDef_58 sc.n ϖ (r - k) k g f P (zmodPrimeZmodDef_6 k (r - k) E))) →
      sc.ω.ConvexMeasureNs2124 (Θ ^ (-(A : ℝ))) fun P =>
        IsConvexMeasureLePred118 (Θ ^ (-(A : ℝ))) (primeZmodDef_14 (w := w) sc.n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f))) P)
          (primeZmodDef_58 sc.n ϖ r 0 g f P) := by
  obtain ⟨cS, val_fld_6544⟩ := convex_measure_ne_zero_of_log_exp_lem_2
  obtain ⟨artinGaloisDef_92, hSB⟩ := convex_measure_ne_zero_of_log_exp_lem
  obtain ⟨cH, h_step_hyp_48242⟩ := convex_measure_ne_zero_of_log_exp_lem_6
  refine ⟨cS + artinGaloisDef_92 + cH, fun ce _ A => ?_⟩
  obtain ⟨linearRecurrenceDef_38, K, -, matrix_eq_zero_lem_168⟩ := ConvexMeasureNs1958.convex_measure_exists_of_log_lem h_step_hyp_10084 ce
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = cS + artinGaloisDef_92 + cH + linearRecurrenceDef_38 + 729 * (A + 5) + 1000000 * (K + 2) + 20 * ce + 10000 :=
    ⟨_, rfl⟩
  refine ⟨A + 5, c, ?_⟩
  intro w sc g hR hW hG hT hΛ he Θ r k h1 hk hrn h_le_hyp_2382 h_le_hyp_11280 h_eq_hyp_7168 h_le_hyp_15186 hβ hη ϖ i₀ hK hϖ f hf ht h_step_hyp_3106
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_2972 : (1 : ℝ) ≤ g.β := (one_le_pow₀ val_fld_5822).trans hW.2.2.1
  have h_mem_hyp_3552 : (1 : ℝ) ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_le_hyp_2972 val_fld_5822
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_mem_hyp_3552).trans hG
  have coreArithmeticDef_1512 : ∀ c' : ℕ, c' ≤ c → ArtinGaloisNs1314 c' sc g sc.T := fun c' h => ArtinGaloisNs1314.convex_measure_prop_lem_1146 hW val_fld_5822 h
  have mG : ∀ c' : ℕ, c' ≤ c → (g.β * sc.T) ^ c' ≤ sc.G := fun c' h => (pow_le_pow_right₀ h_mem_hyp_3552 h).trans hG
  have h_mem_hyp_1864 : ∀ c' : ℕ, c' ≤ c → sc.G ^ c' ≤ sc.ω.Λ := fun c' h => (pow_le_pow_right₀ val_fld_2938 h).trans hΛ
  have mΘ : ∀ c' : ℕ, c' ≤ c → Θ ^ c' ≤ sc.T := fun c' h => (pow_le_pow_right₀ h_le_hyp_10286 h).trans h_eq_hyp_7168
  have hRS : ConvexMeasureNs326 cS sc g := ConvexMeasureNs326.mono (by omega) hR
  have h_le_hyp_8554 : ConvexMeasureNs326 artinGaloisDef_92 sc g := ConvexMeasureNs326.mono (by omega) hR
  have h_step_hyp_3308 : ConvexMeasureNs326 cH sc g := ConvexMeasureNs326.mono (by omega) hR
  have artin_galois_eq_lem_782 : r - k + k = r := Nat.sub_add_cancel hk
  have prop_fld_1586 : Θ ≤ sc.T := by simpa using mΘ 1 (by omega)
  obtain ⟨q', q, Q', Q, q₀, _, _, _, _, _, h_le_hyp_3422, h_card_le_hyp_322, h_step_hyp_59772, hQq, hQQ', hq₀, core_arithmetic_prop_lem_3842, lq, h_step_hyp_40578, h_log_hyp_48, h_step_hyp_14526, ⟨J⟩, ⟨J₁⟩,
      ⟨MatrixLinearNs476⟩, ⟨J'⟩⟩ := matrix_eq_zero_lem_168 w sc g hR.1.2 (coreArithmeticDef_1512 linearRecurrenceDef_38 (by omega)) (mG linearRecurrenceDef_38 (by omega)) hT he Θ r k h1 hk hrn h_le_hyp_2382 h_le_hyp_11280
    (mΘ linearRecurrenceDef_38 (by omega)) h_le_hyp_15186 hβ f hf
  have h_le_hyp_9086 : (K : ℝ) ≤ Θ ^ K := by
    calc (K : ℝ) ≤ 2 ^ K := by exact_mod_cast Nat.lt_two_pow_self.le
      _ ≤ Θ ^ K := pow_le_pow_left₀ (by norm_num) (by linarith) K
  have hK0 : (0 : ℝ) ≤ K * Θ := mul_nonneg (Nat.cast_nonneg K) h_le_hyp_6660.le
  obtain ⟨Z, h_step_hyp_32496⟩ : ∃ Z : ℝ, Z = Θ ^ (K + 2) := ⟨_, rfl⟩
  have h_le_hyp_11318 : 2 * K * Θ ≤ Z := by
    have h2 : (2 : ℝ) * K ≤ Θ * Θ ^ K := mul_le_mul (by linarith) h_le_hyp_9086 (Nat.cast_nonneg K) h_le_hyp_6660.le
    calc 2 * K * Θ ≤ Θ * Θ ^ K * Θ := mul_le_mul_of_nonneg_right h2 h_le_hyp_6660.le
      _ = Z := by rw [h_step_hyp_32496]; ring
  have h_le_hyp_4152 : Θ ^ 2 ≤ Z := h_step_hyp_32496 ▸ pow_le_pow_right₀ h_le_hyp_10286 (by omega)
  have h_le_hyp_2356 : 100 * Θ ≤ Θ ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h_le_hyp_11280 h_le_hyp_6660.le
  have h_le_hyp_9648 : 100 ≤ Z := by linarith
  have h_lt_hyp_1888 : Z ^ 1000000 ≤ sc.T := by rw [h_step_hyp_32496, ← pow_mul]; exact mΘ _ (by omega)
  have h_eq_hyp_2662 : Z ≤ sc.T ^ (1 / 1000 : ℝ) :=
    ContainsSpecialLinear.combinatorics_graph_le_lem_2124 (N := 1000) (by norm_num) (by linarith) val_fld_5822
      (by rw [h_step_hyp_32496, ← pow_mul]; exact mΘ _ (by omega)) (by norm_num)
  have h_zmod_ne_zero_hyp_6 : ∀ x : ℝ, x ≤ K * Θ → x ≤ Z := fun x hx => by linarith
  have h_log_hyp_70 : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_hyp_64 : Real.log Q + Real.log Q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_log_le_hyp_624 : Real.log q₀ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_lin_indep_hyp_70 : (r : ℝ) ≤ Z := by linarith
  have h_step_hyp_51420 : (r : ℝ) + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hσ : (Fintype.card (Unit × Fin (r + 1)) : ℝ) = r + 1 := by simp
  have hnm : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by rw [hσ]; linarith
  have h_step_hyp_32206 : (Fintype.card (Unit × Fin (r + 1)) : ℝ) ≤ Z := by rw [hσ]; linarith
  have hc' : ((10 * r : ℝ≥0) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by push_cast; linarith
  have h_log_le_hyp_738 : sc.n * Real.log sc.Y ≤ Z := by linarith
  have h_step_hyp_60168 : sc.G ^ (10000 + 20 * ce) ≤ sc.ω.Λ := h_mem_hyp_1864 _ (by omega)
  have h_le_hyp_11456 : sc.G ^ 100 ≤ sc.ω.Λ := h_mem_hyp_1864 _ (by omega)
  obtain ⟨h_le_hyp_1090, h_le_hyp_7598, R, hR1, h_le_hyp_668⟩ := ConvexMeasureNs1230.convex_measure_le_of_log_exp_lem hW (by omega) hG hK hϖ
  have h_poly_hyp_56 := ConvexMeasureNs1230.convex_measure_lt_lem_84 hW (by omega) (h_le_hyp_2382.trans prop_fld_1586)
  let polynomial_rings_eq_lem_4506 : ∀ P : Nat.Primes, (towerBound → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F :=
    fun P E => if r < (P : ℕ) then primeZmodDef_58 sc.n ϖ (r - k) k g f P (zmodPrimeZmodDef_6 k (r - k) E) else 0
  have hyS : ∀ P ∈ sc.ω.S, polynomial_rings_eq_lem_4506 P = fun E => primeZmodDef_58 sc.n ϖ (r - k) k g f P (zmodPrimeZmodDef_6 k (r - k) E) := by
    intro P hP
    funext E
    simp only [polynomial_rings_eq_lem_4506, if_pos (h_poly_hyp_56 P hP)]
  have h_step_hyp_22018 : ∀ P, Eqv (polynomial_rings_eq_lem_4506 P) := by
    intro P
    by_cases hP : r < (P : ℕ)
    · have hy : polynomial_rings_eq_lem_4506 P = fun E => primeZmodDef_58 sc.n ϖ (r - k) k g f P (zmodPrimeZmodDef_6 k (r - k) E) := by
        funext E
        simp only [polynomial_rings_eq_lem_4506, if_pos hP]
      rw [hy]
      exact ConvexMeasureNs384.zmod_eq_of_prime_lem_12 sc.n ϖ artin_galois_eq_lem_782 g hf P hP
    · have hy : polynomial_rings_eq_lem_4506 P = fun _ => 0 := by
        funext E
        simp only [polynomial_rings_eq_lem_4506, if_neg hP]
      rw [hy]
      intro γ E _
      exact convex_measure_eq_zero_lem_972 γ
  have hτ1 : sc.τ ≤ 1 := by
    have he1 : sc.e / sc.T ≤ 1 := by
      rw [div_le_one val_fld_2864]
      have := sc.tot_deg_le_lem_36
      have : 1 / sc.T ≤ 1 := by rw [div_le_one val_fld_2864]; exact val_fld_5822
      linarith
    exact sc.prop_fld_2020.trans (pow_le_one₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) he1)
  have h_le_hyp_8702 := sc.core_arithmetic_lt_lem_244
  have h_le_hyp_14434 : (q' : ℝ) ≤ Q' := le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ val_fld_5822)) h_step_hyp_59772
  have h_le_hyp_13382 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * Q' := h_le_hyp_3422.trans (mul_le_mul_of_nonneg_left h_le_hyp_14434 h_le_hyp_8702.le)
  have h_le_hyp_6194 : 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q₀ := by
    have h_step_hyp_55370 : (Q' : ℝ) ≤ Q' * sc.T := le_mul_of_one_le_right (by positivity) val_fld_5822
    have h_mem_hyp_4282 : sc.τ * Q' ≤ Q' := mul_le_of_le_one_left (by positivity) hτ1
    linarith
  have h_step_hyp_60502 : 0 < sc.τ / sc.T := div_pos h_le_hyp_8702 val_fld_2864
  have h_mem_hyp_4058 : sc.τ / sc.T ≤ sc.τ := div_le_self h_le_hyp_8702.le val_fld_5822
  have log_height_le_lem_26 : ∀ x y : ℝ, x * sc.T ≤ sc.τ * y → x ≤ sc.τ / sc.T * y := fun x y h => by
    rw [div_mul_eq_mul_div, le_div_iff₀ val_fld_2864]
    exact h
  have h_step_hyp_4904 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  obtain ⟨h_step_hyp_15084, h_step_hyp_26964⟩ := CoreArithmeticNs32.ConvexMeasureNs1508.combinatorics_graph_prop_of_log_card_lem (Φ := Unit) (r := r) hT q₀ (10 * r) hc'
    (ConvexMeasureNs2214.convex_measure_prop_lem_1556 k g hf) (ConvexMeasureNs2214.convex_measure_le_lem_1416 h1 hk g f) J' hnm h_le_hyp_6194
    (fun _ => h_log_le_hyp_624)
  have h_step_hyp_55662 : IsLinearRecurrenceExistsPred2 sc (sc.τ / sc.T) (ConvexMeasureNs1988.smul (10 * r : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988))
      (primeZmodDef_14 (w := w) sc.n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f)))) (20 * ConvexMeasureNs1482.tendstoDef sc 6) :=
    ConvexMeasureNs1230.convex_measure_prop_of_prime_zmod_lem_58 (ConvexMeasureNs1230.convex_measure_prop_of_prime_zmod_lem_56 h_step_hyp_15084 fun P E hE =>
      ConvexMeasureNs2214.convex_measure_prop_of_prime_zmod_lem_2 h1 hk g hf P hE) (by linarith)
  have sY := val_fld_6544 w sc g hRS (mG cS (by omega)) hT (h_mem_hyp_1864 cS (by omega)) Θ r (r - k) k h1 artin_galois_eq_lem_782 hrn h_le_hyp_2382 h_le_hyp_11280
    (mΘ cS (by omega)) h_le_hyp_15186 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 h_le_hyp_668 Q Q' hQQ' h_log_hyp_64 h_le_hyp_13382 J₁ MatrixLinearNs476
  have h_eq_hyp_224 := ConvexMeasureNs1230.convex_measure_prop_of_prime_zmod_lem_26 sY hyS
  have zmodZmodDef_122 := h_step_hyp_48242 w sc g h_step_hyp_3308 (mG cH (by omega)) hT (h_mem_hyp_1864 cH (by omega)) Θ r r 0 h1 (by omega) hrn h_le_hyp_2382 h_le_hyp_11280
    (mΘ cH (by omega)) h_le_hyp_15186 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 h_le_hyp_668 q q' h_card_le_hyp_322 h_log_hyp_70 h_le_hyp_3422 J
  obtain ⟨h_le_hyp_14604, h_step_hyp_33364, h_step_hyp_8966⟩ := ConvexMeasureNs1230.convex_measure_le_lem_2440 hT
  have h_le_hyp_2968 := PolynomialRingsNs52.witt_subspace_prop_lem_1006 h_step_hyp_26964 (pow_le_pow_right₀ val_fld_2938 (by norm_num : 4 ≤ 5))
    (pow_le_pow_right₀ val_fld_2938 (by norm_num : 30 ≤ 31)) h_step_hyp_8966
  have cardDef_120 := (convex_measure_prop_of_log_lem_86 hT hf h_step_hyp_51420 J₁ MatrixLinearNs476 (by linarith [hQQ']) h_log_hyp_64 h_le_hyp_13382 h_le_hyp_11456 h_le_hyp_1090 h_le_hyp_7598 hR1 h_le_hyp_668).1
  have polynomialRingsDef_772 := (convex_measure_prop_of_log_lem_90 hT (m := r) (k := 0) (by rw [Nat.cast_zero, add_zero]; exact h_step_hyp_51420)
    (ConvexMeasureNs2214.convex_measure_le_lem_1302 g hf) (ConvexMeasureNs2214.prime_ne_zero_lem_22 g f) J (by linarith [h_card_le_hyp_322]) h_log_hyp_70
    h_le_hyp_3422 h_le_hyp_11456 h_le_hyp_1090 h_le_hyp_7598 hR1 h_le_hyp_668).1
  have h_step_hyp_61088 : ConvexMeasureNs1482.tendstoDef sc 6 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := ConvexMeasureNs1230.convex_measure_le_lem_2120 h_le_hyp_10286 (mΘ _ (by omega))
  obtain ⟨hvu, hu1⟩ := ConvexMeasureNs1230.convex_measure_le_lem_1888 h_le_hyp_11280 A
  have abs_sum_le_lem_246 : 0 ≤ Θ ^ (-((A + 5 : ℕ) : ℝ)) := by positivity
  have hD : sc.ω.ConvexMeasureNs2124 (1 / 4) fun P => IsConvexMeasureLePred118 (Θ ^ (-((A + 5 : ℕ) : ℝ)))
      (primeZmodDef_14 (w := w) sc.n (IsSaturated.core_arithmetic_eq_lem_18000 r k (IsSaturated.CoreArithmeticNs1482 r (r - k) k (absSumZmodDef g f))) P) (polynomial_rings_eq_lem_4506 P) :=
    ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω h_step_hyp_3106 (by linarith) fun P hP h => by
      rw [hyS P hP]
      exact h
  have hUp := ContainsSpecialLinear.up (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => Q') hT he h_step_hyp_60168 h_le_hyp_9648 h_lt_hyp_1888 h_log_le_hyp_738
    h_step_hyp_60502 h_mem_hyp_4058 h_step_hyp_32206 (fun _ => log_height_le_lem_26 _ _ (by linarith)) (fun _ => h_zmod_ne_zero_hyp_6 _ h_step_hyp_40578) (fun _ => log_height_le_lem_26 _ _ hq₀)
    (fun _ => h_zmod_ne_zero_hyp_6 _ h_step_hyp_14526) (by linarith) h_le_hyp_14604 h_le_hyp_2968 cardDef_120
    (fun P => ConvexMeasureNs2214.convex_measure_prop_of_prime_lem_16 g hf P) h_step_hyp_22018 h_step_hyp_55662 h_eq_hyp_224 hD
  have hSub := hSB w sc g h_le_hyp_8554 (mG artinGaloisDef_92 (by omega)) hT (h_mem_hyp_1864 artinGaloisDef_92 (by omega)) Θ r (r - k) k h1 artin_galois_eq_lem_782 hrn h_le_hyp_2382 h_le_hyp_11280
    (mΘ artinGaloisDef_92 (by omega)) h_le_hyp_15186 hβ hη ϖ i₀ hK hϖ f hf ht R hR1 h_le_hyp_668 Q Q' q q' h_step_hyp_59772 hQq hQQ' h_card_le_hyp_322 h_log_hyp_64 h_log_hyp_70 h_le_hyp_3422
    J₁ MatrixLinearNs476 J
  have h_card_hyp_78 := ConvexMeasureNs746.convex_measure_prop_of_log_card_lem_34 hT hnm h_step_hyp_59772 h_log_le_hyp_624 J' (10 * r) hUp hSub
  have hsq : √((Fintype.card (Unit × Fin (r + 1)) : ℝ)) ≤ Z := by
    rw [hσ]
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have hle : (r : ℝ) + 1 ≤ ((r : ℝ) + 1) ^ 2 := by
      have matrix_linear_le_lem_662 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith
      calc (r : ℝ) + 1 = ((r : ℝ) + 1) * 1 := (mul_one _).symm
        _ ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1) := mul_le_mul_of_nonneg_left matrix_linear_le_lem_662 (by linarith)
        _ = ((r : ℝ) + 1) ^ 2 := (sq _).symm
    have hs : √((r : ℝ) + 1) ≤ (r : ℝ) + 1 := (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (by linarith))
    linarith
  have hchain := ConvexMeasureNs1230.convex_measure_le_lem_3448 hT h_eq_hyp_2662 h_lin_indep_hyp_70 (Real.sqrt_nonneg _) hsq
  have h_le_hyp_13494 := PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h_card_hyp_78 (show _ ≤ 2 * Θ ^ (-((A + 5 : ℕ) : ℝ)) + 300 * ConvexMeasureNs1482.tendstoDef sc 6 by linarith)
  have h_exists_hyp_264 := ContainsSpecialLinear.ideal_prime_eq_zero_lem (σ := Unit × Fin (r + 1)) (Q := fun _ => q₀) (q := fun _ => q') hT he h_step_hyp_60168 h_le_hyp_9648 h_lt_hyp_1888
    h_log_le_hyp_738 h_step_hyp_60502 h_mem_hyp_4058 h_step_hyp_32206 (fun _ => log_height_le_lem_26 _ _ (by linarith)) (fun _ => h_zmod_ne_zero_hyp_6 _ core_arithmetic_prop_lem_3842)
    (fun _ => log_height_le_lem_26 _ _ ((mul_le_mul_of_nonneg_right h_le_hyp_14434 val_fld_2864.le).trans hq₀)) (fun _ => h_zmod_ne_zero_hyp_6 _ h_step_hyp_14526) h_le_hyp_13494 h_le_hyp_14604 h_le_hyp_2968 polynomialRingsDef_772
    (fun P => ConvexMeasureNs2214.convex_measure_prop_of_prime_lem_16 g hf P) (fun P => ConvexMeasureNs1530.convex_measure_prop_of_prime_lem_22 sc.n ϖ r 0 g hf P) h_step_hyp_55662 zmodZmodDef_122
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω h_exists_hyp_264 (by linarith) fun P _ hP => ?_
  intro E E' hE
  exact (hP E E' hE).trans (by linarith)

end ArtinDedekindLSeries.Full.ConvexMeasureNs1602
