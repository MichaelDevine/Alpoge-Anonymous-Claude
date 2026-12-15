module
public import Proofs.ConvexMeasure.FullAbsSumZmod
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.MatrixLinearNs28ConvexMeasureLe
public import Proofs.ConvexMeasure.FullConvexMeasure1686
public import Proofs.ConvexMeasure.FullArtinGalois2486
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.CoreArithmetic.CoreArithmeticNs3834CoreArithmeticEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1046CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs1224CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3438CombinatoricsGraphLe
public import Proofs.CoreArithmetic.CoreArithmeticNs2726NormSumLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.Full.ConvexMeasureNs1530
open ArtinDedekindLSeries.Full
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem log_le_lem_316 (hTS : MatrixLinearNs28.IsLogExistsPred12) : ∃ c₀ : ℕ, ∀ ce : ℕ, c₀ ≤ ce → ∀ A : ℕ, ∃ C c : ℕ,
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs326 c₀ sc g →
    ArtinGaloisNs1314 c sc g sc.T → (g.β * sc.T) ^ c ≤ sc.G → ConvexMeasureNs1482.IsTendstoEqPred20 sc → sc.G ^ c ≤ sc.ω.Λ → sc.e = (sc.T ^ ce)⁻¹ →
    ∀ (Θ : ℝ) (r m k : ℕ), 1 ≤ m → m + k = r → r ≤ sc.n → (r : ℝ) ≤ Θ → 100 ≤ Θ → Θ ^ c ≤ sc.T →
      sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ → g.η ≤ 1 / 10 →
    ∀ (ϖ : ℝ≥0) (i₀ : ℕ), ⌈C * Real.log Θ / g.η⌉₊ ≤ i₀ → i₀ + ⌈Real.log 2 / g.η⌉₊ ≤ g.K →
      (ϖ : ℝ) = 2 / 5 * (g.β * Real.exp (i₀ * g.η)) →
    ∀ f : ℕ → ℕ, (∀ i, f i ≤ sc.n) →
      (∀ i, f i ≠ 0 → i < g.K ∧ g.absDef_114 i ⊆ Set.Icc (3 * (ϖ : ℝ)) (4 * ϖ)) →
    ∀ (q q' N₁ R : ℕ) [NeZero q] [NeZero q'] [NeZero N₁],
      Θ ^ ((c : ℝ) * Θ) ≤ N₁ → (N₁ : ℝ) * Θ ^ ((c : ℝ) * Θ) ≤ q' → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q →
      Real.log q ^ c ≤ sc.T → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * q' → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * N₁ →
      (ϖ : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 3 →
    ∀ (J : w.ConvexMeasureNs1206 sc q (IsSumLtPred18 g f))
      (WeightedHomogProdStruct : ∀ α : Unit × Fin (m + 1),
        w.ConvexMeasureNs1206 sc N₁ (MatrixLinearNs28.IsSumLePred86 g (κ := 1) i₀ ⌈C * Real.log Θ / g.η⌉₊ ⌈Real.log 2 / g.η⌉₊ ((0 : Fin 1), α.2))),
      Le IsZmodZmodEqPred20 (zmodDef_10 m k J q' ϖ R)
        (ConvexMeasureNs1988.convexMeasureDef_800 (ConvexMeasureNs1988.coreArithmeticDef_34 fun _ : Unit × Fin (m + 1) => ConvexMeasureNs1988.coreArithmeticDef_2316 ((5 * r - k : ℕ) : ℝ≥0))
          (ConvexMeasureNs1988.smul (5 * m : ℝ≥0) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (WeightedHomogProdStruct α).toArtinGaloisNs814.toConvexMeasureNs1988))) (Θ ^ (-(A : ℝ))) := by
  obtain ⟨c₀, hE⟩ := MatrixLinearNs28.log_le_lem_376 hTS
  refine ⟨c₀, fun ce hce A => ?_⟩
  obtain ⟨C₀, polynomialRingsDef_178, IsSumEqPred54, hE⟩ := hE ce hce
  let C : ℕ := 2 * (A + C₀ + polynomialRingsDef_178 + 10)
  let c : ℕ := 10 ^ 5 * (A + C₀ + C + polynomialRingsDef_178 + IsSumEqPred54 + 10) ^ 2
  refine ⟨C, c, ?_⟩
  intro w sc g h_step_hyp_6722 h_eq_hyp_6304 h_mem_hyp_2032 h_step_hyp_56632 h_le_hyp_8320 he Θ r m k hm h_step_hyp_61626 hrn h_le_hyp_2382 hΘ prop_fld_1586 h_le_hyp_15186 h_mem_hyp_3552 hη ϖ i₀ hi₀ h_le_hyp_5310 hϖ f matrix_eq_lem_224 hf
    q q' N₁ R _ _ _ hN₁ hq' hq h_log_hyp_70 h_le_hyp_3422 h_step_hyp_11424 hR h_eq_hyp_8782 J WeightedHomogProdStruct
  let ε : ℝ := Θ ^ (-(C : ℝ))
  let κ : ℕ := ⌈ε⁻¹ ^ 2⌉₊
  let witt_fld : ℝ := max (Real.log q) (Θ ^ (2 * C + 2 + polynomialRingsDef_178))
  let ρ : Node2 → ℕ := fun v => match v with
    | none => k
    | some _ => 0
  have hρ : ∀ v, ((ρ v : ℕ) : ℝ≥0) = zmodAbsDef k v := by
    intro v; cases v <;> simp [ρ, zmodAbsDef]
  let kl : ℕ := ⌈(C : ℝ) * Real.log Θ / g.η⌉₊
  let val_fld_1420 : ℕ := ⌈Real.log 2 / g.η⌉₊
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_hyp_56632.1
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have hX1 : 1 ≤ A + C₀ + C + polynomialRingsDef_178 + IsSumEqPred54 + 10 := by omega
  have h_subset_hyp_160 : 10 ^ 5 * (A + C₀ + C + polynomialRingsDef_178 + IsSumEqPred54 + 10) ≤ c := by
    show _ ≤ 10 ^ 5 * (A + C₀ + C + polynomialRingsDef_178 + IsSumEqPred54 + 10) ^ 2
    rw [sq]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  have h_sqrt_hyp_52 : c = 10 ^ 5 * (A + C₀ + C + polynomialRingsDef_178 + IsSumEqPred54 + 10) ^ 2 := rfl
  have h_step_hyp_30444 : ∀ a b : ℕ, a ≤ 10 ^ 4 * (A + C₀ + C + polynomialRingsDef_178 + IsSumEqPred54 + 10) → b ≤ A + C₀ + C + polynomialRingsDef_178 + IsSumEqPred54 + 10 → a * b ≤ c := by
    intro a b ha hb
    calc a * b ≤ (10 ^ 4 * (A + C₀ + C + polynomialRingsDef_178 + IsSumEqPred54 + 10)) * (A + C₀ + C + polynomialRingsDef_178 + IsSumEqPred54 + 10) := Nat.mul_le_mul ha hb
      _ ≤ c := by
        rw [h_sqrt_hyp_52, sq, Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by norm_num)
  have h_le_hyp_12570 : (2 * C + 2 + polynomialRingsDef_178) * IsSumEqPred54 ≤ c := h_step_hyp_30444 _ _ (by omega) (by omega)
  have h_le_hyp_340 : (4 * C + 6) * polynomialRingsDef_178 + 2 * C + 2 * IsSumEqPred54 ≤ c := by
    have e1 : (4 * C + 6) * polynomialRingsDef_178 ≤ (6 * C + 2 * IsSumEqPred54 + 6) * polynomialRingsDef_178 := Nat.mul_le_mul_right _ (by omega)
    have e2 : (6 * C + 2 * IsSumEqPred54 + 6) * (polynomialRingsDef_178 + 1) = (6 * C + 2 * IsSumEqPred54 + 6) * polynomialRingsDef_178 + (6 * C + 2 * IsSumEqPred54 + 6) := by ring
    have matrix_linear_eq_lem_9940 := h_step_hyp_30444 (6 * C + 2 * IsSumEqPred54 + 6) (polynomialRingsDef_178 + 1) (by omega) (by omega)
    omega
  have h_closed_hyp_62 : 3 ^ 8 * (A + C₀ + 10) ≤ c := by omega
  have h_closed_hyp_28 : 1000 * (2 * C + 2) ≤ c := by omega
  have h_le_hyp_10374 : IsSumEqPred54 ≤ c := by omega
  have h_le_hyp_498 : 2000 ≤ c := by omega
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have h_eq_hyp_7168 : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
    have h := Real.rpow_le_rpow (pow_nonneg h_le_hyp_6660.le c) prop_fld_1586 (inv_nonneg.mpr hc0.le)
    rwa [Real.pow_rpow_inv_natCast h_le_hyp_6660.le (by omega : c ≠ 0)] at h
  have h_step_hyp_20686 : ∀ a : ℕ, 1000 * a ≤ c → Θ ^ a ≤ sc.T ^ ((1 : ℝ) / 1000) := by
    intro a ha
    have h1 : Θ ^ a ≤ (sc.T ^ ((c : ℝ)⁻¹)) ^ a := pow_le_pow_left₀ h_le_hyp_6660.le h_eq_hyp_7168 a
    rw [← Real.rpow_natCast (sc.T ^ _) a, ← Real.rpow_mul val_fld_2864.le] at h1
    refine h1.trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 ?_)
    rw [inv_mul_le_iff₀ hc0]
    have : ((1000 * a : ℕ) : ℝ) ≤ c := by exact_mod_cast ha
    push_cast at this; linarith
  have h_le_hyp_718 : ∀ a b : ℕ, a ≤ b → Θ ^ a ≤ Θ ^ b := fun a b h => pow_le_pow_right₀ h_le_hyp_10286 h
  have h_step_hyp_46390 : ε⁻¹ = Θ ^ C := by
    simp only [ε]; rw [Real.rpow_neg h_le_hyp_6660.le, inv_inv, Real.rpow_natCast]
  have hε0 : 0 < ε := Real.rpow_pos_of_pos h_le_hyp_6660 _
  have prop_fld_734 : ε ≤ 1 / 10 := by
    have h1 : (1 : ℝ) ≤ Θ ^ C := one_le_pow₀ h_le_hyp_10286
    have h2 : (100 : ℝ) ≤ Θ ^ C := le_trans hΘ (by simpa using h_le_hyp_718 1 C (by omega))
    have : ε = (Θ ^ C)⁻¹ := by rw [← h_step_hyp_46390, inv_inv]
    rw [this]; rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h_le_hyp_2576 : 1 ≤ κ := by
    have : (0 : ℝ) < ε⁻¹ ^ 2 := by positivity
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr this).ne'
  have h_le_hyp_3310 : (κ : ℝ) ≤ 2 * Θ ^ (2 * C) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ε⁻¹ ^ 2 by positivity)
    have h2 : ε⁻¹ ^ 2 = Θ ^ (2 * C) := by rw [h_step_hyp_46390, ← pow_mul, mul_comm]
    have h3 : (1 : ℝ) ≤ Θ ^ (2 * C) := one_le_pow₀ h_le_hyp_10286
    simp only [κ]; rw [h2] at h1 ⊢; linarith
  have h_step_hyp_60258 : Θ ^ (2 * C + 2 + polynomialRingsDef_178) ≤ witt_fld := le_max_right _ _
  have h_step_hyp_17250 : ∀ a : ℕ, a ≤ 2 * C + 2 + polynomialRingsDef_178 → Θ ^ a ≤ witt_fld := fun a h => (h_le_hyp_718 a _ h).trans h_step_hyp_60258
  have h_le_hyp_10872 : Θ ≤ witt_fld := by simpa using h_step_hyp_17250 1 (by omega)
  have h_le_hyp_10594 : (m : ℝ) ≤ r := by exact_mod_cast (show m ≤ r by omega)
  have hmn : m ≤ sc.n := by omega
  have h_le_hyp_10064 : (m : ℝ) ≤ witt_fld := by linarith
  have h_card_eq_hyp : (Fintype.card (MatrixLinearNs28.ZmodStruct6 Unit κ m) : ℝ) = κ * (m + 1) := by
    simp [MatrixLinearNs28.ZmodStruct6]
  have h_mvpoly_poly_ne_zero_hyp_4 : (κ : ℝ) * (m + 1) ≤ Θ ^ (2 * C + 2) := by
    have h1 : (m : ℝ) + 1 ≤ 2 * Θ := by linarith
    have h2 : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    calc (κ : ℝ) * (m + 1) ≤ (2 * Θ ^ (2 * C)) * (2 * Θ) := by gcongr
      _ = 4 * Θ * Θ ^ (2 * C) := by ring
      _ ≤ Θ * Θ * Θ ^ (2 * C) := by gcongr; linarith
      _ = Θ ^ (2 * C + 2) := by ring
  have h_le_hyp_8706 : (κ : ℝ) ≤ witt_fld := by
    have : (κ : ℝ) ≤ κ * (m + 1) := le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
    linarith [h_step_hyp_17250 (2 * C + 2) (by omega)]
  have h_card_le_hyp_90 : (Fintype.card (MatrixLinearNs28.ZmodStruct6 Unit κ m) : ℝ) ≤ witt_fld := by
    rw [h_card_eq_hyp]; linarith [h_step_hyp_17250 (2 * C + 2) (by omega)]
  have h_le_hyp_2212 : ε⁻¹ ≤ witt_fld := by rw [h_step_hyp_46390]; exact h_step_hyp_17250 C (by omega)
  have h_log_le_hyp_814 : sc.n * Real.log sc.Y ≤ witt_fld := by linarith
  have h_le_hyp_7778 : 100 ≤ witt_fld := by linarith
  have h_le_hyp_7472 : (polynomialRingsDef_178 : ℝ) ≤ witt_fld := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ Θ - 1 by linarith) polynomialRingsDef_178
    have h2 : (polynomialRingsDef_178 : ℝ) ≤ 1 + polynomialRingsDef_178 * (Θ - 1) := by
      have h0 : (0 : ℝ) ≤ polynomialRingsDef_178 := Nat.cast_nonneg _
      have h4 : (polynomialRingsDef_178 : ℝ) * 1 ≤ polynomialRingsDef_178 * (Θ - 1) := mul_le_mul_of_nonneg_left (by linarith) h0
      linarith
    have h3 : (1 + (Θ - 1)) ^ polynomialRingsDef_178 = Θ ^ polynomialRingsDef_178 := by ring_nf
    linarith [h_step_hyp_17250 polynomialRingsDef_178 (by omega)]
  have h_step_hyp_50578 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊ := by
    rw [h_step_hyp_46390, Real.log_pow]
  have h_step_hyp_14776 : (Fintype.card Unit : ℝ) ≤ sc.T := by simpa using val_fld_5822
  have h_step_hyp_50628 : ∀ v, (ρ v : ℝ) ≤ witt_fld := by
    intro v; cases v
    · show (k : ℝ) ≤ witt_fld
      have : (k : ℝ) ≤ r := by exact_mod_cast (show k ≤ r by omega)
      linarith
    · show ((0 : ℕ) : ℝ) ≤ witt_fld
      simp; linarith
  have h_le_hyp_6188 : (m : ℝ) ≤ Θ := by linarith
  obtain ⟨h_step_hyp_25678, hQ, diff_on_diff_exists_lem_8, h_log_le_hyp_708, h_step_hyp_60006, h_step_hyp_35662⟩ :=
    CoreArithmeticNs1224.core_arithmetic_le_of_log_lem_16 h_step_hyp_56632 h_le_hyp_498 h_le_hyp_10286 (show m ≤ r by omega) hq' hq h_log_hyp_70
  obtain ⟨h_step_hyp_6880, h_step_hyp_19034, h_step_hyp_990⟩ := CoreArithmeticNs1046.core_arithmetic_le_lem_2884 h_le_hyp_10374 h_step_hyp_6722 h_step_hyp_56632 h_eq_hyp_6304 h_mem_hyp_2032 h_le_hyp_8320
  obtain ⟨h_le_hyp_1090, h_le_hyp_7598⟩ := CoreArithmeticNs1046.core_arithmetic_le_of_exp_lem_32 h_step_hyp_6722 h_step_hyp_56632 hϖ hR h_eq_hyp_8782
  have h_step_hyp_45116 := CoreArithmeticNs1046.exp_le_lem_226 h_step_hyp_6722 h_step_hyp_56632 h_mem_hyp_3552
  obtain ⟨h_step_hyp_32138, h_step_hyp_36168⟩ := CoreArithmeticNs3438.core_arithmetic_le_of_exp_lem_26 (κ := κ) h_le_hyp_340 hΘ rfl h_le_hyp_6188 h_le_hyp_3310 h_step_hyp_45116 hN₁ hq'
  have h_le_hyp_9686 : witt_fld ^ IsSumEqPred54 ≤ sc.T := by
    simp only [witt_fld]
    rcases max_choice (Real.log q) (Θ ^ (2 * C + 2 + polynomialRingsDef_178)) with h | h <;> rw [h]
    · exact h_step_hyp_35662 IsSumEqPred54 h_le_hyp_10374
    · rw [← pow_mul]; exact (h_le_hyp_718 _ c h_le_hyp_12570).trans prop_fld_1586
  have h_le_hyp_5244 : (m : ℝ) + k + 4 ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (m : ℝ) + k = r := by exact_mod_cast h_step_hyp_61626
    have h2 : Θ + 4 ≤ Θ ^ 2 := by
      have h4 : Θ * 100 ≤ Θ * Θ := mul_le_mul_of_nonneg_left hΘ h_le_hyp_6660.le
      rw [sq]; linarith
    have h3 := h_step_hyp_20686 2 (by omega)
    linarith
  have hnm : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 : (Fintype.card ((Unit × Fin κ) × Fin (m + 1)) : ℝ) = κ * (m + 1) := by simp
    rw [h1]; exact h_mvpoly_poly_ne_zero_hyp_4.trans (h_step_hyp_20686 _ h_closed_hyp_28)
  have h_log_le_hyp_1032 : Real.log q ≤ witt_fld := le_max_left _ _
  have hR₁ : Fintype.card (Unit × Fin κ) * R ≤ κ * R := by simp
  haveI : Nonempty (Unit × Fin κ) := ⟨((), ⟨0, h_le_hyp_2576⟩)⟩
  have hcell : ∀ α : MatrixLinearNs28.ZmodStruct6 Unit κ m, ∃ z : ZmodLogZmodStruct w sc N₁ (MatrixLinearNs28.IsSumLePred86 g i₀ kl val_fld_1420 (α.1.2, α.2)),
      z.toConvexMeasureNs1988 = (WeightedHomogProdStruct ((), α.2)).toArtinGaloisNs814.toConvexMeasureNs1988 ∧ ConvexMeasureNs1482.AbsZmodStruct2 z := fun α =>
    ConvexMeasureNs1482.convex_measure_eq_of_log_lem_16 h_step_hyp_56632 h_log_le_hyp_708 (WeightedHomogProdStruct ((), α.2))
  choose ζ hζ using hcell
  have artin_galois_ne_lem_14 := Full.convex_measure_prop_of_log_card_lem_14 (w := w) h_step_hyp_56632 (Φ := Unit × Fin κ) (m := m) (k := k) (q := q) (q' := q')
    (a := fun _ => IsSumLtPred18 g f) (fun _ => J.convex_measure_eq_lem_2594) (fun _ => J.le_one) (fun _ => J) h_le_hyp_5244 hnm hQ diff_on_diff_exists_lem_8 h_le_hyp_3422 h_le_hyp_1090 h_le_hyp_7598
    (R' := R) (R₁ := κ * R) hR hR₁
  let Y : Node2 → ConvexMeasureNs1988 w (MatrixLinearNs28.ZmodStruct6 Unit κ m → ZMod q) := fun v =>
    CoreArithmeticNs32.IsZmodPropPred18 (Q := fun _ : MatrixLinearNs28.ZmodStruct6 Unit κ m => q) (zmodAbsDef k v) fun _ => J
  have h_step_hyp_2664 : ∀ i : Fin 3, PolynomialRingsNs52.WittSubspaceNs982 (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i))
      (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : MatrixLinearNs28.ZmodStruct6 Unit κ m => q') (injAbsDef_2 i) (ρ (injAbsDef_2 i) : ℝ≥0) (Y (injAbsDef_2 i))))
      ((κ * R : ℕ) / ϖ) (ConvexMeasureNs1482.tendstoDef sc 5) := by
    intro i
    rw [hρ]
    refine artin_galois_ne_lem_14.2 (injAbsDef_2 i) ?_
    intro u hu
    fin_cases i <;> simp [injAbsDef_2] at hu <;> subst hu <;> norm_num
  have h_eq_hyp_5508 := hE w sc g h_step_hyp_6722 h_step_hyp_6880 h_step_hyp_19034 h_step_hyp_990 he h_step_hyp_56632 ε witt_fld m κ hε0 prop_fld_734 hη rfl hm hmn h_le_hyp_10064 h_le_hyp_8706 h_le_hyp_2212
    h_log_le_hyp_814 h_le_hyp_7778 h_le_hyp_7472 h_le_hyp_9686 ϖ i₀ kl val_fld_1420 hi₀ h_le_hyp_5310 hϖ rfl h_step_hyp_50578 Unit q q' Y ρ h_step_hyp_14776 h_step_hyp_50628 h_step_hyp_25678 h_log_le_hyp_1032 h_card_le_hyp_90
    (κ * R) (ConvexMeasureNs1482.tendstoDef sc 5) h_step_hyp_2664 N₁ h_step_hyp_36168 h_step_hyp_32138 ζ (fun α => (hζ α).2)
  have hpc : (5 * m : ℝ≥0) + MatrixLinearNs28.matrixLinearDef_392 (zmodAbsDef k) = ((5 * r - k : ℕ) : ℝ≥0) := by
    have h5 : 5 * r - k = 5 * m + 4 * k := by omega
    rw [h5]
    simp [MatrixLinearNs28.matrixLinearDef_392, Fin.sum_univ_three, injAbsDef_2, mvpolyPolyDef_574, zmodAbsDef]
  have hζ1 : ∀ α, (ζ α).toConvexMeasureNs1988 = (WeightedHomogProdStruct ((), α.2)).toArtinGaloisNs814.toConvexMeasureNs1988 := fun α => (hζ α).1
  simp only [hρ, hζ1] at h_eq_hyp_5508
  have h1 := PolynomialRingsNs52.convex_measure_prop_lem_472 h_eq_hyp_5508 artin_galois_ne_lem_14.1
  rw [hpc] at h1
  have h2 := CoreArithmeticNs3834.core_arithmetic_prop_of_zmod_lem_88 (zmodDef_10 m k J q' ϖ R) (fun β => (WeightedHomogProdStruct β).toArtinGaloisNs814.toConvexMeasureNs1988) _ _ h1
  have h3 := Full.convex_measure_prop_lem_1392 IsZmodZmodEqPred20 _ _ h_le_hyp_2576 h2
  refine PolynomialRingsNs52.polynomial_rings_prop_lem_1776 h3 ?_
  exact CoreArithmeticNs2726.norm_sum_le_of_card_lem_4 (C := C) rfl h_closed_hyp_62 hΘ prop_fld_1586 rfl h_le_hyp_6188 h_le_hyp_2576

end ArtinDedekindLSeries.Full.ConvexMeasureNs1530

end
