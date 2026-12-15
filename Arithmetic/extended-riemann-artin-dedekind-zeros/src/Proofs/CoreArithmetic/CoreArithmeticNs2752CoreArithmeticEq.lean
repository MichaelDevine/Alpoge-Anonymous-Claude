module
public import Proofs.CoreArithmetic.BaseCoreArithmetic2856
public import Proofs.CombinatoricsGraph.CoreArithmeticNs130Split
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.CoreArithmetic.BaseHeight2
public import Proofs.CoreArithmetic.BaseSqrtLe120
public import Proofs.CoreArithmetic.BaseLogExpLe
public import Proofs.CoreArithmetic.BaseZmodZmodPred34
public import Proofs.CombinatoricsGraph.BaseCombinatoricsGraphLe
public import Proofs.CoreArithmetic.BaseCoreArithmetic776
public import Proofs.CoreArithmetic.BaseLogIff2
public import Proofs.CoreArithmetic.BaseCoreArithmetic3920
public import Proofs.CoreArithmetic.PolynomialRingsNs52CoreArithmetic1292
public import Proofs.CoreArithmetic.CoreArithmeticNs1564CoreArithmeticLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs882LogCardLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticNs2752

open ArtinDedekindLSeries.Base AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs130

open Classical

theorem core_arithmetic_eq_of_zmod_lem_14 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q : ℕ} [NeZero q] {ι : Type} {a b : ι → ℕ → ℝ → ℝ≥0}
    (e : a = b) {P : (ι → ConvexMeasureNs1988 w (ZMod q)) → Prop}
    (h : ∀ ζ : ∀ i, ZmodLogZmodStruct w sc q (a i), (∀ i, ConvexMeasureNs1482.AbsZmodStruct2 (ζ i)) → P fun i => (ζ i).toConvexMeasureNs1988) :
    ∀ ζ : ∀ i, ZmodLogZmodStruct w sc q (b i), (∀ i, ConvexMeasureNs1482.AbsZmodStruct2 (ζ i)) → P fun i => (ζ i).toConvexMeasureNs1988 := by
  subst e; exact h

set_option maxHeartbeats 800000 in
theorem core_arithmetic_le_lem_1138 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) (hT : MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce →
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, ∃ C₁ K c : ℕ,
    ∀ (B x : ℝ) (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η ε Θ U β : ℝ) (n κ kl val_fld_1420 ArtinGaloisNs2082 R W q q₁ : ℕ) [NeZero q] [NeZero q₁],
      CoreArithmeticNs1966 ce C₁ c B x sc h η ε Θ n κ kl val_fld_1420 ArtinGaloisNs2082 R → 0 ≤ x → 0 < β → β ≤ 1 / 20 → η ≤ 1 / 10000 →
      (R : ℝ) ≤ coreArithmeticDef_2856 h * Θ ^ (C₁ + 1) →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ ArtinGaloisNs2082 →
      (ArtinGaloisNs2082 : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (CoreArithmeticNs3078 w sc h η β n (Fin κ) q q₁ (fun α => coreArithmeticDef_2620 η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ArtinGaloisNs2082 + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-A))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * ConvexMeasureNs1482.tendstoDef sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0) := by
  have val_fld_2864 := hT
  obtain ⟨c₀, h_eq_hyp_3744⟩ := val_fld_2864
  obtain ⟨artin_galois_eq_lem_8148, MatrixLinearNs1188⟩ := height_2 hH
  obtain ⟨el, CoreArithmeticNs1670⟩ := sum_le_lem_4 hH hT
  obtain ⟨ev, PolynomialRingsNs216⟩ := log_exp_le_lem_94 hH
  obtain ⟨em, MatrixLinearNs2814⟩ := exp_le_of_measurable_lem hH
  obtain ⟨coreArithmeticDef_1504, IsArtinGaloisExistsPred490⟩ := combinatorics_graph_le_lem_1118 hH
  refine ⟨c₀ + artin_galois_eq_lem_8148 + el + ev + em + coreArithmeticDef_1504, fun ce hce => ?_⟩
  obtain ⟨_, IsMatrixLinearEqPred1664, convexMeasureDef_830, ComplexAnalyticNs108⟩ := h_eq_hyp_3744 ce (by omega)
  obtain ⟨CoreArithmeticNs812, MatrixLinearNs1188⟩ := MatrixLinearNs1188 ce (by omega) IsMatrixLinearEqPred1664 convexMeasureDef_830
  obtain ⟨ConvexMeasureNs1758, IsNormLePred22, PolynomialRingsNs216⟩ := PolynomialRingsNs216 ce (by omega) IsMatrixLinearEqPred1664 convexMeasureDef_830
  obtain ⟨CoreArithmeticNs782, cm, MatrixLinearNs2814⟩ := MatrixLinearNs2814 ce (by omega)
  obtain ⟨ArtinGaloisNs842, cr, IsArtinGaloisExistsPred490⟩ := IsArtinGaloisExistsPred490 ce (by omega)
  obtain ⟨CoreArithmeticNs1612, h_le_hyp_8244⟩ : ∃ CoreArithmeticNs1612 : ℝ, CoreArithmeticNs1612 = 2 * ((CoreArithmeticNs812 : ℝ) + 1) ^ 2 + 10 * ((IsMatrixLinearEqPred1664 : ℝ) + 1) + 100 := ⟨_, rfl⟩
  refine ⟨CoreArithmeticNs1612, by rw [h_le_hyp_8244]; positivity, fun A => ?_⟩
  obtain ⟨ConvexMeasureGenNs, cl, CoreArithmeticNs1670⟩ := CoreArithmeticNs1670 ce (by omega) IsMatrixLinearEqPred1664 convexMeasureDef_830 (A + 2)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℕ, C₁ = IsMatrixLinearEqPred1664 + CoreArithmeticNs812 + ConvexMeasureNs1758 + CoreArithmeticNs782 + ArtinGaloisNs842 + ConvexMeasureGenNs + 16 := ⟨_, rfl⟩
  obtain ⟨ch, MatrixLinearNs1188⟩ := MatrixLinearNs1188 (C₁ + 1)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = C₁ + 1 + CoreArithmeticNs812 + ConvexMeasureNs1758 + CoreArithmeticNs782 + ArtinGaloisNs842 + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 20000 * (K + ⌈A⌉₊ + 10) + c₀ + convexMeasureDef_830 + IsNormLePred22 + cm + cr + cl + ch := ⟨_, rfl⟩
  refine ⟨C₁, K, c, ?_⟩
  intro B x w sc h η ε Θ U β n κ kl val_fld_1420 ArtinGaloisNs2082 R W q q₁ _ _ hS hx hβ hβ' hη hR hq₁ h_step_hyp_62604 hqW h_le_hyp_8788 h_ideal_eq_hyp_24 hU₁ hU₂
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_lt_hyp_1728 : 0 < sc.T := by linarith
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith [hS.core_arithmetic_le_lem_686]
  have hn1 : 1 ≤ n := hS.m_pos
  have h_le_hyp_3954 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have prop_fld_734 : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hS.ε_pos).mpr (by linarith [hS.card_le_lem_534])
  have h_le_hyp_2576 : (1 : ℝ) ≤ κ := by
    rw [hS.prop_fld_498]; exact (one_le_pow₀ prop_fld_734).trans (Nat.le_ceil _)
  have h_le_hyp_1286 : (1 : ℝ) ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le h_le_hyp_2576 h_le_hyp_3954
  have h_mem_hyp_1064 : sc.T ^ c ≤ h := hS.prime_val_lt_lem_2.prop_fld_1688
  have h_step_hyp_45072 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := h_step_hyp_45072.trans h_mem_hyp_1064
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_ne_zero_hyp_2010 : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ val_fld_5822
  have val_fld_3716 : (1 : ℝ) ≤ W := (one_le_mul_of_one_le_of_one_le polynomial_rings_eq_lem_774 h_ne_zero_hyp_2010).trans hqW
  have h_le_hyp_10612 : (1 : ℝ) ≤ C₁ := by exact_mod_cast (show 1 ≤ C₁ by omega)
  have h_step_hyp_37918 : ∀ (a y : ℝ) (C' c' : ℕ), 1 ≤ a → 1 ≤ y → C' ≤ C₁ → c' ≤ c →
      a * (C' : ℝ) ^ n * ((κ : ℝ) * n) ^ C' * y ^ c' ≤ a * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * y ^ c := by
    intro a y C' c' ha hy hC hc'
    have ha0 : 0 ≤ a := by linarith
    have hy0 : 0 ≤ y := by linarith
    have h1 : (C' : ℝ) ^ n ≤ (C₁ : ℝ) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hC) n
    have h2 : ((κ : ℝ) * n) ^ C' ≤ ((κ : ℝ) * n) ^ C₁ := pow_le_pow_right₀ h_le_hyp_1286 hC
    have h3 : y ^ c' ≤ y ^ c := pow_le_pow_right₀ hy hc'
    apply mul_le_mul _ h3 (pow_nonneg hy0 _) (mul_nonneg (mul_nonneg ha0 (by positivity)) (by positivity))
    apply mul_le_mul _ h2 (by positivity) (mul_nonneg ha0 (by positivity))
    exact mul_le_mul_of_nonneg_left h1 ha0
  have h_le_hyp_13656 : (1 : ℝ) ≤ ArtinGaloisNs2082 := le_trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le val_fld_3716 (one_le_pow₀ h_le_hyp_10612)) (one_le_pow₀ h_le_hyp_1286)) h_step_hyp_45072) h_le_hyp_8788
  have : NeZero W := ⟨by exact_mod_cast (show (W : ℝ) ≠ 0 by linarith)⟩
  have : NeZero ArtinGaloisNs2082 := ⟨by exact_mod_cast (show (ArtinGaloisNs2082 : ℝ) ≠ 0 by linarith)⟩
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ k p : ℕ, 0 < k → k * p ≤ c → Θ ^ p ≤ sc.T ^ ((k : ℝ)⁻¹) :=
    fun k p hk hp => CoreArithmeticNs1564.core_arithmetic_le_lem_3420 h_le_hyp_10286 hS.prop_fld_1952 hk hp
  have h_step_hyp_54196 : ∀ p : ℕ, 1000 * p ≤ c → Θ ^ p ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro p hp
    have := witt_subspace_prop_of_mvpoly_poly_lem_138 1000 p (by norm_num) hp
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have h_step_hyp_58010 : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow val_fld_5822 (by norm_num)
  have h_step_hyp_38998 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_29646 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have diff_on_diff_exists_lem_8 : 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 := CoreArithmeticNs1564.log_le_lem_134 h_lt_hyp_1728
    ((pow_le_pow_left₀ (by norm_num) hS.core_arithmetic_le_lem_686 10).trans (witt_subspace_prop_of_mvpoly_poly_lem_138 2000 10 (by norm_num) (by omega)))
  have h_step_hyp_51018 : ∀ i, 0 ≤ ConvexMeasureNs1482.tendstoDef sc i := fun i => by unfold ConvexMeasureNs1482.tendstoDef; exact Real.rpow_nonneg h_lt_hyp_1728.le _
  have h_step_hyp_10238 : ∀ i j : ℕ, i ≤ j → ConvexMeasureNs1482.tendstoDef sc i ≤ ConvexMeasureNs1482.tendstoDef sc j := by
    intro i j hij
    unfold ConvexMeasureNs1482.tendstoDef
    apply Real.rpow_le_rpow_of_exponent_le val_fld_5822
    have : ((1 : ℝ) / 3) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    linarith
  have h_le_hyp_6660 : 0 < Θ := by linarith
  have h_le_hyp_10602 : ConvexMeasureNs1482.tendstoDef sc 9 ≤ Θ ^ (-A) / 100 := by
    unfold ConvexMeasureNs1482.tendstoDef; exact CoreArithmeticNs1564.core_arithmetic_le_lem_2510 h_lt_hyp_1728 hS.core_arithmetic_le_lem_686 (witt_subspace_prop_of_mvpoly_poly_lem_138 19683 _ (by norm_num) (by omega))
  have hS0 := hS.mono hx (show 0 ≤ C₁ by omega) (show c₀ ≤ c by omega)
  have hST := hS.mono hx (show IsMatrixLinearEqPred1664 ≤ C₁ by omega) (show convexMeasureDef_830 ≤ c by omega)
  have h_eq_hyp_9522 := hS.mono hx (show CoreArithmeticNs812 ≤ C₁ by omega) (show ch ≤ c by omega)
  have h_step_hyp_18126 := hS.mono hx (show ConvexMeasureGenNs ≤ C₁ by omega) (show cl ≤ c by omega)
  have h_eq_hyp_9568 := hS.mono hx (show ConvexMeasureNs1758 ≤ C₁ by omega) (show IsNormLePred22 ≤ c by omega)
  have h_step_hyp_57186 := hS.mono hx (show CoreArithmeticNs782 ≤ C₁ by omega) (show cm ≤ c by omega)
  have h_step_hyp_39036 := hS.mono hx (show ArtinGaloisNs842 ≤ C₁ by omega) (show cr ≤ c by omega)
  have h_step_hyp_6722 : ConvexMeasureNs326 c₀ sc hS.measurableDef_6 := by
    refine ⟨⟨?_, hS.prop_fld_1062⟩, hS0.wide⟩
    rw [hS.prime_val_lt_lem_2.polynomial_rings_iff_lem_178]
    exact inv_anti₀ (pow_pos h_lt_hyp_1728 _) (pow_le_pow_right₀ val_fld_5822 (by omega))
  have hϖ : ((coreArithmeticDef_2856 h : ℝ≥0) : ℝ) = 2 / 5 * h := by
    unfold coreArithmeticDef_2856; exact Real.coe_toNNReal _ (by linarith)
  have hRT : (R : ℝ) ≤ coreArithmeticDef_2856 h * sc.T := by
    refine hR.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans hS.prop_fld_1952
  obtain ⟨𝓔, coeff_ne_zero_of_val_lem, hinj, supp_coeff_le_of_mvpoly_poly_lem_80, h_step_hyp_24748⟩ := ComplexAnalyticNs108 w sc hS.measurableDef_6 h_step_hyp_6722 hST.wide hST.prop_fld_1720 hST.prime_val_lt_lem_2.prop_fld_1084 hS.prime_val_lt_lem_2.polynomial_rings_iff_lem_178 hS.polynomial_rings_exists_lem_300
    ε Θ n κ hS.ε_pos hS.card_le_lem_534 (by show η ≤ 1 / 10; linarith [hS.val_fld_128]) hS.prop_fld_498 hn1 hS.combinatorics_graph_le_lem_680 hS.prop_fld_2256 hS.prop_fld_1410 hS.prop_fld_2344
    hS.log_le_fld_36 hS.core_arithmetic_le_lem_686 hST.prop_fld_1402 hST.prop_fld_1952 (coreArithmeticDef_2856 h) kl kl val_fld_1420 le_rfl (le_of_eq rfl)
    (by
      rw [hϖ]; simp only [CoreArithmeticNs1966.measurableDef_6, coreArithmeticDef_1666]
      rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
    hS.log_eq_fld_2 hS.core_arithmetic_ne_lem_212 ArtinGaloisNs2082 hST.convex_measure_le_lem_1188 hS.exp_le_lem_612
  obtain ⟨-, h_step_hyp_52696, h_step_hyp_15140, -⟩ := h_step_hyp_24748 R hST.prop_fld_1190 hRT
  have h_lt_hyp_1316 := MatrixLinearNs1188 B x w sc h η ε Θ n κ kl val_fld_1420 ArtinGaloisNs2082 R h_eq_hyp_9522 𝓔 ⟨coeff_ne_zero_of_val_lem, hinj, supp_coeff_le_of_mvpoly_poly_lem_80⟩ hR
  have h_step_hyp_40896 : ∀ C' : ℕ, C' ≤ C₁ → (C' : ℝ) ≤ Θ := fun C' h' => le_trans (by exact_mod_cast h') hS.prop_fld_1402
  have h_le_hyp_1174 : (n : ℝ) ≤ Θ := hS.prop_fld_2256
  have h_le_hyp_4042 : (κ : ℝ) ≤ Θ := hS.prop_fld_1410
  have h_log_le_hyp_632 : Real.log (ArtinGaloisNs2082 : ℝ) ≤ Θ := hS.exp_le_lem_612
  have h_log_le_hyp_382 : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg h_le_hyp_1286
  have h_log_le_hyp_270 : 0 ≤ Real.log (ArtinGaloisNs2082 : ℝ) := Real.log_nonneg h_le_hyp_13656
  have h_step_hyp_4876 : (coreArithmeticDef_2856 h : ℝ) ≤ h := by rw [hϖ]; linarith
  have h_le_hyp_9932 : (CoreArithmeticNs812 : ℝ) ≤ Θ := h_step_hyp_40896 CoreArithmeticNs812 (by omega)
  obtain ⟨h_step_hyp_61424, hX⟩ := CoreArithmeticNs1564.log_le_lem_798 (CoreArithmeticNs812 := CoreArithmeticNs812) hS.core_arithmetic_le_lem_686 h_le_hyp_9932 h_le_hyp_1174 h_le_hyp_4042 h_le_hyp_1286 h_le_hyp_13656 h_log_le_hyp_632 (by positivity) h_step_hyp_4876
    ((pow_le_pow_right₀ h_le_hyp_10286 (by omega)).trans hS.prop_fld_1952)
  have h_ne_zero_hyp_696 : 0 ≤ (CoreArithmeticNs812 : ℝ) * coreArithmeticDef_2856 h * n ^ 2 * (κ * (n + 1) * (Real.log ArtinGaloisNs2082 + CoreArithmeticNs812 * n + CoreArithmeticNs812 * Real.log (κ * n))) + sc.T ^ ch :=
    add_nonneg h_step_hyp_61424 (pow_nonneg h_lt_hyp_1728.le _)
  have h_le_hyp_10390 : (5 * (n : ℝ))⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have h_le_hyp_2724 : (0 : ℝ) ≤ (5 * (n : ℝ))⁻¹ := by positivity
  have h_step_hyp_43102 := mul_le_mul_of_nonneg_right h_le_hyp_10390 h_ne_zero_hyp_696
  have h_ne_zero_hyp_478 := mul_nonneg h_le_hyp_2724 h_ne_zero_hyp_696
  have hTs : ∀ c' : ℕ, c' + 1 ≤ c → sc.T ^ c' * 100 ≤ h := by
    intro c' hc'
    have h1 : sc.T ^ (c' + 1) ≤ h := (pow_le_pow_right₀ val_fld_5822 hc').trans h_mem_hyp_1064
    rw [pow_succ] at h1
    have := mul_le_mul_of_nonneg_left sc.artin_galois_le_lem_1846 (pow_nonneg h_lt_hyp_1728.le c')
    linarith
  have h_mem_hyp_2814 : 100 * h ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_left sc.artin_galois_le_lem_1846 (show (0 : ℝ) ≤ h by linarith)
    linarith
  have h_le_hyp_13918 : ∀ a : ℕ, a + 1 ≤ K → Θ ^ a * 100 ≤ Θ ^ K := by
    intro a ha
    calc Θ ^ a * 100 ≤ Θ ^ a * Θ := mul_le_mul_of_nonneg_left hS.core_arithmetic_le_lem_686 (pow_nonneg h_le_hyp_6660.le _)
      _ = Θ ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ Θ ^ K := pow_le_pow_right₀ h_le_hyp_10286 ha
  have h_eq_hyp_7612 : Θ ^ K ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_hyp_54196 K (by omega)
  have h_le_hyp_4660 : 100 ≤ Θ ^ K := by have := h_le_hyp_13918 0 (by omega); rw [pow_zero, one_mul] at this; exact this
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg h_lt_hyp_1728.le _
  have core_arithmetic_eq_lem_1284 : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have h_le_hyp_2356 : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_hyp_54196 2 (by omega)
  have h_le_hyp_2042 : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_hyp_54196 3 (by omega)
  have h_le_hyp_13442 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hS.core_arithmetic_le_lem_686]
  have h_step_hyp_11766 : 5 * (100 * (n : ℝ) + 2) + 100 ≤ Θ ^ 3 := by
    have : Θ * 10000 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_left h_le_hyp_13442 h_le_hyp_6660.le
      have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
      linarith
    linarith
  have h_le_hyp_6594 : 0 ≤ (IsMatrixLinearEqPred1664 : ℝ) * n ^ 3 * Real.sqrt (ε * κ) := by positivity
  have h_le_hyp_13712 := h_step_hyp_10238 7 9 (by norm_num)
  have val_fld_1674 := h_step_hyp_10238 2 9 (by norm_num)
  have h_le_hyp_9136 := h_step_hyp_51018 7
  have h_eq_hyp_6518 := h_step_hyp_51018 9
  have prop_fld_1244 : (0 : ℝ) ≤ Θ ^ (-(A + 2)) := Real.rpow_nonneg h_le_hyp_6660.le _
  have h_step_hyp_32862 : (0 : ℝ) ≤ Θ ^ (C₁ + 1 + CoreArithmeticNs812) := pow_nonneg h_le_hyp_6660.le _
  have abs_sum_le_lem_246 : (0 : ℝ) ≤ Θ ^ ConvexMeasureNs1758 := pow_nonneg h_le_hyp_6660.le _
  have hm0 : (0 : ℝ) ≤ Θ ^ CoreArithmeticNs782 := pow_nonneg h_le_hyp_6660.le _
  have hr0 : (0 : ℝ) ≤ Θ ^ ArtinGaloisNs842 := pow_nonneg h_le_hyp_6660.le _
  have h_le_hyp_3846 : (0 : ℝ) ≤ sc.T ^ IsNormLePred22 := pow_nonneg h_lt_hyp_1728.le _
  have h_step_hyp_48352 : (0 : ℝ) ≤ sc.T ^ cm := pow_nonneg h_lt_hyp_1728.le _
  have h_le_hyp_15206 : (0 : ℝ) ≤ sc.T ^ cr := pow_nonneg h_lt_hyp_1728.le _
  have h_val_lt_hyp_40 := hTs IsNormLePred22 (by omega)
  have hTm := hTs cm (by omega)
  have h_le_hyp_5486 := hTs cr (by omega)
  have h_eq_hyp_1070 := hTs ch (by omega)
  have h_le_hyp_1366 : (0 : ℝ) ≤ ConvexMeasureNs1758 * Θ ^ (-(A + 2)) := mul_nonneg (Nat.cast_nonneg _) prop_fld_1244
  have h_supp_mem_hyp_58 := h_le_hyp_13918 (C₁ + 1 + CoreArithmeticNs812) (by omega)
  have h_eq_hyp_7912 := h_le_hyp_13918 ConvexMeasureNs1758 (by omega)
  have h_le_hyp_14146 := h_le_hyp_13918 CoreArithmeticNs782 (by omega)
  have h_step_hyp_38272 := h_le_hyp_13918 ArtinGaloisNs842 (by omega)
  have h_le_hyp_3142 : Real.log 𝓔.card + (Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * Real.log ArtinGaloisNs2082
      ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine (CombinatoricsGraphNs882.log_card_le_of_inj_abs_lem 𝓔 coeff_ne_zero_of_val_lem hinj (by positivity) supp_coeff_le_of_mvpoly_poly_lem_80).trans ?_
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h_le_hyp_492 : ((IsMatrixLinearEqPred1664 + 1 : ℕ) : ℝ) ≤ Θ := h_step_hyp_40896 (IsMatrixLinearEqPred1664 + 1) (by omega)
    push_cast at h_le_hyp_492
    exact CoreArithmeticNs1564.log_le_lem_1132 hS.core_arithmetic_le_lem_686 h_le_hyp_492 h_le_hyp_1174 h_le_hyp_4042 h_le_hyp_3954 h_le_hyp_2576 h_le_hyp_13656 h_log_le_hyp_632 (h_step_hyp_54196 6 (by omega))
  obtain ⟨h_step_hyp_47018, exp_norm_le_lem_88, matrix_linear_prop_of_submodule_lem_18, tot_deg_exists_of_mvpoly_poly_lem_6⟩ := PolynomialRingsNs216 B x w sc h η ε Θ n κ kl val_fld_1420 ArtinGaloisNs2082 R h_eq_hyp_9568 𝓔 ⟨coeff_ne_zero_of_val_lem, hinj, supp_coeff_le_of_mvpoly_poly_lem_80⟩
    (U + 30 * Real.log sc.T) (Θ ^ (-(A + 2))) _ (sc.T ^ (1 / 1000 : ℝ)) _ _ _ _ _
    (le_trans (h_step_hyp_37918 _ _ _ _ h_le_hyp_13656 h_le_hyp_4734 (by omega) (by omega)) h_ideal_eq_hyp_24)
    (by linarith [h_step_hyp_58010]) (by linarith) le_rfl h_le_hyp_3142 (by positivity) (by linarith)
    h_ne_zero_hyp_696 (by linarith) (one_le_pow₀ h_le_hyp_10286) (by linarith) prop_fld_1244 (by linarith) h_le_hyp_9136 matrix_linear_exists_lem_1318
    (by
      intro Q _ hQ h_step_hyp_9322 h_le_hyp_5894 h_le_hyp_13352 J
      obtain ⟨k, rfl⟩ := hQ
      have core_arithmetic_eq_lem_1694 : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by push_cast; exact Real.log_pow 2 k
      refine CoreArithmeticNs1670 B x w sc h η ε Θ n κ kl val_fld_1420 ArtinGaloisNs2082 R h_step_hyp_18126 𝓔 ⟨coeff_ne_zero_of_val_lem, hinj, supp_coeff_le_of_mvpoly_poly_lem_80⟩ k ?_ (by rw [← core_arithmetic_eq_lem_1694]; exact h_le_hyp_5894)
        (by rw [← core_arithmetic_eq_lem_1694]; linarith) J
      have h3 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ (2 : ℝ) ^ k := by
        rw [← Real.exp_log (show (0 : ℝ) < 2 ^ k by positivity), Real.log_pow]
        exact Real.exp_le_exp.mpr (by rw [← core_arithmetic_eq_lem_1694]; exact h_le_hyp_5894)
      exact le_trans (le_trans (h_step_hyp_37918 _ _ _ _ h_le_hyp_13656 h_le_hyp_4734 (by omega) (by omega)) h_ideal_eq_hyp_24) h3)
    h_step_hyp_15140 (core_arithmetic_prop_lem_1292 h_step_hyp_52696 (by positivity) (h_step_hyp_54196 IsMatrixLinearEqPred1664 (by omega))) h_lt_hyp_1316
  have h_le_hyp_978 : (q₁ : ℝ) ≤ W := by
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q₁ by positivity) h_ne_zero_hyp_2010
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q by positivity) h_ne_zero_hyp_2010
    linarith
  have h_step_hyp_12716 : ∀ (a : ℝ) (c' : ℕ), 0 ≤ a → a ≤ C₁ → c' ≤ c → (a / ε) ^ n * sc.T ^ c' ≤ q₁ := by
    intro a c' ha matrix_linear_eq_lem_13314 hc'
    refine le_trans ?_ hq₁
    apply mul_le_mul _ (pow_le_pow_right₀ val_fld_5822 hc') (pow_nonneg h_lt_hyp_1728.le _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hS.ε_pos.le) _)
    exact pow_le_pow_left₀ (div_nonneg ha hS.ε_pos.le) (div_le_div_of_nonneg_right matrix_linear_eq_lem_13314 hS.ε_pos.le) n
  have h_le_hyp_6600 : (W : ℝ) * (IsMatrixLinearEqPred1664 : ℝ) ^ n * ((κ : ℝ) * n) ^ IsMatrixLinearEqPred1664 * sc.T ^ convexMeasureDef_830 ≤ ArtinGaloisNs2082 :=
    le_trans (h_step_hyp_37918 _ _ _ _ val_fld_3716 val_fld_5822 (by omega) (by omega)) h_le_hyp_8788
  have h_log_le_hyp_870 : ((IsMatrixLinearEqPred1664 : ℝ) / ε) ^ n * sc.T ^ convexMeasureDef_830 ≤ W :=
    (h_step_hyp_12716 _ _ (Nat.cast_nonneg _) (by exact_mod_cast (show IsMatrixLinearEqPred1664 ≤ C₁ by omega)) (by omega)).trans h_le_hyp_978
  have h_eq_hyp_7026 := core_arithmetic_eq_of_zmod_lem_14 (q := W) (funext fun α => core_arithmetic_eq_lem_12550 h_eq_hyp_9568.hh h_eq_hyp_9568.hη h_eq_hyp_9568.val_fld_128 kl val_fld_1420 α)
    (P := fun f => Le IsZmodZmodEqPred20 (zmodDef_112 (w := w) 𝓔 ArtinGaloisNs2082 (coreArithmeticDef_2856 h) R) (ConvexMeasureNs1988.coreArithmeticDef_34 f)
      ((IsMatrixLinearEqPred1664 : ℝ) * n ^ 3 * Real.sqrt (ε * κ) + ConvexMeasureNs1482.tendstoDef sc 7 + ConvexMeasureNs1482.tendstoDef sc 9))
    (exp_norm_le_lem_88 W h_le_hyp_6600 h_log_le_hyp_870)
  have h_le_hyp_1524 : (W : ℝ) * sc.T ^ 10 ≤ ArtinGaloisNs2082 := by
    refine le_trans ?_ h_le_hyp_8788
    have a1 : (1 : ℝ) ≤ (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_le_hyp_10612) (one_le_pow₀ h_le_hyp_1286)
    have a3 : sc.T ^ 10 ≤ sc.T ^ c := pow_le_pow_right₀ val_fld_5822 (by omega)
    calc (W : ℝ) * sc.T ^ 10 ≤ (W * ((C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁)) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (by linarith) a1) a3 (by positivity) (by positivity)
      _ = _ := by ring
  have h_norm_lt_hyp_22 : (16 : ℝ) ≤ C₁ := by exact_mod_cast (show 16 ≤ C₁ by omega)
  obtain ⟨artin_galois_le_lem_1338, artin_galois_eq_lem_9700, h_step_hyp_52518, val_sum_le_lem_4⟩ := MatrixLinearNs2814 B x w sc h η ε Θ n κ kl val_fld_1420 ArtinGaloisNs2082 R h_step_hyp_57186 W
    h_le_hyp_1524 ((h_step_hyp_12716 16 cm (by norm_num) h_norm_lt_hyp_22 (by omega)).trans h_le_hyp_978) (zmodDef_112 (w := w) 𝓔 ArtinGaloisNs2082 (coreArithmeticDef_2856 h) R) _ _ _ _ _ _ _ _ _
    (by linarith [one_le_pow₀ (n := C₁ + 1 + CoreArithmeticNs812) h_le_hyp_10286]) (by linarith)
    (add_nonneg (mul_nonneg h_le_hyp_2724 h_ne_zero_hyp_696) h_le_hyp_3846) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by positivity) (by linarith) le_rfl (by linarith) (by linarith) tot_deg_exists_of_mvpoly_poly_lem_6 matrix_linear_prop_of_submodule_lem_18 h_step_hyp_47018 h_eq_hyp_7026
  obtain ⟨I, -⟩ := IsArtinGaloisExistsPred490 B x w sc h η ε Θ n κ kl val_fld_1420 ArtinGaloisNs2082 R h_step_hyp_39036 β hβ' W q q₁ h_le_hyp_1524 hqW h_step_hyp_62604
    (h_step_hyp_12716 16 cr (by norm_num) h_norm_lt_hyp_22 (by omega))
    (IsZmodZmodPropPred34 W (zmodDef_112 (w := w) 𝓔 ArtinGaloisNs2082 (coreArithmeticDef_2856 h) R)) _ _ _ _ _ _ _ _
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by positivity) (by linarith) (by linarith) (by linarith) artin_galois_le_lem_1338 artin_galois_eq_lem_9700 h_step_hyp_52518 val_sum_le_lem_4
  have hk₀ : (⌊Real.log ε / η⌋ : ℤ) = -(kl : ℤ) := by
    have ha : 0 ≤ Real.log ε⁻¹ / η := div_nonneg (Real.log_nonneg prop_fld_734) hS.hη.le
    rw [hS.core_arithmetic_ne_lem_212, show Real.log ε / η = -(Real.log ε⁻¹ / η) by rw [Real.log_inv]; ring, Int.floor_neg]
    congr 1
    exact (Int.natCast_ceil_eq_ceil ha).symm
  rw [hk₀]
  have h_le_hyp_9154 : 100 ≤ CoreArithmeticNs1612 := by
    rw [h_le_hyp_8244]; linarith [sq_nonneg ((CoreArithmeticNs812 : ℝ) + 1), (Nat.cast_nonneg IsMatrixLinearEqPred1664 : (0 : ℝ) ≤ IsMatrixLinearEqPred1664)]
  have h_step_hyp_25736 : 5 * ((IsMatrixLinearEqPred1664 : ℝ) * n ^ 3 * Real.sqrt (ε * κ)) ≤ CoreArithmeticNs1612 * n ^ 3 * Real.sqrt (ε * κ) := by
    have h1 : 5 * (IsMatrixLinearEqPred1664 : ℝ) ≤ CoreArithmeticNs1612 := by
      rw [h_le_hyp_8244]; linarith [sq_nonneg ((CoreArithmeticNs812 : ℝ) + 1), (Nat.cast_nonneg IsMatrixLinearEqPred1664 : (0 : ℝ) ≤ IsMatrixLinearEqPred1664)]
    have h2 : (0 : ℝ) ≤ n ^ 3 * Real.sqrt (ε * κ) := by positivity
    linarith [mul_le_mul_of_nonneg_right h1 h2]
  have h32 : 32 * ConvexMeasureNs1482.tendstoDef sc 9 ≤ CoreArithmeticNs1612 * ConvexMeasureNs1482.tendstoDef sc 9 := mul_le_mul_of_nonneg_right (by linarith) h_eq_hyp_6518
  have hA2 : (ConvexMeasureNs1758 : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := CoreArithmeticNs1564.core_arithmetic_le_lem_2640 hS.core_arithmetic_le_lem_686 (h_step_hyp_40896 ConvexMeasureNs1758 (by omega))
  have h_le_hyp_5688 : (0 : ℝ) ≤ Θ ^ (-A) := Real.rpow_nonneg h_le_hyp_6660.le _
  refine ⟨(CoreArithmeticNs3078.mono I ?_ ?_ ?_ ?_ le_rfl ?_ ?_ ?_ le_rfl le_rfl).choose⟩
  ·
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h_le_hyp_7766 : (CoreArithmeticNs812 : ℝ) * (CoreArithmeticNs812 + 1) + 1 ≤ CoreArithmeticNs1612 := by
      rw [h_le_hyp_8244]; nlinarith only [Nat.cast_nonneg (α := ℝ) CoreArithmeticNs812, Nat.cast_nonneg (α := ℝ) IsMatrixLinearEqPred1664]
    exact CoreArithmeticNs1564.log_prop_lem_32 h_le_hyp_3954 h_le_hyp_2576 h_le_hyp_13656 h_step_hyp_26740 h_step_hyp_4876 (pow_nonneg h_lt_hyp_1728.le _) h_eq_hyp_1070 h_le_hyp_3846 h_val_lt_hyp_40 h_step_hyp_48352 hTm h_le_hyp_15206 h_le_hyp_5486 h_le_hyp_7766
  ·
    linarith
  ·
    linarith [mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ CoreArithmeticNs1612 by linarith) matrix_linear_exists_lem_1318]
  ·
    have hsq : Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * (n * (Real.log ε⁻¹ + 2)))
        = Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * n * (Real.log ε⁻¹ + 2)) := by rw [mul_assoc]
    linarith
  ·
    linarith
  ·
    linarith
  ·
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith

end ArtinDedekindLSeries.Base.CoreArithmeticNs2752
