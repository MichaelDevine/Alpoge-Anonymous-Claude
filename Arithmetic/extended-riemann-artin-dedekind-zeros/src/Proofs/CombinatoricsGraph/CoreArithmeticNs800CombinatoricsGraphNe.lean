module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CoreArithmetic.CoreArithmeticNs130CardLe742
public import Proofs.CombinatoricsGraph.CoreArithmeticNs130Split
public import Proofs.CombinatoricsGraph.CoreArithmeticNs800CombinatoricsGraphEq
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmetic3264

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

private theorem combinatorics_graph_ne_zero_lem_294 {σ₀ : Type} {η : ℝ} {m : ℕ} {g : σ₀ → ℤ → ℕ} (hη : 0 < η) (hD : IsExpNeZeroPred η m g)
    (a : σ₀) : ∀ k, g a k ≠ 0 → 0 ≤ k ∧ k < logDef_38 η := by
  intro k hk
  obtain ⟨h1, h2⟩ := hD.2 a k hk
  constructor
  · by_contra hneg
    have schemes_curves_mem_lem_272 : k ≤ -1 := by omega
    have core_arithmetic_eq_lem_1694 : (k : ℝ) ≤ -1 := by exact_mod_cast schemes_curves_mem_lem_272
    have prop_fld_1940 : (k : ℝ) * η < 0 := by nlinarith
    have h_le_hyp_14932 := Real.exp_lt_exp.mpr prop_fld_1940
    rw [Real.exp_zero] at h_le_hyp_14932
    norm_num at h1
    linarith
  · have hl := Real.log_le_log (Real.exp_pos _) h2
    rw [Real.log_exp] at hl
    have h_step_hyp_41014 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
    have h3 : (k : ℝ) + 1 < Real.log 1.8 / η := by
      rw [lt_div_iff₀ hη]
      linarith
    have h4 : Real.log 1.8 / η ≤ (logDef_38 η : ℝ) := by
      unfold logDef_38
      exact Int.le_ceil _
    have h5 : ((k + 1 : ℤ) : ℝ) < ((logDef_38 η : ℤ) : ℝ) := by
      push_cast
      linarith
    have core_arithmetic_eq_lem_23628 : k + 1 < logDef_38 η := by exact_mod_cast h5
    omega

private theorem combinatorics_graph_prop_of_sum_lem_28 {σ₀ : Type} [Fintype σ₀] {r : ℕ} (f : σ₀ × Fin (r + 1) → ℝ) (N : ℕ) :
    ∑ α : (σ₀ × Fin N) × Fin (r + 1), f (α.1.1, α.2) = (N : ℝ) * ∑ α : σ₀ × Fin (r + 1), f α := by
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.mul_sum]

private theorem combinatorics_graph_prop_lem_1372 {ce c c' : ℕ} {B x : ℝ} {sc : CoreArithmeticNs3364} {h : ℝ} (hx : 1 ≤ x) (hc : c ≤ c')
    (hs : ConvexMeasureNs1532.LogStruct46 ce c' B x sc h) : ConvexMeasureNs1532.LogStruct46 ce c B x sc h := by
  have hT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have hG : (1 : ℝ) ≤ sc.G := hT.trans sc.polynomial_rings_le_lem_1844
  have hh : (1 : ℝ) ≤ h := (one_le_pow₀ hT).trans hs.prop_fld_1688
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  refine ⟨(pow_le_pow_right₀ hx hc).trans hs.artin_galois_le_lem_1846, hs.inj_le_lem_42, hs.prop_fld_1580, (pow_le_pow_right₀ hT hc).trans hs.prop_fld_1688,
    (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hs.convex_measure_le_lem_1784, (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hs.prop_fld_1558, hs.prop_fld_1294, ?_, hs.artin_galois_le_lem_1012,
    hs.log_le_fld_68, (pow_le_pow_right₀ h_mem_hyp_2814 hc).trans hs.prop_fld_2206, (pow_le_pow_right₀ hG hc).trans hs.prop_fld_1084, hs.polynomial_rings_iff_lem_178, hs.prop_fld_2040⟩
  have hz : (sc.T ^ c')⁻¹ ≤ (sc.T ^ c)⁻¹ :=
    inv_anti₀ (pow_pos (by linarith) _) (pow_le_pow_right₀ hT hc)
  intro P hP
  obtain ⟨h1, h2⟩ := hs.thin P hP
  refine ⟨h1, h2.trans ?_⟩
  have : (0 : ℝ) ≤ (⌊sc.lo⌋₊ : ℝ) := Nat.cast_nonneg _
  nlinarith

private theorem combinatorics_graph_le_lem_2774 {P K Wo L h X D sumDef_210 CoreArithmeticNs1994 C C₇ : ℝ} (hP : 1 ≤ P) (hK : 1 ≤ K) (hh : 0 ≤ h)
    (hX : 0 ≤ X) (h_le_hyp_13794 : 1 ≤ C₇) (hC : 10 * C₇ + 200 ≤ C) (hD : D ≤ h * Wo * L + h * K * X) (h_mem_hyp_1064 : sumDef_210 ≤ h)
    (h_mem_hyp_1354 : CoreArithmeticNs1994 ≤ 2 * h) :
    P * (10 * (D + sumDef_210)) + CoreArithmeticNs1994 ≤ h * (P * (10 * Wo)) * L + C * h * (P * K) * (X + 1) := by
  have hP0 : 0 ≤ P := by linarith
  have a1 : P * D ≤ P * (h * Wo * L + h * K * X) := mul_le_mul_of_nonneg_left hD hP0
  have a2 : P * sumDef_210 ≤ P * h := mul_le_mul_of_nonneg_left h_mem_hyp_1064 hP0
  have polynomial_rings_le_lem_1128 : 1 ≤ P * K := one_le_mul_of_one_le_of_one_le hP hK
  have hPK : 0 ≤ h * (P * K) := mul_nonneg hh (by linarith)
  have polynomial_rings_le_lem_1056 : h ≤ h * (P * K) := le_mul_of_one_le_right hh polynomial_rings_le_lem_1128
  have polynomial_rings_exists_lem_148 : P * h ≤ h * (P * K) := by
    have := mul_le_mul_of_nonneg_left hK (mul_nonneg hP0 hh)
    nlinarith [this]
  have a7 : 0 ≤ (C - 12) * (h * (P * K) * (X + 1)) :=
    mul_nonneg (by linarith) (mul_nonneg hPK (by linarith))
  have core_arithmetic_le_lem_6554 : 0 ≤ 2 * (h * (P * K) * X) := mul_nonneg (by norm_num) (mul_nonneg hPK hX)
  nlinarith [a1, a2, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7, core_arithmetic_le_lem_6554]

set_option maxHeartbeats 800000 in
theorem log_card_le_lem_82 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η β : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (N'' eq₂ e₃ : ℕ) (k₀ : ℤ) (D R o ν e U δ δ₁ h_step_hyp_51048 em X : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → 1 ≤ x → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) →
    c * Real.log (h * sc.T) ≤ sc.n / 100 →
    0 < β → β ≤ 1 / 500 → 1 ≤ r → r ≤ m → (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g →
    (∀ α k, IsExpLtPred6 η β k → r ≤ g α k) → Nonempty σ₀ → k₀ ≤ 0 → Real.exp (-(k₀ * η)) ≤ Θ →
    (2 : ℝ) ^ e₃ * sc.T ^ 10 ≤ 2 ^ eq₂ → sc.Y ^ sc.n * (h * sc.T) ^ c ≤ 2 ^ e₃ → eq₂ * Real.log 2 ≤ Θ →
    1 ≤ R → R ≤ Θ → 0 ≤ D → D ≤ h * sc.T → 0 ≤ X →
    D ≤ h * (∑ α : σ₀ × Fin (r + 1), AbelianHeightsNs136.wt (coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2)) η m 0 (logDef_38 η)) *
        (eq₂ * Real.log 2) + h * Fintype.card (σ₀ × Fin (r + 1)) * X →
    (10 * R + Θ ^ C) ^ 2 ≤ N'' → (N'' : ℝ) ≤ sc.T → N'' * (10 * (D + sc.T ^ c)) ≤ h * sc.T ^ 2 / 10 ^ 9 →
    0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ e → e ≤ 1 → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    0 ≤ δ₁ → 0 ≤ em → 0 ≤ h_step_hyp_51048 → h_step_hyp_51048 ≤ sc.T ^ (1 / 100 : ℝ) →
    CoreArithmeticStruct356 w sc h η (σ₀ × Fin (r + 1)) (2 ^ eq₂) (2 ^ e₃) (fun α => coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2))
      (fun α => IsLogLePred52 r η k₀ α.2) 0 (1 / 2) D R o ν e (3 * sc.n * Real.log sc.Y) U δ δ₁
      (sc.T ^ (1 / 1000 : ℝ)) h_step_hyp_51048 em →
    ∃ S : CoreArithmeticNs3078 w sc h η β r (σ₀ × Fin N'') (2 ^ eq₂) (2 ^ e₃) (fun α => IsCoreArithmeticLtPred46 r (g α.1.1) α.2) k₀
        (h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), AbelianHeightsNs136.wt (IsCoreArithmeticLtPred46 r (g α.1.1) α.2) η r 0
            ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
          C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T)
        (10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))))
        (C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))))
        (3 * sc.n * Real.log sc.Y) (U - C * r - c * Real.log sc.T) (10 * δ + ConvexMeasureNs1482.tendstoDef sc 9)
        (C * δ₁ + C * em + ConvexMeasureNs1482.tendstoDef sc 9) (sc.T ^ (1 / 1000 : ℝ)) (N'' * (10 * h_step_hyp_51048 + 300)) (10 * N'' * em),
      ∃ ζ : ∀ α : (σ₀ × Fin N'') × Fin (r + 1), ZmodLogZmodStruct w sc (2 ^ eq₂) ((IsCoreArithmeticLtPred46 r (g α.1.1) α.2).convex_measure_eq_lem_2594 h η),
        (∀ α, ConvexMeasureNs1482.AbsZmodStruct2 (ζ α)) ∧
        MatrixLinearExpansionNs S.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (ζ α).toConvexMeasureNs1988)
          ((10 * e + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)))) := by
  obtain ⟨h_step_hyp_17068, C₇, h_le_hyp_13794, h_le_hyp_10722⟩ := card_le_lem_742 hH
  refine ⟨h_step_hyp_17068, fun ce hce => ?_⟩
  obtain ⟨h_le_hyp_1694, h_step_hyp_2458⟩ := h_le_hyp_10722 ce hce
  refine ⟨10 * C₇ + 200, by linarith, fun C h_step_hyp_31332 => ?_⟩
  refine ⟨max (max (h_le_hyp_1694 + 1) 300) (⌈C₇⌉₊ + 2), fun cc hcc => ?_⟩
  have h_le_hyp_3386 : h_le_hyp_1694 + 1 ≤ cc := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcc
  have h_le_hyp_3922 : 300 ≤ cc := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcc
  have h_le_hyp_5252 : ⌈C₇⌉₊ + 2 ≤ cc := le_trans (le_max_right _ _) hcc
  intro Θ B x w sc h η β m r σ₀ _ _ g N'' eq₂ e₃ k₀ D R o ν e U δ δ₁ h_step_hyp_51048 em X
    hS hx hSt core_arithmetic_mem_lem_832 h_ne_zero_hyp_1696 h_le_hyp_2972 hr1 hrm hmn h_step_hyp_33998 h_le_hyp_860 coeff_ne_zero_of_val_lem hk₀ h_step_hyp_56180 hq hq₁ heq ArtinGaloisNs1956 h_step_hyp_51852 CoreArithmeticNs646 h_step_hyp_1760 MatrixLinearNs766 h_step_hyp_24056 h_ne_zero_hyp_1820 h_step_hyp_23806 h_eq_hyp_3928
    artin_galois_eq_lem_252 h_eq_hyp_8022 e0 e1 δ0 PolynomialRingsNs994 PolynomialRingsNs2000 h_step_hyp_49906 artin_galois_exists_lem_1028 h_step_hyp_49444 h_step_hyp_7298 hUp
  have h_le_hyp_7444 : h_le_hyp_1694 ≤ cc := by omega
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_hyp_1728 : (0 : ℝ) < sc.T := by linarith
  have hΘ : (100 : ℝ) ≤ Θ := hSt.ge
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_718 : ∀ k, k ≤ cc → Θ ^ k ≤ sc.T := fun k hk => (pow_le_pow_right₀ h_le_hyp_10286 hk).trans hSt.pow_le
  have prop_fld_1586 : Θ ≤ sc.T := by simpa using h_le_hyp_718 1 (by omega)
  have h_step_hyp_19836 : ∀ k, k ≤ cc → sc.T ^ k ≤ h := fun k hk => (pow_le_pow_right₀ val_fld_5822 hk).trans hS.prop_fld_1688
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := by simpa using h_step_hyp_19836 0 (by omega)
  have h_le_hyp_2020 : (0 : ℝ) < h := by linarith
  have h_le_hyp_4734 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_lt_hyp_1032 := hSt.coeff_eq_lem_930
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_sum_hyp_8 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 9 := by
    unfold ConvexMeasureNs1482.tendstoDef
    exact Real.rpow_nonneg h_lt_hyp_1728.le _
  set K : ℝ := (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) with hK
  have hK1 : (1 : ℝ) ≤ K := by
    have : 0 < Fintype.card (σ₀ × Fin (r + 1)) := Fintype.card_pos
    rw [hK]
    exact_mod_cast this
  have hcard : ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ) = N'' * K := by
    rw [hK]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  set a : ℝ := ((r : ℝ) + 1) * K with ha
  have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ a := by
    have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    exact one_le_mul_of_one_le_of_one_le this hK1
  have hsa : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr polynomial_rings_lt_lem_106
  have h_step_hyp_7288 := combinatorics_graph_prop_lem_1372 hx h_le_hyp_7444 hS
  have h_step_hyp_26848 : LogStruct h_le_hyp_1694 Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) :=
    { hSt with pow_le := (pow_le_pow_right₀ h_le_hyp_10286 h_le_hyp_7444).trans hSt.pow_le }
  have hq' : ((2 ^ e₃ : ℕ) : ℝ) * sc.T ^ 10 ≤ ((2 ^ eq₂ : ℕ) : ℝ) := by
    push_cast
    exact hq
  have h_step_hyp_27734 : sc.Y ^ sc.n * (h * sc.T) ^ h_le_hyp_1694 ≤ ((2 ^ e₃ : ℕ) : ℝ) := by
    push_cast
    rcases le_or_gt 0 (sc.Y ^ sc.n) with hY | hY
    · exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_4734 h_le_hyp_7444) hY).trans hq₁
    · have h1 : sc.Y ^ sc.n * (h * sc.T) ^ h_le_hyp_1694 < 0 := mul_neg_of_neg_of_pos hY (pow_pos (by linarith) _)
      have h2 : (0 : ℝ) ≤ 2 ^ e₃ := by positivity
      linarith
  have h_log_hyp_70 : Real.log ((2 ^ eq₂ : ℕ) : ℝ) ≤ Θ := by
    push_cast
    rw [Real.log_pow]
    exact heq
  have hrn : (r : ℝ) ≤ sc.n := le_trans (by exact_mod_cast hrm) hmn
  obtain ⟨h_step_hyp_38490, ζ, hζ, h_step_hyp_47996⟩ := h_step_hyp_2458 Θ B x w sc h η β m r σ₀ g (2 ^ eq₂) (2 ^ e₃) k₀ D R o ν e U δ δ₁
    (sc.T ^ (1 / 1000 : ℝ)) h_step_hyp_51048 em h_step_hyp_7288 h_step_hyp_26848 h_ne_zero_hyp_1696 h_le_hyp_2972 h_lt_hyp_1032 hSt.convex_measure_le_lem_2342 hr1 h_step_hyp_33998 h_le_hyp_860 hk₀ hmn h_step_hyp_56180 hq' h_step_hyp_27734 h_log_hyp_70
    ArtinGaloisNs1956 h_step_hyp_51852 coeff_ne_zero_of_val_lem hrn rfl CoreArithmeticNs646 h_step_hyp_1760 artin_galois_eq_lem_252 h_eq_hyp_8022 δ0 PolynomialRingsNs994 PolynomialRingsNs2000 h_step_hyp_49906 artin_galois_exists_lem_1028 h_step_hyp_49444 e0 e1 h_step_hyp_7298 hUp
  have h_le_hyp_9868 : (1 : ℝ) ≤ N'' := by
    have h1 : (0 : ℝ) ≤ Θ ^ C := Real.rpow_nonneg (by linarith) _
    exact (one_le_pow₀ (by linarith)).trans h_ne_zero_hyp_1820
  have hN1 : 1 ≤ N'' := by exact_mod_cast h_le_hyp_9868
  have hsN : 1 ≤ Real.sqrt N'' := Real.one_le_sqrt.mpr h_le_hyp_9868
  have h_le_hyp_15132 : Real.sqrt ((r + 1) * ((Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) : ℕ) : ℝ)) =
      Real.sqrt N'' * Real.sqrt a := by
    rw [hcard, ← Real.sqrt_mul (Nat.cast_nonneg _)]
    congr 1
    rw [ha]
    ring
  have h_eq_hyp_1778 : ConvexMeasureStruct30 (h * sc.T ^ 2) sc.T (1 / sc.T) := by
    have val_fld_1694 : sc.T ^ 6 ≤ h := h_step_hyp_19836 6 (by omega)
    have val_fld_5458 : (100 : ℝ) ^ 5 ≤ sc.T :=
      (pow_le_pow_left₀ (by norm_num) hΘ 5).trans (h_le_hyp_718 5 (by omega))
    have h_le_hyp_1080 : sc.T ≤ sc.T ^ 2 := le_self_pow₀ val_fld_5822 (by norm_num)
    have h_le_hyp_8220 : sc.T ^ 2 ≤ h * sc.T ^ 2 := le_mul_of_one_le_left (pow_nonneg h_lt_hyp_1728.le 2) h_step_hyp_26740
    refine ⟨by linarith, by norm_num at val_fld_5458 ⊢; linarith, by linarith, ?_, le_refl _, ?_, ⟨sc.ω, ?_⟩⟩
    · have witt_subspace_eq_lem_2668 : sc.T ^ 8 = sc.T ^ 6 * sc.T ^ 2 := by ring
      rw [witt_subspace_eq_lem_2668]
      exact mul_le_mul_of_nonneg_right val_fld_1694 (by positivity)
    · rw [div_le_one h_lt_hyp_1728]
      exact val_fld_5822
    · have e1 : h * sc.T ^ 2 ≤ (h * sc.T) ^ 2 := by
        calc h * sc.T ^ 2 ≤ h * (h * sc.T ^ 2) :=
              le_mul_of_one_le_left (mul_nonneg h_le_hyp_2020.le (pow_nonneg h_lt_hyp_1728.le 2)) h_step_hyp_26740
          _ = (h * sc.T) ^ 2 := by ring
      calc (h * sc.T ^ 2) ^ 140 ≤ ((h * sc.T) ^ 2) ^ 140 :=
            pow_le_pow_left₀ (mul_nonneg h_le_hyp_2020.le (pow_nonneg h_lt_hyp_1728.le 2)) e1 _
        _ = (h * sc.T) ^ 280 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ cc := pow_le_pow_right₀ h_le_hyp_4734 (by omega)
        _ ≤ sc.ω.Λ := hS.prop_fld_1558
  have h_le_hyp_1630 : 10 * R + Θ ^ C₇ ≤ sc.T := by
    set k := ⌈C₇⌉₊ with hk
    have schemes_curves_mem_lem_272 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
      rw [hk]
      exact (Nat.ceil_pos.mpr (by linarith)).ne')
    have p1 : Θ ^ C₇ ≤ Θ ^ (k + 1) := by
      calc Θ ^ C₇ ≤ Θ ^ ((k + 1 : ℕ) : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by push_cast; linarith [Nat.le_ceil C₇])
        _ = Θ ^ (k + 1) := Real.rpow_natCast _ _
    have p2 : Θ ^ 2 ≤ Θ ^ (k + 1) := pow_le_pow_right₀ h_le_hyp_10286 (by omega)
    have core_arithmetic_ne_zero_lem_70 : Θ ^ (k + 2) = Θ * Θ ^ (k + 1) := by ring
    have matrix_linear_le_lem_512 : Θ ^ (k + 2) ≤ sc.T := h_le_hyp_718 _ (by omega)
    have core_arithmetic_iff_lem_736 : 0 ≤ Θ ^ (k + 1) := by positivity
    have matrix_linear_eq_lem_10522 : 100 * Θ ≤ Θ ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hΘ (by linarith)
    have val_fld_5902 : 2 * Θ ^ (k + 1) ≤ Θ * Θ ^ (k + 1) := mul_le_mul_of_nonneg_right (by linarith) core_arithmetic_iff_lem_736
    linarith
  have h_mem_hyp_1210 : (10 * R + Θ ^ C₇) ^ 2 ≤ N'' := by
    have h1 : Θ ^ C₇ ≤ Θ ^ C := Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (by linarith)
    have h2 : 0 ≤ 10 * R + Θ ^ C₇ := by
      have := Real.rpow_nonneg (show (0 : ℝ) ≤ Θ by linarith) C₇
      linarith
    exact (pow_le_pow_left₀ h2 (by linarith) 2).trans h_ne_zero_hyp_1820
  have h_le_hyp_15154 : (N'' : ℝ) * (10 * (D + sc.T ^ h_le_hyp_1694)) ≤ h * sc.T ^ 2 / 10 ^ 9 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) h_eq_hyp_3928
    have := pow_le_pow_right₀ val_fld_5822 h_le_hyp_7444
    linarith
  have h_le_hyp_1528 : 0 ≤ sc.T ^ (-(9 / 10 : ℝ)) := Real.rpow_nonneg h_lt_hyp_1728.le _
  have h_step_hyp_47822 : sc.T ^ (-(9 / 10 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num)
  have h_le_hyp_1830 : o ≤ 1 := h_eq_hyp_8022.trans (Real.rpow_le_one_of_one_le_of_nonpos val_fld_5822 (by norm_num))
  have h_sqrt_le_hyp_46 : 1 ≤ C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have : C₇ * Real.sqrt a ≥ 1 := one_le_mul_of_one_le_of_one_le h_le_hyp_13794 hsa
    rw [ha, hK] at this
    linarith
  have h_le_hyp_9512 : 0 ≤ 10 * δ + ConvexMeasureNs1482.tendstoDef sc 9 := by linarith
  have h_le_hyp_13526 : 0 ≤ C₇ * δ₁ + C₇ * em + ConvexMeasureNs1482.tendstoDef sc 9 := by
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) h_step_hyp_49906
    have := mul_nonneg (by linarith : (0 : ℝ) ≤ C₇) artin_galois_exists_lem_1028
    linarith
  obtain ⟨I', hI'⟩ := CoreArithmeticNs3078.card_eq_lem_300 h_eq_hyp_1778 N'' hN1 h_le_hyp_1630 h_step_hyp_23806 h_le_hyp_15154 h_mem_hyp_1210 h_sqrt_le_hyp_46 h_le_hyp_9512 h_le_hyp_13526 h_step_hyp_38490
  have hW : 10 * (∑ α : σ₀ × Fin (r + 1), AbelianHeightsNs136.wt (coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2)) η m 0 (logDef_38 η)) =
      ∑ α : σ₀ × Fin (r + 1), AbelianHeightsNs136.wt (IsCoreArithmeticLtPred46 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    exact log_eq_lem_158 h_lt_hyp_1032 hr1 hrm (fun k => h_step_hyp_33998.1 α.1 k) (combinatorics_graph_ne_zero_lem_294 h_lt_hyp_1032 h_step_hyp_33998 α.1)
      (Nat.lt_succ_iff.mp α.2.isLt)
  have hsum : (∑ α : (σ₀ × Fin N'') × Fin (r + 1), AbelianHeightsNs136.wt (IsCoreArithmeticLtPred46 r (g α.1.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) =
      N'' * ∑ α : σ₀ × Fin (r + 1), AbelianHeightsNs136.wt (IsCoreArithmeticLtPred46 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉ :=
    combinatorics_graph_prop_of_sum_lem_28 (fun α => AbelianHeightsNs136.wt (IsCoreArithmeticLtPred46 r (g α.1) α.2) η r 0 ⌈Real.log 1.9 / η⌉) N''
  set Wo := ∑ α : σ₀ × Fin (r + 1), AbelianHeightsNs136.wt (coreArithmeticDef_1882 (IsCoreArithmeticLtPred40 r (g α.1) α.2) (1 / 2)) η m 0 (logDef_38 η) with h_eq_hyp_8942
  have h_log_le_hyp_354 : sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ 2 * h := by
    have e1 : h * sc.T ^ 2 = (h * sc.T) * sc.T := by ring
    have e2 : Real.log (h * sc.T ^ 2) = Real.log (h * sc.T) + Real.log sc.T := by
      rw [e1, Real.log_mul (by positivity) (by positivity)]
    have matrix_linear_eq_lem_9940 : Real.log sc.T ≤ sc.T := by
      have := Real.log_le_sub_one_of_pos h_lt_hyp_1728
      linarith
    have matrix_linear_eq_lem_662 : Real.log (h * sc.T ^ 2) ≤ 2 * sc.T := by
      rw [e2]
      linarith [hSt.hT]
    have matrix_linear_eq_lem_8308 : sc.T ^ 6 ≤ h := h_step_hyp_19836 6 (by omega)
    calc sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤ sc.T ^ 5 * (2 * sc.T) :=
          mul_le_mul_of_nonneg_left matrix_linear_eq_lem_662 (by positivity)
      _ = 2 * sc.T ^ 6 := by ring
      _ ≤ 2 * h := by linarith
  have hD' : (N'' : ℝ) * (10 * (D + sc.T ^ h_le_hyp_1694)) + sc.T ^ 5 * Real.log (h * sc.T ^ 2) ≤
      h * (∑ α : (σ₀ × Fin N'') × Fin (r + 1), AbelianHeightsNs136.wt (IsCoreArithmeticLtPred46 r (g α.1.1) α.2) η r 0
          ⌈Real.log 1.9 / η⌉) * (eq₂ * Real.log 2) +
        C * h * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1)) * (X + 1) := by
    rw [hsum, hcard, ← hW]
    exact combinatorics_graph_le_lem_2774 h_le_hyp_9868 hK1 h_le_hyp_2020.le MatrixLinearNs766 h_le_hyp_13794 h_step_hyp_31332 h_step_hyp_24056 (h_step_hyp_19836 h_le_hyp_1694 (by omega)) h_log_le_hyp_354
  have h_eq_hyp_2992 : 10 * Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) +
      (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) * Real.log sc.T := by
    rw [h_le_hyp_15132]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have inner : C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 ≤ C₇ * Real.sqrt a + 20 * Real.sqrt a := by
      linarith
    have h_le_hyp_12578 : 0 ≤ Real.sqrt N'' := Real.sqrt_nonneg _
    calc 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1) * Real.log sc.T
        ≤ 10 * Real.sqrt N'' * (C₇ * Real.sqrt a + 20 * Real.sqrt a) * Real.log sc.T := by
          apply mul_le_mul_of_nonneg_right _ h_log_height_hyp_12
          exact mul_le_mul_of_nonneg_left inner (by linarith)
      _ = (10 * C₇ + 200) * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T := by ring
      _ ≤ C * (Real.sqrt N'' * Real.sqrt a) * Real.log sc.T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_hyp_31332 (by positivity)) h_log_height_hyp_12
  have h_exists_hyp_350 : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) + 1 / sc.T ≤
      10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) := by
    have linear_recurrence_eq_lem_486 : sc.T ^ (-1 : ℝ) ≤ sc.T ^ (-(9 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    have linear_recurrence_eq_lem_500 : 1 / sc.T = sc.T ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, one_div]
    have linear_recurrence_eq_lem_320 : sc.T ^ (-(9 / 10 : ℝ)) ≤ Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := le_mul_of_one_le_left h_le_hyp_1528 hsN
    have e1 : Real.sqrt N'' * (10 * o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ)) := by ring
    have e2 : 10 * Real.sqrt N'' * (o + sc.T ^ (-(9 / 10 : ℝ))) =
        10 * (Real.sqrt N'' * o) + 10 * (Real.sqrt N'' * sc.T ^ (-(9 / 10 : ℝ))) := by ring
    rw [e1, e2, linear_recurrence_eq_lem_500]
    linarith
  have h_le_hyp_1062 : Real.sqrt N'' * (C₇ * Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ))) ≤
      C * Real.sqrt ((r + 1) * Fintype.card ((σ₀ × Fin N'') × Fin (r + 1))) := by
    rw [h_le_hyp_15132]
    have e0 : Real.sqrt ((r + 1) * (Fintype.card (σ₀ × Fin (r + 1)) : ℝ)) = Real.sqrt a := by rw [ha, hK]
    rw [e0]
    have h0 : 0 ≤ Real.sqrt N'' * Real.sqrt a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have h1 := mul_le_mul_of_nonneg_right (show C₇ ≤ C by linarith) h0
    linarith
  have hUt : U - C * r - cc * Real.log sc.T ≤ U - C₇ * r - h_le_hyp_1694 * Real.log sc.T := by
    have h1 : C₇ * r ≤ C * r :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    have h2 : (h_le_hyp_1694 : ℝ) * Real.log sc.T ≤ cc * Real.log sc.T :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_7444) h_log_height_hyp_12
    linarith
  have h_le_hyp_690 : C₇ * δ₁ + C₇ * em + ConvexMeasureNs1482.tendstoDef sc 9 ≤ C * δ₁ + C * em + ConvexMeasureNs1482.tendstoDef sc 9 := by
    have h1 : C₇ * δ₁ ≤ C * δ₁ := mul_le_mul_of_nonneg_right (by linarith) h_step_hyp_49906
    have h2 : C₇ * em ≤ C * em := mul_le_mul_of_nonneg_right (by linarith) artin_galois_exists_lem_1028
    linarith
  have h_le_hyp_458 : (N'' : ℝ) * (10 * em) ≤ 10 * N'' * em := le_of_eq (by ring)
  obtain ⟨I'', h_step_hyp_60338⟩ := core_arithmetic_prop_lem_3264 I' hD' h_eq_hyp_2992 h_exists_hyp_350 h_le_hyp_1062 hUt (le_refl _) h_le_hyp_690 (le_refl _) h_le_hyp_458
  refine ⟨I'', fun α => ζ (α.1.1, α.2), fun α => hζ _, ?_⟩
  rw [h_step_hyp_60338]
  have h_step_hyp_11710 : 0 ≤ (10 * e + ConvexMeasureNs1482.tendstoDef sc 9) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hfin := hI' ζ _ h_step_hyp_11710 h_step_hyp_47996
  convert hfin using 1
  rw [hcard, Real.sqrt_mul (Nat.cast_nonneg _), hK]
  ring

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800
