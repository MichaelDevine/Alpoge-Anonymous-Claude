module

public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1188CoreArithmetic3914
public import Proofs.CoreArithmetic.CoreArithmeticNs1188CardLe1232
public import Proofs.CombinatoricsGraph.CoreArithmeticNs1188CombinatoricsGraph1564

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs1988

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem core_arithmetic_le_lem_4212 {r : ℕ} {C δ o Θ A s : ℝ} (h1r : 1 ≤ r) (val_fld_5594 : 1 ≤ C) (prop_fld_1244 : 0 ≤ δ) (h_le_hyp_1724 : 0 ≤ o)
    (h_le_hyp_4388 : 100 ≤ Θ) (hs : 0 ≤ s) :
    (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) + 2 * 0 ≤
      (C * δ + C * r ^ 2 * o + Θ ^ (-A)) * s := by
  have h_le_hyp_6660 : (0 : ℝ) < Θ := lt_of_lt_of_le (by norm_num) h_le_hyp_4388
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast h1r
  have hA : Θ ^ (-(A + 1)) ≤ Θ ^ (-A) / 100 := by
    rw [show -(A + 1) = -A + -1 by ring, Real.rpow_add h_le_hyp_6660, Real.rpow_neg_one, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) h_le_hyp_4388) (Real.rpow_pos_of_pos h_le_hyp_6660 _).le
  have h_eq_hyp_6110 : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos h_le_hyp_6660 _).le
  have hp : 0 ≤ Θ ^ (-A) := (Real.rpow_pos_of_pos h_le_hyp_6660 _).le
  have h_le_hyp_5898 : 0 ≤ (10 * r : ℝ)⁻¹ := by positivity
  have h_le_hyp_9910 : (10 * r : ℝ)⁻¹ ≤ 1 / 10 := by
    rw [one_div]; exact inv_anti₀ (by norm_num) (by nlinarith)
  have artin_galois_eq_lem_6348 : (10 * r : ℝ)⁻¹ * (C * r * δ) ≤ C * δ := by
    have : (10 * r : ℝ)⁻¹ * (C * r * δ) = C * δ / 10 := by field_simp
    rw [this]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ C) prop_fld_1244]
  have core_arithmetic_eq_of_matrix_lem_356 : (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) ≤ C * r ^ 2 * o := by
    have hp2 : 0 ≤ C * r ^ 2 * o := by positivity
    nlinarith
  have h_le_hyp_918 : (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1))) ≤ Θ ^ (-A) := by nlinarith
  have e1 : (10 * r : ℝ)⁻¹ * ((C * r * δ + C * r ^ 2 * o + Θ ^ (-(A + 1))) * s + 2 * (Θ ^ (-(A + 1)) * s)) +
      2 * 0 = ((10 * r : ℝ)⁻¹ * (C * r * δ) + (10 * r : ℝ)⁻¹ * (C * r ^ 2 * o) +
        (10 * r : ℝ)⁻¹ * (3 * Θ ^ (-(A + 1)))) * s := by ring
  rw [e1]
  exact mul_le_mul_of_nonneg_right (by linarith) hs

theorem card_le_lem_876 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ,
    ∀ C : ℝ, C₀ ≤ C → ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (CoreArithmeticNs286 : ℕ) (D R o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → LogStruct c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → IsExpNeZeroPred η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ CoreArithmeticNs286 →
    (CoreArithmeticNs286 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ S : CoreArithmeticStruct474 w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
    ∀ (Q₀ : ℕ) [NeZero Q₀], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₀ →
      Real.log Q₀ ≤ U - C * sc.n - c * Real.log sc.T + 5 * Real.log sc.T →
    ∀ J₀ : ∀ α : σ₀ × Fin (r + 1), w.ConvexMeasureNs1206 sc Q₀ ((IsCoreArithmeticLtPred40 r (g α.1) α.2).convex_measure_eq_lem_2594 h η),
      Le (IsZmodZmodEqPred20 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988)
        (coreArithmeticDef_2248 r S.st.y q' (Real.toNNReal (2 / 5 * h)) CoreArithmeticNs286)
        ((C * δ + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨h_step_hyp_12234, hP0⟩ := CoreArithmeticNs1188.log_card_le_lem_276 hH
  obtain ⟨h_step_hyp_47088, h_eq_hyp_4996⟩ := CoreArithmeticNs1188.card_le_lem_1232 hH hT
  obtain ⟨h_step_hyp_40376, hId⟩ := CoreArithmeticNs1188.card_le_lem_108 hH hT
  refine ⟨max h_step_hyp_12234 (max h_step_hyp_47088 h_step_hyp_40376), fun ce hce => ?_⟩
  have h_le_hyp_148 : h_step_hyp_12234 ≤ ce := le_trans (le_max_left _ _) hce
  have h_le_hyp_7268 : h_step_hyp_47088 ≤ ce := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hce
  have h_le_hyp_8636 : h_step_hyp_40376 ≤ ce := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hce
  obtain ⟨C1, hP0⟩ := hP0 ce h_le_hyp_148
  obtain ⟨ArtinGaloisNs674, h_eq_hyp_4996⟩ := h_eq_hyp_4996 ce h_le_hyp_7268
  refine ⟨max C1 (max ArtinGaloisNs674 1), fun C hC A => ?_⟩
  have val_fld_5610 : C1 ≤ C := le_trans (le_max_left _ _) hC
  have val_fld_1540 : ArtinGaloisNs674 ≤ C := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hC
  have val_fld_5594 : (1 : ℝ) ≤ C := le_trans ((le_max_right _ _).trans (le_max_right _ _)) hC
  obtain ⟨c1, hP0⟩ := hP0 C val_fld_5610
  obtain ⟨c2, h_eq_hyp_4996⟩ := h_eq_hyp_4996 C val_fld_1540 (A + 1)
  obtain ⟨matrix_linear_eq_lem_12938, hId⟩ := hId ce h_le_hyp_8636 (A + 1)
  refine ⟨max c1 (max c2 (max matrix_linear_eq_lem_12938 3000)), fun c hc => ?_⟩
  have hc1 : c1 ≤ c := le_trans (le_max_left _ _) hc
  have norm_le_lem_26 : c2 ≤ c := le_trans ((le_max_left _ _).trans (le_max_right _ _)) hc
  have hc3 : matrix_linear_eq_lem_12938 ≤ c := le_trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  have h_eq_hyp_1426 : 3000 ≤ c := le_trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) hc
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 h1r hrm hmn h_step_hyp_33998 h_lt_hyp_1032 h_le_hyp_6070 h_card_le_hyp_322 hlq hq'
    h_le_hyp_8984 h_le_hyp_6664 hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_56632 S Q₀ _ h_step_hyp_43780 h_step_hyp_20324 h_step_hyp_36146 J₀
  obtain ⟨Q₁, h_step_hyp_26374, h_step_hyp_13452, h_step_hyp_31858, h_step_hyp_44970, h_step_hyp_50720, h_step_hyp_27584, ⟨J⟩⟩ := hP0 c hc1 Θ B x w sc h η m r σ₀ g q q' U h_step_hyp_62178
    h_step_hyp_55878 h1r hrm hmn h_step_hyp_33998 hlq hq' val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_56632 Q₀ h_step_hyp_43780 h_step_hyp_20324 h_step_hyp_36146
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.artin_galois_le_lem_1846
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) sc.artin_galois_le_lem_1846
  have h_step_hyp_26740 : sc.T ≤ h := le_trans (le_self_pow₀ val_fld_5822 (by omega)) h_step_hyp_62178.prop_fld_1688
  have infPlaceFinPlaceDiscrDef : 0 < h := lt_of_lt_of_le val_fld_2864 h_step_hyp_26740
  have val_fld_2938 : h ≤ sc.G := by
    have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := by nlinarith
    calc h ≤ h * sc.T := le_mul_of_one_le_right infPlaceFinPlaceDiscrDef.le val_fld_5822
      _ ≤ (h * sc.T) ^ c := le_self_pow₀ h_mem_hyp_2814 (by omega)
      _ ≤ sc.G := h_step_hyp_62178.prop_fld_2206
  have h_ne_zero_hyp_1506 : 0 < sc.G := lt_of_lt_of_le infPlaceFinPlaceDiscrDef val_fld_2938
  set R' : ℕ := ⌈2 / 5 * h * sc.G ^ 2⌉₊ with h_step_hyp_42748
  have h_le_hyp_4870 : 2 / 5 * h * sc.G ^ 2 ≤ R' := Nat.le_ceil _
  have h_le_hyp_972 : (R' : ℝ) ≤ sc.G ^ 4 := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 / 5 * h * sc.G ^ 2 by positivity)
    have h_le_hyp_64 : (100 : ℝ) ≤ sc.G := le_trans sc.artin_galois_le_lem_1846 (h_step_hyp_26740.trans val_fld_2938)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right val_fld_2938 (by positivity)
        _ = sc.G ^ 3 := by ring
    have h3 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    have h4 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    nlinarith
  have h_step_hyp_62220 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ :=
    hq'.trans (le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ val_fld_5822)) h_step_hyp_43780)
  have hle := h_eq_hyp_4996 c norm_le_lem_26 Θ B x w sc h η m r σ₀ g q q' CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 h1r hrm hmn h_step_hyp_33998 h_lt_hyp_1032 h_le_hyp_6070 h_card_le_hyp_322 hlq
    hq' h_le_hyp_8984 h_le_hyp_6664 hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_56632 S Q₀ Q₁ h_step_hyp_43780 h_step_hyp_13452 h_step_hyp_31858 h_step_hyp_44970 h_step_hyp_50720
    h_step_hyp_27584 J R' h_le_hyp_4870 h_le_hyp_972
  have h_step_hyp_47996 := hId c hc3 Θ B x w sc h η m r σ₀ g h_step_hyp_62178 h_step_hyp_55878 h1r hrm hmn h_step_hyp_33998 h_step_hyp_56632 coeff_ne_zero_of_val_lem Q₁ Q₀ h_step_hyp_31858 h_step_hyp_27584
    h_step_hyp_62220 J J₀ R' h_le_hyp_4870 h_le_hyp_972
  have h1 := convex_measure_prop_lem_472 hle h_step_hyp_47996
  have h2 := convex_measure_eq_lem_1682 h1 (10 * r : ℝ≥0)⁻¹
  have hr0 : (10 * r : ℝ≥0) ≠ 0 := by
    have : (1 : ℝ≥0) ≤ r := by exact_mod_cast h1r
    positivity
  have h3 : MatrixLinearExpansionNs (((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988).smul (10 * r : ℝ≥0)).smul (10 * r : ℝ≥0)⁻¹)
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J₀ α).toArtinGaloisNs814.toConvexMeasureNs1988) 0 := by
    intro X hX
    show dist ((10 * r : ℝ≥0)⁻¹ • ((10 * r : ℝ≥0) • _)) _ ≤ 0
    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul, dist_self]
  have h4 := convex_measure_prop_lem_472 h2 h3
  refine polynomial_rings_prop_lem_1776 h4 ?_
  have hinv : (((10 * r : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (10 * r : ℝ)⁻¹ := by push_cast; ring
  rw [hinv]
  exact core_arithmetic_le_lem_4212 h1r val_fld_5594 prop_fld_1244 h_le_hyp_1724 h_step_hyp_55878.ge (Real.sqrt_nonneg _)

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs1988
