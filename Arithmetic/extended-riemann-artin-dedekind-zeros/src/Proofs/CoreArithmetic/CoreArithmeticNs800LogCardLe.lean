module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.CombinatoricsGraph.CoreArithmeticNs130LogCardLePart2
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmetic1774
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmetic3282
public import Proofs.CoreArithmetic.CoreArithmeticNs800CoreArithmeticEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs580CombinatoricsGraph896
public import Proofs.CoreArithmetic.CoreArithmeticNs96CoreArithmetic3648

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168

open Classical

theorem log_card_le_lem_288 (hH : IsExpGaloisExistsPred) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∀ cp : ℝ, 0 < cp →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N₀ κ : ℕ) (E ρ o ε U δ : ℝ),
    ConvexMeasureNs1532.LogStruct46 ce c B x sc h → 1 ≤ x → sc.n = n → LogStruct c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → ConvexMeasureNs1968 η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) → ((N₀ * κ : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side →
    side * Real.log 2 ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side →
    η ≤ (side * Real.log 2) ^ (-3 : ℝ) → 0 ≤ E →
    ((N₀ * κ : ℕ) : ℝ) * (h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) +
      h * (Fintype.card Λ * (m + 1)) * E) ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    IsConvexMeasurePropPred38 w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (CoreArithmeticStruct474 w sc h η ((ArtinGaloisNs2458 m r Λ × Fin N₀) × Fin κ) (fun α => coreArithmeticDef_914 f α.1.1) (2 ^ side)
      (h * (∑ α : (ArtinGaloisNs2458 m r Λ × Fin N₀) × Fin κ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f α.1.1)) η m 0 (logDef_38 η)) *
          (side * Real.log 2) +
        h * Fintype.card ((ArtinGaloisNs2458 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε)
      (Θ ^ C * ((N₀ * κ : ℕ) : ℝ)) (sqrtDef_8 N₀ κ sc.T o) (C * ε + ConvexMeasureNs1482.tendstoDef sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + ConvexMeasureNs1482.tendstoDef sc 9)) := by
  obtain ⟨h_step_hyp_17068, hK⟩ := ArtinDedekindLSeries.CoreArithmeticNs130.log_card_le_lem_96 hH
  refine ⟨h_step_hyp_17068, fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK2⟩ := hK cp hcp
  refine ⟨C₁, hC₁, fun C hC => ?_⟩
  obtain ⟨c₁, h_mvpoly_poly_eq_hyp_2⟩ := hK2 ce hce
  refine ⟨max c₁ 1, fun c hc => ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N₀ κ E ρ o ε U δ hs hx hn hS h_finrank_le_hyp h_step_hyp_45724 hrm hmn hW hf h_le_hyp_13366 h_step_hyp_44056
    he h_step_hyp_57774 hY hη hE h_step_hyp_35682 hρ hε0 prop_fld_734 h_le_hyp_1724 h_le_hyp_1830 hδ val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_41950
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have h_ne_zero_hyp_1604 : (c₁ : ℝ) ≤ c := by exact_mod_cast hc1
  have hcone : 1 ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨h_le_hyp_13692, h_eq_hyp_1070, -, -, -⟩ := log_exp_le_lem_172 hs hS hcone
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_13692
  have h_step_hyp_26740 : (1 : ℝ) ≤ h := le_trans val_fld_5822 h_eq_hyp_1070
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ h := le_trans zero_le_one h_step_hyp_26740
  have h_mem_hyp_2814 : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.ge
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_hyp_250 : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg h_mem_hyp_2814
  have hs₁ := ArtinDedekindLSeries.CutOutInWeight.CoreArithmeticNs96.core_arithmetic_prop_lem_3648 hx hc1 hs
  have hS₁ := core_arithmetic_prop_lem_1844 hS hc1 le_rfl ((pow_le_pow_right₀ h_le_hyp_10286 hc1).trans hS.pow_le) hS.names
  have h_log_le_hyp_582 : (c₁ : ℝ) * Real.log (h * sc.T) ≤ n := le_trans (mul_le_mul_of_nonneg_right h_ne_zero_hyp_1604 h_log_hyp_250) h_finrank_le_hyp
  have h_eq_hyp_166 : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₁ ≤ 2 ^ side :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_mem_hyp_2814 hc1)
      (pow_nonneg (le_trans zero_le_one (artin_galois_le_lem_3090 hs)) _)) hY
  have h_eq_zero_hyp_64 : (((N₀ * κ : ℕ) : ℝ)) * logCardSumDef_2 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 :=
    le_trans (mul_le_mul_of_nonneg_left (ArtinDedekindLSeries.CoreArithmeticNs130.CombinatoricsGraphNs580.card_le_of_log_lem f E infPlaceFinPlaceDiscrDef hS.coeff_eq_lem_930 hS.convex_measure_le_lem_2342 he)
      (Nat.cast_nonneg _)) h_step_hyp_35682
  obtain ⟨S⟩ := h_mvpoly_poly_eq_hyp_2 Θ B x w sc h η n m r Λ f e₀ side (N₀ * κ) E ρ o ε U δ hs₁ hn hS₁ h_log_le_hyp_582 h_step_hyp_45724 hrm hmn hW hf
    h_le_hyp_13366 h_step_hyp_44056 he h_step_hyp_57774 h_eq_hyp_166 hη hE h_eq_zero_hyp_64 hρ hε0 prop_fld_734 h_le_hyp_1724 h_le_hyp_1830 hδ val_fld_4958 polynomial_rings_le_lem_644 h_step_hyp_41950
  let e : (ArtinGaloisNs2458 m r Λ × Fin N₀) × Fin κ ≃ ArtinGaloisNs2458 m r Λ × Fin (N₀ * κ) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)
  obtain ⟨S'⟩ := core_arithmetic_eq_lem_19270 e S
  have hsum : ∑ α : (ArtinGaloisNs2458 m r Λ × Fin N₀) × Fin κ, AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f α.1.1)) η m 0 (logDef_38 η) =
      ∑ β : ArtinGaloisNs2458 m r Λ × Fin (N₀ * κ), AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f β.1)) η m 0 (logDef_38 η) :=
    Equiv.sum_comp e (fun β : ArtinGaloisNs2458 m r Λ × Fin (N₀ * κ) => AbelianHeightsNs136.wt (AbelianHeightsNs136.IsCoreArithmeticLtPred22 (coreArithmeticDef_914 f β.1)) η m 0 (logDef_38 η))
  have hQ : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  have hcard : (Fintype.card ((ArtinGaloisNs2458 m r Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (r + 1) * N₀ * κ := by
    simp only [Fintype.card_prod, Fintype.card_fin, card_eq_lem_160 m r Λ hrm]
    push_cast
    ring
  have h_mem_hyp_2698 : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have hX : C₁ * h * Fintype.card (Λ × Fin (m + 1)) * ((N₀ * κ : ℕ) : ℝ) *
        (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * Fintype.card ((ArtinGaloisNs2458 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε := by
    have hr1 : (0 : ℝ) < r + 1 := by positivity
    have hrhs : h * Fintype.card ((ArtinGaloisNs2458 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε =
        C * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
      rw [hcard]
      unfold X₁
      field_simp
    rw [hrhs, h_mem_hyp_2698]
    push_cast
    have hnn : 0 ≤ h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
      positivity
    calc _ = C₁ * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hnn
  have hR : Θ ^ C₁ * ((N₀ * κ : ℕ) : ℝ) ≤ Θ ^ C * ((N₀ * κ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 hC) (Nat.cast_nonneg _)
  have ho : Real.sqrt ((N₀ * κ : ℕ) : ℝ) * o + sc.T ^ (-(9 / 10 : ℝ)) ≤ sqrtDef_8 N₀ κ sc.T o := by
    unfold sqrtDef_8
    push_cast
    exact le_rfl
  have h_le_hyp_14570 : C₁ * ε + ConvexMeasureNs1482.tendstoDef sc 9 ≤ C * ε + ConvexMeasureNs1482.tendstoDef sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hε0) le_rfl
  have h_mem_hyp_3756 : C₁ * δ + ConvexMeasureNs1482.tendstoDef sc 9 ≤ C * δ + ConvexMeasureNs1482.tendstoDef sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hδ) le_rfl
  have hU : U - side * Real.log 2 - c * Real.log sc.T ≤ U - side * Real.log 2 - c₁ * Real.log sc.T :=
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_right h_ne_zero_hyp_1604 h_log_height_hyp_12)
  exact core_arithmetic_nonempty_lem_12 S' (by rw [hsum]; first | exact add_le_add le_rfl hX | linarith [hX]) hR ho h_le_hyp_14570 hU h_mem_hyp_3756

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs800
