module
public import Proofs.CoreArithmetic.CoreArithmeticNs130CoreArithmeticLt
public import Proofs.ArtinGalois.ArtinDedekindLSeriesConvexMeasureNs30
public import Proofs.CoreArithmetic.ConvexMeasureNs1532LogStruct46
public import Proofs.ArtinGalois.ArtinDedekindLSeriesGaloisEq4
public import Proofs.ConvexMeasure.TensorLiouvilleNs168Log38
public import Proofs.ConvexMeasure.MatrixLinearNs28LogExistsPred12
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs522ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs236SumLe1180
public import Proofs.CoreArithmetic.CoreArithmeticNs3294SqrtLe208
public import Proofs.ConvexMeasure.CoreArithmeticNs32ConvexMeasureLog
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq


@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3944

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.TensorLiouvilleNs168 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.ConvexMeasureNs188

open Classical

set_option maxHeartbeats 800000 in
theorem combinatorics_graph_le_lem_3190 (hH : IsExpGaloisExistsPred) (hT : ArtinDedekindLSeries.MatrixLinearNs28.IsLogExistsPred12) : ∃ h_step_hyp_17068 : ℕ, ∀ ce : ℕ, h_step_hyp_17068 ≤ ce → ∃ C₀ : ℝ,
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
    ∀ (Q₀ Q₁ : ℕ) [NeZero Q₀] [NeZero Q₁], (q' : ℝ) * sc.T ^ 10 ≤ Q₀ → (q : ℝ) * sc.T ^ 10 ≤ Q₁ →
      (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ → 3 * sc.n * Real.log sc.Y ≤ Real.log Q₁ → Real.log Q₁ ≤ U →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ J : ∀ a : σ₀, w.ConvexMeasureNs1206 sc Q₁ ((AbelianHeightsNs136.IsCoreArithmeticLtPred22 (g a)).convex_measure_eq_lem_2594 h η),
    ∀ R' : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R' → (R' : ℝ) ≤ sc.G ^ 4 →
    ∀ v : Node2, (v = some (-1) ∨ v = some (-2) ∨ v = none) →
      Le (IsZmodZmodEqPred20 (Q := fun _ : σ₀ × Fin (r + 1) => Q₀) (q := fun _ => q'))
        (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => Q₀) v 0 (coreArithmeticDef_846 r (ConvexMeasureNs1988.coreArithmeticDef_34 fun a => (J a).toArtinGaloisNs814.toConvexMeasureNs1988)))) (ConvexMeasureNs1988.smul (mvpolyPolyDef_574 v) (CoreArithmeticNs32.wittSubspaceDef_20 (fun _ : σ₀ × Fin (r + 1) => q') v 0 (coreArithmeticDef_846 r S.st.y)))
        ((C * r * δ + C * r ^ 2 * o) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 3 + Θ ^ (-A) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) / 10) := by
  refine ⟨0, fun ce _ => ⟨12, fun C hC A => ?_⟩⟩
  obtain ⟨c₁, hc₁⟩ := CoreArithmeticNs3294.sqrt_le_lem_208 A
  refine ⟨max c₁ 1000, fun c hc => ?_⟩
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ CoreArithmeticNs286 D R o ε U δ h_step_hyp_62178 h_step_hyp_55878 hr1 hrm hmn h_step_hyp_33998 h_lt_hyp_1032 h_le_hyp_6070 h_step_hyp_62604 h_log_hyp_70 hq'
    h_le_hyp_8984 h_le_hyp_6664 hε0 prop_fld_734 hD0 hD1 hR1 coeff_ne_zero_of_val_lem h_le_hyp_1724 h_le_hyp_1830 prop_fld_1244 val_fld_4958 polynomial_rings_le_lem_644 hT S Q₀ Q₁ _ _ h_step_hyp_43780 hQ₁ h_step_hyp_22836 hlo h_step_hyp_22540 h_log_hyp_64 J R' h_le_hyp_4870
    h_le_hyp_972 v core_arithmetic_eq_lem_15176
  have hΘ : 100 ≤ Θ := h_step_hyp_55878.ge
  have h_eq_hyp_7168 : Θ ^ c ≤ sc.T := h_step_hyp_55878.pow_le
  have h_card_le_hyp_364 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ Θ := h_step_hyp_55878.names
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) ≤ sc.T := by linarith
  have h_le_hyp_8238 : (1000 : ℝ) ≤ c := by exact_mod_cast le_trans (le_max_right c₁ 1000) hc
  have prop_fld_1586 : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0] at h_le_hyp_8238
      norm_num at h_le_hyp_8238
    have h1 : Θ ≤ sc.T ^ ((c : ℝ)⁻¹) := by
      calc Θ = (Θ ^ c) ^ ((c : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast (by linarith) hc0).symm
        _ ≤ sc.T ^ ((c : ℝ)⁻¹) := Real.rpow_le_rpow (pow_nonneg (by linarith) _) h_eq_hyp_7168 (by positivity)
    refine le_trans h1 (Real.rpow_le_rpow_of_exponent_le val_fld_5822 ?_)
    rw [one_div]
    exact inv_anti₀ (by norm_num) h_le_hyp_8238
  have h_step_hyp_58010 : (0 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg val_fld_2864 _
  have h_step_hyp_11878 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    have := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num : (1 / 1000 : ℝ) ≤ 1)
    rwa [Real.rpow_one] at this
  have hcard : Fintype.card (σ₀ × Fin (r + 1)) = Fintype.card σ₀ * (r + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
  have h_lt_hyp_774 : 0 < Fintype.card σ₀ := Fintype.card_pos
  have hrM : r + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [hcard]
    exact Nat.le_mul_of_pos_left (r + 1) h_lt_hyp_774
  have h_mem_hyp_2508 : Fintype.card σ₀ ≤ Fintype.card (σ₀ × Fin (r + 1)) := by
    rw [hcard]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos r)
  have h_step_hyp_29554 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans h_card_le_hyp_364 prop_fld_1586
  have h_card_le_hyp_176 : (Fintype.card σ₀ : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := by exact_mod_cast h_mem_hyp_2508
  have h_card_le_hyp_174 : (r : ℝ) + 1 ≤ Fintype.card (σ₀ × Fin (r + 1)) := by exact_mod_cast hrM
  have h_step_hyp_59844 : (Fintype.card σ₀ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := le_trans h_card_le_hyp_176 h_step_hyp_29554
  have h_log_le_hyp_458 : Real.log Q₁ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have h_eq_hyp_6140 : 0 ≤ Real.log Q₁ := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne Q₁)
  have prop_fld_1538 : (0 : ℝ) ≤ Fintype.card (σ₀ × Fin (r + 1)) := Nat.cast_nonneg _
  have h1 := S.abv (fun _ => Q₁) (fun _ => hQ₁) (fun _ => ⟨hlo, h_step_hyp_22540⟩) J
  have h2 := CombinatoricsGraphNs522.convex_measure_le_lem_2798 r prop_fld_1244 h1
  have hS' : (Fintype.card σ₀ : ℝ) * Real.log Q₁ ≤ Fintype.card (σ₀ × Fin (r + 1)) * sc.T ^ (1 / 1000 : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right h_card_le_hyp_176 h_eq_hyp_6140) (mul_le_mul_of_nonneg_left h_log_le_hyp_458 prop_fld_1538)
  have absDef_164 := ConvexMeasureNs236.sqrt_card_eq_of_log_lem hT r h_step_hyp_59844 h_log_le_hyp_458 J hS'
  have hv' : ∀ u : ℤ, v = some u → |u| ≤ 2 := by
    intro u hu
    rcases core_arithmetic_eq_lem_15176 with h' | h' | h'
    · rw [h'] at hu
      cases hu
      norm_num
    · rw [h'] at hu
      cases hu
      norm_num
    · rw [h'] at hu
      cases hu
  have h_step_hyp_22396 : ((mvpolyPolyDef_574 v : ℝ≥0) : ℝ) ≤ 4 := by
    cases v with
    | none => simp [mvpolyPolyDef_574]
    | some u =>
      show ((mvpolyPolyDef_574 (some u) : ℝ≥0) : ℝ) ≤ 4
      simp only [mvpolyPolyDef_574]
      norm_num
  have hρ : (r : ℝ) + ((0 : ℝ≥0) : ℝ) ≤ sc.T := by
    rw [NNReal.coe_zero, add_zero]
    linarith
  have h_log_hyp_224 : Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₁ : ℝ)) ≤
      Fintype.card (σ₀ × Fin (r + 1)) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
    exact mul_le_mul_of_nonneg_left h_log_le_hyp_458 prop_fld_1538
  have val_fld_1524 : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ val_fld_5822 (by norm_num)
  have h_ne_zero_hyp_1986 : (0 : ℝ) ≤ q' := Nat.cast_nonneg _
  have hQ' : ∀ _α : σ₀ × Fin (r + 1), (q' : ℝ) * sc.T ^ 4 ≤ Q₀ := fun _ =>
    le_trans (mul_le_mul_of_nonneg_left val_fld_1524 h_ne_zero_hyp_1986) h_step_hyp_43780
  have hq3 : ∀ _α _β : σ₀ × Fin (r + 1), 3 ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ q := by
    intro _ _
    have hk : (0 : ℝ) ≤ 3 ^ r * ((r : ℝ) + 1) * q' := by positivity
    have := mul_le_mul_of_nonneg_left val_fld_1524 hk
    calc 3 ^ r * ((r : ℝ) + 1) * (q' : ℝ) * sc.T ^ 4 ≤ 3 ^ r * ((r : ℝ) + 1) * q' * sc.T ^ 10 := this
      _ = (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := h_step_hyp_62604
  have diff_on_diff_exists_lem_8 : Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₀ : ℝ)) + Real.log (∏ _α : σ₀ × Fin (r + 1), (Q₁ : ℝ)) ≤
      sc.T ^ (1 / 100 : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow, Finset.prod_const, Finset.card_univ, Real.log_pow,
      ← mul_add]
    have h_val_hyp_138 : (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * (Real.log Q₀ + Real.log Q₁) ≤
        sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (1 / 1000 : ℝ) := by
      have hx : Real.log Q₀ + Real.log Q₁ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
      exact le_trans (mul_le_mul_of_nonneg_left hx prop_fld_1538) (mul_le_mul_of_nonneg_right h_step_hyp_29554 h_step_hyp_58010)
    refine le_trans h_val_hyp_138 ?_
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h3 := CoreArithmeticNs32.convex_measure_prop_of_log_card_lem_24 (Φ := σ₀) (r := r) (Q := fun _ => Q₁) (q := fun _ => q) (Q' := fun _ => Q₀)
    (q' := fun _ => q') hT v hv' 0 hρ _ _ h2 absDef_164 h_log_hyp_224 hQ' hq3 diff_on_diff_exists_lem_8 h_step_hyp_29554
  have h4 := convex_measure_eq_lem_1682 h3 (mvpolyPolyDef_574 v)
  refine polynomial_rings_prop_lem_1776 h4 ?_
  have hX : 0 ≤ (r : ℝ) * δ * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) prop_fld_1244) (Real.sqrt_nonneg _)
  have he1 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := Real.rpow_nonneg val_fld_2864 _
  have h_le_hyp_5278 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 5 := Real.rpow_nonneg val_fld_2864 _
  have hκ : 0 ≤ artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) ((Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * sc.T ^ (1 / 1000 : ℝ)) :=
    Real.sqrt_nonneg _
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_hyp_4904 : 0 ≤ ((r : ℝ) + 1) * r * (ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card σ₀)) +
      8 * ((r : ℝ) + 1) * r * artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) ((Fintype.card (σ₀ × Fin (r + 1)) : ℝ) * sc.T ^ (1 / 1000 : ℝ)) +
      ConvexMeasureNs1482.tendstoDef sc 5 := by
    have ha : 0 ≤ ((r : ℝ) + 1) * r := mul_nonneg (by linarith) hr0
    exact add_nonneg (add_nonneg (mul_nonneg ha (mul_nonneg he1 (Real.sqrt_nonneg _)))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hr0) hκ)) h_le_hyp_5278
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 := hc₁ c (le_trans (le_max_left c₁ 1000) hc) Θ sc (Fintype.card (σ₀ × Fin (r + 1))) r
    (Fintype.card σ₀) hT hΘ h_eq_hyp_7168 h_card_le_hyp_364 hrM h_mem_hyp_2508
  have h_eq_hyp_7894 := mul_le_mul_of_nonneg_right h_step_hyp_22396 (add_nonneg hX h_step_hyp_4904)
  have hCX := mul_nonneg (sub_nonneg.mpr hC) hX
  have hY : 0 ≤ C * r ^ 2 * o * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1))) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (pow_nonneg hr0 2)) h_le_hyp_1724) (Real.sqrt_nonneg _)
  linarith [h_eq_hyp_7894, hCX, hY, polynomial_rings_eq_of_mvpoly_poly_lem_560]

end ArtinDedekindLSeries.CoreArithmeticNs130.CoreArithmeticNs3944
