module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureExistsPart8
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureExistsPart3
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureExistsPart2
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureExistsPart5
public import Proofs.ConvexMeasure.CutOutInWeightLogProdLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsConvexMeasureExistsPred140 : Prop :=
  ∃ (c : ℕ) (C C₁ C₂ C₃ C₄ : ℝ), ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z : ℝ} {R₀ : ℕ} {Θ h_step_hyp_43606 US zc : ℝ} {q₂ : ℕ} [NeZero q₂] {ε : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ s : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626 → Real.log q ≤ z → 1 ≤ z →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) + C * Real.sqrt (convexMeasureDef_68 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * convexMeasureDef_276 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ S₁ → convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) ^ 2 * D ≤ mvpolyPolyDef_184 / 10 ^ 10 →
    0 ≤ R → 1 ≤ S₁ →
    ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ → 2 * U ≤ sc.T ^ (1 / 1000 : ℝ) →
    zc ≤ Real.log q₂ → 4 ^ convexMeasureDef_68 β r * sc.T ^ c * q₂ ≤ q₁ → (q₂ : ℝ) * sc.T ^ 20 ≤ q' →
    Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ S →
    Real.log (∏ _x : ArtinGaloisNs1314 Φ β r, (q : ℝ)) ≤ sc.T ^ (1 / 2000 : ℝ) →
    (WittSubspaceNs42 (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) (R₀ / (convexMeasureDef_756 h * convexMeasureDef_276 β r) + C₁ * (Real.sqrt (convexMeasureDef_68 β r + 1) * o + h_step_hyp_30626 + 1))
      ((∑ l, (convexMeasureDef_380 β r l : ℝ)) * D + C₁ * convexMeasureDef_756 h * convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) * (ν + o + 1) ^ 2 +
        C₁ * R₀ * Real.log (2 * R₀) / (convexMeasureDef_756 h * convexMeasureDef_276 β r) + C₁ * (convexMeasureDef_68 β r + 1) ^ 2 * S₁ ^ 6 * Real.log mvpolyPolyDef_184)
      (C₁ * (Real.sqrt (convexMeasureDef_68 β r + 1) * o + h_step_hyp_30626 + 1 / (convexMeasureDef_756 h * convexMeasureDef_276 β r)))) ∧
    TensorLiouvilleNs16 (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) S 2 (2 / (convexMeasureDef_756 h * convexMeasureDef_276 β r)) ∧
    (ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (fun x : ArtinGaloisNs1314 Φ β r => (convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).convex_measure_eq_lem_2594 h η)
      (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) lo (U - C₂ * Real.log sc.T - 2 * convexMeasureDef_68 β r)
      (δ + C₂ * ConvexMeasureNs1482.tendstoDef sc 7 + C₂ * η * Real.sqrt (r * Θ) + C₂ * Real.sqrt (convexMeasureDef_68 β r + 1) * o + C₂ * h_step_hyp_30626)) ∧
    (h_step_hyp_43606 ≤ Real.log q → 10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) → ∀ J : ∀ α : Φ × Fin (r + 1), w.ConvexMeasureNs1206 sc q ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η),
      MatrixLinearExpansionNs s.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc q' ((convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).convex_measure_eq_lem_2594 h η),
        MatrixLinearExpansionNs (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J' x).toArtinGaloisNs814.toConvexMeasureNs1988)
          ((C₃ * ε + C₃ * ConvexMeasureNs1482.tendstoDef sc 7 + C₃ * η * Real.sqrt (r * Θ) + C₃ * Real.sqrt (convexMeasureDef_68 β r + 1) * o + C₃ * h_step_hyp_30626) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) + C₃ * (Real.sqrt (convexMeasureDef_68 β r + 1) * (o + h_step_hyp_30626) + 1 / (convexMeasureDef_756 h * convexMeasureDef_276 β r) + ConvexMeasureNs1482.tendstoDef sc 7))) ∧
    (∀ ζ : ∀ x : ArtinGaloisNs1314 Φ β r, ZmodLogZmodStruct w sc q₂ ((convexMeasureDef_86 (β := β) h η k₀ x).convex_measure_eq_lem_2594 h η), (∀ x, ConvexMeasureNs1482.AbsZmodStruct2 (ζ x)) →
      Le IsZmodZmodEqPred20 (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (ζ x).toConvexMeasureNs1988)
        ((8 * δ₁ + C₄ * ConvexMeasureNs1482.tendstoDef sc 8 + C₄ * η * Real.sqrt (r * Θ) + C₄ * Real.sqrt (convexMeasureDef_68 β r + 1) * o + C₄ * h_step_hyp_30626 +
          C₄ * (convexMeasureDef_68 β r + 1) * (e + Λ * AnalyticZeroFree.artinGaloisDef_72 (sc.T ^ (-3 : ℝ)) S)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))))

theorem convex_measure_eq_lem_5100 : IsConvexMeasureExistsPred140 := by
  obtain ⟨C₁, h₁⟩ := convex_measure_eq_lem_5928
  obtain ⟨c₂, C₂, h₂⟩ := convex_measure_eq_lem_5716
  obtain ⟨c₃, C₃, h₃⟩ := convex_measure_eq_lem_2448
  obtain ⟨c₄, C₄, h₄⟩ := convex_measure_eq_lem_7196
  refine ⟨max c₂ (max c₃ c₄), max (max C₁ C₂) (max C₃ C₄), C₁, C₂, C₃, C₄, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z R₀ Θ h_step_hyp_43606 US zc q₂ _ ε
    hN hT s hq h_step_hyp_6192 h_step_hyp_6722 hz matrix_linear_eq_lem_13028 hR₀ h_le_hyp_14616 hS₁ hD h_step_hyp_14068 hS1 h_le_hyp_14146 polynomial_rings_le_lem_644 deriv_card_coeff_prop_lem hq₂ h_step_hyp_17264 h_ideal_hyp_96 h_log_hyp_60
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have hA : 0 ≤ (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) :=
    add_nonneg (by linarith) (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg hS1))
  have hB : (0 : ℝ) ≤ convexMeasureDef_68 β r + 1 := by positivity
  have ha : 0 ≤ convexMeasureDef_756 h * convexMeasureDef_276 β r := by
    have := hN.h_pos
    unfold convexMeasureDef_756
    positivity
  have key : ∀ MatrixLinearNs356 : ℝ, MatrixLinearNs356 ≤ max (max C₁ C₂) (max C₃ C₄) →
      sc.T ^ MatrixLinearNs356 ≤ (q' : ℝ) ∧ convexMeasureDef_756 h * convexMeasureDef_276 β r * (MatrixLinearNs356 * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) +
          MatrixLinearNs356 * Real.sqrt (convexMeasureDef_68 β r + 1) * (o + 1)) + 2 ≤ R₀ ∧
        MatrixLinearNs356 * convexMeasureDef_276 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ S₁ := by
    intro MatrixLinearNs356 h_step_hyp_44032
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_hyp_44032 hA) hB
    have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h_step_hyp_44032 (Nat.cast_nonneg (convexMeasureDef_276 β r))) hA) hB
    refine ⟨le_trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 h_step_hyp_44032) h_step_hyp_6192, le_trans ?_ hR₀, le_trans ?_ hS₁⟩
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_hyp_44032 (Real.sqrt_nonneg (convexMeasureDef_68 β r + 1)))
      (by linarith [h_le_hyp_14146.prop_fld_1642] : (0 : ℝ) ≤ o + 1)
    · linarith [mul_le_mul_of_nonneg_left (add_le_add h1 h2) ha]
    · exact h3
  have k₁ := key C₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  have k₂ := key C₂ (le_trans (le_max_right _ _) (le_max_left _ _))
  have k₃ := key C₃ (le_trans (le_max_left _ _) (le_max_right _ _))
  have k₄ := key C₄ (le_trans (le_max_right _ _) (le_max_right _ _))
  have h_step_hyp_14892 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ val_fld_5822) h_le_hyp_14146.env.polynomial_rings_le_lem_1844
  have h_eq_hyp_1426 : (sc.T : ℝ) ^ c₄ ≤ sc.T ^ (max c₂ (max c₃ c₄)) :=
    pow_le_pow_right₀ val_fld_5822 (le_trans (le_max_right c₃ c₄) (le_max_right c₂ _))
  have h_step_hyp_6584 : 4 ^ convexMeasureDef_68 β r * sc.T ^ c₄ * (q₂ : ℝ) ≤ q₁ := le_trans (by gcongr) hq₂
  exact ⟨h₁ hN hT h_step_hyp_14892 s hq k₁.1 h_step_hyp_6722 hz matrix_linear_eq_lem_13028 k₁.2.1 h_le_hyp_14616 k₁.2.2 hD h_step_hyp_14068 h_le_hyp_14146.prop_fld_1642,
    convex_measure_prop_of_log_prod_lem hN.h_pos hN.prop_fld_2116 R₀ _ h_ideal_hyp_96,
    h₂ hN hT s hq k₂.1 h_step_hyp_6722 hz matrix_linear_eq_lem_13028 k₂.2.1 h_le_hyp_14616 k₂.2.2 hD (h_le_hyp_14146.mono (le_max_left _ _)) polynomial_rings_le_lem_644,
    fun h_le_hyp_12670 h_step_hyp_10548 => h₃ (ε := ε) hN hT s hq k₃.1 h_step_hyp_6722 hz h_le_hyp_12670 matrix_linear_eq_lem_13028 k₃.2.1 h_le_hyp_14616 k₃.2.2 hD
      (h_le_hyp_14146.mono (le_trans (le_max_left _ _) (le_max_right _ _))) h_step_hyp_10548,
    h₄ hN hT s hq k₄.1 h_step_hyp_6722 hz matrix_linear_eq_lem_13028 k₄.2.1 h_le_hyp_14616 k₄.2.2 hD
      (h_le_hyp_14146.mono (le_trans (le_max_right _ _) (le_max_right _ _))) deriv_card_coeff_prop_lem h_step_hyp_6584 h_step_hyp_17264 h_ideal_hyp_96 h_log_hyp_60⟩

end ArtinDedekindLSeries.CutOutInWeight
