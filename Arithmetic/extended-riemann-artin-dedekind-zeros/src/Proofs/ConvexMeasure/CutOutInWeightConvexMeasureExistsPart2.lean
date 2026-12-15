module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureExistsPart6
public import Proofs.ConvexMeasure.ConvexMeasureNs2162ConvexMeasure578
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188

def IsConvexMeasureExistsPred74 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ]
    {q q₁ q' : ℕ} [NeZero q] [NeZero q₁] [NeZero q'] {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {k₀ : ℤ}
    {D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z : ℝ} {R₀ : ℕ} {Θ h_step_hyp_43606 US zc : ℝ} {ε : ℝ},
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs1482.IsTendstoEqPred20 sc →
    ∀ s : CoreArithmeticNs130.CoreArithmeticNs3078 w sc h η β r Φ q q₁ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e,
    4 ^ convexMeasureDef_68 β r * (convexMeasureDef_68 β r + 1) * sc.T ^ 10 * q' ≤ q → sc.T ^ C ≤ q' →
    PolynomialRingsNs52.ConvexMeasureStruct30 mvpolyPolyDef_184 S₁ h_step_hyp_30626 → Real.log q ≤ z → h_step_hyp_43606 ≤ Real.log q → 1 ≤ z →
    convexMeasureDef_756 h * convexMeasureDef_276 β r * (C * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) + C * Real.sqrt (convexMeasureDef_68 β r + 1) * (o + 1)) + 2 ≤ R₀ → (R₀ : ℝ) ≤ h * sc.T →
    C * convexMeasureDef_276 β r * (R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁) * (convexMeasureDef_68 β r + 1) ≤ S₁ → convexMeasureDef_276 β r * (convexMeasureDef_68 β r + 1) ^ 2 * D ≤ mvpolyPolyDef_184 / 10 ^ 10 →
    ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc δ δ₁ o e Λ →
    10 * sc.Y ^ sc.n * sc.T ≤ sc.τ * (q' : ℝ) →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.ConvexMeasureNs1206 sc q ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η),
      MatrixLinearExpansionNs s.y (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) →
      ∀ J' : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc q' ((convexMeasureDef_426 (β := β) h η h_step_hyp_58240 x).convex_measure_eq_lem_2594 h η),
        MatrixLinearExpansionNs (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J' x).toArtinGaloisNs814.toConvexMeasureNs1988)
          ((C * ε + C * ConvexMeasureNs1482.tendstoDef sc 7 + C * η * Real.sqrt (r * Θ) + C * Real.sqrt (convexMeasureDef_68 β r + 1) * o + C * h_step_hyp_30626) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) + C * (Real.sqrt (convexMeasureDef_68 β r + 1) * (o + h_step_hyp_30626) + 1 / (convexMeasureDef_756 h * convexMeasureDef_276 β r) + ConvexMeasureNs1482.tendstoDef sc 7))

set_option maxHeartbeats 800000 in
theorem convex_measure_eq_lem_2448 : IsConvexMeasureExistsPred74 := by
  obtain ⟨c₁, C₁, hI⟩ := convex_measure_eq_lem_2466
  obtain ⟨C₂, hC₂, hL⟩ := ConvexMeasureNs2162.log_sqrt_card_le_lem_18
  refine ⟨max c₁ 2000, 4 * C₂ + max C₁ 0 + 10, ?_⟩
  intro w sc h η β r Φ _ _ q q₁ q' _ _ _ h_step_hyp_58240 k₀ D R o ν lo U δ δ₁ S Λ e mvpolyPolyDef_184 S₁ h_step_hyp_30626 z R₀ Θ h_step_hyp_43606 US zc ε
    hN hT s hq h_step_hyp_6192 h_eq_hyp_1778 hz h_le_hyp_6522 matrix_linear_eq_lem_13028 hR₀ h_le_hyp_14616 hS₁ hD h_step_hyp_6722 h_step_hyp_10548 J hε J'
  set C : ℝ := 4 * C₂ + max C₁ 0 + 10 with hC
  have h_le_hyp_12124 : C₁ ≤ C := by have := le_max_left C₁ 0; linarith
  have h_le_hyp_8552 : C₂ ≤ C := by have := le_max_right C₁ 0; linarith
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num) : (1 : ℝ) ≤ 10 ^ 5000) hT.1
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_36482 := h_step_hyp_6722.env
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hN.prop_fld_2116
  have h_step_hyp_26740 : 1 ≤ h := le_trans (one_le_pow₀ val_fld_5822) h_step_hyp_36482.polynomial_rings_le_lem_1844
  have hρ : (convexMeasureDef_276 β r : ℝ) = convexMeasureDef_68 β r + 2 * r := by unfold convexMeasureDef_276; push_cast; ring
  have h_le_hyp_10326 : (1 : ℝ) ≤ convexMeasureDef_276 β r := by rw [hρ]; have := (Nat.cast_nonneg (convexMeasureDef_68 β r) : (0 : ℝ) ≤ _); linarith
  have ht : (0 : ℝ) < convexMeasureDef_756 h * convexMeasureDef_276 β r := mul_pos (by unfold convexMeasureDef_756; linarith) (by linarith)
  set t : ℝ≥0 := Real.toNNReal (convexMeasureDef_756 h * convexMeasureDef_276 β r) with h_step_hyp_29808
  have h_norm_le_hyp_128 : (t : ℝ) = convexMeasureDef_756 h * convexMeasureDef_276 β r := Real.coe_toNNReal _ ht.le
  have h_lt_hyp_462 : 0 < t := Real.toNNReal_pos.mpr ht
  have matrix_linear_exists_lem_288 : IsInjNeZeroPred primeDef_168 (0, 1) := ⟨by simp, fun v => by fin_cases v <;> norm_num [primeDef_168]⟩
  obtain ⟨X₀, -, -, h_step_hyp_40824, -⟩ := disjoint_exists_lem_62 (CoreArithmeticNs2200.Box fun _ : Φ × Fin (r + 1) => q) ∅
  have h_le_hyp_3812 : 0 ≤ ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))) := le_trans dist_nonneg (hε X₀ h_step_hyp_40824)
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := s.rat X₀ h_step_hyp_40824
    exact le_trans dist_nonneg hu
  have hδr : 0 ≤ h_step_hyp_30626 := le_trans (by have := h_eq_hyp_1778.prop_fld_2148; positivity) h_eq_hyp_1778.prop_fld_1112
  have hW : (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) = (Fintype.card (Φ × Fin (r + 1)) : ℝ) * (convexMeasureDef_68 β r + 1) := by
    rw [Fintype.card_prod (Φ × Fin (r + 1)) (Fin (convexMeasureDef_68 β r + 1)), Fintype.card_fin]; push_cast; ring
  have h_step_hyp_25826 : Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) =
      Real.sqrt (Fintype.card (Φ × Fin (r + 1))) * Real.sqrt (convexMeasureDef_68 β r + 1) := by
    rw [hW, Real.sqrt_mul (Nat.cast_nonneg _)]
  have h_sqrt_le_hyp_52 : 0 ≤ ε * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [h_step_hyp_25826, ← mul_assoc]; exact mul_nonneg h_le_hyp_3812 (Real.sqrt_nonneg _)
  have hwt : ∀ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_380 β r l : ℝ) ≤ 1 := by
    intro l
    have : convexMeasureDef_380 β r l ≤ 1 := by
      unfold convexMeasureDef_380
      refine div_le_one_of_le₀ ?_ (by positivity)
      exact_mod_cast (show convexMeasureDef_68 β r - (l : ℕ) + r ≤ convexMeasureDef_276 β r by unfold convexMeasureDef_276; omega)
    exact_mod_cast this
  have h_step_hyp_55148 : Real.sqrt (∑ l : Fin (convexMeasureDef_68 β r + 1),
      ((convexMeasureDef_380 β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2) ≤
      ε * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨h_sqrt_le_hyp_52, ?_⟩
    calc ∑ l : Fin (convexMeasureDef_68 β r + 1), ((convexMeasureDef_380 β r l : ℝ) * (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1))))) ^ 2
        ≤ ∑ _l : Fin (convexMeasureDef_68 β r + 1), (ε * Real.sqrt (Fintype.card (Φ × Fin (r + 1)))) ^ 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (NNReal.coe_nonneg _) (hwt l))
      _ = (ε * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow, mul_pow,
            Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _), hW]
          push_cast; ring
  have hw : MatrixLinearExpansionNs (artinGaloisDef_42 (β := β) s.y) (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988))
      (ε * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) := by
    have h0 : MatrixLinearExpansionNs (artinGaloisDef_42 (β := β) s.y) (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)) _ :=
      MatrixLinearExpansionNs.tensorLiouvilleDef_10 _ (MatrixLinearExpansionNs.coreArithmeticDef_34 fun l : Fin (convexMeasureDef_68 β r + 1) => MatrixLinearExpansionNs.smul (convexMeasureDef_380 β r l) hε)
    intro X hX
    exact (h0 X hX).trans h_step_hyp_55148
  have h_lt_hyp_894 : (convexMeasureDef_276 β r : ℝ) ≠ 0 := by linarith
  have h_step_hyp_4362 : ∀ i : Fin 3, MatrixLinearExpansionNs (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) s.y))
      (convex_measure_eq_lem_6218 (β := β) (some (primeDef_168 i)) q' (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (ε * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) := by
    intro i
    have h3 := MatrixLinearExpansionNs.smul ((convexMeasureDef_276 β r : ℝ≥0)⁻¹)
      (CoreArithmeticNs32.convex_measure_prop_of_zmod_lem_28 (q' := fun _ : ArtinGaloisNs1314 Φ β r => q') (some (primeDef_168 i)) (2 * r : ℝ≥0)
        (MatrixLinearExpansionNs.smul (convexMeasureDef_276 β r : ℝ≥0) hw))
    intro X hX
    refine (h3 X hX).trans (le_of_eq ?_)
    push_cast
    exact inv_mul_cancel_left₀ h_lt_hyp_894 _
  set R₀' : ℕ := max R₀ (⌈convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2⌉₊ + 2) with h_le_hyp_8592
  have h_eq_hyp_2588 : R₀ ≤ R₀' := le_max_left _ _
  have h_mem_hyp_2814 : 100 ≤ h * sc.T := by nlinarith
  have val_fld_4718 : (h * sc.T) ^ 2 ≤ sc.G :=
    le_trans (pow_le_pow_right₀ (by linarith) (by have := le_max_right c₁ 2000; omega)) h_step_hyp_36482.prop_fld_2206
  have h_le_hyp_64 : 100 * (h * sc.T) ≤ sc.G :=
    calc 100 * (h * sc.T) ≤ (h * sc.T) * (h * sc.T) :=
          mul_le_mul_of_nonneg_right h_mem_hyp_2814 (by linarith)
      _ = (h * sc.T) ^ 2 := by ring
      _ ≤ sc.G := val_fld_4718
  have val_fld_2938 : 1 ≤ sc.G := by linarith
  have h_eq_hyp_702 : (r : ℝ) ≤ convexMeasureDef_68 β r := by
    unfold convexMeasureDef_68
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ hN.val_fld_5168]
    have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    have := mul_le_mul_of_nonneg_left hN.prop_fld_1198 hr0
    linarith
  have h_le_hyp_10286 : 1 ≤ Θ := le_trans (by linarith) h_step_hyp_6722.val_fld_5334
  have prop_fld_1586 : Θ ≤ sc.T :=
    le_trans (le_self_pow₀ h_le_hyp_10286 (by have := le_max_right c₁ 2000; omega)) h_step_hyp_36482.prop_fld_1010
  have h_step_hyp_52024 : Θ ^ (2000 : ℕ) ≤ sc.T :=
    le_trans (pow_le_pow_right₀ h_le_hyp_10286 (le_max_right c₁ 2000)) h_step_hyp_36482.prop_fld_1010
  have h_le_hyp_2796 : Θ ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ Θ := by linarith
    have e : (1 / 2000 : ℝ) = ((2000 : ℕ) : ℝ)⁻¹ := by norm_num
    rw [e]
    calc Θ = (Θ ^ (2000 : ℕ)) ^ (((2000 : ℕ) : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast h0 (by norm_num)).symm
      _ ≤ sc.T ^ (((2000 : ℕ) : ℝ)⁻¹) := Real.rpow_le_rpow (by positivity) h_step_hyp_52024 (by positivity)
  have h_log_le_hyp_462 : 2 * Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have h1 := h_step_hyp_6722.combinatorics_graph_le_lem_2790
    have h2 := h_step_hyp_6722.log_le_fld_10
    have h3 := h_step_hyp_6722.prop_fld_1702
    have h4 := h_step_hyp_6722.core_arithmetic_le_lem_4808
    have h5 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
    linarith
  have h_step_hyp_53030 : convexMeasureDef_756 h * convexMeasureDef_276 β r ≤ 5 * (h * sc.T) := by
    rw [hρ]; unfold convexMeasureDef_756
    have hx : (convexMeasureDef_68 β r : ℝ) + 2 * r ≤ 3 * sc.T := by linarith [h_step_hyp_6722.val_fld_5334]
    have := mul_le_mul_of_nonneg_left hx (by linarith : (0 : ℝ) ≤ h)
    linarith
  have hR1 : convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 + 2 ≤ (R₀' : ℝ) := by
    rw [h_le_hyp_8592, Nat.cast_max]
    refine le_max_of_le_right ?_
    push_cast
    linarith [Nat.le_ceil (convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2)]
  have h_le_hyp_668 : (R₀' : ℝ) ≤ sc.G ^ 4 := by
    rw [h_le_hyp_8592, Nat.cast_max]
    have val_fld_2790 : sc.G ≤ sc.G ^ 4 := le_self_pow₀ val_fld_2938 (by norm_num)
    refine max_le (by linarith) ?_
    push_cast
    have hx0 : 0 ≤ convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 := by positivity
    have := Nat.ceil_lt_add_one hx0
    have ha : convexMeasureDef_756 h * convexMeasureDef_276 β r ≤ sc.G := by linarith
    have hx1 : convexMeasureDef_756 h * convexMeasureDef_276 β r * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 :=
      mul_le_mul_of_nonneg_right ha (by positivity)
    have val_fld_4290 : sc.G ≤ sc.G ^ 3 := le_self_pow₀ val_fld_2938 (by norm_num)
    have h_le_hyp_14332 : 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have matrix_linear_eq_lem_9940 : sc.G * sc.G ^ 2 = sc.G ^ 3 := by ring
    have matrix_linear_eq_lem_662 : sc.G * sc.G ^ 3 = sc.G ^ 4 := by ring
    linarith
  set A : ℝ := R + 1 + Real.sqrt (Fintype.card (Φ × Fin (r + 1)) * z + 1) * Real.log S₁ with hA
  have hs1 : 0 ≤ Real.sqrt (convexMeasureDef_68 β r + 1) := Real.sqrt_nonneg _
  have h_le_hyp_2242 : (0 : ℝ) ≤ convexMeasureDef_68 β r + 1 := by positivity
  have h_le_hyp_9340 : C₂ * convexMeasureDef_276 β r * A * (convexMeasureDef_68 β r + 1) ≤ S₁ := by
    have hS1 := h_eq_hyp_1778.prop_fld_2148
    rcases le_or_gt 0 A with h_ne_zero_hyp_1368 | h_ne_zero_hyp_1368
    · have val_fld_5594 : 0 ≤ C := by linarith [le_max_right C₁ 0]
      have h2 : 0 ≤ convexMeasureDef_276 β r * A * (convexMeasureDef_68 β r + 1) := by
        have : (0 : ℝ) ≤ convexMeasureDef_276  β r := by linarith
        exact mul_nonneg (mul_nonneg this h_ne_zero_hyp_1368) h_le_hyp_2242
      have := mul_le_mul_of_nonneg_right h_le_hyp_8552 h2
      linarith
    · have h_lt_hyp_1078 : (0 : ℝ) < convexMeasureDef_276 β r := by linarith
      have := mul_le_mul_of_nonneg_right
        (mul_neg_of_pos_of_neg (mul_pos hC₂       h_lt_hyp_1078) h_ne_zero_hyp_1368).le h_le_hyp_2242
      linarith
  have h_step_hyp_38272 : C₂ * A * (convexMeasureDef_68 β r + 1) ≤ (R₀ : ℝ) / (t : ℝ) := by
    rw [h_norm_le_hyp_128, le_div_iff₀ ht]
    have hB : 0 ≤ C * Real.sqrt (convexMeasureDef_68 β r + 1) * (o + 1) := by
      have : 0 ≤ C := by linarith
      positivity
    rcases le_or_gt 0 A with h_ne_zero_hyp_1368 | h_ne_zero_hyp_1368
    · have h2 : 0 ≤ A * (convexMeasureDef_68 β r + 1) := mul_nonneg h_ne_zero_hyp_1368 h_le_hyp_2242
      have k := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_hyp_8552 h2) ht.le
      have linear_recurrence_eq_lem_500 := mul_nonneg ht.le hB
      linarith
    · have k := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_neg_of_pos_of_neg hC₂ h_ne_zero_hyp_1368).le h_le_hyp_2242) ht.le
      have : 0 ≤ (R₀ : ℝ) := Nat.cast_nonneg _
      linarith
  have core_arithmetic_prop_lem_2620 := fun i => hL (q' := q') hN s.rat ho h_eq_hyp_1778 hz matrix_linear_eq_lem_13028 h_le_hyp_9340 hD h_step_hyp_38272 i
  have hc1 : MatrixLinearExpansionNs (convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)) (convexMeasureDef_618 h q' R₀' (artinGaloisDef_42 (β := β) s.y))
      (4 * (C₂ * (Real.sqrt (convexMeasureDef_68 β r + 1) * (o + h_step_hyp_30626))) + 4 / t) :=
    convex_measure_prop_of_inj_lem_2 inj_eq_lem_68 matrix_linear_exists_lem_288 (by norm_num) h_lt_hyp_462 h_eq_hyp_2588 _ core_arithmetic_prop_lem_2620
  have norm_le_lem_26 : MatrixLinearExpansionNs (convexMeasureDef_618 h q' R₀' (artinGaloisDef_42 (β := β) s.y))
      (convexMeasureDef_618 h q' R₀' (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (ε * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) + 2 / t) :=
    MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_68 matrix_linear_exists_lem_288 (by norm_num) h_lt_hyp_462 R₀' h_step_hyp_4362
  have h_step_hyp_30658 : ConvexMeasureNs326 c₁ Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 :=
    { h_step_hyp_6722 with
      env := CoreArithmeticNs2200.ConvexMeasureNs1330.mono (le_max_left c₁ 2000) h_step_hyp_6722.env
      prop_fld_1998 := le_rfl
      prop_fld_2366 := le_rfl
      prop_fld_1642 := le_rfl
      convex_measure_le_lem_1218 := le_rfl
      prop_fld_1696 := le_rfl }
  have h_le_hyp_7498 : sc.T ^ C₁ ≤ (q' : ℝ) := le_trans (Real.rpow_le_rpow_of_exponent_le val_fld_5822 h_le_hyp_12124) h_step_hyp_6192
  have hUS : Real.log q ≤ US := by
    have h1 := h_step_hyp_6722.combinatorics_graph_le_lem_2790
    have h2 := h_step_hyp_6722.log_le_fld_10
    have h3 : 0 ≤ sc.T ^ (1 / 2000 : ℝ) := by positivity
    have h4 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
    linarith only [hz, h1, h2, h3, h4]
  have hc3 := hI (Q := q) (Q' := q') (R₀ := R₀') hN h_step_hyp_30658 s.prop_fld_1368 s.prop_fld_376 s.prop_fld_1660 s.prop_fld_1416 hq h_le_hyp_7498
    h_le_hyp_6522 hUS h_step_hyp_10548 h_log_le_hyp_462 hR1 h_le_hyp_668 J J'
  intro X hX
  have d1 := hc1 X hX
  have d2 := norm_le_lem_26 X hX
  have d3 := hc3 X hX
  clear hc1 norm_le_lem_26 hc3 core_arithmetic_prop_lem_2620 h_step_hyp_4362 hw hε hI hL h_step_hyp_30658
  have val_fld_5594 : 0 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
  have h_eq_hyp_7116 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 7 := by unfold ConvexMeasureNs1482.tendstoDef; positivity
  have h_step_hyp_13802 : 0 ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := Real.sqrt_nonneg _
  have h_step_hyp_56530 : 0 ≤ η * Real.sqrt (r * Θ) := mul_nonneg hN.val_fld_6058.le (Real.sqrt_nonneg _)
  have hinv : 0 < 1 / (convexMeasureDef_756 h * convexMeasureDef_276 β r) := one_div_pos.mpr ht
  have dt := dist_triangle4 ((convexMeasureDef_618 h q' R₀ (artinGaloisDef_42 (β := β) s.y)).Y X)
    ((convexMeasureDef_618 h q' R₀' (artinGaloisDef_42 (β := β) s.y)).Y X)
    ((convexMeasureDef_618 h q' R₀' (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988))).Y X)
    ((ConvexMeasureNs1988.coreArithmeticDef_34 fun x => (J' x).toArtinGaloisNs814.toConvexMeasureNs1988).Y X)
  rw [h_norm_le_hyp_128] at d1 d2
  have linear_recurrence_eq_lem_486 : 4 * (C₂ * (Real.sqrt (convexMeasureDef_68 β r + 1) * (o + h_step_hyp_30626))) ≤ C * (Real.sqrt (convexMeasureDef_68 β r + 1) * (o + h_step_hyp_30626)) := by
    have hX : 0 ≤ Real.sqrt (convexMeasureDef_68 β r + 1) * (o + h_step_hyp_30626) := by positivity
    have h4 : 4 * C₂ ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h4 hX
    linarith only [this]
  have linear_recurrence_eq_lem_500 : C₁ * (1 / (convexMeasureDef_756 h * convexMeasureDef_276 β r)) + 6 * (1 / (convexMeasureDef_756 h * convexMeasureDef_276 β r)) ≤ C * (1 / (convexMeasureDef_756 h * convexMeasureDef_276 β r)) := by
    have core_arithmetic_eq_lem_23628 : C₁ + 6 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right core_arithmetic_eq_lem_23628 hinv.le
    linarith only [this]
  have core_arithmetic_exists_lem_1208 : 4 / (convexMeasureDef_756 h * convexMeasureDef_276 β r) = 4 * (1 / (convexMeasureDef_756 h * convexMeasureDef_276 β r)) := by ring
  have core_arithmetic_exists_lem_182 : 2 / (convexMeasureDef_756 h * convexMeasureDef_276 β r) = 2 * (1 / (convexMeasureDef_756 h * convexMeasureDef_276 β r)) := by ring
  have mvpoly_poly_tot_deg_eq_lem_16 : C₁ / (convexMeasureDef_756 h * convexMeasureDef_276 β r) = C₁ * (1 / (convexMeasureDef_756 h * convexMeasureDef_276 β r)) := by ring
  have linear_recurrence_eq_lem_320 : ε * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) ≤ C * ε * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    rw [mul_assoc]
    have h_le_hyp_4596 : 1 ≤ C := by linarith only [le_max_left C₁ 0, le_max_right C₁ 0, hC, hC₂]
    have := mul_le_mul_of_nonneg_right h_le_hyp_4596 h_sqrt_le_hyp_52
    linarith only [this]
  have linear_recurrence_eq_lem_844 : C₁ * ConvexMeasureNs1482.tendstoDef sc 7 ≤ C * ConvexMeasureNs1482.tendstoDef sc 7 := mul_le_mul_of_nonneg_right h_le_hyp_12124 h_eq_hyp_7116
  have linear_recurrence_eq_lem_372 : C₁ * η * Real.sqrt (r * Θ) ≤ C * η * Real.sqrt (r * Θ) := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right h_le_hyp_12124 h_step_hyp_56530
  have core_arithmetic_le_of_matrix_zmod_lem : 0 ≤ (C * Real.sqrt (convexMeasureDef_68 β r + 1) * o + C * h_step_hyp_30626) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by
    positivity
  have core_arithmetic_eq_lem_21820 : (C₁ * ConvexMeasureNs1482.tendstoDef sc 7 + C₁ * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) ≤
      (C * ConvexMeasureNs1482.tendstoDef sc 7 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) :=
    mul_le_mul_of_nonneg_right (by linarith only [linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372]) h_step_hyp_13802
  calc dist _ _ ≤ _ := dt
    _ ≤ _ := add_le_add (add_le_add d1 d2) d3
    _ ≤ _ := by linarith only [linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem, core_arithmetic_eq_lem_21820, core_arithmetic_exists_lem_1208, core_arithmetic_exists_lem_182, mvpoly_poly_tot_deg_eq_lem_16, h_eq_hyp_7116, hinv, val_fld_5594, h_step_hyp_13802, h_sqrt_le_hyp_52, h_step_hyp_56530, h_le_hyp_12124]

end ArtinDedekindLSeries.CutOutInWeight
