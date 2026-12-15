module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasure86
public import Proofs.ConvexMeasure.ConvexMeasureNs1522LogAbsLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1522CoreArithmeticStruct82
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1132

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem sqrt_le_lem_76 {T h : ℝ} (hT : 1 ≤ T) (hh : Real.sqrt h ≤ T) :
    (T ^ 3)⁻¹ + Real.sqrt (2 * (T ^ 3)⁻¹ + 2 * (T ^ 3)⁻¹ * Real.sqrt h) ≤ 3 / T := by
  have val_fld_2864 : 0 < T := by linarith
  set t : ℝ := (T ^ 3)⁻¹ with ht
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by positivity
  have htT : t * T = (T ^ 2)⁻¹ := by
    rw [ht, show T ^ 3 = T ^ 2 * T by ring, mul_inv, mul_assoc, inv_mul_cancel₀ val_fld_2864.ne', mul_one]
  have h1 : t * Real.sqrt h ≤ t * T := mul_le_mul_of_nonneg_left hh matrix_linear_exists_lem_1318
  have h2 : t * 1 ≤ t * T := mul_le_mul_of_nonneg_left hT matrix_linear_exists_lem_1318
  have h4 : (2 / T) ^ 2 = 4 * (t * T) := by rw [htT]; ring
  have hsq : 2 * t + 2 * t * Real.sqrt h ≤ (2 / T) ^ 2 := by rw [h4]; nlinarith
  have hs : Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 2 / T :=
    calc Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ Real.sqrt ((2 / T) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = 2 / T := Real.sqrt_sq (by positivity)
  have h_norm_le_hyp_118 : t ≤ 1 / T := by
    rw [ht, one_div]
    have h3 : T ≤ T ^ 3 :=
      calc T = T * 1 := (mul_one T).symm
        _ ≤ T * T ^ 2 := mul_le_mul_of_nonneg_left (one_le_pow₀ hT) val_fld_2864.le
        _ = T ^ 3 := by ring
    exact inv_anti₀ val_fld_2864 h3
  calc t + Real.sqrt (2 * t + 2 * t * Real.sqrt h) ≤ 1 / T + 2 / T := add_le_add h_norm_le_hyp_118 hs
    _ = 3 / T := by ring

theorem convex_measure_le_lem_1030 (sc : CoreArithmeticNs3364) (hT : (100 : ℝ) ≤ sc.T) : 6 / sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 4 := by
  have val_fld_2864 : 0 < sc.T := by linarith
  have val_fld_5822 : 1 ≤ sc.T := by linarith
  show 6 / sc.T ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 4))
  rw [show ((1 / 3 : ℝ) ^ 4) = 1 / 81 by norm_num]
  have h_le_hyp_11280 : (100 : ℝ) ^ (1 / 2 : ℝ) = 10 := by
    rw [← Real.sqrt_eq_rpow, show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h_step_hyp_48100 : (10 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    rw [← h_le_hyp_11280]
    exact Real.rpow_le_rpow (by norm_num) hT (by norm_num)
  have h80 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (80 / 81 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have hsplit : sc.T ^ (80 / 81 : ℝ) = sc.T * sc.T ^ (-(1 / 81 : ℝ)) := by
    rw [show (80 / 81 : ℝ) = 1 + -(1 / 81) by norm_num, Real.rpow_add val_fld_2864, Real.rpow_one]
  rw [div_le_iff₀ val_fld_2864, mul_comm, ← hsplit]
  linarith

theorem convex_measure_prop_of_log_lem_78 {κ m : ℕ} (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)] {T : ℝ}
    (hQ : ∀ i, Real.log (Q i) ≤ T) {B : towerBound → MatrixLinearNs796 (κ := κ) Q} (hB : Loc B) :
    H B ≤ (κ * (m + 1) : ℝ) * T := by
  classical
  refine (AnalyticZeroFree.log_card_sum_le_lem_20 hB).trans ?_
  rw [Fintype.card_pi]
  simp only [ZMod.card]
  rw [Nat.cast_prod, Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
  calc ∑ α : MatrixLinearNs1586 κ m, Real.log (Q α.2) ≤ ∑ _α : MatrixLinearNs1586 κ m, T := Finset.sum_le_sum fun α _ => hQ α.2
    _ = (κ * (m + 1) : ℝ) * T := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      ring

theorem convex_measure_prop_of_zmod_lem_166 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] (J : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1988 w (ZMod (Q α.2))) (B : towerBound → MatrixLinearNs796 (κ := κ) Q)
    (X : towerBound → MatrixLinearNs2330 𝓔 N) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X)) :
    (IsPolynomialRingsLtPred96 (N := N) 𝓔 J).Y X =
      absDef_484 X ((ConvexMeasureNs1988.coreArithmeticDef_34 J).Y (fun o => convexMeasureDef_326 1 (B o) (X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) := by
  refine (ConvexMeasureNs1988.convex_measure_eq_lem_4878 (PolynomialRingsNs52.convex_measure_prop_lem_130 (1 : ℝ≥0) Prod.fst (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N =>
    convexMeasureDef_326 1 p.1 p.2) convex_measure_prop_lem_1638 (ConvexMeasureNs1988.coreArithmeticDef_34 J))) B X h).trans ?_
  show absDef_484 X ((PolynomialRingsNs52.tensorLiouvilleDef_10 (fun p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N => convexMeasureDef_326 1 p.1 p.2) convex_measure_prop_lem_1638
    (ConvexMeasureNs1988.coreArithmeticDef_34 J)).Y (mvpoly_poly_eq_lem_28 B X) ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => (mvpoly_poly_eq_lem_28 B X o).1)) = _
  rw [one_smul]
  rfl

theorem convex_measure_prop_lem_166 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)}
    {Q Q₂ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)] [∀ i, NeZero (Q₂ i)]
    (P : ConvexMeasureNs1988 w (MatrixLinearNs796 (κ := κ) Q)) (P₂ : ConvexMeasureNs1988 w (MatrixLinearNs796 (κ := κ) Q₂)) {B : towerBound → MatrixLinearNs796 (κ := κ) Q} {X : towerBound → MatrixLinearNs2330 𝓔 N}
    {V : towerBound → MatrixLinearNs796 (κ := κ) Q₂} (hBX : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X)) (h_le_hyp_6386 : MatrixLinearNs1134 V) (hV : Indep V (mvpoly_poly_eq_lem_28 B X)) {t : ℝ}
    (hd : ∀ D : towerBound → MatrixLinearNs796 (κ := κ) Q₂, MatrixLinearNs1134 (fun o => (B o, X o, D o)) →
      dist (P.Y (fun o => convexMeasureDef_326 1 (B o) (X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D)
        (P₂.Y (fun o => convexMeasureDef_326 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) ≤ t)
    (hip : tensorLiouvilleDef_126 (P.Y (fun o => convexMeasureDef_326 1 (B o) (X o))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B) ≤ t) :
    dist (absDef_484 X (P.Y (fun o => convexMeasureDef_326 1 (B o) (X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B))
      (absDef_484 X (P₂.Y (fun o => convexMeasureDef_326 1 (V o) (X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V)) ≤
      t + Real.sqrt (2 * t + 2 * t * Real.sqrt (H B)) := by
  classical
  have hX : MatrixLinearNs1134 X := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 hBX
  have h_le_hyp_10942 : Indep V X := hV.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 V) (CombinatoricsGraphNs104.inj_eq_lem_156 B X)
  have h_step_hyp_55460 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 V X) := convex_measure_iff_lem_102.2 ⟨h_le_hyp_6386, hX, h_le_hyp_10942⟩
  obtain ⟨ι, hι⟩ : ∃ ι : MatrixLinearNs796 (κ := κ) Q → MatrixLinearNs796 (κ := κ) Q₂,
      ι = fun (b : MatrixLinearNs796 (κ := κ) Q) (α : MatrixLinearNs1586 κ m) => (((b α).val : ℕ) : ZMod (Q₂ α.2)) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : towerBound → MatrixLinearNs796 (κ := κ) Q₂, D = fun o => V o - ι (B o) := ⟨_, rfl⟩
  have h_step_hyp_9514 : (fun o => D o + ι (B o)) = V := by
    funext o
    rw [hD]
    exact sub_add_cancel _ _
  have hU : MatrixLinearNs1134 fun o => (B o, X o, D o) := by
    let e : MatrixLinearNs796 (κ := κ) Q₂ × (MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N) ≃ MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N × MatrixLinearNs796 (κ := κ) Q₂ :=
      { toFun := fun p => (p.2.1, p.2.2, p.1 - ι p.2.1)
        invFun := fun p => (p.2.2 + ι p.1, (p.1, p.2.1))
        left_inv := fun p => by simp
        right_inv := fun p => by simp }
    have h := MatrixLinearNs1134.comp (convex_measure_iff_lem_102.2 ⟨h_le_hyp_6386, hBX, hV⟩) (MatrixLinearNs370.convex_measure_eq_lem_4216 e)
    rw [hD]
    exact h
  have hres : (fun o => convexMeasureDef_326 (𝓔 := 𝓔) (N := N) 1
      (fun α : MatrixLinearNs1586 κ m => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) = fun o => convexMeasureDef_326 1 (V o) (X o) := by
    funext o
    congr 1
    funext α
    rw [hD, hι]
    simp
  have hd' := hd D hU
  rw [hres] at hd'
  have hs := PolynomialRingsNs50.convex_measure_prop_lem_86 w.A hU ι
    (a := (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N => convexMeasureDef_326 1 p.1 p.2) convex_measure_prop_lem_1638 P).Y (mvpoly_poly_eq_lem_28 B X))
    (a₂ := (PolynomialRingsNs52.tensorLiouvilleDef_10 (fun p : MatrixLinearNs796 (κ := κ) Q₂ × MatrixLinearNs2330 𝓔 N => convexMeasureDef_326 1 p.1 p.2) convex_measure_prop_lem_1638 P₂).Y (mvpoly_poly_eq_lem_28 V X))
    ((PolynomialRingsNs52.tensorLiouvilleDef_10 _ convex_measure_prop_lem_1638 P).mean _ hBX) ((PolynomialRingsNs52.tensorLiouvilleDef_10 _ convex_measure_prop_lem_1638 P).fix _ hBX)
    ((PolynomialRingsNs52.tensorLiouvilleDef_10 _ convex_measure_prop_lem_1638 P₂).mean _ h_step_hyp_55460)
    (by rw [h_step_hyp_9514]; exact (PolynomialRingsNs52.tensorLiouvilleDef_10 _ convex_measure_prop_lem_1638 P₂).fix _ h_step_hyp_55460) hd' hip
  rw [h_step_hyp_9514] at hs
  exact hs.2.1

theorem log_abs_le_of_inj_lem_2 (hH : IsExpGaloisExistsPred) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (Q' : Fin (m + 1) → ℕ) [∀ i, NeZero (Q' i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q' i) →
      (∀ i, Real.log (Q' i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J' : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q' α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
      PolynomialRingsNs52.MatrixLinearExpansionNs (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)
        (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1482.tendstoDef sc 4) := by
  classical
  obtain ⟨C₁, c₁, h_eq_hyp_6282⟩ := ConvexMeasureNs1522.log_abs_le_of_inj_lem_30 hH 3
  obtain ⟨C₂, c₂, h_step_hyp_18160⟩ := ConvexMeasureNs1522.CoreArithmeticStruct82 hH 3
  refine ⟨max C₁ C₂, max (max c₁ c₂) 3, ?_⟩
  intro C c hC hc w sc g h_le_hyp_8786 ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 Q _ hQ h_step_hyp_55370 J Q' _ hQ' h_log_le_hyp_1100 J' X
    hX
  have hC₁ : C₁ ≤ C := le_trans (le_max_left _ _) hC
  have hC₂ : C₂ ≤ C := le_trans (le_max_right _ _) hC
  have hc₁ : c₁ ≤ c := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have hc₂ : c₂ ≤ c := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have hc3 : 3 ≤ c := le_trans (le_max_right _ _) hc
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
  have h_step_hyp_20686 : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    have h0 : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
    linarith
  have hΘ : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_2042 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.prop_fld_538
  have h_step_hyp_38256 : (κ : ℝ) * (m + 1) ≤ sc.T := by
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.prop_fld_800).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.val_fld_5624
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have h_le_hyp_196 : ∀ {Q₀ : Fin (m + 1) → ℕ} [∀ i, NeZero (Q₀ i)],
      (∀ i, Real.log (Q₀ i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) → ∀ B₀ : towerBound → MatrixLinearNs796 (κ := κ) Q₀, Loc B₀ →
      Real.sqrt (H B₀) ≤ sc.T := by
    intro Q₀ _ h_step_hyp_43780 B₀ hB₀
    have h := convex_measure_prop_of_log_lem_78 Q₀ (fun i => (h_step_hyp_43780 i).trans h_step_hyp_20686) hB₀
    have h2 : H B₀ ≤ sc.T ^ 2 := h.trans (by nlinarith)
    calc Real.sqrt (H B₀) ≤ Real.sqrt (sc.T ^ 2) := Real.sqrt_le_sqrt h2
      _ = sc.T := Real.sqrt_sq (by linarith)
  obtain ⟨Q₂, hQ₂, K, hK⟩ := h_step_hyp_18160 C c hC₂ hc₂ w sc g h_le_hyp_8786 ε Θ r κ m N ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910
    (fun i => max (Q i) (Q' i)) (fun i => by
      show Real.log ((max (Q i) (Q' i) : ℕ) : ℝ) ≤ _
      rcases le_total (Q i) (Q' i) with h | h
      · rw [max_eq_right h]; exact h_log_le_hyp_1100 i
      · rw [max_eq_left h]; exact h_step_hyp_55370 i)
  obtain ⟨B, h_ne_zero_hyp_2002, hBX⟩ := sum_eq_zero_of_submodule_card_lem (MatrixLinearNs796 (κ := κ) Q) hX.1
  have h_step_hyp_44596 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) := convex_measure_iff_lem_102.2 ⟨h_ne_zero_hyp_2002, hX, hBX⟩
  obtain ⟨B', h_step_hyp_13554, h_step_hyp_57400⟩ := sum_eq_zero_of_submodule_card_lem (MatrixLinearNs796 (κ := κ) Q') h_step_hyp_44596.1
  have h_step_hyp_4268 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' (mvpoly_poly_eq_lem_28 B X)) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_13554, h_step_hyp_44596, h_step_hyp_57400⟩
  obtain ⟨V, h_le_hyp_6386, h_witt_ne_hyp⟩ := sum_eq_zero_of_submodule_card_lem (MatrixLinearNs796 (κ := κ) Q₂) h_step_hyp_4268.1
  have hB'X : Indep B' X := h_step_hyp_57400.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 B') (CombinatoricsGraphNs104.inj_eq_lem_156 B X)
  have h_step_hyp_22652 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' X) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_13554, hX, hB'X⟩
  have h_step_hyp_16190 : Indep V (mvpoly_poly_eq_lem_28 B X) :=
    h_witt_ne_hyp.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 V) (CombinatoricsGraphNs104.inj_eq_lem_156 B' (mvpoly_poly_eq_lem_28 B X))
  have h_step_hyp_49244 : Indep V (mvpoly_poly_eq_lem_28 B' X) := h_witt_ne_hyp.mono (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 V) (fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.2⟩)
  have hs₁ := convex_measure_prop_lem_166 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 K) h_step_hyp_44596 h_le_hyp_6386 h_step_hyp_16190
    (hK Q hQ (fun i => le_max_left _ _) J B X)
    (h_eq_hyp_6282 C c hC₁ hc₁ w sc g h_le_hyp_8786 ε Θ r κ m N ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 Q hQ h_step_hyp_55370 J B X h_step_hyp_44596)
  have hs₂ := convex_measure_prop_lem_166 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (ConvexMeasureNs1988.coreArithmeticDef_34 K) h_step_hyp_22652 h_le_hyp_6386 h_step_hyp_49244
    (hK Q' hQ' (fun i => le_max_right _ _) J' B' X)
    (h_eq_hyp_6282 C c hC₁ hc₁ w sc g h_le_hyp_8786 ε Θ r κ m N ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 Q' hQ' h_log_le_hyp_1100 J' B' X h_step_hyp_22652)
  rw [convex_measure_prop_of_zmod_lem_166 𝓔 _ B X h_step_hyp_44596, convex_measure_prop_of_zmod_lem_166 𝓔 _ B' X h_step_hyp_22652]
  refine (dist_triangle_right _ _ (absDef_484 X ((ConvexMeasureNs1988.coreArithmeticDef_34 K).Y (fun o => convexMeasureDef_326 1 (V o) (X o)) ⊞₂
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V))).trans ?_
  calc _ ≤ 3 / sc.T + 3 / sc.T :=
        add_le_add (hs₁.trans (sqrt_le_lem_76 val_fld_5822 (h_le_hyp_196 h_step_hyp_55370 B h_ne_zero_hyp_2002.1))) (hs₂.trans (sqrt_le_lem_76 val_fld_5822 (h_le_hyp_196 h_log_le_hyp_1100 B' h_step_hyp_13554.1)))
    _ = 6 / sc.T := by ring
    _ ≤ ConvexMeasureNs1482.tendstoDef sc 4 := convex_measure_le_lem_1030 sc sc.artin_galois_le_lem_1846

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1132
