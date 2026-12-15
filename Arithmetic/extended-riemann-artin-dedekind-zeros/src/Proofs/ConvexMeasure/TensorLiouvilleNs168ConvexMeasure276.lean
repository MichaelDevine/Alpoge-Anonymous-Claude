module
public import Proofs.ConvexMeasure.TensorLiouvilleNs168ConvexMeasureStruct64
public import Proofs.ConvexMeasure.ConvexMeasureNs1532LogExpSqrt
public import Proofs.ConvexMeasure.CoreArithmeticNs2200AuxConvexMeasureExists
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreArithmeticNs2604
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.TensorLiouvilleNs168
open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.ConvexMeasureNs1532

theorem AbelianHeightsNs16.convex_measure_prop_lem_276 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → AbelianHeightsNs136}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : AbelianHeightsNs16 w sc h η P q D R o ε) :
    ∃ s' : AbelianHeightsNs16 w sc h η P q' D R o ε, ∀ (p : σ → ℕ → ℝ → ℝ≥0) (lo U δ : ℝ),
      ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p s.y lo U δ → ConvexMeasureNs1482.ArtinGaloisMemNs2 sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ _ h => h⟩

theorem convex_measure_eq_lem_2348 (hH : AnalyticZeroFree.IsExpGaloisExistsPred) (hL : IsConvexMeasureExistsPred94 hH) : IsLogExistsPred10 := by
  obtain ⟨artinGaloisDef_1328, h_log_hyp_276⟩ := convex_measure_prop_lem_1808 hH hL
  obtain ⟨matrixDef_284, h_le_hyp_8554⟩ := log_nonempty_lem
  obtain ⟨cS, hSc⟩ := convex_measure_eq_lem_5404
  intro c₁
  obtain ⟨c₂, c, hnum⟩ := sum_exists_lem_304 artinGaloisDef_1328 matrixDef_284 cS (max c₁ (4 * artinGaloisDef_1328 + 20)) (le_max_right _ _)
  refine ⟨max c₂ c₁, c, ?_⟩
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc hm h_le_hyp_860 hf hee he0 hG val_fld_2332 h_card_eq_hyp_2 h_step_hyp_3144 hρ h_step_hyp_4904 hE hε
    h_le_hyp_1724 ho hq deriv_card_coeff_prop_lem hlo h_step_hyp_3212 hU hδ polynomial_rings_le_lem_644 h_step_hyp_62572 h_log_le_hyp_308 hsup h_step_hyp_36482 hM S
  have h_le_hyp_10286 : (1 : ℝ) ≤ Θ := by linarith
  have h_le_hyp_6660 : (0 : ℝ) < Θ := by linarith
  have hG' : Θ ^ c₂ ≤ 2 ^ G := (Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (le_max_left _ _)).trans hG
  have h_le_hyp_850 : ε ≤ Θ ^ (-c₁) := hε.trans (Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (neg_le_neg (le_max_right _ _)))
  have hε' : ε ≤ Θ ^ (-c₂) := hε.trans (Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (neg_le_neg (le_max_left _ _)))
  have hc₁ : Θ ^ (-(max c₁ (4 * artinGaloisDef_1328 + 20))) ≤ Θ ^ (-c₁) :=
    Real.rpow_le_rpow_of_exponent_le h_le_hyp_10286 (neg_le_neg (le_max_left _ _))
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) h_step_hyp_36482.polynomial_rings_exists_lem_300.1
  have infPlaceFinPlaceDiscrDef : 0 ≤ h := by
    have h1 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    exact h1.trans h_step_hyp_36482.polynomial_rings_le_lem_1844
  have prop_fld_1538 : (0 : ℝ) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := Real.sqrt_nonneg _
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ ConvexMeasureNs1482.tendstoDef; positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  ·
    have h_step_hyp_27964 : ∀ α : Λ × Fin (0 + 1), e' α.2 = e α.2 := fun α => by
      rw [Fin.fin_one_eq_zero α.2]; exact he0
    have hq' : (convexMeasureDef_632 0 e : Λ × Fin (0 + 1) → ℕ) = convexMeasureDef_632 0 e' := funext fun α => by simp only [convexMeasureDef_632, h_step_hyp_27964 α]
    obtain ⟨artin_galois_exists_lem_102, h_step_hyp_57002⟩ := AbelianHeightsNs16.convex_measure_prop_lem_276 hq' S
    have hD : logCardSumDef_2 h η 0 f e E ≤ logCardSumDef_2 h η 0 f e' (E + 1 / Θ) := by
      unfold logCardSumDef_2
      simp only [h_step_hyp_27964]
      have : 0 ≤ h * (Fintype.card (Λ × Fin (0 + 1)) : ℝ) * (1 / Θ) := by positivity
      nlinarith
    obtain ⟨schemes_curves_mem_lem_344, hy2⟩ := AbelianHeightsNs16.mono (D' := logCardSumDef_2 h η 0 f e' (E + 1 / Θ))
      (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (0 + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁)) hD
      (mul_le_mul_of_nonneg_right (hρ.trans (le_self_pow₀ h_le_hyp_10286 (by norm_num))) prop_fld_1538) (by have := inv_nonneg.mpr val_fld_2864.le; linarith)
      h_le_hyp_850 artin_galois_exists_lem_102
    refine ⟨schemes_curves_mem_lem_344, fun h_step_hyp_46372 => ?_⟩
    rw [hy2]
    refine convex_measure_prop_lem_32 (by have : (0 : ℝ) ≤ Θ ^ 3 := (by positivity); linarith) ?_ (h_step_hyp_57002 _ _ _ _ h_step_hyp_46372)
    have : 0 ≤ Θ ^ 6 * (o + o₁ sc + Real.sqrt η) := by positivity
    linarith
  set ε₀ := max ε 0 with hε₀
  have h_le_hyp_12048 : ε₀ ≤ Θ ^ (-c₂) := max_le hε' (Real.rpow_nonneg h_le_hyp_6660.le _)
  have hyp : ConvexMeasureStruct64 c₂ c Θ w sc h η m f e e' G E ρ o ε₀ lo U δ zc :=
    ⟨hΘ, hm, h_le_hyp_860, hf, hee, he0, hG', val_fld_2332, h_card_eq_hyp_2, h_step_hyp_3144, hρ, h_step_hyp_4904, hE, h_le_hyp_12048, h_le_hyp_1724, ho, hq, deriv_card_coeff_prop_lem, hlo, h_step_hyp_3212, hU, hδ,
      polynomial_rings_le_lem_644, h_step_hyp_62572, h_log_le_hyp_308, hsup, h_step_hyp_36482, hM⟩
  set e'' : ℕ → ℕ := fun s => if s ≤ m then e' s else e s with he''
  obtain ⟨L, h_finrank_le_hyp_28, hV, hF, hsum⟩ := sum_le_lem_226 (m := m) (G := G) (e := e) (e' := e'')
    (fun s hs => by simp only [he'', if_pos hs]; exact hee s hs)
    (by simp only [he'', if_pos (Nat.zero_le m)]; exact he0)
    (fun s hs => by simp only [he'', if_neg (show ¬ s ≤ m by omega)])
    (fun s hs => val_fld_2332 s hs)
  have h_le_hyp_13350 : ∀ s ≤ m, e'' s = e' s := fun s hs => by simp only [he'', if_pos hs]
  have hsum' : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := by
    refine hsum.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h_le_hyp_13350 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have N := hnum hm1 hyp h_finrank_le_hyp_28 hsum'
  have h_step_hyp_61474 := h_log_hyp_276 N.val_fld_604
  have h_step_hyp_3392 := h_le_hyp_8554 (h_step_hyp_53202 := o + sc.T⁻¹ / 4) N.val_fld_942
  obtain ⟨hK1, hK2, h_mvpoly_poly_eq_hyp_2, val_fld_1100, h_card_le_hyp_196, h_le_hyp_4506, h_le_hyp_10722, h_le_hyp_11890, h_le_hyp_15258, h_step_hyp_50624, h_step_hyp_24642, h_step_hyp_43176⟩ := N.core_arithmetic_le_lem_3048
  have h_step_hyp_1180 : convexMeasureDef_692 (1 : ℝ≥0) (convexMeasureDef_310 m f) = convexMeasureDef_310 m f := by
    funext α j k; simp [convexMeasureDef_692]
  obtain ⟨h_step_hyp_20256, h_ne_zero_hyp_98⟩ := AbelianHeightsNs16.convex_measure_eq_lem_6832 h_step_hyp_1180.symm S
  obtain ⟨matrix_linear_mem_lem_2158, hy0⟩ := AbelianHeightsNs16.mono (D' := logCardSumDef_2 h η m f e E) (R' := ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))))
    (o' := o) (ε' := ε₀) le_rfl le_rfl le_rfl (le_max_left _ _) h_step_hyp_20256
  have h_sum_mem_hyp_84 : ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * (((L.foldl sumDef_32 e s : ℕ) : ℝ) - e s) =
      ∑ s ∈ Finset.range (m + 1), wittSubspaceDef_860 η m f s * ((e' s : ℝ) - e s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hF, h_le_hyp_13350 s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have h_card_lt_hyp : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ ((L.foldl sumDef_32 e α : ℕ) : ℝ) + 2 ≤ Θ + 2 := by
    intro α hα
    rw [hF, h_le_hyp_13350 α hα]
    exact N.exp_eventually_lem_18 α hα
  obtain ⟨artin_galois_exists_lem_102, h_step_hyp_57002⟩ := convex_measure_prop_lem_1674 h_step_hyp_61474 h_step_hyp_3392 N.core_arithmetic_le_lem_2256 N.val_fld_6058 N.hG N.supp_coeff_eq_zero_of_mvpoly_poly_lem h_finrank_le_hyp_28 hV h_card_lt_hyp
    (A := 1) (by rw [NNReal.coe_one]; exact N.card_le_lem_296) le_rfl N.convex_measure_eq_zero_lem_348 (by rw [h_sum_mem_hyp_84]; exact N.log_fld_8)
    N.sqrt_fld_2 h_le_hyp_1724 N.val_fld_6178 (le_max_right _ _) N.val_fld_6702 hK1 hK2 h_card_le_hyp_196 h_le_hyp_4506 h_le_hyp_10722 h_le_hyp_11890 h_mvpoly_poly_eq_hyp_2 val_fld_1100 le_rfl N.val_fld_2210
    h_le_hyp_15258 h_step_hyp_50624 h_step_hyp_24642 h_step_hyp_43176 matrix_linear_mem_lem_2158
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, A = 1 - 2 * (L.sum : ℝ≥0) * convexMeasureDef_216 Θ := ⟨_, rfl⟩
  have h_step_hyp_28524 : (A : ℝ) = 1 - 2 * L.sum * (convexMeasureDef_216 Θ : ℝ) := by rw [hA]; exact_mod_cast N.val_fld_2174
  have h_ne_zero_hyp_1368 : 0 < (A : ℝ) := by rw [h_step_hyp_28524]; linarith [N.card_le_lem_296]
  have h_ne_zero_hyp_666 : A ≠ 0 := by intro h0; rw [h0] at h_ne_zero_hyp_1368; simp at h_ne_zero_hyp_1368
  set κ : ℝ≥0 := A⁻¹ with hκ
  have h_step_hyp_9932 : κ * A = 1 := by rw [hκ]; exact inv_mul_cancel₀ h_ne_zero_hyp_666
  have h_step_hyp_21106 : (κ : ℝ) * (1 - 2 * L.sum * convexMeasureDef_216 Θ) = 1 := by rw [← h_step_hyp_28524]; exact_mod_cast h_step_hyp_9932
  obtain ⟨h_step_hyp_47196, -, h_step_hyp_33188, mvpolyPolyDerivDef_68, artinGaloisDef_1580, polynomial_rings_eq_lem_4466, h_step_hyp_14492, fU, h_step_hyp_28828⟩ := N.prop_fld_612 κ h_step_hyp_21106
  have h_exists_hyp_210 : convexMeasureDef_692 κ (convexMeasureDef_692 (1 - 2 * (L.sum : ℝ≥0) * convexMeasureDef_216 Θ) (convexMeasureDef_310 m f)) = convexMeasureDef_310 m f := by
    funext α j k; simp only [convexMeasureDef_692]; rw [← mul_assoc, ← hA, h_step_hyp_9932, one_mul]
  have polynomial_rings_eq_lem_774 : ∀ α : Λ × Fin (m + 1), convexMeasureDef_632 m (L.foldl sumDef_32 e) α = convexMeasureDef_632 m e' α := by
    intro α; simp only [convexMeasureDef_632, hF]; rw [h_le_hyp_13350 α.2 (Nat.lt_succ_iff.mp α.2.isLt)]
  have h_log_hyp_70 : ∀ α : Λ × Fin (m + 1), Real.log (convexMeasureDef_632 m (L.foldl sumDef_32 e) α) = Real.log (2 ^ e' α.2) := by
    intro α; rw [polynomial_rings_eq_lem_774]; simp [convexMeasureDef_632]
  have h_step_hyp_44066 : (κ : ℝ) ≤ 2 := by
    have h1 : (κ : ℝ) * (1 / 2) ≤ (κ : ℝ) * (1 - 2 * L.sum * convexMeasureDef_216 Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [N.card_le_lem_296]) κ.coe_nonneg
    linarith
  have h_step_hyp_24564 : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h_le_hyp_7904 : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have h3 : (3 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      have h_eq_hyp_9622 : (3 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
      rw [← h_le_hyp_7904] at h_eq_hyp_9622
      exact h_eq_hyp_9622.trans (Real.rpow_le_rpow (by positivity) h_step_hyp_36482.polynomial_rings_exists_lem_300.1 (by norm_num))
    linarith
  have hU₁ : U - (L.sum * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U := by
    have : 0 ≤ (L.sum : ℝ) * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) := by
      positivity
    linarith
  obtain ⟨schemes_curves_mem_lem_344, -, h_step_hyp_7050⟩ := hSc (k₀ := 0) (k₁ := logDef_38 η) (lo := lo)
    (U := U - (L.sum * (Real.log (mvpoly_poly_eq_zero_of_prime_val_lem artinGaloisDef_1328 Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)))
    (zc := zc) (z := (Θ + 2) * Real.log 2 + 1) (S := (h * sc.T) ^ 3) (S₁ := sc.T ^ 2) (h_step_hyp_30626 := (sc.T ^ 2)⁻¹) κ
    h_step_hyp_36482.polynomial_rings_exists_lem_300 h_step_hyp_33188 (ConvexMeasureNs848.mono (by linarith) hsup) N.prop_fld_150
    (fun α => by rw [h_log_hyp_70]; exact N.log_le_fld_34 _ (Nat.lt_succ_iff.mp α.2.isLt))
    (fun α => by rw [h_log_hyp_70]; exact N.matrixLinearDef_906 _ (Nat.lt_succ_iff.mp α.2.isLt))
    N.val_fld_604.prop_fld_696 N.val_fld_604.core_arithmetic_le_lem_4808 N.val_fld_604.rat (N.sqrt_fld_2.trans N.val_fld_604.prop_fld_1798) N.val_fld_604.val_fld_5918
    (by simpa only [h_sum_mem_hyp_84] using N.convex_measure_le_lem_3100) (fun α => by rw [h_log_hyp_70]; exact N.val_fld_1148 _ (Nat.lt_succ_iff.mp α.2.isLt)) N.val_fld_6628 h_log_le_hyp_308
    (by linarith [hyp.core_arithmetic_le_lem_1444]) (fun α => by rw [h_exists_hyp_210]; exact N.prop_fld_674 α) h_step_hyp_47196 h_step_hyp_24564 Fintype.card_pos artin_galois_exists_lem_102
  obtain ⟨combinatoricsGraphDef_516, h_eq_hyp_7082⟩ := AbelianHeightsNs16.convex_measure_eq_lem_6832 h_exists_hyp_210 schemes_curves_mem_lem_344
  obtain ⟨h_step_hyp_58726, h_step_hyp_1030⟩ := AbelianHeightsNs16.convex_measure_prop_lem_276 (q' := convexMeasureDef_632 m e') (funext polynomial_rings_eq_lem_774) combinatoricsGraphDef_516
  obtain ⟨h_step_hyp_8254, h_step_hyp_14034⟩ := AbelianHeightsNs16.mono (D' := logCardSumDef_2 h η m f e' (E + 1 / Θ))
    (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁))
    (by simpa only [h_sum_mem_hyp_84] using mvpolyPolyDerivDef_68) artinGaloisDef_1580 polynomial_rings_eq_lem_4466 (h_step_hyp_14492.trans hc₁) h_step_hyp_58726
  refine ⟨h_step_hyp_8254, fun h_step_hyp_46372 => ?_⟩
  have h0 : ConvexMeasureNs1482.ArtinGaloisMemNs2 sc (convexMeasureDef_770 h η (convexMeasureDef_692 1 (convexMeasureDef_310 m f))) matrix_linear_mem_lem_2158.y lo U δ := by
    rw [hy0, h_ne_zero_hyp_98, h_step_hyp_1180]; exact h_step_hyp_46372
  have h1 := h_step_hyp_57002 δ h0
  have h2 := h_step_hyp_7050 _ h1
  rw [← h_eq_hyp_7082, h_exists_hyp_210] at h2
  have h4 := h_step_hyp_1030 _ _ _ _ h2
  rw [← h_step_hyp_14034] at h4
  exact convex_measure_prop_lem_32 fU (h_step_hyp_28828 δ hδ) h4

end ArtinDedekindLSeries.TensorLiouvilleNs168
