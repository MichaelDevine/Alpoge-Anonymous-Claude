module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs378ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs378ConvexMeasure580
public import Proofs.ConvexMeasure.ConvexMeasureNs1132ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs780ConvexMeasureExists
public import Proofs.CoreArithmetic.CoreArithmeticNs2424ArtinGaloisLe
public import Proofs.ConvexMeasure.ConvexMeasureNs838ConvexMeasureExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1522

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem CoreArithmeticStruct82 (hH : IsExpGaloisExistsPred) (c₁ : ℕ) : ∃ C₀ c₀ : ℕ, ∀ C c : ℕ, C₀ ≤ C → c₀ ≤ c →
    ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ h_eq_hyp_4344 : Fin (m + 1) → ℕ, (∀ i, Real.log (h_eq_hyp_4344 i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∃ (Q₂ : Fin (m + 1) → ℕ) (_ : ∀ i, NeZero (Q₂ i)) (K : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1988 w (ZMod (Q₂ α.2))),
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) → (∀ i, Q i ≤ h_eq_hyp_4344 i) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (B : towerBound → MatrixLinearNs796 (κ := κ) Q) (X : towerBound → MatrixLinearNs2330 𝓔 N) (D : towerBound → MatrixLinearNs796 (κ := κ) Q₂),
      MatrixLinearNs1134 (fun o => (B o, X o, D o)) →
      dist ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B o) (X o)) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D)
        ((ConvexMeasureNs1988.coreArithmeticDef_34 K).Y (fun o => convexMeasureDef_326 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) ⊞₂
          IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 D) ≤ (sc.T ^ c₁)⁻¹ := by

  classical
  obtain ⟨artinGaloisDef_1328, hL⟩ := ConvexMeasureNs780.convex_measure_exists_lem_438 hH (c₁ + 2)
  refine ⟨0, artinGaloisDef_1328 + 4 * c₁ + 40, ?_⟩
  intro C c _ hc w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 _ IsMatrixLinearNePred4 h_abs_hyp_42 _ h_eq_hyp_4344 h_eq_hyp_5318
  obtain ⟨hR, h_eq_hyp_6070, -, -⟩ := hE
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have hβ : 1 ≤ g.β := (one_le_pow₀ val_fld_5822).trans hR.2.2.2.1
  have prop_fld_2202 : artinGaloisDef_1328 ≤ c := by omega
  have h_step_hyp_21180 : ConvexMeasureNs326 artinGaloisDef_1328 sc g := ConvexMeasureNs326.mono prop_fld_2202 hR
  have h_le_hyp_10656 : (g.β * sc.T) ^ artinGaloisDef_1328 ≤ sc.G :=
    (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hβ val_fld_5822) prop_fld_2202).trans h_eq_hyp_6070
  have h_step_hyp_20686 : sc.T ^ (1 / 1000 : ℝ) / 2 ≤ sc.T / 2 := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      simpa using Real.rpow_le_rpow_of_exponent_le val_fld_5822 (show (1 / 1000 : ℝ) ≤ 1 by norm_num)
    linarith
  have h_zmod_eq_hyp_40 : ∀ i, NeZero (max (h_eq_hyp_4344 i) 1) := fun i => ⟨(Nat.lt_of_lt_of_le Nat.one_pos (le_max_right _ _)).ne'⟩
  have h_log_le_hyp_546 : ∀ i, Real.log ((max (h_eq_hyp_4344 i) 1 : ℕ) : ℝ) ≤ sc.T / 2 := by
    intro i
    rcases le_total (h_eq_hyp_4344 i) 1 with h | h
    · rw [max_eq_right h, Nat.cast_one, Real.log_one]; linarith
    · rw [max_eq_left h]; exact (h_eq_hyp_5318 i).trans h_step_hyp_20686
  have hex := fun i => @hL w sc g h_step_hyp_21180 h_le_hyp_10656 (max (h_eq_hyp_4344 i) 1) (h_zmod_eq_hyp_40 i) (h_log_le_hyp_546 i)
  choose hG he Q₂ hQ₂ h4 h_log_hyp_336 h_step_hyp_23306 using hex
  haveI : ∀ i, NeZero (Q₂ i) := hQ₂
  haveI : ∀ α : MatrixLinearNs1586 κ m, NeZero (Q₂ α.2) := fun α => hQ₂ α.2
  set sc' : CoreArithmeticNs3364 := ArtinDedekindLSeries.ConvexMeasureNs1388.ConvexMeasureNs1570.matrix_linear_exists_lem_612 sc (c₁ + 2) (hG 0) (he 0) with h_step_hyp_35390
  have hst : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1910 sc.n (IsSumZmodLePred g i₀ kl val_fld_1420 α) := fun α =>
    AnalyticZeroFree.Cone.ConvexMeasureNs838.convex_measure_exists_lem_366 (ArtinDedekindLSeries.ConvexMeasureNs378.convex_measure_prop_lem_580 g i₀ kl val_fld_1420 α) (hS.prop_fld_800.trans hS.r_le_n)
  have hon : ∀ α : MatrixLinearNs1586 κ m, g.CoreArithmeticNs2604 (IsSumZmodLePred g i₀ kl val_fld_1420 α) := fun α =>
    ArtinDedekindLSeries.ConvexMeasureNs378.convex_measure_prop_lem_692 i₀ kl val_fld_1420 hS.prop_fld_540 α
  have hle : ∀ α : MatrixLinearNs1586 κ m, ∀ j μ, IsSumZmodLePred g i₀ kl val_fld_1420 α j μ ≤ 1 := fun α j μ =>
    ArtinDedekindLSeries.Filter.ConvexMeasureNs1132.convex_measure_le_lem_3580 i₀ kl val_fld_1420 α j μ
  have h_le_hyp_5118 : ∀ α : MatrixLinearNs1586 κ m, Nonempty (w.ConvexMeasureNs1206 sc' (Q₂ α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α)) := fun α =>
    h_step_hyp_23306 α.2 (IsSumZmodLePred g i₀ kl val_fld_1420 α) (hst α) (hon α) (hle α)
  have J₂ : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc' (Q₂ α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α) := fun α => (h_le_hyp_5118 α).some
  refine ⟨Q₂, hQ₂, fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988, ?_⟩
  intro Q _ hQ h_mem_hyp_1032 J B X D hU
  have hJ' : ∀ α : MatrixLinearNs1586 κ m, ∃ J' : w.ConvexMeasureNs1206 sc' (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α), J'.Y = (J α).Y := fun α =>
    AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.mvpolyPolyDegDef w (J α) (sc' := sc') rfl rfl rfl rfl (by show sc.T ≤ 4 * sc.T; linarith)
      (by show sc.e ≤ ((4 * sc.T) ^ (c₁ + 2 + 1))⁻¹; linarith [sc.polynomial_rings_lt_lem_40, he 0]) le_rfl le_rfl (J α).hat
  choose J' h_step_hyp_45874 using hJ'
  have h_mem_hyp_1064 : (0 : ℝ) < sc.T ^ c := by positivity
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have h_lt_hyp_742 : ∀ i, (0 : ℝ) < Q i := fun i => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q i))
  have h_step_hyp_22374 : ∀ i, IsMatrixLinearNePred4 / Q i ≤ t := by
    intro i
    rw [div_le_iff₀ (h_lt_hyp_742 i), ht]
    calc IsMatrixLinearNePred4 = IsMatrixLinearNePred4 * sc.T ^ c * (sc.T ^ c)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ h_mem_hyp_1064.ne', mul_one]
      _ ≤ Q i * (sc.T ^ c)⁻¹ := mul_le_mul_of_nonneg_right  (hQ i) (inv_nonneg.2 h_mem_hyp_1064.le)
      _ = (sc.T ^ c)⁻¹ * Q i := mul_comm _ _
  have hc3 : 3 ≤ c := by omega
  have h_le_hyp_3852 : (4 : ℝ) ≤ sc.T ^ c := le_trans (by linarith) (le_self_pow₀ val_fld_5822 (by omega))
  have matrix_linear_prop_lem_1010 : t ≤ 1 / 4 := by rw [ht, one_div]; exact inv_anti₀ (by norm_num) h_le_hyp_3852
  have h_step_hyp_51052 : ∀ α : MatrixLinearNs1586 κ m, 4 * (Q α.2 : ℝ) ≤ sc'.τ * Q₂ α.2 := by
    intro α
    have h1 : (Q α.2 : ℝ) ≤ ((max (h_eq_hyp_4344 α.2) 1 : ℕ) : ℝ) := by
      exact_mod_cast (h_mem_hyp_1032 α.2).trans (le_max_left _ _)
    calc 4 * (Q α.2 : ℝ) ≤ 4 * ((max (h_eq_hyp_4344 α.2) 1 : ℕ) : ℝ) := by linarith
      _ ≤ sc.τ * Q₂ α.2 := h4 α.2
  have hcard : ∀ α : MatrixLinearNs1586 κ m, (Q₂ α.2 : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α.2))
    rw [← Real.exp_log hpos]
    exact Real.exp_le_exp.2 (by show Real.log (Q₂ α.2) ≤ 4 * sc.T; linarith [h_log_hyp_336 α.2])
  have hU' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D (mvpoly_poly_eq_lem_28 B X)) :=
    MatrixLinearNs1134.comp hU (f := fun p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N × MatrixLinearNs796 (κ := κ) Q₂ => (p.2.2, (p.1, p.2.1)))
      (convex_measure_eq_lem_4216
        { toFun := fun p => (p.2.2, (p.1, p.2.1)), invFun := fun q => (q.2.1, q.2.2, q.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  have h_step_hyp_57022 := ArtinDedekindLSeries.ConvexMeasureNs378.convex_measure_prop_of_exp_abs_lem_6 J' (Q₂ := fun α : MatrixLinearNs1586 κ m => Q₂ α.2) J₂ h_step_hyp_51052 hcard h_abs_hyp_42 h_step_hyp_22374 matrix_linear_prop_lem_1010 B X D hU'
  have val_fld_5668 : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B o) (X o)) =
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B o) (X o)) := by
    show ConvexMeasureNs1988.IsConvexMeasureEqPred134 _ _ = ConvexMeasureNs1988.IsConvexMeasureEqPred134 _ _
    unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
    congr 1
    funext α
    exact congrFun (h_step_hyp_45874 α).symm _
  have hR1 : (fun o => convexMeasureDef_326 1 (fun α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2))) (X o)) =
      (fun o α => D o α + (((B o α).val : ℕ) : ZMod (Q₂ α.2)) +
        ((convexMeasureDef_790 𝓔 N (X o) α : ℤ) : ZMod (Q₂ α.2))) := by
    funext o α
    simp [convexMeasureDef_326]
  rw [val_fld_5668, hR1]
  refine h_step_hyp_57022.trans ?_
  have hΘ : (100 : ℝ) ≤ Θ := hS.core_arithmetic_le_lem_686
  have h_le_hyp_2042 : Θ ^ 3 ≤ sc.T := (pow_le_pow_right₀ (by linarith) hc3).trans hS.prop_fld_538
  have hM : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ sc.T := by
    have h_card_le_hyp_198 : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = (κ : ℝ) * (m + 1) := by
      simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    rw [h_card_le_hyp_198]
    have hm : (m : ℝ) ≤ Θ := (Nat.cast_le.2 hS.prop_fld_800).trans hS.r_le
    have hk : (κ : ℝ) ≤ Θ := hS.val_fld_5624
    have h1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul hk (by linarith) (by positivity) (by linarith)
    nlinarith
  have h_eq_hyp_2388 : sc.τ ≤ t := by
    have he1 : sc.e ≤ 1 := sc.tot_deg_le_lem_36.trans (by rw [div_le_one val_fld_2864]; exact val_fld_5822)
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self sc.polynomial_rings_lt_lem_40.le val_fld_5822
    have h2 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) (h1.trans he1) (by norm_num)
    exact sc.prop_fld_2020.trans (h2.trans (h1.trans hR.1.1))
  have hf := CoreArithmeticNs2424.artin_galois_le_lem_336 hT (b := c₁ + 2) (c := c) (by omega) (inv_nonneg.2 h_mem_hyp_1064.le) le_rfl
    sc.core_arithmetic_lt_lem_244.le h_eq_hyp_2388
  have core_arithmetic_eq_zero_lem_46 : 0 ≤ coreArithmeticDef_620 (2 * t + 2 * sc.τ) (4 * sc.T) := Real.sqrt_nonneg _
  exact CoreArithmeticNs2424.core_arithmetic_le_lem_4212 hT (Nat.cast_nonneg _) hM c₁ core_arithmetic_eq_zero_lem_46 hf

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1522
