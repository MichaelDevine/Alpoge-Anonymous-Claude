module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs378SumLe822
public import Proofs.ConvexMeasure.ConvexMeasureNs378ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.CoreArithmetic.ConvexMeasureNs1226ArtinGaloisEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370LogLePred30Part2
public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1624

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

theorem log_abs_le_of_inj_lem_14 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (N₁ : ℕ) [NeZero N₁], (N₁ : ℝ) * sc.T ^ 10 ≤ N → ((C : ℝ) / ε) ^ r * sc.T ^ c ≤ N₁ →
    ∀ (X₀ : towerBound → MatrixLinearNs2330 𝓔 N) (D : towerBound → (MatrixLinearNs1586 κ m → ZMod N₁)) (B' : towerBound → MatrixLinearNs796 (κ := κ) Q),
      MatrixLinearNs1134 (fun o => (X₀ o, D o, B' o)) →
      tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y
            (fun o => IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o)))
               (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => convexMeasureDef_326 1 (B' o) (X₀ o))) ≤ ConvexMeasureNs1482.tendstoDef sc 1 ∧
      tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y
            (fun o => IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o)))
               (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₀) = 0 ∧
      tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y
            (fun o => IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o)))
               (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun o => convexMeasureDef_326 1 (B' o) (X₀ o)) X₀)) =
        tensorLiouvilleDef_126 ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y
                 (fun o => IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (convexMeasureDef_326 1 (B' o) (X₀ o)) (D o)))
          (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => convexMeasureDef_326 1 (B' o) (X₀ o))) := by
  classical
  obtain ⟨cF, h_eq_hyp_6282⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_8 hH 100
  refine ⟨10, cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 Q _ hQ h_log_hyp_64 J N₁ _ h_step_hyp_29566 hN₁ X₀ D B' hU
  have hε := hS.ε_pos
  obtain ⟨q₀, h_step_hyp_15492, h_le_hyp_13914, h_step_hyp_57422⟩ : ∃ q₀ : ℕ, q₀.Prime ∧ 4 / ε ≤ q₀ ∧ (q₀ : ℝ) ≤ 10 / ε := by
    have hn : ⌈4 / ε⌉₊ ≠ 0 := by
      have : 0 < 4 / ε := by positivity
      exact (Nat.ceil_pos.2 this).ne'
    obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn
    refine ⟨p, hp, ?_, ?_⟩
    · have h1 : 4 / ε ≤ (⌈4 / ε⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈4 / ε⌉₊ : ℝ) < p := by exact_mod_cast hlt
      linarith
    · have h1 : (⌈4 / ε⌉₊ : ℝ) < 4 / ε + 1 := Nat.ceil_lt_add_one (by positivity)
      have h2 : (p : ℝ) ≤ 2 * ⌈4 / ε⌉₊ := by exact_mod_cast hle
      have h3 : 2 ≤ 2 / ε := by
        rw [le_div_iff₀ hε]; nlinarith [hS.card_le_lem_534]
      have h4 : (10 : ℝ) / ε = 2 * (4 / ε) + 2 / ε := by ring
      linarith
  have h_step_hyp_22670 : ∀ α : MatrixLinearNs1586 κ m, ArtinDedekindLSeries.ConvexMeasureNs1388.MatrixLinearNs708 cF sc g q₀ (i₀ - kl) (kl + val_fld_1420) m (IsSumZmodLePred g i₀ kl val_fld_1420 α) N :=
    fun α => ArtinDedekindLSeries.ConvexMeasureNs378.convex_measure_prop_of_prime_lem_42 hE hS (by norm_num) (by omega) h_step_hyp_15492 h_le_hyp_13914 h_step_hyp_57422 α
  have h_le_hyp_12414 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_12414
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.card_le_lem_534]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (cF + 100) := le_self_pow₀ val_fld_5822 (by omega)
    have h4 := hS.convex_measure_le_lem_1188
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_12414
    have core_arithmetic_eq_lem_23628 : sc.T ^ (cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have h_le_hyp_7934 : (N : ℝ) / 2 ≤ IsMatrixLinearNePred4 := by
    obtain ⟨h_step_hyp_41136⟩ : Nonempty towerBound := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.prop_fld_498]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : MatrixLinearNs1586 κ m := (⟨0, hκ'⟩, 0)
    let e := (X₀ h_step_hyp_41136).1
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) ≤ N := by linarith
      exact_mod_cast this
    have zmodDef_48 : (((N - 1 : ℕ) : ZMod N)).val = N - 1 := ZMod.val_natCast_of_lt (by omega)
    have h1 := h_abs_hyp_42 (e, fun _ => 0) α₁
    have h2 := h_abs_hyp_42 (e, fun _ => ((N - 1 : ℕ) : ZMod N)) α₁
    simp only [convexMeasureDef_790, ZMod.val_zero, zmodDef_48] at h1 h2
    push_cast [Nat.cast_sub hN1] at h1 h2
    set z : ℤ := (e : MatrixLinearNs1586 κ m → ℤ) α₁
    rcases le_or_gt 0 z with hz | hz
    · have hz' : (0 : ℝ) ≤ z := by exact_mod_cast hz
      have h3 := le_abs_self ((N : ℝ) * z + ((N : ℝ) - 1))
      have h4 : (0 : ℝ) ≤ N * z := by positivity
      linarith
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      rw [add_zero] at h1
      have h3 := neg_le_abs ((N : ℝ) * z)
      have h4 : (N : ℝ) * z ≤ -N := by nlinarith
      linarith
  have h_le_hyp_4876 : ∀ i, (N₁ : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans h_step_hyp_29566 (le_trans ?_ (hQ i))
    have h2 : (2 : ℝ) ≤ sc.T ^ (cF + 100) :=
      le_trans (le_trans (by norm_num) h_le_hyp_12414) (le_self_pow₀ val_fld_5822 (by omega))
    have val_fld_4070 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) = (N / 2) * 2 := by ring
      _ ≤ IsMatrixLinearNePred4 * sc.T ^ (cF + 100) := mul_le_mul h_le_hyp_7934 h2 (by norm_num) (by linarith)
  have h_log_le_hyp_894 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_log_hyp_64 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have h_le_hyp_2644 : (q₀ : ℝ) ^ m * sc.T ^ cF ≤ N₁ := by
    have h_step_hyp_48100 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.card_le_lem_534]
    have h_le_hyp_8958 : (q₀ : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by push_cast; exact h_step_hyp_57422
    have h1 : (q₀ : ℝ) ^ m ≤ (((10 : ℕ) : ℝ) / ε) ^ r :=
      le_trans (pow_le_pow_left₀ (Nat.cast_nonneg _) h_le_hyp_8958 m) (pow_le_pow_right₀ h_step_hyp_48100 hS.prop_fld_800)
    have h2 : sc.T ^ cF ≤ sc.T ^ (cF + 100) := pow_le_pow_right₀ val_fld_5822 (by omega)
    refine le_trans ?_ hN₁
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h_step_hyp_29554 : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ sc.T := by
    have hΘ := hS.core_arithmetic_le_lem_686
    have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
      simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.val_fld_5624
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.prop_fld_538
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have core_arithmetic_eq_lem_23628 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  let B'' : towerBound → MatrixLinearNs796 (κ := κ) Q := fun o => convexMeasureDef_326 1 (B' o) (X₀ o)
  have hU' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' (mvpoly_poly_eq_lem_28 X₀ D)) := by
    let e : MatrixLinearNs2330 𝓔 N × ((MatrixLinearNs1586 κ m → ZMod N₁) × MatrixLinearNs796 (κ := κ) Q) ≃ MatrixLinearNs796 (κ := κ) Q × (MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod N₁)) :=
      { toFun := fun p => (p.2.2, p.1, p.2.1), invFun := fun p => (p.2.1, p.2.2, p.1),
        left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    exact PolynomialRingsNs52.convex_measure_eq_lem_5558 (matrix_linear_eq_of_bij_lem e.bijective) _ hU
  have hV : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B'' (mvpoly_poly_eq_lem_28 X₀ D)) := by
    have h := MatrixLinearNs1134.matrix_linear_eq_lem_2346 hU' (fun p : MatrixLinearNs2330 𝓔 N × (MatrixLinearNs1586 κ m → ZMod N₁) =>
      (fun α => (((1 : ℤ) * convexMeasureDef_790 𝓔 N p.1 α : ℤ) : ZMod (Q α.2)) : MatrixLinearNs796 (κ := κ) Q))
    exact h
  obtain ⟨h_step_hyp_21408, hXD, h_step_hyp_8856⟩ := (convex_measure_iff_lem_102).1 hV
  obtain ⟨h_step_hyp_53230, h_step_hyp_36800, h_step_hyp_5424⟩ := (convex_measure_iff_lem_102).1 hXD
  have h_step_hyp_36744 : Indep B'' D := h_step_hyp_8856.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.2)
  have h_step_hyp_2200 : Indep B'' X₀ := h_step_hyp_8856.mono (fun _ _ h => h) (fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.1)
  have h_step_hyp_6020 : Indep X₀ (mvpoly_poly_eq_lem_28 B'' D) := (Indep.convex_measure_eq_lem_18 h_step_hyp_8856 h_step_hyp_5424).2
  have h_step_hyp_33488 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B'' D) := (convex_measure_iff_lem_102).2 ⟨h_step_hyp_21408, h_step_hyp_36800, h_step_hyp_36744⟩
  let F : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1988 w (ZMod (Q α.2)) := fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988
  let matrixLinearDef_644 : towerBound → MatrixLinearNs796 (κ := κ) Q := fun o => IsZmodZmodEqPred20 (Q := fun α : MatrixLinearNs1586 κ m => Q α.2) (q := fun _ => N₁) (B'' o) (D o)
  have h_step_hyp_49954 : MatrixLinearNs1134 matrixLinearDef_644 := by
    have h := MatrixLinearNs1134.matrix_linear_eq_lem_2346 h_step_hyp_33488 (fun d : MatrixLinearNs1586 κ m → ZMod N₁ =>
      (fun α => (((d α).val : ℕ) : ZMod (Q α.2)) : MatrixLinearNs796 (κ := κ) Q))
    exact ((convex_measure_iff_lem_102).1 h).1
  set f := (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y matrixLinearDef_644 with h_step_hyp_3754
  have hfN : ConvexMeasureConeNs14 f := convex_measure_eq_lem_3976 ((ConvexMeasureNs1988.coreArithmeticDef_34 F).mean matrixLinearDef_644 h_step_hyp_49954)
  have h_step_hyp_57310 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B'' D) f := ConvexMeasureConeNs2.mono ((ConvexMeasureNs1988.coreArithmeticDef_34 F).fix matrixLinearDef_644 h_step_hyp_49954) (fun ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp only [matrixLinearDef_644, h.1, h.2])
  have h_le_hyp_13994 : Loc X₀ := h_step_hyp_53230.1
  have h_log_hyp_276 : Loc B'' := h_step_hyp_21408.1
  have h_step_hyp_61934 : tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 X₀) = 0 :=
    ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1226.artin_galois_eq_zero_lem_1006 h_step_hyp_6020.symm hfN h_step_hyp_57310 (convex_measure_eq_lem_6708 (W := w.A.toConvexMeasureNs210) h_le_hyp_13994)
  have h_step_hyp_48964 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B'' D) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B'') := ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (W := w.A.toConvexMeasureNs210) h_log_hyp_276)
    (fun ω ω' h => by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h; exact h.1)
  have h_step_hyp_29274 : tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 B'' X₀)) = tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B'') := by
    rw [(convex_measure_eq_zero_lem_1022 (W := w.A.toConvexMeasureNs210) h_step_hyp_2200).1, convex_measure_eq_lem_5090, convex_measure_eq_lem_500,
      CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h_step_hyp_6020 (convex_measure_eq_lem_3042 (W := w.A.toConvexMeasureNs210) h_le_hyp_13994) (convex_measure_eq_lem_6708 (W := w.A.toConvexMeasureNs210) h_le_hyp_13994)
        h_step_hyp_48964 h_step_hyp_57310, convex_measure_eq_lem_500]
  have h_step_hyp_22042 : ∀ α (B₀ : towerBound → ZMod (Q α.2)) (Y₀ : towerBound → ZMod N₁), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ Y₀) →
      tensorLiouvilleDef_126 ((F α).Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 Y₀))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ Y₀ hu
    obtain ⟨hR, h_cont_hyp_150, hp, h_le_hyp_7478, h_step_hyp_45838, matrix_linear_eq_lem_5150, hmn, hst, h_val_hyp_138, hon, hsupp, -, -⟩ := h_step_hyp_22670 α
    exact h_eq_hyp_6282 w sc g hR h_cont_hyp_150 q₀ hp h_le_hyp_7478 (i₀ - kl) (kl + val_fld_1420) h_step_hyp_45838 matrix_linear_eq_lem_5150 (IsSumZmodLePred g i₀ kl val_fld_1420 α) m hmn hst h_val_hyp_138 hon
      hsupp N₁ h_le_hyp_2644 (Q α.2) (h_le_hyp_4876 α.2) (h_log_le_hyp_894 α.2) (J α) B₀ Y₀ hu
  have h_step_hyp_49200 := ArtinDedekindLSeries.ConvexMeasureNs378.convex_measure_prop_of_zmod_lem_72 w F (N := N₁) (B := B'') (E := X₀) (Ξ := D) hV
    (fun _ _ => (0 : ℤ)) h_step_hyp_22042
  have h_step_hyp_4658 : (fun ω α => B'' ω α + ((((0 : ℤ) + (((D ω α).val : ℤ) : ℤ)) : ℤ) : ZMod (Q α.2))) = matrixLinearDef_644 := by
    funext ω α
    simp [matrixLinearDef_644, IsZmodZmodEqPred20]
  rw [h_step_hyp_4658] at h_step_hyp_49200
  have h_eq_hyp_7806 : tensorLiouvilleDef_126 f (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B'') ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by
    refine h_step_hyp_49200.trans ?_
    have h1 : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (sc.T ^ 100)⁻¹ ≤ sc.T⁻¹ := by
      rw [mul_inv_le_iff₀ (by positivity)]
      rw [show sc.T ^ 100 = sc.T * sc.T ^ 99 by ring, ← mul_assoc, inv_mul_cancel₀ val_fld_2864.ne', one_mul]
      exact h_step_hyp_29554.trans (le_self_pow₀ val_fld_5822 (by norm_num))
    refine h1.trans ?_
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  exact ⟨h_eq_hyp_7806, h_step_hyp_61934, h_step_hyp_29274⟩

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1624
