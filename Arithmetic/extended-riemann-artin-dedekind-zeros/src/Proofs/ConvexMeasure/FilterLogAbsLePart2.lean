module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ConvexMeasureNs378SumLe822
public import Proofs.ConvexMeasure.ConvexMeasureNs378ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs1388MatrixLinearNs708
public import Proofs.ConvexMeasure.ConvexMeasureNs1570MatrixLinearExists
public import Proofs.ConvexMeasure.PolynomialRingsNs50ExpExistsPrimePart2
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasure86
public import Proofs.ConvexMeasure.PolynomialRingsNs50ConvexMeasureExp
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticEqPart17
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs476
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.CoreArithmetic.AnalyticZeroFreeConvexMeasureLt

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section



namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

theorem log_abs_le_of_inj_lem_32 (hH : IsExpGaloisExistsPred) : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, IsMatrixLinearNePred4 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α),
    ∀ (B' : towerBound → MatrixLinearNs796 (κ := κ) Q) (X : towerBound → MatrixLinearNs2330 𝓔 N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B' X) →
      dist ((IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B')
        ((ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y (fun o => convexMeasureDef_326 1 (B' o) (X o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') ≤
        ConvexMeasureNs1482.tendstoDef sc 5 := by
  classical
  obtain ⟨linearRecurrenceDef_38, h_eq_hyp_6892⟩ := ArtinDedekindLSeries.ConvexMeasureNs1388.ConvexMeasureNs1570.zmod_eq_lem_188 hH 100
  obtain ⟨cF, h_eq_hyp_6282⟩ := ArtinDedekindLSeries.PolynomialRingsNs50.exp_exists_of_prime_lem_8 hH 100
  refine ⟨10, linearRecurrenceDef_38 + cF + 100, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 h_step_hyp_37910 Q _ hQ h_log_hyp_64 J B' X hU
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
  have h_step_hyp_40682 : ∀ α : MatrixLinearNs1586 κ m, ArtinDedekindLSeries.ConvexMeasureNs1388.MatrixLinearNs708 linearRecurrenceDef_38 sc g q₀ (i₀ - kl) (kl + val_fld_1420) m (IsSumZmodLePred g i₀ kl val_fld_1420 α) N :=
    fun α => ArtinDedekindLSeries.ConvexMeasureNs378.convex_measure_prop_of_prime_lem_42 hE hS (by norm_num) (by omega) h_step_hyp_15492 h_le_hyp_13914 h_step_hyp_57422 α
  have h_step_hyp_22670 : ∀ α : MatrixLinearNs1586 κ m, ArtinDedekindLSeries.ConvexMeasureNs1388.MatrixLinearNs708 cF sc g q₀ (i₀ - kl) (kl + val_fld_1420) m (IsSumZmodLePred g i₀ kl val_fld_1420 α) N :=
    fun α => ArtinDedekindLSeries.ConvexMeasureNs378.convex_measure_prop_of_prime_lem_42 hE hS (by norm_num) (by omega) h_step_hyp_15492 h_le_hyp_13914 h_step_hyp_57422 α
  have h_le_hyp_12414 : (10 : ℝ) ^ 12 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 12 ≤ 5000)) hE.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_12414
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_mem_hyp_1064 : sc.T ^ 100 ≤ sc.T ^ (linearRecurrenceDef_38 + cF + 100) := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_le_hyp_13692 : 2 * sc.T ^ 10 ≤ sc.T ^ 100 := by
    have h1 : sc.T ^ 100 = sc.T ^ 90 * sc.T ^ 10 := by rw [← pow_add]
    have h2 : (2 : ℝ) ≤ sc.T ^ 90 := le_trans (by norm_num) (le_trans h_le_hyp_12414 (le_self_pow₀ val_fld_5822 (by norm_num)))
    rw [h1]; nlinarith [pow_pos val_fld_2864 10]
  have hN2 : (2 : ℝ) ≤ N := by
    have h1 : (1 : ℝ) ≤ ((10 : ℕ) : ℝ) / ε := by
      rw [le_div_iff₀ hε]
      push_cast
      linarith [hS.card_le_lem_534]
    have h2 : (1 : ℝ) ≤ (((10 : ℕ) : ℝ) / ε) ^ r := one_le_pow₀ h1
    have h3 : sc.T ≤ sc.T ^ (linearRecurrenceDef_38 + cF + 100) := le_self_pow₀ val_fld_5822 (by omega)
    have h4 := hS.convex_measure_le_lem_1188
    have h5 : (2 : ℝ) ≤ sc.T := le_trans (by norm_num) h_le_hyp_12414
    have core_arithmetic_eq_lem_23628 : sc.T ^ (linearRecurrenceDef_38 + cF + 100) ≤ (((10 : ℕ) : ℝ) / ε) ^ r * sc.T ^ (linearRecurrenceDef_38 + cF + 100) :=
      le_mul_of_one_le_left (by positivity) h2
    linarith
  have h_le_hyp_7934 : (N : ℝ) / 2 ≤ IsMatrixLinearNePred4 := by
    obtain ⟨h_step_hyp_41136⟩ : Nonempty towerBound := inferInstance
    have hκ' : 0 < κ := by
      rw [hS.prop_fld_498]
      exact Nat.ceil_pos.2 (by positivity)
    let α₁ : MatrixLinearNs1586 κ m := (⟨0, hκ'⟩, 0)
    let e := (X h_step_hyp_41136).1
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
  have h_le_hyp_4876 : ∀ i, (N : ℝ) * sc.T ^ 10 ≤ Q i := by
    intro i
    refine le_trans ?_ (hQ i)
    have val_fld_4070 : (0 : ℝ) ≤ N := by linarith
    calc (N : ℝ) * sc.T ^ 10 = (N / 2) * (2 * sc.T ^ 10) := by ring
      _ ≤ IsMatrixLinearNePred4 * sc.T ^ (linearRecurrenceDef_38 + cF + 100) := by
        apply mul_le_mul h_le_hyp_7934 (h_le_hyp_13692.trans h_mem_hyp_1064) (by positivity) (by linarith)
  have h_log_le_hyp_894 : ∀ i, Real.log (Q i) ≤ sc.T / 2 := by
    intro i
    refine (h_log_hyp_64 i).trans ?_
    have : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
      calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
        _ = sc.T := Real.rpow_one _
    linarith
  have hκ : 0 < κ := by
    rw [hS.prop_fld_498]
    exact Nat.ceil_pos.2 (by positivity)
  let α₀ : MatrixLinearNs1586 κ m := (⟨0, hκ⟩, 0)
  choose hG he hJ' Q₂ h_step_hyp_28328 hQ₂ h_log_hyp_436 h_le_hyp_5118 using fun α : MatrixLinearNs1586 κ m =>
    h_eq_hyp_6892 w sc g q₀ (i₀ - kl) (kl + val_fld_1420) m (IsSumZmodLePred g i₀ kl val_fld_1420 α) N (h_step_hyp_40682 α) (Q α.2) (h_le_hyp_4876 α.2) (h_log_le_hyp_894 α.2) (J α)
  have : ∀ α, NeZero (Q₂ α) := h_step_hyp_28328
  let sc' := ArtinDedekindLSeries.ConvexMeasureNs1388.ConvexMeasureNs1570.matrix_linear_exists_lem_612 sc 100 (hG α₀) (he α₀)
  let J' : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc' (Q α.2) (IsSumZmodLePred g i₀ kl val_fld_1420 α) := fun α => (hJ' α).choose
  have h_step_hyp_45874 : ∀ α, (J' α).Y = (J α).Y := fun α => (hJ' α).choose_spec
  let J₂ : ∀ α : MatrixLinearNs1586 κ m, w.ConvexMeasureNs1206 sc' (Q₂ α) (IsSumZmodLePred g i₀ kl val_fld_1420 α) := fun α => (h_le_hyp_5118 α).some
  obtain ⟨I, hI⟩ : Loc (mvpoly_poly_eq_lem_28 B' X) := hU.1
  obtain ⟨D, JD, hdisj, h_step_hyp_36800, h_step_hyp_14404⟩ := disjoint_exists_lem_62 (∀ α : MatrixLinearNs1586 κ m, ZMod (Q₂ α)) I
  have h_eq_hyp_4562 : Indep (mvpoly_poly_eq_lem_28 B' X) D :=
    convex_measure_prop_of_disjoint_lem_2 hI (CombinatoricsGraphNs104.card_eq_lem_652 h_step_hyp_14404) hdisj
  have hB' : MatrixLinearNs1134 B' := ((convex_measure_iff_lem_102).1 hU).1
  have hX : MatrixLinearNs1134 X := ((convex_measure_iff_lem_102).1 hU).2.1
  have hB'X : Indep B' X := ((convex_measure_iff_lem_102).1 hU).2.2
  have h_le_hyp_8378 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 B' X) D) := (convex_measure_iff_lem_102).2 ⟨hU, h_step_hyp_36800, h_eq_hyp_4562⟩
  have h_lt_hyp_20 : MatrixLinearNs1134 fun ω => (B' ω, X ω, D ω) :=
    PolynomialRingsNs52.convex_measure_eq_lem_5558 (matrix_linear_eq_of_bij_lem (Equiv.prodAssoc _ _ _).bijective) _ h_le_hyp_8378
  let ι : MatrixLinearNs796 (κ := κ) Q → ∀ α : MatrixLinearNs1586 κ m, ZMod (Q₂ α) := fun b α => (((b α).val : ℤ) : ZMod (Q₂ α))
  let B'' : towerBound → ∀ α : MatrixLinearNs1586 κ m, ZMod (Q₂ α) := fun ω => D ω + ι (B' ω)
  let F : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1988 w (ZMod (Q α.2)) := fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988
  let F₂ : ∀ α : MatrixLinearNs1586 κ m, ConvexMeasureNs1988 w (ZMod (Q₂ α)) := fun α => (J₂ α).toArtinGaloisNs814.toConvexMeasureNs1988
  let V : towerBound → MatrixLinearNs796 (κ := κ) Q := fun o => convexMeasureDef_326 1 (B' o) (X o)
  let V₂ : towerBound → ∀ α : MatrixLinearNs1586 κ m, ZMod (Q₂ α) := fun ω α => D ω α + ((((B' ω α).val : ℤ) + convexMeasureDef_790 𝓔 N (X ω) α : ℤ) : ZMod (Q₂ α))
  have h_le_hyp_6386 : MatrixLinearNs1134 V := PolynomialRingsNs52.convex_measure_eq_lem_5558 convex_measure_prop_lem_1638 (mvpoly_poly_eq_lem_28 B' X) hU
  have h_step_hyp_53240 : MatrixLinearNs1134 V₂ := by
    have h1 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D (mvpoly_poly_eq_lem_28 B' X)) := (convex_measure_iff_lem_102).2 ⟨h_step_hyp_36800, hU, h_eq_hyp_4562.symm⟩
    have h2 := MatrixLinearNs1134.matrix_linear_eq_lem_2346 h1 (fun p : MatrixLinearNs796 (κ := κ) Q × MatrixLinearNs2330 𝓔 N => fun α : MatrixLinearNs1586 κ m =>
      ((((p.1 α).val : ℤ) + convexMeasureDef_790 𝓔 N p.2 α : ℤ) : ZMod (Q₂ α)))
    exact ((convex_measure_iff_lem_102).1 h2).1
  set a := (ConvexMeasureNs1988.coreArithmeticDef_34 F).Y V with h_step_hyp_7092
  set a₂ := (ConvexMeasureNs1988.coreArithmeticDef_34 F₂).Y V₂ with h_step_hyp_18624
  have ha : a.integrable_integral_eq_of_tendsto_lem = 0 := (ConvexMeasureNs1988.coreArithmeticDef_34 F).mean V h_le_hyp_6386
  have matrix_eq_lem_2288 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B' X) a := ConvexMeasureConeNs2.mono ((ConvexMeasureNs1988.coreArithmeticDef_34 F).fix V h_le_hyp_6386) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    simp only [V, h.1, h.2])
  have ha₂ : a₂.integrable_integral_eq_of_tendsto_lem = 0 := (ConvexMeasureNs1988.coreArithmeticDef_34 F₂).mean V₂ h_step_hyp_53240
  have h_eq_hyp_2346 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (fun ω => D ω + ι (B' ω)) X) a₂ := ConvexMeasureConeNs2.mono ((ConvexMeasureNs1988.coreArithmeticDef_34 F₂).fix V₂ h_step_hyp_53240) (fun ω ω' h => by
    simp only [Prod.mk.injEq] at h
    funext α
    have h1 := congrFun h.1 α
    simp only [V₂, ι, Pi.add_apply] at h1 ⊢
    push_cast at h1 ⊢
    rw [← add_assoc, ← add_assoc, h1, h.2])
  have hcard : ∀ α, (Q₂ α : ℝ) ≤ Real.exp sc'.T := by
    intro α
    have hpos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    rw [← Real.exp_log hpos]
    apply Real.exp_le_exp.2
    show Real.log (Q₂ α) ≤ 4 * sc.T
    linarith [h_log_hyp_436 α]
  have val_fld_3994 : ∀ α : MatrixLinearNs1586 κ m, IsMatrixLinearNePred4 / (Q α.2 : ℝ) ≤ 1 / 8 := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos]
    have h_dvd_hyp_98 : (8 : ℝ) ≤ sc.T ^ (linearRecurrenceDef_38 + cF + 100) := le_trans (le_trans (by norm_num) h_le_hyp_12414) (le_self_pow₀ val_fld_5822 (by omega))
    have := hQ α.2
    nlinarith
  have core_arithmetic_exists_lem_828 := ArtinDedekindLSeries.ConvexMeasureNs378.convex_measure_prop_of_exp_zmod_lem w J' J₂ (fun α => hQ₂ α) hcard h_lt_hyp_20 (fun x α => convexMeasureDef_790 𝓔 N x α)
    (fun x α => h_abs_hyp_42 x α) val_fld_3994
  have hA : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y
      (fun ω α => B' ω α + ((convexMeasureDef_790 𝓔 N (X ω) α : ℤ) : ZMod (Q α.2))) = a := by
    show ConvexMeasureNs1988.IsConvexMeasureEqPred134 _ _ = ConvexMeasureNs1988.IsConvexMeasureEqPred134 _ _
    unfold ConvexMeasureNs1988.IsConvexMeasureEqPred134
    congr 1
    funext α
    show (J' α).Y _ = (J α).Y _
    rw [h_step_hyp_45874 α]
    congr 1
    funext ω
    simp [V, convexMeasureDef_326]
  rw [hA] at core_arithmetic_exists_lem_828
  have h_step_hyp_22042 : ∀ α (B₀ : towerBound → ZMod (Q α.2)) (X₀ : towerBound → ZMod N), MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B₀ X₀) →
      tensorLiouvilleDef_126 ((F α).Y (mvpolyPolyDef_12 B₀ (core_arithmetic_iff_lem_206 X₀))) (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B₀) ≤ (sc.T ^ 100)⁻¹ := by
    intro α B₀ X₀ hu
    obtain ⟨hR, h_cont_hyp_150, hp, h_le_hyp_7478, h_step_hyp_45838, matrix_linear_eq_lem_5150, hmn, hst, h_val_hyp_138, hon, hsupp, h_dvd_hyp_110, -⟩ := h_step_hyp_22670 α
    exact h_eq_hyp_6282 w sc g hR h_cont_hyp_150 q₀ hp h_le_hyp_7478 (i₀ - kl) (kl + val_fld_1420) h_step_hyp_45838 matrix_linear_eq_lem_5150 (IsSumZmodLePred g i₀ kl val_fld_1420 α) m hmn hst h_val_hyp_138 hon
      hsupp N h_dvd_hyp_110 (Q α.2) (h_le_hyp_4876 α.2) (h_log_le_hyp_894 α.2) (J α) B₀ X₀ hu
  have h_step_hyp_49200 := ArtinDedekindLSeries.ConvexMeasureNs378.convex_measure_prop_of_zmod_lem_72 w F (N := N) (B := B') (E := fun ω => (X ω).1)
    (Ξ := fun ω => (X ω).2) hU (fun e α => (N : ℤ) * e.1 α) h_step_hyp_22042
  have hV : (fun ω α => B' ω α + (((N : ℤ) * ((X ω).1 : MatrixLinearNs1586 κ m → ℤ) α + (((X ω).2 α).val : ℤ) : ℤ) :
      ZMod (Q α.2))) = V := by
    funext ω α
    simp [V, convexMeasureDef_326, convexMeasureDef_790]
  rw [hV] at h_step_hyp_49200
  have h_step_hyp_15028 := ArtinDedekindLSeries.PolynomialRingsNs50.convex_measure_prop_lem_86 w.A h_lt_hyp_20 ι ha matrix_eq_lem_2288 ha₂ h_eq_hyp_2346 core_arithmetic_exists_lem_828 h_step_hyp_49200
  have h_step_hyp_40286 : (IsPolynomialRingsLtPred96 (N := N) 𝓔 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X = absDef_484 X (a ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B') := by
    unfold IsPolynomialRingsLtPred96
    rw [ArtinDedekindLSeries.ConvexMeasureNs1988.convex_measure_eq_lem_4878 _ B' X hU]
    simp only [PolynomialRingsNs52.convex_measure_prop_lem_130, PolynomialRingsNs52.tensorLiouvilleDef_10, ConvexMeasureNs1988.tensorLiouvilleDef_10, one_smul]
    rfl
  rw [h_step_hyp_40286, dist_comm]
  refine h_step_hyp_15028.2.2.trans ?_
  have hΘ := hS.core_arithmetic_le_lem_686
  have h_step_hyp_29554 : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) ≤ sc.T := by
    have hcard : (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) = κ * (m + 1) := by
      simp [MatrixLinearNs1586, Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have h1 : (κ : ℝ) ≤ Θ := hS.val_fld_5624
    have h2 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
    have h3 : Θ ^ 3 ≤ Θ ^ (linearRecurrenceDef_38 + cF + 100) := pow_le_pow_right₀ (by linarith) (by omega)
    have h4 := hS.prop_fld_538
    have h5 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) :=
      mul_le_mul h1 (by linarith) (by positivity) (by linarith)
    have core_arithmetic_eq_lem_23628 : Θ * (Θ + 1) ≤ Θ ^ 3 := by nlinarith
    linarith
  have h_le_hyp_3870 : H B' ≤ sc.T ^ 2 := by
    rw [MatrixLinearNs1134.H hB']
    have hc : (Fintype.card (MatrixLinearNs796 (κ := κ) Q) : ℝ) = ∏ α : MatrixLinearNs1586 κ m, (Q α.2 : ℝ) := by
      simp [MatrixLinearNs796, Fintype.card_pi, ZMod.card]
    rw [hc, Real.log_prod (fun α _ => by exact_mod_cast NeZero.ne (Q α.2))]
    calc ∑ α : MatrixLinearNs1586 κ m, Real.log (Q α.2) ≤ ∑ _α : MatrixLinearNs1586 κ m, sc.T / 2 :=
          Finset.sum_le_sum fun α _ => h_log_le_hyp_894 α.2
      _ = (Fintype.card (MatrixLinearNs1586 κ m) : ℝ) * (sc.T / 2) := by simp
      _ ≤ sc.T ^ 2 := by nlinarith
  have h_le_hyp_7958 : sc'.e ≤ (sc.T ^ 21)⁻¹ := by
    show ((4 * sc.T) ^ (100 + 1))⁻¹ ≤ (sc.T ^ 21)⁻¹
    apply inv_anti₀ (by positivity)
    calc sc.T ^ 21 ≤ sc.T ^ (100 + 1) := pow_le_pow_right₀ val_fld_5822 (by norm_num)
      _ ≤ (4 * sc.T) ^ (100 + 1) := pow_le_pow_left₀ val_fld_2864.le (by linarith) _
  have h_le_hyp_3706 : sc'.τ ≤ (sc.T ^ 84)⁻¹ := by
    show sc.τ ≤ (sc.T ^ 84)⁻¹
    have h_le_hyp_14096 : sc.e ≤ (sc.T ^ 20)⁻¹ := by
      have h0 := hE.polynomial_rings_exists_lem_300.2.2
      have h_le_hyp_11598 : sc.T ^ (20 : ℝ) = sc.T ^ (20 : ℕ) := by
        rw [← Real.rpow_natCast]
        norm_num
      rwa [Real.rpow_neg val_fld_2864.le, h_le_hyp_11598] at h0
    have hq : sc.e / sc.T ≤ (sc.T ^ 21)⁻¹ := by
      rw [div_le_iff₀ val_fld_2864]
      calc sc.e ≤ (sc.T ^ 20)⁻¹ := h_le_hyp_14096
        _ = (sc.T ^ 21)⁻¹ * sc.T := by
          rw [show sc.T ^ 21 = sc.T ^ 20 * sc.T from pow_succ _ _, mul_inv, mul_assoc, inv_mul_cancel₀ val_fld_2864.ne',
            mul_one]
    calc sc.τ ≤ (sc.e / sc.T) ^ 4 := sc.prop_fld_2020
      _ ≤ ((sc.T ^ 21)⁻¹) ^ 4 := pow_le_pow_left₀ (div_nonneg sc.polynomial_rings_lt_lem_40.le val_fld_2864.le) hq 4
      _ = (sc.T ^ 84)⁻¹ := by rw [inv_pow, ← pow_mul]
  have h_le_hyp_6108 : 0 < IsMatrixLinearNePred4 := by linarith
  have hy0 : ∀ α : MatrixLinearNs1586 κ m, 0 ≤ IsMatrixLinearNePred4 / (Q α.2 : ℝ) := fun α => div_nonneg h_le_hyp_6108.le (Nat.cast_nonneg _)
  have hy : ∀ α : MatrixLinearNs1586 κ m, IsMatrixLinearNePred4 / (Q α.2 : ℝ) ≤ (sc.T ^ 100)⁻¹ := by
    intro α
    have hpos : (0 : ℝ) < Q α.2 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α.2))
    rw [div_le_iff₀ hpos, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
    have := hQ α.2
    nlinarith
  have hfin := ArtinDedekindLSeries.ConvexMeasureNs378.card_sum_le_lem_14 (fun α : MatrixLinearNs1586 κ m => IsMatrixLinearNePred4 / (Q α.2 : ℝ)) h_le_hyp_12414 sc'.polynomial_rings_lt_lem_40.le h_le_hyp_7958 sc'.core_arithmetic_lt_lem_244.le h_le_hyp_3706 hy0 hy
    h_step_hyp_29554 h_le_hyp_3870
  exact hfin

end ArtinDedekindLSeries.Filter
