module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesCoreArithmeticEq
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGaloisEqPart6
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNePart2
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe436
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs2548PrimeEq18
public import Proofs.ArtinGalois.ArtinGaloisNs3146PolynomialRingsFinrank
public import Proofs.ArtinGalois.ArtinGaloisNs1136ArtinGaloisEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1614PolynomialRingsEq
public import Proofs.ArtinGalois.QuantitativeCoreArithmeticLe

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries

open AnalyticZeroFree AnalyticZeroFree.Field PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem ArtinGaloisNs1672.artinGaloisDef_14 (hH : AnalyticZeroFree.Field.Quantitative.IsExpGaloisExistsPred L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_le_hyp_6298 : ℕ, c₀ ≤ h_le_hyp_6298 → ∀ (convexMeasureDef_830 primitiveElementConstant c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (ArtinGaloisNs846 : ArtinGaloisNs692 L β₀ A a c B) (R : ArtinGaloisNs1672 ArtinGaloisNs846 K₀ Q cH convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant), x₀ ≤ ArtinGaloisNs846.x →
    ∀ (X : R.ArtinGaloisNs1844 → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D ArtinGaloisNs846.q) (artinGaloisDef_1172 : Fin ArtinGaloisNs846.I → towerBound → convexMeasureDef_696 ArtinGaloisNs846.w.D R.q'), R.IsArtinGaloisEqPred2044 X artinGaloisDef_1172 →
      tensorLiouvilleDef_126 (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) (R.MatrixLinearNs1124 X artinGaloisDef_1172) ≤ R.logCardDef + ArtinGaloisNs846.I * ArtinGaloisNs846.x ^ (-9 : ℝ) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := ArtinGaloisNs1672.core_arithmetic_eq_lem_24 (L := L) β₀ A a K₀ Q cH
  obtain ⟨cN, hN⟩ := ArtinGaloisNs1672.artin_galois_eq_zero_lem_634 (L := L) β₀ A a K₀ Q cH
  obtain ⟨artinGaloisDef_1328, hL⟩ := SchemesCurvesNs564.artin_galois_ne_zero_lem_534 (L := L) hH 4 1
  obtain ⟨h_mem_hyp_2718, hB⟩ := ArtinGaloisNs3146.polynomial_rings_prop_of_finrank_lem (L := L) β₀ A a K₀ Q cH
  refine ⟨max (max cF cN) (max artinGaloisDef_1328 8), fun h_le_hyp_6298 hc convexMeasureDef_830 primitiveElementConstant c B => ?_⟩
  have hcF : cF ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hc
  have h_le_hyp_2026 : cN ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hc
  have prop_fld_2202 : artinGaloisDef_1328 ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc
  have h_le_hyp_2116 : 8 ≤ h_le_hyp_6298 := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc
  obtain ⟨polynomial_rings_eq_lem_7034, hxF⟩ := hF h_le_hyp_6298 hcF convexMeasureDef_830 primitiveElementConstant c B
  obtain ⟨h_step_hyp_48714, h_step_hyp_16150⟩ := hN h_le_hyp_6298 h_le_hyp_2026 convexMeasureDef_830 primitiveElementConstant c B
  refine ⟨max (max polynomial_rings_eq_lem_7034 h_step_hyp_48714) (max h_mem_hyp_2718 (100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun ArtinGaloisNs846 R hx X artinGaloisDef_1172 h_ideal_le_hyp_2 => ?_⟩
  have h_le_hyp_2488 : polynomial_rings_eq_lem_7034 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_step_hyp_17530 : h_step_hyp_48714 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have h_le_hyp_8726 : h_mem_hyp_2718 ≤ ArtinGaloisNs846.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have h_le_hyp_1736 : 100 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ ArtinGaloisNs846.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by
    have : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    exact_mod_cast this
  have h_step_hyp_39710 : 100 ≤ ArtinGaloisNs846.x := by nlinarith
  have hx0 : 0 < ArtinGaloisNs846.x := by linarith
  have hx1 : 1 ≤ ArtinGaloisNs846.x := by linarith
  haveI := ArtinGaloisNs846.val_fld_724
  obtain ⟨h_step_hyp_21108, h_step_hyp_30600, h_step_hyp_4460, h_step_hyp_36928, h_step_hyp_56278, h_step_hyp_14718, h_step_hyp_59102, -, h_step_hyp_35162, h_diff_hyp_96, h_le_hyp_9248, h_step_hyp_31176⟩ := hxF ArtinGaloisNs846 R h_le_hyp_2488
  obtain ⟨-, -, -, -, -, h_step_hyp_40362⟩ := h_step_hyp_16150 ArtinGaloisNs846 R h_step_hyp_17530 X artinGaloisDef_1172 h_ideal_le_hyp_2
  have hX1 := hB convexMeasureDef_830 h_le_hyp_6298 primitiveElementConstant c B ArtinGaloisNs846 R h_le_hyp_8726
  have h_step_hyp_58940 : CoreArithmeticNs3170 L ⟨R.q₀, R.prime_fld_4⟩ := by
    show ¬ ((R.q₀ : ℕ) : ℤ) ∣ NumberField.discr L
    intro hdvd
    have coeff_ne_zero_of_val_lem : NumberField.discr L ≠ 0 := NumberField.discr_ne_zero L
    have h1 : R.q₀ ≤ (NumberField.discr L).natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      rw [Int.natAbs_natCast] at this
      exact Nat.le_of_dvd (Int.natAbs_pos.mpr coeff_ne_zero_of_val_lem) this
    have h2 : ((NumberField.discr L).natAbs : ℤ) ≤ K₀ := by
      rw [Int.natCast_natAbs]; exact R.discr_le_of_finrank_norm_lem
    have h3 := R.val_fld_690
    omega
  obtain ⟨p₀, hp₀⟩ := ArtinGaloisNs2548.prime_eq_lem_18 ⟨R.q₀, R.prime_fld_4⟩ h_step_hyp_58940
  have hP : (p₀.1.P : ℕ) = R.q₀ := by rw [hp₀]
  have hmem : p₀ ∈ R.supp := (R.mem_supp p₀).2 (Or.inl ⟨by rw [hP]; exact R.val_fld_690,
    by rw [hP]; exact Nat.le_self_pow two_ne_zero _⟩)
  set p : R.supp := ⟨p₀, hmem⟩ with h_step_hyp_616
  have hPp : (p.1.1.P : ℕ) = R.q₀ := hP
  set E : SchemesCurvesNs564 L := R.L' p with hE
  have h_step_hyp_2238 : E.ConvexMeasureSitesNs2 h_le_hyp_6298 := R.prop_fld_1178 p₀ hmem
  have h_step_hyp_12922 : E.P = R.q₀ := hP
  set f : R.ArtinGaloisNs1844 → SchemesCurvesNs564.ArtinGaloisNs950 L := fun k => E.flat ArtinGaloisNs846.a₀ (R.S k) with h_step_hyp_3754
  have h_step_hyp_8398 : ∀ (b : Fin ArtinGaloisNs846.I) τ u, ∑ i ∈ Finset.range (E.CoreArithmeticNs2718 + 1), ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b},
      R.S k.1 (E.MatrixLinearNs718 ^ i * τ) (u + i * Real.log E.P) ≤ (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) / 2 := by
    intro b τ u
    have := h_step_hyp_30600 p b τ u
    simpa only [ArtinGaloisNs1136.artin_galois_eq_of_sum_lem_10 R.absDef_362 b] using this
  have h_step_hyp_42686 : ∀ (b : Fin ArtinGaloisNs846.I) τ u, ∑ i ∈ Finset.range (E.CoreArithmeticNs2718 + 1), ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b},
      R.S k.1 (E.MatrixLinearNs718 ^ i * τ) (u + i * Real.log E.P) ≤ ArtinGaloisNs846.sc.n := by
    intro b τ u
    have := h_step_hyp_4460 p hPp b τ u
    simpa only [ArtinGaloisNs1136.artin_galois_eq_of_sum_lem_10 R.absDef_362 b] using this
  have h_le_hyp_9482 : (0 : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 := by positivity
  have h_val_hyp_300 : ∀ k τ j, f k τ j ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := fun k τ j => by
    have h1 : (f k τ j : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 / 2 :=
      ArtinGaloisNs1136.artin_galois_le_of_log_sum_lem (h_step_hyp_21108 p (R.absDef_362 k)) h_le_hyp_9482 (h_step_hyp_8398 (R.absDef_362 k)) ⟨k, rfl⟩ τ j
    have h2 : (f k τ j : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by linarith [show (0 : ℝ) ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 from Nat.cast_nonneg _]
    exact_mod_cast h2
  have hdisj : ∀ k k', k ≠ k' → R.absDef_362 k = R.absDef_362 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 :=
    fun k k' h_le_hyp_916 hb τ j h0 => ArtinGaloisNs1136.artin_galois_eq_zero_lem_136 (h_step_hyp_21108 p (R.absDef_362 k))
      (k := ⟨k, rfl⟩) (k' := ⟨k', hb.symm⟩) (fun h => h_le_hyp_916 (congrArg Subtype.val h)) τ j h0
  have h_eq_hyp_7156 : ∀ b V, E.sumDef_312 (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.absDef_362 k₁ = b), f k₁ τ j) V ≤
      ArtinGaloisNs846.sc.n := by
    intro b V
    have h := ArtinGaloisNs1136.sum_le_of_log_lem (h_step_hyp_21108 p b) (h_step_hyp_42686 b) V
    have he : (fun τ j => ∑ k₁ ∈ Finset.univ.filter (fun k₁ => R.absDef_362 k₁ = b), f k₁ τ j) =
        (fun τ j => ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b}, E.flat ArtinGaloisNs846.a₀ (R.S k.1) τ j) := by
      funext τ j; exact ArtinGaloisNs1136.artin_galois_eq_of_sum_lem_10 R.absDef_362 b (fun k => f k τ j)
    rw [he]; exact_mod_cast h
  have ha := R.prop_fld_306
  have val_fld_588 : (1 : ℝ) ≤ R.Z := by linarith [R.prop_fld_1142]
  have h_le_hyp_8398 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_4.one_lt.le
  have h_le_hyp_13488 : ArtinGaloisNs846.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h2 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_le_hyp_8398
    have h3 : 0 ≤ ArtinGaloisNs846.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [R.card_le_fld_14]
  have h_step_hyp_54742 : ArtinGaloisNs846.x ^ (120 : ℕ) ≤ R.Z := by
    refine le_trans ?_ h_le_hyp_13488
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)
  have h_le_hyp_7894 : ArtinGaloisNs846.x ^ (4 : ℕ) ≤ R.Z := (pow_le_pow_right₀ hx1 (by norm_num)).trans h_step_hyp_54742
  have h_step_hyp_1252 : R.Z ≤ R.Z ^ 4 := le_self_pow₀ val_fld_588 (by norm_num)
  have h_step_hyp_5958 : (ArtinGaloisNs846.I : ℝ) ≤ R.Z := by
    refine ArtinGaloisNs846.matrix_linear_mem_lem_1192.trans (le_trans ?_ h_le_hyp_13488)
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have h_le_hyp_3590 : 0 < Real.log ArtinGaloisNs846.x := Real.log_pos (by linarith)
  have h_step_hyp_15620 : Real.log ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h_le_hyp_3894 : 1 ≤ ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 := by
    unfold ArtinGaloisNs692.mvpolyPolyMvpolyDef_106; exact Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
  have h_le_hyp_2668 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) ≤ R.Z := by
    have h1 : (ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 : ℝ) < ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 + 1 := by
      unfold ArtinGaloisNs692.mvpolyPolyMvpolyDef_106; exact Nat.ceil_lt_add_one (by positivity)
    have h2 : ArtinGaloisNs846.x * Real.log ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ 2 := by gcongr
    have h3 : ArtinGaloisNs846.x * ArtinGaloisNs846.x ^ 2 + 1 ≤ ArtinGaloisNs846.x ^ 4 := by nlinarith
    linarith
  have h_le_hyp_5240 : (100 : ℝ) ≤ R.q₀ := by
    have h1 : ArtinGaloisNs846.x ≤ ArtinGaloisNs846.x ^ ((a + 12) * (cH : ℝ) + 10 * (a + 8)) := by
      conv_lhs => rw [← Real.rpow_one ArtinGaloisNs846.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1
        (by have : (0 : ℝ) ≤ (a + 12) * cH := by positivity
            linarith)
    linarith [R.prop_fld_724]
  have hτ : R.sc'.τ ≤ 1 := AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1748.artin_galois_le_lem_3774 R.sc'
  have hD1 : (1 : ℝ) ≤ Fintype.card ArtinGaloisNs846.w.D := by rw [← AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1748.card_eq_lem_112 ArtinGaloisNs846.w]; exact core_arithmetic_eq_lem_3242
  have h_le_hyp_7746 : (0 : ℝ) < R.q' := by exact_mod_cast NeZero.pos R.q'
  have h_step_hyp_25678 : (R.q' : ℝ) ≤ ArtinGaloisNs846.q := by
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ ArtinGaloisNs846.q := Nat.cast_nonneg _
    have h1 : (R.q' : ℝ) ≤ Fintype.card ArtinGaloisNs846.w.D * R.q' := le_mul_of_one_le_left h_le_hyp_7746.le hD1
    have h2 : R.sc'.τ * ArtinGaloisNs846.q ≤ 1 * ArtinGaloisNs846.q := mul_le_mul_of_nonneg_right hτ polynomial_rings_eq_lem_1442
    linarith [h_diff_hyp_96]
  have h_mem_hyp_3966 : (Fintype.card (Fin ArtinGaloisNs846.I) : ℝ) ≤ E.Z ^ 4 := by rw [Fintype.card_fin]; exact h_step_hyp_5958.trans h_step_hyp_1252
  have h_step_hyp_54798 : (Fintype.card R.ArtinGaloisNs1844 : ℝ) ≤ E.Z ^ 4 := h_le_hyp_9248.trans h_step_hyp_1252
  have h_le_hyp_12056 : E.logCardDef_2 R.ArtinGaloisNs1844 ArtinGaloisNs846.q ≤ E.Z ^ 4 := h_step_hyp_31176.trans h_step_hyp_1252
  have h_prod_mem_hyp_26 : E.logCardDef_2 (Fin ArtinGaloisNs846.I) R.q' ≤ E.Z ^ 4 := by
    show (Fintype.card (Fin ArtinGaloisNs846.I) : ℝ) * Fintype.card ArtinGaloisNs846.w.D * Real.log R.q' ≤ R.Z ^ 4
    rw [Fintype.card_fin, ← AnalyticZeroFree.Field.Quantitative.ArtinGaloisNs1748.card_eq_lem_112 ArtinGaloisNs846.w]
    have hl : Real.log R.q' ≤ 2 * ArtinGaloisNs846.x ^ 2 := (Real.log_le_log h_le_hyp_7746 h_step_hyp_25678).trans ArtinGaloisNs846.log_eventually_lem_2
    have h_ne_zero_hyp_608 : 0 ≤ Real.log R.q' := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne R.q'))
    have hdx : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ ArtinGaloisNs846.x := by nlinarith
    have h_le_hyp_15270 : 2 * ArtinGaloisNs846.x ^ 3 ≤ R.Z := by nlinarith
    calc (ArtinGaloisNs846.I : ℝ) * Fintype.card (L ≃ₐ[ℚ] L) * Real.log R.q' ≤ R.Z * ArtinGaloisNs846.x * (2 * ArtinGaloisNs846.x ^ 2) := by gcongr
      _ = R.Z * (2 * ArtinGaloisNs846.x ^ 3) := by ring
      _ ≤ R.Z * R.Z := mul_le_mul_of_nonneg_left h_le_hyp_15270 (by linarith)
      _ ≤ R.Z ^ 4 := by rw [← sq]; exact pow_le_pow_right₀ val_fld_588 (by norm_num)
  have h_le_hyp_1200 : ArtinGaloisNs846.q * E.Υ ≤ E.top := by
    have h1 : (ArtinGaloisNs846.q : ℝ) * E.Υ ≤ Real.exp (R.Z ^ 2) := (h_step_hyp_59102 p).2.2.2
    have h2 : Real.exp (R.Z ^ 2) ≤ Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) :=
      Real.exp_le_exp.2 ((pow_le_pow_right₀ val_fld_588 (by norm_num)).trans (Nat.le_ceil _))
    have h3 : Real.exp (⌈R.Z ^ 5⌉₊ : ℝ) ≤ (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
      rw [← Real.exp_one_pow]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (by rw [h_step_hyp_12922]; linarith [Real.exp_one_lt_d9]) _
    have h4 : ((ArtinGaloisNs846.q * E.Υ : ℕ) : ℝ) ≤ (E.top : ℝ) := by
      have ht : (E.top : ℝ) = (E.P : ℝ) ^ ⌈R.Z ^ 5⌉₊ := by
        show ((E.P ^ ⌈R.Z ^ 5⌉₊ : ℕ) : ℝ) = _
        exact Nat.cast_pow _ _
      rw [ht]; push_cast; linarith
    exact_mod_cast h4
  have h_step_hyp_48474 : E.IsArtinGaloisPropPred136 4 R.absDef_362 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q R.q' X artinGaloisDef_1172 :=
    ⟨h_le_hyp_3894, h_le_hyp_2668, h_ideal_le_hyp_2, h_mem_hyp_3966, h_step_hyp_54798, h_le_hyp_12056, h_prod_mem_hyp_26, h_step_hyp_56278, h_step_hyp_14718, h_diff_hyp_96, h_le_hyp_1200, (h_step_hyp_59102 p).2.2.1⟩
  have h_step_hyp_59220 : E.SchemesCurvesNs40 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.sc.n R.q' := h_step_hyp_35162 p hPp
  have hnx : (ArtinGaloisNs846.sc.n : ℝ) ≤ 2 * ArtinGaloisNs846.x ^ 2 := by
    have h1 : R.q₀ ^ ArtinGaloisNs846.sc.n ≤ R.q' := by
      have := h_step_hyp_59220.2.1
      rw [h_step_hyp_12922] at this
      exact le_trans (Nat.le_mul_of_pos_right _ (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.Υ)) 2)) this
    have h_eq_hyp_8490 : ((R.q₀ ^ ArtinGaloisNs846.sc.n : ℕ) : ℝ) ≤ R.q' := by exact_mod_cast h1
    push_cast at h_eq_hyp_8490
    have h2 : (R.q₀ : ℝ) ^ ArtinGaloisNs846.sc.n ≤ ArtinGaloisNs846.q := h_eq_hyp_8490.trans h_step_hyp_25678
    have val_fld_1682 : 1 ≤ Real.log R.q₀ := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1)
        ((Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 100)).trans h_le_hyp_5240)
    have h3 : (ArtinGaloisNs846.sc.n : ℝ) * Real.log R.q₀ ≤ Real.log ArtinGaloisNs846.q := by
      rw [← Real.log_pow]; exact Real.log_le_log (pow_pos (by linarith only [h_le_hyp_5240]) _) h2
    have h4 : (ArtinGaloisNs846.sc.n : ℝ) ≤ ArtinGaloisNs846.sc.n * Real.log R.q₀ := le_mul_of_one_le_right (Nat.cast_nonneg _) val_fld_1682
    linarith only [h3, h4, ArtinGaloisNs846.log_eventually_lem_2]
  have h_step_hyp_15810 : (ArtinGaloisNs846.sc.n : ℝ) ≤ E.Z ^ 3 := by
    have h1 : 2 * ArtinGaloisNs846.x ^ 2 ≤ R.Z := by
      have h_step_hyp_60530 : (2 : ℝ) ≤ ArtinGaloisNs846.x ^ 2 := by nlinarith only [h_step_hyp_39710]
      calc 2 * ArtinGaloisNs846.x ^ 2 ≤ ArtinGaloisNs846.x ^ 2 * ArtinGaloisNs846.x ^ 2 := mul_le_mul_of_nonneg_right h_step_hyp_60530 (sq_nonneg _)
        _ = ArtinGaloisNs846.x ^ 4 := by ring
        _ ≤ R.Z := h_le_hyp_7894
    have h_le_hyp_14548 : R.Z ≤ R.Z ^ 3 := le_self_pow₀ val_fld_588 (by norm_num)
    show (ArtinGaloisNs846.sc.n : ℝ) ≤ R.Z ^ 3
    linarith
  have hq' : R.q' = Q ^ R.r' * E.P ^ ArtinGaloisNs846.sc.n := by
    show Q ^ R.r' * R.q₀ ^ ArtinGaloisNs846.sc.n = Q ^ R.r' * E.P ^ ArtinGaloisNs846.sc.n
    rw [h_step_hyp_12922]
  have hcop : (Q ^ R.r').Coprime E.P := by
    rw [h_step_hyp_12922]
    exact Nat.Coprime.pow_left _ ((Nat.coprime_primes R.prime_fld R.prime_fld_4).2
      (by have := R.prop_fld_1034; have := R.val_fld_690; omega))
  have h_step_hyp_22042 := hL E (h_step_hyp_2238.mono prop_fld_2202) R.absDef_362 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 ArtinGaloisNs846.q R.q' X artinGaloisDef_1172 h_step_hyp_48474 f h_val_hyp_300 hdisj ArtinGaloisNs846.sc.n (Q ^ R.r')
    h_eq_hyp_7156 h_step_hyp_15810 h_step_hyp_59220 hq' hcop
  have h_diff_hyp : 0 < R.Z := by linarith
  have hcR : 8 ≤ R.matrixDef_284 := le_trans h_le_hyp_2116 h_step_hyp_2238.1
  have hU : MatrixLinearNs1134 (fun o (k : R.ArtinGaloisNs1844) => X k o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun o (k : R.ArtinGaloisNs1844) => X k o) (E' := fun o (b : Fin ArtinGaloisNs846.I) => artinGaloisDef_1172 b o) h_ideal_le_hyp_2
  have h_step_hyp_25466 : ∀ k, MatrixLinearNs1134 (X k) := fun k => (convex_measure_iff_lem_316.mp hU).1 k
  have h_mem_hyp_1064 : ∀ k, ArtinGaloisNs2378 ArtinGaloisNs846.w R.sc' R.matrixDef_284 R.B' ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (E.IsSubmoduleIffPred (f k)) := fun k =>
    ⟨(h_step_hyp_36928 k).1, (h_step_hyp_36928 k).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, SchemesCurvesNs564.ArtinGaloisNs1624.convex_measure_le_lem_3034 E (fun τ j => h_val_hyp_300 k τ j)⟩
  set log_eventually_fld : R.ArtinGaloisNs1844 → ArtinGaloisNs846.w.W.M.F := fun k => R.ℛ.matrix_linear_exists_lem_470 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) ArtinGaloisNs846.q (X k) with h_step_hyp_306
  set absDef_186 : R.ArtinGaloisNs1844 → ArtinGaloisNs846.w.W.M.F := fun k => R.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k)) ArtinGaloisNs846.q (X k) with hyc
  have h_step_hyp_40708 : R.IsZmodZmodExistsPred8 X = core_arithmetic_prop_lem_1546 Finset.univ log_eventually_fld := rfl
  have h_le_hyp_7908 : dist (R.IsZmodZmodExistsPred8 X) (core_arithmetic_prop_lem_1546 Finset.univ absDef_186) ^ 2 = ∑ k, dist (log_eventually_fld k) (absDef_186 k) ^ 2 := by
    rw [h_step_hyp_40708]
    exact ArtinGaloisNs36.sum_eq_lem_1434 (w := ArtinGaloisNs846.w) hU log_eventually_fld absDef_186
      (fun k => R.ℛ.coreArithmeticDef_824 (X k) (h_step_hyp_36928 k) h_step_hyp_56278 (h_step_hyp_25466 k)) (fun k => R.ℛ.coreArithmeticDef_824 (X k) (h_mem_hyp_1064 k) h_step_hyp_56278 (h_step_hyp_25466 k))
      (fun k => R.ℛ.fix (X k) (h_step_hyp_36928 k) h_step_hyp_56278 (h_step_hyp_25466 k)) (fun k => R.ℛ.fix (X k) (h_mem_hyp_1064 k) h_step_hyp_56278 (h_step_hyp_25466 k))
  have hk : ∀ k, dist (log_eventually_fld k) (absDef_186 k) ^ 2 ≤
      artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) (E.IsSubmoduleIffPred (f k)) + R.sc'.e * R.sc'.T ^ 2 :=
    fun k => R.ℛ.card_prop_lem_98 (by omega) (by omega) (h_step_hyp_36928 k) (h_mem_hyp_1064 k) h_step_hyp_56278 (h_step_hyp_25466 k)
  have h_eq_hyp_4536 : ∀ b : Fin ArtinGaloisNs846.I, ∑ k : {k : R.ArtinGaloisNs1844 // R.absDef_362 k = b},
      artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k.1)) (E.IsSubmoduleIffPred (f k.1)) ≤
        Fintype.card (L ≃ₐ[ℚ] L) * ArtinGaloisNs846.sc.n * (8 * ArtinGaloisNs846.x ^ (-27 : ℝ)) := by
    intro b
    refine le_trans (SchemesCurvesNs564.card_sum_le_lem_152 (h_step_hyp_21108 p b) ArtinGaloisNs846.mvpolyPolyMvpolyDef_106) ?_
    exact mul_le_mul_of_nonneg_left (hX1 p hPp) (by positivity)
  have h_eq_hyp_1790 : ∑ k, artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) (E.IsSubmoduleIffPred (f k)) ≤
      ArtinGaloisNs846.I * (Fintype.card (L ≃ₐ[ℚ] L) * ArtinGaloisNs846.sc.n * (8 * ArtinGaloisNs846.x ^ (-27 : ℝ))) := by
    rw [← Fintype.sum_fiberwise R.absDef_362 (fun k => artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) (E.IsSubmoduleIffPred (f k)))]
    calc _ ≤ ∑ _b : Fin ArtinGaloisNs846.I, (Fintype.card (L ≃ₐ[ℚ] L) * ArtinGaloisNs846.sc.n * (8 * ArtinGaloisNs846.x ^ (-27 : ℝ)) : ℝ) :=
          Finset.sum_le_sum fun b _ => h_eq_hyp_4536 b
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have val_fld_5822 : (1 : ℝ) ≤ R.sc'.T := le_trans (by norm_num) R.sc'.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < R.sc'.T := by linarith
  have h_ideal_eq_hyp_18 : R.sc'.e * R.sc'.T ^ 2 ≤ (R.Z ^ 2)⁻¹ := by
    have he : R.sc'.e ≤ (R.sc'.T ^ R.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
    have h_eq_hyp_7790 : R.sc'.T ^ 8 ≤ R.sc'.T ^ R.matrixDef_284 := pow_le_pow_right₀ val_fld_5822 hcR
    have hZT : R.Z ^ 8 ≤ R.sc'.T := le_trans (pow_le_pow_right₀ val_fld_588 h_le_hyp_2116) h_step_hyp_2238.2.1
    calc R.sc'.e * R.sc'.T ^ 2 ≤ (R.sc'.T ^ 8)⁻¹ * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_right (he.trans (inv_anti₀ (pow_pos val_fld_2864 8) h_eq_hyp_7790)) (sq_nonneg _)
      _ = (R.sc'.T ^ 6)⁻¹ := by
          rw [show R.sc'.T ^ 8 = R.sc'.T ^ 6 * R.sc'.T ^ 2 by ring, mul_inv, mul_assoc,
            inv_mul_cancel₀ (pow_ne_zero 2 val_fld_2864.ne'), mul_one]
      _ ≤ (R.sc'.T)⁻¹ := inv_anti₀ val_fld_2864 (le_self_pow₀ val_fld_5822 (by norm_num))
      _ ≤ (R.Z ^ 8)⁻¹ := inv_anti₀ (pow_pos h_diff_hyp 8) hZT
      _ ≤ (R.Z ^ 2)⁻¹ := inv_anti₀ (pow_pos h_diff_hyp 2) (pow_le_pow_right₀ val_fld_588 (by norm_num))
  have h_card_le_hyp_386 : (Fintype.card R.ArtinGaloisNs1844 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z⁻¹ := by
    calc (Fintype.card R.ArtinGaloisNs1844 : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ R.Z * (R.Z ^ 2)⁻¹ :=
          mul_le_mul h_le_hyp_9248 h_ideal_eq_hyp_18 (mul_nonneg R.sc'.polynomial_rings_lt_lem_40.le (sq_nonneg _)) h_diff_hyp.le
      _ = R.Z⁻¹ := by rw [sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ h_diff_hyp.ne', one_mul]
  have h_eq_hyp_3496 : ArtinGaloisNs846.x ^ (-27 : ℝ) = (ArtinGaloisNs846.x ^ 27)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have h_le_hyp_3850 : (ArtinGaloisNs846.sc.n : ℝ) * (ArtinGaloisNs846.x ^ 27)⁻¹ ≤ 2 * (ArtinGaloisNs846.x ^ 25)⁻¹ := by
    have hx2 : ArtinGaloisNs846.x ^ 2 ≠ 0 := pow_ne_zero 2 hx0.ne'
    have h_le_hyp_6742 : (0 : ℝ) ≤ (ArtinGaloisNs846.x ^ 25)⁻¹ := inv_nonneg.2 (pow_nonneg hx0.le _)
    rw [show ArtinGaloisNs846.x ^ 27 = ArtinGaloisNs846.x ^ 25 * ArtinGaloisNs846.x ^ 2 by ring, mul_inv, ← mul_assoc]
    calc (ArtinGaloisNs846.sc.n : ℝ) * (ArtinGaloisNs846.x ^ 25)⁻¹ * (ArtinGaloisNs846.x ^ 2)⁻¹ ≤ 2 * ArtinGaloisNs846.x ^ 2 * (ArtinGaloisNs846.x ^ 25)⁻¹ * (ArtinGaloisNs846.x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnx h_le_hyp_6742) (inv_nonneg.2 (sq_nonneg _))
      _ = 2 * (ArtinGaloisNs846.x ^ 25)⁻¹ * (ArtinGaloisNs846.x ^ 2 * (ArtinGaloisNs846.x ^ 2)⁻¹) := by ring
      _ = 2 * (ArtinGaloisNs846.x ^ 25)⁻¹ := by rw [mul_inv_cancel₀ hx2, mul_one]
  have hS2 : dist (R.IsZmodZmodExistsPred8 X) (core_arithmetic_prop_lem_1546 Finset.univ absDef_186) ^ 2 ≤
      16 * ArtinGaloisNs846.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (ArtinGaloisNs846.x ^ 25)⁻¹ + R.Z⁻¹ := by
    rw [h_le_hyp_7908]
    have hs1 : ∑ k, dist (log_eventually_fld k) (absDef_186 k) ^ 2 ≤ ∑ k, artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) (E.IsSubmoduleIffPred (f k)) +
        Fintype.card R.ArtinGaloisNs1844 * (R.sc'.e * R.sc'.T ^ 2) := by
      calc _ ≤ ∑ k, (artinGaloisDef_168 ArtinGaloisNs846.mvpolyPolyMvpolyDef_106 (artinGaloisDef_600 ArtinGaloisNs846.a₀ (R.S k)) (E.IsSubmoduleIffPred (f k)) + R.sc'.e * R.sc'.T ^ 2) :=
            Finset.sum_le_sum fun k _ => hk k
        _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hI0 : (0 : ℝ) ≤ ArtinGaloisNs846.I := Nat.cast_nonneg _
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := Nat.cast_nonneg _
    have h_eq_hyp_1326 : (ArtinGaloisNs846.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * ArtinGaloisNs846.sc.n * (8 * ArtinGaloisNs846.x ^ (-27 : ℝ))) ≤
        16 * ArtinGaloisNs846.I * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (ArtinGaloisNs846.x ^ 25)⁻¹ := by
      rw [h_eq_hyp_3496]
      have h_dvd_hyp_98 : (0 : ℝ) ≤ 8 * ArtinGaloisNs846.I * Fintype.card (L ≃ₐ[ℚ] L) := by positivity
      calc (ArtinGaloisNs846.I : ℝ) * (Fintype.card (L ≃ₐ[ℚ] L) * ArtinGaloisNs846.sc.n * (8 * (ArtinGaloisNs846.x ^ 27)⁻¹)) =
            8 * ArtinGaloisNs846.I * Fintype.card (L ≃ₐ[ℚ] L) * ((ArtinGaloisNs846.sc.n : ℝ) * (ArtinGaloisNs846.x ^ 27)⁻¹) := by ring
        _ ≤ 8 * ArtinGaloisNs846.I * Fintype.card (L ≃ₐ[ℚ] L) * (2 * (ArtinGaloisNs846.x ^ 25)⁻¹) := mul_le_mul_of_nonneg_left h_le_hyp_3850 h_dvd_hyp_98
        _ = _ := by ring
    linarith
  have h_step_hyp_28860 : tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ absDef_186 ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) (R.MatrixLinearNs1124 X artinGaloisDef_1172) ≤ R.logCardDef + (R.Z ^ 1)⁻¹ := h_step_hyp_22042
  have hlip : tensorLiouvilleDef_126 (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) (R.MatrixLinearNs1124 X artinGaloisDef_1172) - tensorLiouvilleDef_126 (core_arithmetic_prop_lem_1546 Finset.univ absDef_186 ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) (R.MatrixLinearNs1124 X artinGaloisDef_1172) ≤
      norm_integral_eq_of_measurable_lem (R.MatrixLinearNs1124 X artinGaloisDef_1172) * dist (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) (core_arithmetic_prop_lem_1546 Finset.univ absDef_186 ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) := by
    rw [CoreArithmeticNs3666.convex_measure_eq_lem_500 (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172), CoreArithmeticNs3666.convex_measure_eq_lem_500 (core_arithmetic_prop_lem_1546 Finset.univ absDef_186 ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172)]
    exact CoreArithmeticNs3666.convex_measure_le_lem_66 _ _ _
  have hdb : dist (R.IsZmodZmodExistsPred8 X ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) (core_arithmetic_prop_lem_1546 Finset.univ absDef_186 ⊞₂ R.CoreArithmeticNs1604 X artinGaloisDef_1172) ≤
      dist (R.IsZmodZmodExistsPred8 X) (core_arithmetic_prop_lem_1546 Finset.univ absDef_186) := by
    have h := CoreArithmeticNs3666.convex_measure_eq_lem_7224 (R.IsZmodZmodExistsPred8 X) (R.CoreArithmeticNs1604 X artinGaloisDef_1172) (core_arithmetic_prop_lem_1546 Finset.univ absDef_186) (R.CoreArithmeticNs1604 X artinGaloisDef_1172)
    rwa [dist_self, add_zero] at h
  have val_fld_4070 : 0 ≤ norm_integral_eq_of_measurable_lem (R.MatrixLinearNs1124 X artinGaloisDef_1172) := dist_nonneg
  have hfin := CoreArithmeticNs1614.polynomial_rings_eq_lem_56 h_le_hyp_1736 core_arithmetic_eq_lem_3242 (by exact_mod_cast R.I_pos) h_step_hyp_54742 h_step_hyp_40362 val_fld_4070 dist_nonneg hS2
  have h_step_hyp_14122 : (R.Z ^ 1)⁻¹ ≤ R.Z⁻¹ := by rw [pow_one]
  have h_eq_hyp_32 : ArtinGaloisNs846.x ^ (-9 : ℝ) = (ArtinGaloisNs846.x ^ 9)⁻¹ := by rw [Real.rpow_neg hx0.le]; norm_cast
  have hmul := mul_le_mul_of_nonneg_left hdb val_fld_4070
  rw [h_eq_hyp_32]
  linarith

end ArtinDedekindLSeries
