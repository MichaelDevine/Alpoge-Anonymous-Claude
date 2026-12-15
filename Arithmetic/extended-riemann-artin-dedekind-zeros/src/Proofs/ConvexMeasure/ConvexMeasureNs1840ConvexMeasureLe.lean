module

public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.ConvexMeasure.ConvexMeasureNs1002ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs1564ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs626ConvexMeasureLe

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1840

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs626

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {a b : ℕ → ℝ → ℝ≥0}


private theorem convex_measure_le_of_log_zmod_lem (hab : ∀ m μ, a m μ ≤ b m μ) {Q q Q₂ : ℕ} [NeZero Q] [NeZero q]
    [NeZero Q₂] (IsAnalyticDetDerivLePred : w.ConvexMeasureNs1206 sc Q b) (J₂ : w.ConvexMeasureNs1206 sc Q₂ a) {ζ : ZmodLogZmodStruct w sc q b}
    (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T / 2) (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂)
    (hT : IsTendstoEqPred20 sc) {Z : towerBound → ZMod Q₂} {X : towerBound → ZMod q} (h_eq_hyp_4346 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X)) :
    dist (J₂.Y Z ⊞₂ ζ.Y X) (J₂.Y (mvpolyPolyDef_12 Z (core_arithmetic_iff_lem_206 X)) ⊞₂ ζ.Y X) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
  classical
  obtain ⟨IsConvexMeasureExistsPred82, hX, h_step_hyp_24472⟩ := convex_measure_iff_lem_102.1 h_eq_hyp_4346
  obtain ⟨B, hB, h_step_hyp_31212⟩ := sum_eq_zero_of_submodule_card_lem (ZMod Q) (Loc.mvpoly_poly_eq_lem_28 IsConvexMeasureExistsPred82.1 hX.1)
  have h_le_hyp_13692 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q)
  have h_lt_hyp_440 : (0 : ℝ) < Q₂ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne Q₂)
  have hBX : Indep B X := Indep.mono h_step_hyp_31212 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.inj_eq_lem_156 Z X)
  have h_step_hyp_10154 : Indep Z (mvpoly_poly_eq_lem_28 B X) := (Indep.convex_measure_eq_lem_18 h_step_hyp_31212 h_step_hyp_24472).2
  have h_step_hyp_44596 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 B X) := convex_measure_iff_lem_102.2 ⟨hB, hX, hBX⟩
  obtain ⟨h_eq_hyp_7768, -⟩ := Indep.wittSubspaceDef_454 hB hBX fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set C : towerBound → ZMod Q := mvpolyPolyDef_12 B (core_arithmetic_iff_lem_206 X) with h_step_hyp_20810
  have h_step_hyp_13144 : IsConvexMeasureEqPred184 C (mvpoly_poly_eq_lem_28 B X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [C, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h1, h2]
  obtain ⟨h_step_hyp_29796, h_step_hyp_8974⟩ := Indep.wittSubspaceDef_454 IsConvexMeasureExistsPred82 h_step_hyp_10154 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.2.val : ℤ)) : ZMod Q₂)
  set IsArtinGaloisExistsPred224 : towerBound → ZMod Q₂ := mvpolyPolyDef_12 Z (core_arithmetic_iff_lem_206 X) with h_step_hyp_43186
  have h_step_hyp_9686 : Indep IsArtinGaloisExistsPred224 (mvpoly_poly_eq_lem_28 B X) := h_step_hyp_8974
  have h_step_hyp_57556 : IsConvexMeasureEqPred184 IsArtinGaloisExistsPred224 (mvpoly_poly_eq_lem_28 Z X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [IsArtinGaloisExistsPred224, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h1, h2]
  obtain ⟨h_step_hyp_36800, h_le_hyp_12454⟩ := Indep.wittSubspaceDef_454 h_step_hyp_29796 h_step_hyp_9686 fun p : ZMod Q × ZMod q =>
    Equiv.subRight (((((p.1 + (((p.2.val : ℤ)) : ZMod Q)).val : ℤ)) : ZMod Q₂))
  set D : towerBound → ZMod Q₂ := fun ω => IsArtinGaloisExistsPred224 ω - (((C ω).val : ℤ) : ZMod Q₂) with h_step_hyp_33764
  have h_integrable_hyp_80 : Indep D (mvpoly_poly_eq_lem_28 B X) := h_le_hyp_12454
  have h_step_hyp_59710 : MatrixLinearNs1134 D := h_step_hyp_36800
  have h_step_hyp_8570 : Indep D C := Indep.mono h_integrable_hyp_80 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) h_step_hyp_13144
  have h_step_hyp_40508 : Indep D B := Indep.mono h_integrable_hyp_80 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 B X)
  have h_step_hyp_57564 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 D C) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_59710, h_eq_hyp_7768, h_step_hyp_8570⟩
  have h_step_hyp_17054 : mvpolyPolyDef_12 D (core_arithmetic_iff_lem_206 C) = IsArtinGaloisExistsPred224 := by
    funext ω
    simp only [mvpolyPolyDef_12, core_arithmetic_iff_lem_206, D]
    ring
  obtain ⟨h_step_hyp_57612, h_lt_hyp_2190⟩ := Indep.wittSubspaceDef_454 h_step_hyp_59710 h_integrable_hyp_80 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set inf_place_fld_8 : ZMod Q → ℤ := fun x => (x.val : ℤ) with h_le_hyp_8596
  set E : towerBound → ZMod Q₂ := mvpolyPolyDef_12 D (inf_place_fld_8 ∘ B) with h_step_hyp_57566
  have h_step_hyp_27596 : Indep E (mvpoly_poly_eq_lem_28 B X) := h_lt_hyp_2190
  have h_step_hyp_32250 : MatrixLinearNs1134 E := h_step_hyp_57612
  set IsFinrankExistsPred178 := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 B with h_step_hyp_48964
  have h_step_hyp_50866 : IsFinrankExistsPred178.integrable_integral_eq_of_tendsto_lem = 0 := ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_zero_lem_636 B hB.1
  have h_step_hyp_45740 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B X) IsFinrankExistsPred178 := ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 B X) (convex_measure_eq_lem_6708 hB.1)
  have h_prime_eq_hyp_10 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B X) (ζ.Y X) := ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.inj_eq_lem_156 B X) (ζ.fix X hX)
  have h_step_hyp_26448 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 B X) (IsAnalyticDetDerivLePred.Y C) := ConvexMeasureNs1564.convex_measure_prop_lem_1572 h_step_hyp_13144 (IsAnalyticDetDerivLePred.fix C h_eq_hyp_7768)
  have val_lt_lem_18 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z X) (J₂.Y Z ⊞₂ ζ.Y X) :=
    ConvexMeasureNs1908.convex_measure_eq_lem_178 (ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z X) (J₂.fix Z IsConvexMeasureExistsPred82))
      (ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.inj_eq_lem_156 Z X) (ζ.fix X hX))
  have h_step_hyp_51206 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 Z X) (J₂.Y IsArtinGaloisExistsPred224 ⊞₂ ζ.Y X) :=
    ConvexMeasureNs1908.convex_measure_eq_lem_178 (ConvexMeasureNs1564.convex_measure_prop_lem_1572 h_step_hyp_57556 (J₂.fix IsArtinGaloisExistsPred224 h_step_hyp_29796))
      (ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.inj_eq_lem_156 Z X) (ζ.fix X hX))
  have sum_eq_lem_414 : (J₂.Y Z ⊞₂ ζ.Y X).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, J₂.mean Z IsConvexMeasureExistsPred82, ζ.mean X hX]; ring
  have deriv_sum_eq_lem_56 : (J₂.Y IsArtinGaloisExistsPred224 ⊞₂ ζ.Y X).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, J₂.mean IsArtinGaloisExistsPred224 h_step_hyp_29796, ζ.mean X hX]; ring
  have c1 := convex_measure_eq_lem_1168 (w := w) h_step_hyp_31212.symm sum_eq_lem_414 deriv_sum_eq_lem_56 val_lt_lem_18 h_step_hyp_51206 (convex_measure_eq_lem_6708 hB.1)
  rw [← c1]
  have r1 : (J₂.Y Z ⊞₂ ζ.Y X) ⊞₂ IsFinrankExistsPred178 = J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ IsFinrankExistsPred178) :=
    convex_measure_eq_lem_6502 h_step_hyp_10154 (J₂.mean Z IsConvexMeasureExistsPred82) (J₂.fix Z IsConvexMeasureExistsPred82) h_prime_eq_hyp_10 h_step_hyp_45740
  have r2 : (J₂.Y IsArtinGaloisExistsPred224 ⊞₂ ζ.Y X) ⊞₂ IsFinrankExistsPred178 = J₂.Y IsArtinGaloisExistsPred224 ⊞₂ (ζ.Y X ⊞₂ IsFinrankExistsPred178) :=
    convex_measure_eq_lem_6502 h_step_hyp_9686 (J₂.mean IsArtinGaloisExistsPred224 h_step_hyp_29796) (J₂.fix IsArtinGaloisExistsPred224 h_step_hyp_29796) h_prime_eq_hyp_10 h_step_hyp_45740
  rw [r1, r2]
  have hcell : dist (IsAnalyticDetDerivLePred.Y C ⊞₂ IsFinrankExistsPred178) (ζ.Y X ⊞₂ IsFinrankExistsPred178) ≤ 1 / sc.T := ζ.cell Q hQ h_step_hyp_55370 IsAnalyticDetDerivLePred B X h_step_hyp_44596
  have s1 : dist (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ IsFinrankExistsPred178)) (J₂.Y Z ⊞₂ (IsAnalyticDetDerivLePred.Y C ⊞₂ IsFinrankExistsPred178)) ≤ 1 / sc.T := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, zero_add, dist_comm]; exact hcell
  have s2 : dist (J₂.Y IsArtinGaloisExistsPred224 ⊞₂ (IsAnalyticDetDerivLePred.Y C ⊞₂ IsFinrankExistsPred178)) (J₂.Y IsArtinGaloisExistsPred224 ⊞₂ (ζ.Y X ⊞₂ IsFinrankExistsPred178)) ≤ 1 / sc.T := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, zero_add]; exact hcell
  have h_le_hyp_14684 : (Q : ℝ) * sc.T ^ 4 ≤ Q₂ := by
    have : sc.T ^ 4 ≤ sc.T ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    nlinarith
  have t1 : J₂.Y IsArtinGaloisExistsPred224 ⊞₂ (IsAnalyticDetDerivLePred.Y C ⊞₂ IsFinrankExistsPred178) = (J₂.Y IsArtinGaloisExistsPred224 ⊞₂ IsAnalyticDetDerivLePred.Y C) ⊞₂ IsFinrankExistsPred178 :=
    (convex_measure_eq_lem_6502 h_step_hyp_9686 (J₂.mean IsArtinGaloisExistsPred224 h_step_hyp_29796) (J₂.fix IsArtinGaloisExistsPred224 h_step_hyp_29796) h_step_hyp_26448 h_step_hyp_45740).symm
  have h_coeff_eq_hyp_48 := convex_measure_le_of_zmod_lem_110 hT J₂ IsAnalyticDetDerivLePred hab h_step_hyp_57564 h_le_hyp_14684
  rw [h_step_hyp_17054] at h_coeff_eq_hyp_48
  have t2 : dist ((J₂.Y IsArtinGaloisExistsPred224 ⊞₂ IsAnalyticDetDerivLePred.Y C) ⊞₂ IsFinrankExistsPred178) ((J₂.Y D ⊞₂ IsAnalyticDetDerivLePred.Y C) ⊞₂ IsFinrankExistsPred178) ≤ 24 * sc.e + 16 / sc.T := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact h_coeff_eq_hyp_48
  have matrix_linear_le_lem_2088 : (J₂.Y D ⊞₂ IsAnalyticDetDerivLePred.Y C) ⊞₂ IsFinrankExistsPred178 = (J₂.Y D ⊞₂ IsFinrankExistsPred178) ⊞₂ IsAnalyticDetDerivLePred.Y C := by
    rw [convex_measure_eq_lem_6502 h_integrable_hyp_80 (J₂.mean D h_step_hyp_59710) (J₂.fix D h_step_hyp_59710) h_step_hyp_26448 h_step_hyp_45740, convex_measure_eq_lem_5090 (IsAnalyticDetDerivLePred.Y C) IsFinrankExistsPred178,
      ← convex_measure_eq_lem_6502 h_integrable_hyp_80 (J₂.mean D h_step_hyp_59710) (J₂.fix D h_step_hyp_59710) h_step_hyp_45740 h_step_hyp_26448]
  obtain ⟨hs1, det_eq_lem_132, h_le_hyp_13608⟩ := convex_measure_prop_of_matrix_sum_lem hQ₂
  have h_le_hyp_3870 : H B ≤ sc.G := by
    have h1 := PlacedTensorLiouville.Heights.ConvexMeasureNs320.log_card_le_lem_28 hB.1
    rw [ZMod.card] at h1
    linarith [sc.polynomial_rings_le_lem_1844]
  have hκ : ∀ c : ZMod Q, |((inf_place_fld_8 c : ℤ) : ℝ)| ≤ (Q : ℝ) / Q₂ * Q₂ := by
    intro c
    rw [div_mul_cancel₀ _ h_lt_hyp_440.ne', h_le_hyp_8596]
    simp only [Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt c).le
  have coreArithmeticDef_1500 := AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_abs_zmod_lem_6 w J₂ h_step_hyp_59710 hB.1 h_step_hyp_40508 h_le_hyp_3870 inf_place_fld_8 hs1 hκ
  have hfp := convex_measure_le_lem_678 hT det_eq_lem_132 h_le_hyp_13608
  have matrix_linear_lt_lem_352 : dist ((J₂.Y D ⊞₂ IsFinrankExistsPred178) ⊞₂ IsAnalyticDetDerivLePred.Y C) ((J₂.Y E ⊞₂ IsFinrankExistsPred178) ⊞₂ IsAnalyticDetDerivLePred.Y C) ≤ 50 * sc.e + 20 * (4 / sc.T) := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]
    refine coreArithmeticDef_1500.trans ?_
    linarith
  have matrix_linear_eq_lem_12402 : (J₂.Y E ⊞₂ IsFinrankExistsPred178) ⊞₂ IsAnalyticDetDerivLePred.Y C = J₂.Y E ⊞₂ (IsAnalyticDetDerivLePred.Y C ⊞₂ IsFinrankExistsPred178) := by
    rw [convex_measure_eq_lem_6502 h_step_hyp_27596 (J₂.mean E h_step_hyp_32250) (J₂.fix E h_step_hyp_32250) h_step_hyp_45740 h_step_hyp_26448, convex_measure_eq_lem_5090 IsFinrankExistsPred178 (IsAnalyticDetDerivLePred.Y C)]
  have h_abs_hyp_66 : ∀ ω, |((core_arithmetic_iff_lem_206 X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [core_arithmetic_iff_lem_206, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have h_step_hyp_5756 : Indep B (core_arithmetic_iff_lem_206 X) := Indep.mono hBX (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (by
    intro ω ω' h; simp only [core_arithmetic_iff_lem_206, h])
  have h_eq_hyp_636 := convex_measure_ne_lem_50 hB h_step_hyp_5756 h_abs_hyp_66
  have h_step_hyp_30520 : ∀ ω, core_arithmetic_iff_lem_206 C ω = core_arithmetic_iff_lem_206 B ω + core_arithmetic_iff_lem_206 X ω → E ω = Z ω := by
    intro ω hω
    have h_step_hyp_25444 : (((C ω).val : ℤ) : ZMod Q₂) = (((B ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [core_arithmetic_iff_lem_206] using this
    simp only [E, D, IsArtinGaloisExistsPred224, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, Function.comp, inf_place_fld_8]
    rw [h_step_hyp_25444]
    ring
  have h_step_hyp_17182 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 E ω ≠ core_arithmetic_iff_lem_206 Z ω) ≤ (q : ℝ) / Q := by
    refine le_trans (PlacedTensorLiouville.Heights.ConvexMeasureNs320.convex_measure_iff_lem_124 fun ω h => ?_) h_eq_hyp_636
    intro hω
    apply h
    simp only [core_arithmetic_iff_lem_206] at hω ⊢
    rw [h_step_hyp_30520 ω hω]
  obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540, hq3⟩ := convex_measure_prop_of_matrix_sum_lem hQ
  have absDef_164 := AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w J₂ J₂ h_step_hyp_32250 IsConvexMeasureExistsPred82 polynomial_rings_eq_lem_774 h_step_hyp_17182
  have hfq := convex_measure_le_lem_678 hT norm_le_lem_540 hq3
  have matrix_linear_prop_lem_1706 : dist (J₂.Y E ⊞₂ (IsAnalyticDetDerivLePred.Y C ⊞₂ IsFinrankExistsPred178)) (J₂.Y Z ⊞₂ (IsAnalyticDetDerivLePred.Y C ⊞₂ IsFinrankExistsPred178)) ≤ 20 * sc.e + 20 * (4 / sc.T) := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine absDef_164.trans ?_
    linarith
  rw [t1] at s2
  rw [matrix_linear_le_lem_2088] at t2
  rw [← matrix_linear_eq_lem_12402] at matrix_linear_prop_lem_1706
  have d1 := dist_triangle (J₂.Y Z ⊞₂ (ζ.Y X ⊞₂ IsFinrankExistsPred178)) (J₂.Y Z ⊞₂ (IsAnalyticDetDerivLePred.Y C ⊞₂ IsFinrankExistsPred178)) (J₂.Y IsArtinGaloisExistsPred224 ⊞₂ (ζ.Y X ⊞₂ IsFinrankExistsPred178))
  have d2 := dist_triangle (J₂.Y Z ⊞₂ (IsAnalyticDetDerivLePred.Y C ⊞₂ IsFinrankExistsPred178)) ((J₂.Y E ⊞₂ IsFinrankExistsPred178) ⊞₂ IsAnalyticDetDerivLePred.Y C)
    (J₂.Y IsArtinGaloisExistsPred224 ⊞₂ (ζ.Y X ⊞₂ IsFinrankExistsPred178))
  have d3 := dist_triangle ((J₂.Y E ⊞₂ IsFinrankExistsPred178) ⊞₂ IsAnalyticDetDerivLePred.Y C) ((J₂.Y D ⊞₂ IsFinrankExistsPred178) ⊞₂ IsAnalyticDetDerivLePred.Y C)
    (J₂.Y IsArtinGaloisExistsPred224 ⊞₂ (ζ.Y X ⊞₂ IsFinrankExistsPred178))
  have core_arithmetic_le_lem_3474 := dist_triangle ((J₂.Y D ⊞₂ IsFinrankExistsPred178) ⊞₂ IsAnalyticDetDerivLePred.Y C) ((J₂.Y IsArtinGaloisExistsPred224 ⊞₂ IsAnalyticDetDerivLePred.Y C) ⊞₂ IsFinrankExistsPred178)
    (J₂.Y IsArtinGaloisExistsPred224 ⊞₂ (ζ.Y X ⊞₂ IsFinrankExistsPred178))
  rw [dist_comm] at matrix_linear_prop_lem_1706 matrix_linear_lt_lem_352 t2
  have core_arithmetic_eq_lem_7230 := le_trans d1 (add_le_add s1 (le_trans d2 (add_le_add matrix_linear_prop_lem_1706 (le_trans d3 (add_le_add matrix_linear_lt_lem_352
    (le_trans core_arithmetic_le_lem_3474 (add_le_add t2 s2)))))))
  refine core_arithmetic_eq_lem_7230.trans (le_of_eq ?_)
  ring

theorem convex_measure_prop_of_log_lem_68 (hab : ∀ m μ, a m μ ≤ b m μ) {Q q : ℕ} [NeZero Q] [NeZero q] (J : w.ConvexMeasureNs1206 sc Q a)
    (h_step_hyp_60576 : w.ConvexMeasureNs1206 sc Q b)
    {Q₂ : ℕ} [NeZero Q₂] (hQ₂ : (Q : ℝ) * sc.T ^ 10 ≤ Q₂) (h_log_le_hyp_482 : Real.log Q₂ ≤ sc.T ^ (1 / 1000 : ℝ)) (h_step_hyp_13320 : w.ConvexMeasureNs1206 sc Q₂ a)
    {ζ : ZmodLogZmodStruct w sc q b} (hζ : AbsZmodStruct2 ζ) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q) (h_step_hyp_55370 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ))
    (hT : IsTendstoEqPred20 sc) :
    Le (zmodZmodDef_162 Q q) J.toArtinGaloisNs814.toConvexMeasureNs1988 ζ.toConvexMeasureNs1988 (tendstoDef sc 1) := by
  classical
  refine ⟨fun d => (Equiv.addRight (((d.val : ℕ) : ZMod Q))).bijective, fun A X h_log_hyp_334 => ?_⟩
  have h_coeff_eq_hyp_48 : (fun o => zmodZmodDef_162 Q q (A o) (X o)) = mvpolyPolyDef_12 A (core_arithmetic_iff_lem_206 X) := by
    funext o; simp [zmodZmodDef_162, mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
  show dist (J.Y A ⊞₂ ζ.Y X) (J.Y (fun o => zmodZmodDef_162 Q q (A o) (X o)) ⊞₂ ζ.Y X) ≤ tendstoDef sc 1
  rw [h_coeff_eq_hyp_48]
  obtain ⟨h_le_hyp_13692, -, h_log_le_hyp_872⟩ := ConvexMeasureNs1564.log_le_lem_578 hT h_step_hyp_55370
  obtain ⟨-, -, h_step_hyp_58138⟩ := ConvexMeasureNs1564.log_le_lem_578 hT h_log_le_hyp_482
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  obtain ⟨h_step_hyp_33916, h_step_hyp_61318, -⟩ := convex_measure_eq_of_log_lem_16 hT h_step_hyp_55370 J
  have hY : ∀ V, h_step_hyp_33916.Y V = J.Y V := fun V => congrFun (congrArg ConvexMeasureNs1988.Y h_step_hyp_61318) V
  have h_step_hyp_42868 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X) := h_log_hyp_334
  obtain ⟨hA, hX, h_step_hyp_21134⟩ := convex_measure_iff_lem_102.1 h_step_hyp_42868
  obtain ⟨W₀, hW, h_step_hyp_19832⟩ := sum_eq_zero_of_submodule_card_lem (ZMod Q₂) (Loc.mvpoly_poly_eq_lem_28 hA.1 hX.1)
  obtain ⟨h_step_hyp_44428, h_step_hyp_11614⟩ := Indep.wittSubspaceDef_454 hA h_step_hyp_21134 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q)
  set A' : towerBound → ZMod Q := mvpolyPolyDef_12 A (core_arithmetic_iff_lem_206 X) with h_step_hyp_29980
  have h_step_hyp_18792 : MatrixLinearNs1134 A' := h_step_hyp_44428
  have h_step_hyp_50452 : Indep A' X := h_step_hyp_11614
  have h_step_hyp_11154 : IsConvexMeasureEqPred184 A' (mvpoly_poly_eq_lem_28 A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [A', mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h1, h2]
  have h_step_hyp_2328 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 A' X) (mvpoly_poly_eq_lem_28 A X) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    show (A' ω, X ω) = (A' ω', X ω')
    simp only [A', mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h1, h2]
  have h_step_hyp_172 : Indep W₀ (mvpoly_poly_eq_lem_28 A' X) := Indep.mono h_step_hyp_19832 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) h_step_hyp_2328
  have h_step_hyp_37216 : Indep (mvpoly_poly_eq_lem_28 W₀ A) X := (Indep.convex_measure_eq_lem_18 h_step_hyp_19832 h_step_hyp_21134).1
  have h_step_hyp_2248 : Indep (mvpoly_poly_eq_lem_28 W₀ A') X := (Indep.convex_measure_eq_lem_18 h_step_hyp_172 h_step_hyp_50452).1
  have h_step_hyp_45492 : Indep W₀ A := Indep.mono h_step_hyp_19832 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 A X)
  have h_step_hyp_37130 : Indep W₀ A' := Indep.mono h_step_hyp_172 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 A' X)
  have h_step_hyp_26456 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W₀ A) := convex_measure_iff_lem_102.2 ⟨hW, hA, h_step_hyp_45492⟩
  have h_step_hyp_9378 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 W₀ A') := convex_measure_iff_lem_102.2 ⟨hW, h_step_hyp_18792, h_step_hyp_37130⟩
  set ConvexMeasureNs1716 := IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 W₀ with h_le_hyp_1532
  have h_step_hyp_58 : ConvexMeasureNs1716.integrable_integral_eq_of_tendsto_lem = 0 := ArtinDedekindLSeries.PolynomialRingsNs52.convex_measure_eq_zero_lem_636 W₀ hW.1
  have h_step_hyp_6104 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 W₀ A) ConvexMeasureNs1716 := ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 W₀ A) (convex_measure_eq_lem_6708 hW.1)
  have h_step_hyp_6454 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 W₀ A') ConvexMeasureNs1716 := ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 W₀ A') (convex_measure_eq_lem_6708 hW.1)
  have fx : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A X) (J.Y A ⊞₂ ζ.Y X) :=
    ConvexMeasureNs1908.convex_measure_eq_lem_178 (ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.convex_measure_eq_lem_7102 A X) (J.fix A hA))
      (ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.inj_eq_lem_156 A X) (ζ.fix X hX))
  have fx' : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 A X) (J.Y A' ⊞₂ ζ.Y X) :=
    ConvexMeasureNs1908.convex_measure_eq_lem_178 (ConvexMeasureNs1564.convex_measure_prop_lem_1572 h_step_hyp_11154 (J.fix A' h_step_hyp_18792))
      (ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.inj_eq_lem_156 A X) (ζ.fix X hX))
  have IsMatrixLinearLePred76 : (J.Y A ⊞₂ ζ.Y X).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, J.mean A hA, ζ.mean X hX]; ring
  have h_step_hyp_25772 : (J.Y A' ⊞₂ ζ.Y X).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, J.mean A' h_step_hyp_18792, ζ.mean X hX]; ring
  have c0 := convex_measure_eq_lem_1168 (w := w) h_step_hyp_19832.symm IsMatrixLinearLePred76 h_step_hyp_25772 fx fx' (convex_measure_eq_lem_6708 hW.1)
  rw [← c0]
  have g1 : (J.Y A ⊞₂ ζ.Y X) ⊞₂ ConvexMeasureNs1716 = (J.Y A ⊞₂ ConvexMeasureNs1716) ⊞₂ ζ.Y X :=
    convex_measure_eq_lem_3542 h_step_hyp_37216 (J.mean A hA) h_step_hyp_58
      (ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.inj_eq_lem_156 W₀ A) (J.fix A hA)) h_step_hyp_6104 (ζ.fix X hX)
  have g2 : (J.Y A' ⊞₂ ζ.Y X) ⊞₂ ConvexMeasureNs1716 = (J.Y A' ⊞₂ ConvexMeasureNs1716) ⊞₂ ζ.Y X :=
    convex_measure_eq_lem_3542 h_step_hyp_2248 (J.mean A' h_step_hyp_18792) h_step_hyp_58
      (ConvexMeasureNs1564.convex_measure_prop_lem_1572 (CombinatoricsGraphNs104.inj_eq_lem_156 W₀ A') (J.fix A' h_step_hyp_18792)) h_step_hyp_6454 (ζ.fix X hX)
  rw [g1, g2]
  have hc1 := h_step_hyp_33916.cell Q₂ hQ₂ h_step_hyp_58138 h_step_hyp_13320 W₀ A h_step_hyp_26456
  have norm_le_lem_26 := h_step_hyp_33916.cell Q₂ hQ₂ h_step_hyp_58138 h_step_hyp_13320 W₀ A' h_step_hyp_9378
  rw [hY] at hc1 norm_le_lem_26
  obtain ⟨h_step_hyp_21332, h_step_hyp_14122⟩ := Indep.wittSubspaceDef_454 hW h_step_hyp_19832 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z : towerBound → ZMod Q₂ := mvpolyPolyDef_12 W₀ (core_arithmetic_iff_lem_206 A) with h_step_hyp_40460
  have h_step_hyp_39400 : MatrixLinearNs1134 Z := h_step_hyp_21332
  have h_step_hyp_52262 : Indep Z (mvpoly_poly_eq_lem_28 A X) := h_step_hyp_14122
  have h_eq_hyp_4346 : Indep Z X := Indep.mono h_step_hyp_52262 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (CombinatoricsGraphNs104.inj_eq_lem_156 A X)
  have h_step_hyp_31722 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X) := convex_measure_iff_lem_102.2 ⟨h_step_hyp_39400, hX, h_eq_hyp_4346⟩
  have h_step_hyp_12354 : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 W₀ A) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z, mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h1, h2]
  obtain ⟨h_step_hyp_35998, -⟩ := Indep.wittSubspaceDef_454 hW h_step_hyp_172 fun p : ZMod Q × ZMod q =>
    Equiv.addRight (((p.1.val : ℤ)) : ZMod Q₂)
  set Z' : towerBound → ZMod Q₂ := mvpolyPolyDef_12 W₀ (core_arithmetic_iff_lem_206 A') with h_step_hyp_43368
  have h_step_hyp_17558 : MatrixLinearNs1134 Z' := h_step_hyp_35998
  have h_step_hyp_51090 : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 W₀ A') := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    simp only [Z', mvpolyPolyDef_12, core_arithmetic_iff_lem_206, h1, h2]
  have coreArithmeticDef_2204 : (h_step_hyp_13320.Y Z ⊞₂ ζ.Y X) ⊞₂ ConvexMeasureNs1716 = (h_step_hyp_13320.Y Z ⊞₂ ConvexMeasureNs1716) ⊞₂ ζ.Y X :=
    convex_measure_eq_lem_3542 h_step_hyp_37216 (h_step_hyp_13320.mean Z h_step_hyp_39400) h_step_hyp_58 (ConvexMeasureNs1564.convex_measure_prop_lem_1572 h_step_hyp_12354 (h_step_hyp_13320.fix Z h_step_hyp_39400)) h_step_hyp_6104 (ζ.fix X hX)
  have artin_galois_eq_lem_10278 : (h_step_hyp_13320.Y Z' ⊞₂ ζ.Y X) ⊞₂ ConvexMeasureNs1716 = (h_step_hyp_13320.Y Z' ⊞₂ ConvexMeasureNs1716) ⊞₂ ζ.Y X :=
    convex_measure_eq_lem_3542 h_step_hyp_2248 (h_step_hyp_13320.mean Z' h_step_hyp_17558) h_step_hyp_58 (ConvexMeasureNs1564.convex_measure_prop_lem_1572 h_step_hyp_51090 (h_step_hyp_13320.fix Z' h_step_hyp_17558)) h_step_hyp_6454
      (ζ.fix X hX)
  have h_norm_lt_hyp_26 := convex_measure_le_of_log_zmod_lem hab h_step_hyp_60576 h_step_hyp_13320 (ζ := ζ) hQ h_log_le_hyp_872 hQ₂ hT h_step_hyp_31722
  obtain ⟨h_step_hyp_29796, -⟩ := Indep.wittSubspaceDef_454 h_step_hyp_39400 h_eq_hyp_4346 fun x : ZMod q => Equiv.addRight (((x.val : ℤ)) : ZMod Q₂)
  have h_step_hyp_20390 : MatrixLinearNs1134 (mvpolyPolyDef_12 Z (core_arithmetic_iff_lem_206 X)) := h_step_hyp_29796
  have h_abs_hyp_66 : ∀ ω, |((core_arithmetic_iff_lem_206 X ω : ℤ) : ℝ)| ≤ (q : ℝ) := by
    intro ω
    simp only [core_arithmetic_iff_lem_206, Int.cast_natCast]
    rw [abs_of_nonneg (by positivity)]
    exact_mod_cast (ZMod.val_lt (X ω)).le
  have h_step_hyp_17374 : Indep A (core_arithmetic_iff_lem_206 X) := Indep.mono h_step_hyp_21134 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _) (by
    intro ω ω' h; simp only [core_arithmetic_iff_lem_206, h])
  have h_eq_hyp_636 := convex_measure_ne_lem_50 hA h_step_hyp_17374 h_abs_hyp_66
  have h_step_hyp_33202 : ∀ ω, core_arithmetic_iff_lem_206 A' ω = core_arithmetic_iff_lem_206 A ω + core_arithmetic_iff_lem_206 X ω → Z' ω = mvpolyPolyDef_12 Z (core_arithmetic_iff_lem_206 X) ω := by
    intro ω hω
    have h_step_hyp_25444 : (((A' ω).val : ℤ) : ZMod Q₂) = (((A ω).val : ℤ) : ZMod Q₂) + (((X ω).val : ℤ) : ZMod Q₂) := by
      have := congrArg (fun z : ℤ => (z : ZMod Q₂)) hω
      simpa [core_arithmetic_iff_lem_206] using this
    simp only [Z', Z, mvpolyPolyDef_12, core_arithmetic_iff_lem_206]
    rw [h_step_hyp_25444]
    ring
  have h_step_hyp_44468 : card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 (mvpolyPolyDef_12 Z (core_arithmetic_iff_lem_206 X)) ω ≠ core_arithmetic_iff_lem_206 Z' ω) ≤ (q : ℝ) / Q := by
    refine le_trans (PlacedTensorLiouville.Heights.ConvexMeasureNs320.convex_measure_iff_lem_124 fun ω h => ?_) h_eq_hyp_636
    intro hω
    apply h
    simp only [core_arithmetic_iff_lem_206] at hω ⊢
    rw [h_step_hyp_33202 ω hω]
  obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540, hq3⟩ := convex_measure_prop_of_matrix_sum_lem hQ
  have absDef_164 := AnalyticZeroFree.CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_176 w h_step_hyp_13320 h_step_hyp_13320 h_step_hyp_20390 h_step_hyp_17558 polynomial_rings_eq_lem_774 h_step_hyp_44468
  have hfq := convex_measure_le_lem_678 hT norm_le_lem_540 hq3
  have e1 : dist ((J.Y A ⊞₂ ConvexMeasureNs1716) ⊞₂ ζ.Y X) ((h_step_hyp_13320.Y Z ⊞₂ ConvexMeasureNs1716) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero, dist_comm]; exact hc1
  have e2 : dist ((h_step_hyp_13320.Y Z ⊞₂ ConvexMeasureNs1716) ⊞₂ ζ.Y X) ((h_step_hyp_13320.Y (mvpolyPolyDef_12 Z (core_arithmetic_iff_lem_206 X)) ⊞₂ ζ.Y X) ⊞₂ ConvexMeasureNs1716) ≤
      2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) + (20 * sc.e + 20 * (4 / sc.T)) := by
    rw [← coreArithmeticDef_2204]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact h_norm_lt_hyp_26
  have matrix_linear_eq_lem_9940 : dist ((h_step_hyp_13320.Y (mvpolyPolyDef_12 Z (core_arithmetic_iff_lem_206 X)) ⊞₂ ζ.Y X) ⊞₂ ConvexMeasureNs1716) ((h_step_hyp_13320.Y Z' ⊞₂ ConvexMeasureNs1716) ⊞₂ ζ.Y X) ≤
      20 * sc.e + 20 * (4 / sc.T) := by
    rw [← artin_galois_eq_lem_10278]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine absDef_164.trans ?_
    linarith
  have matrix_linear_eq_lem_662 : dist ((h_step_hyp_13320.Y Z' ⊞₂ ConvexMeasureNs1716) ⊞₂ ζ.Y X) ((J.Y A' ⊞₂ ConvexMeasureNs1716) ⊞₂ ζ.Y X) ≤ 1 / sc.T := by
    refine (convex_measure_eq_lem_7224 _ _ _ _).trans ?_
    rw [dist_self, add_zero]; exact norm_le_lem_26
  have core_arithmetic_eq_lem_7230 := le_trans (dist_triangle _ _ _) (add_le_add e1 (le_trans (dist_triangle _ _ _)
    (add_le_add e2 (le_trans (dist_triangle _ _ _) (add_le_add matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662)))))
  refine core_arithmetic_eq_lem_7230.trans ?_
  have hsum : 1 / sc.T + ((2 / sc.T + (24 * sc.e + 16 / sc.T) + (50 * sc.e + 20 * (4 / sc.T)) +
      (20 * sc.e + 20 * (4 / sc.T))) + ((20 * sc.e + 20 * (4 / sc.T)) + 1 / sc.T)) =
      260 / sc.T + 114 * sc.e := by ring
  rw [hsum]
  have h_le_hyp_14372 : 114 * sc.e ≤ 114 / sc.T := by
    have := sc.tot_deg_le_lem_36
    calc 114 * sc.e ≤ 114 * (1 / sc.T) := by gcongr
      _ = 114 / sc.T := by ring
  have h_le_hyp_9812 : 260 / sc.T + 114 / sc.T ≤ 1000 / sc.T := by
    rw [← add_div]; exact div_le_div_of_nonneg_right (by norm_num) val_fld_2864.le
  have hfin := convex_measure_le_lem_4238 hT
  linarith

end ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1840
