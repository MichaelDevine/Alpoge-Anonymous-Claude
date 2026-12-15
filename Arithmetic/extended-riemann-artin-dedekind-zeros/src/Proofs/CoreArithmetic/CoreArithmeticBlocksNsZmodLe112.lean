module

public import Proofs.CoreArithmetic.CoreArithmeticBlocksNsBlocksAbsZmod36

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticBlocksNs

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810


theorem zmod_le_lem_112 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q')
    {s s' : ℕ → ℝ → ℝ≥0} (hs : s' = s) (J : w.ConvexMeasureNs1206 sc q s) (J' : w.ConvexMeasureNs1206 sc q' s') {W : towerBound → ZMod q'}
    (hW : MatrixLinearNs1134 W) : dist (J.toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => ((W o).val : ZMod q)) (J'.toArtinGaloisNs814.toConvexMeasureNs1988.Y W) ≤ 20 * sc.e := by
  subst hq
  subst hs
  have hX : (fun o => ((W o).val : ZMod q)) = W := funext fun o => ZMod.natCast_zmod_val (W o)
  rw [hX]
  show dist (J.Y W) (J'.Y W) ≤ 20 * sc.e
  refine J.convex_measure_le_of_zmod_lem_118 w J' hW hW ?_
  have : (fun ω => core_arithmetic_iff_lem_206 W ω ≠ core_arithmetic_iff_lem_206 W ω) = fun _ => False := funext fun ω => by simp
  rw [this]
  have hτ := sc.core_arithmetic_lt_lem_244
  simp [card_abs_prod_le_lem]
  positivity

theorem sqrt_le_lem_216 (P I : ℕ) (hP : 1 ≤ P) {e t coreArithmeticDef_1504 : ℝ} (he : 0 ≤ e) (ht : 0 < t) (matrix_linear_eq_lem_4016 : 54 * e ≤ coreArithmeticDef_1504) :
    (4 * e + 22 / t) * (P + I) + Real.sqrt P * (28 * e + 4 / t) + Real.sqrt I * (22 * e + 22 / t) ≤
      (2 * P + I) * (coreArithmeticDef_1504 + 30 / t) := by
  set p := Real.sqrt (P : ℝ) with h_step_hyp_13888
  set s := Real.sqrt (I : ℝ) with h_step_hyp_2560
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hp2 : p ^ 2 = P := Real.sq_sqrt hP0
  have det_eq_lem_132 : s ^ 2 = I := Real.sq_sqrt hI0
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hp1 : 1 ≤ p := by rw [h_step_hyp_13888]; exact Real.one_le_sqrt.mpr hP1
  have hpP : p ≤ P := by nlinarith
  have h_step_hyp_59778 : s ≤ I := by
    rcases Nat.eq_zero_or_pos I with h | h
    · subst h; simp [h_step_hyp_2560]
    · have : (1 : ℝ) ≤ I := by exact_mod_cast h
      have : 1 ≤ s := by rw [h_step_hyp_2560]; exact Real.one_le_sqrt.mpr this
      nlinarith
  have h_le_hyp_4740 : 22 * s ≤ 8 * I + 34 := by nlinarith [sq_nonneg (s - 11 / 8)]
  set u := 1 / t with hu
  have hu0 : 0 < u := by positivity
  have h_step_hyp_13280 : 22 / t = 22 * u := by rw [hu]; ring
  have h4 : 4 / t = 4 * u := by rw [hu]; ring
  have h_le_hyp_10858 : 30 / t = 30 * u := by rw [hu]; ring
  rw [h_step_hyp_13280, h4, h_le_hyp_10858]
  have linear_recurrence_eq_lem_486 : p * (28 * e + 4 * u) ≤ P * (28 * e + 4 * u) := mul_le_mul_of_nonneg_right hpP (by positivity)
  have linear_recurrence_eq_lem_500 : s * (22 * e) ≤ I * (22 * e) := mul_le_mul_of_nonneg_right h_step_hyp_59778 (by positivity)
  have linear_recurrence_eq_lem_320 : (22 * s) * u ≤ (8 * I + 34) * u := mul_le_mul_of_nonneg_right h_le_hyp_4740 hu0.le
  have linear_recurrence_eq_lem_844 : 34 * u ≤ 34 * P * u := by nlinarith
  have linear_recurrence_eq_lem_372 : (2 * P + I) * (54 * e) ≤ (2 * P + I) * coreArithmeticDef_1504 := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_4016 (by positivity)
  have core_arithmetic_le_of_matrix_zmod_lem : 0 ≤ e * P := by positivity
  have core_arithmetic_eq_lem_21820 : 0 ≤ e * I := by positivity
  nlinarith

theorem sqrt_le_lem_66 {P I A C : ℝ} (hP : 0 ≤ P) (hI : 0 ≤ I) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    Real.sqrt (P * A ^ 2 + I * C ^ 2) ≤ Real.sqrt P * A + Real.sqrt I * C := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hP
  have h2 := Real.sq_sqrt hI
  have h3 : 0 ≤ Real.sqrt P * A * (Real.sqrt I * C) := by positivity
  have : (Real.sqrt P * A + Real.sqrt I * C) ^ 2 =
      Real.sqrt P ^ 2 * A ^ 2 + Real.sqrt I ^ 2 * C ^ 2 + 2 * (Real.sqrt P * A * (Real.sqrt I * C)) := by ring
  rw [this, h1, h2]
  linarith

theorem core_arithmetic_le_lem_1204 {sc : CoreArithmeticNs3364} (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (he : sc.e ≤ (sc.T ^ 1)⁻¹) : 54 * sc.e ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by
  have val_fld_5822 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have h_lt_hyp_1728 : 0 < sc.T := lt_of_lt_of_le (by positivity) val_fld_5822
  have h4 : (2916 : ℝ) ≤ 10 ^ 4 := by norm_num
  have h_le_hyp_3688 : (10 : ℝ) ^ 4 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h_log_hyp_348 : (2916 : ℝ) ≤ sc.T := le_trans (le_trans h4 h_le_hyp_3688) val_fld_5822
  have h_le_hyp_14072 : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h_log_hyp_348
  unfold ConvexMeasureNs1482.tendstoDef
  rw [pow_one] at he
  have hsq : (54 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) h_lt_hyp_1728.le]
    calc (54 : ℝ) ^ 2 = 2916 := by norm_num
      _ ≤ sc.T := h_log_hyp_348
  have h23 : Real.sqrt sc.T ≤ sc.T ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le h_le_hyp_14072 (by norm_num)
  have hmul : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T = sc.T ^ (2 / 3 : ℝ) := by
    have := Real.rpow_add h_lt_hyp_1728 (-((1 / 3 : ℝ) ^ 1)) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hpos : 0 < sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_pos_of_pos h_lt_hyp_1728 _
  have h1 : 54 * sc.e ≤ 54 * sc.T⁻¹ := by linarith
  have h2 : 54 * sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← div_eq_mul_inv, div_le_iff₀ h_lt_hyp_1728, hmul]; linarith
  linarith


theorem combinatorics_graph_eq_lem_3424 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Fintype Γ] {y y' : ConvexMeasureNs1988 w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y; cases y'; cases h; rfl

theorem core_arithmetic_eq_zero_lem_788 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ : Type} [Subsingleton Γ] {Z : towerBound → Γ} {y : w.A.M.F}
    (hf : ConvexMeasureConeNs2 Z y) (hm : y.integrable_integral_eq_of_tendsto_lem = 0) : y = 0 := by
  have hinv : ConvexMeasureConeNs18 y := fun g => hf g (funext fun _ => Subsingleton.elim _ _)
  have hN : ConvexMeasureConeNs14 y := convex_measure_eq_lem_3976 hm
  have h1 : tensorLiouvilleDef_126 y y ≤ 0 := hN y hinv
  rw [convex_measure_eq_zero_lem_266] at h1
  have h2 : norm_integral_eq_of_measurable_lem y = 0 := by nlinarith [convex_measure_eq_zero_lem_728 y]
  exact convex_measure_iff_lem_82.mp h2

theorem core_arithmetic_prop_of_inj_card_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496] [IsEmpty Pl] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a Q) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (hk : 3 ≤ k) (wi : ℤ)
    (matrix_linear_exists_lem_288 : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) (t : ℝ≥0) (ht : 1 ≤ t) (R : ℕ)
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R)
    {st st' : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i)))
    (h_step_hyp_23598 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α)) (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q α) (st' α))
    (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ) (he : 54 * sc.e ≤ ConvexMeasureNs1482.tendstoDef sc 1) :
    MatrixLinearExpansionNs (tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi)
             (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
               tensorLiouvilleDef_10 (e.wittSubspaceDef_454 (ν v)) (e.core_arithmetic_prop_lem_1088 (ν v)) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988)))
        (zmodDef_262 e ha (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (ConvexMeasureNs1482.tendstoDef sc 1 + 30 / t)) := by
  classical
  set matrixLinearDef_602 : ∀ α, ConvexMeasureNs1988 w (ZMod (Q α)) := fun α => (h_step_hyp_23598 α).toArtinGaloisNs814.toConvexMeasureNs1988 with h_ne_zero_hyp_1870
  have h_card_le_hyp_428 : Fintype.card Pl = 0 := Fintype.card_eq_zero
  have hσ : Fintype.card σ = Fintype.card h_step_hyp_49496 := by
    rw [← Fintype.card_congr e]; simp [Fintype.card_sum]
  have h_coeff_eq_hyp_48 : ∀ v : ℤ, ∀ X : Box Q, e.wittSubspaceDef_454 v X = X := by
    intro v X; funext α
    exact e.core_arithmetic_eq_lem_1172 v X α (fun ⟨π, _⟩ => isEmptyElim π)
  have hz : (fun v => tensorLiouvilleDef_10 (e.wittSubspaceDef_454 (ν v)) (e.core_arithmetic_prop_lem_1088 (ν v)) (ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602)) = fun _ => ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602 := by
    funext v
    apply combinatorics_graph_eq_lem_3424
    funext X
    show (ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602).Y (fun o => e.wittSubspaceDef_454 (ν v) (X o)) = (ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602).Y X
    simp only [h_coeff_eq_hyp_48]
  rw [hz]
  intro X' hX'
  have h_sqrt_hyp_40 : Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) = 0 := by simp
  rw [h_sqrt_hyp_40, zero_add]
  rcases Nat.eq_zero_or_pos (Fintype.card h_step_hyp_49496) with hI | hI
  ·
    have h_le_hyp_11494 : Fintype.card σ = 0 := by rw [hσ, hI]
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp h_le_hyp_11494
    have matrix_linear_eq_lem_13028 := core_arithmetic_eq_zero_lem_788 (Z := X')
      ((tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi) (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602)).fix X' hX')
      ((tensorLiouvilleDef_10 (e.ex a wi) (e.convex_measure_prop_lem_310 ha wi) (polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602)).mean X' hX')
    have hz2 := core_arithmetic_eq_zero_lem_788 (Z := X')
      ((zmodDef_262 e ha (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)).fix X' hX')
      ((zmodDef_262 e ha (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)).mean X' hX')
    rw [matrix_linear_eq_lem_13028, hz2, dist_self, h_le_hyp_11494]; simp
  · have core_arithmetic_exists_lem_758 : 0 < k := by omega
    have matrix_linear_exists_lem_1318 : (0 : ℝ≥0) < t := lt_of_lt_of_le zero_lt_one ht
    have h_norm_le_hyp_128 : (0 : ℝ) < t := by exact_mod_cast matrix_linear_exists_lem_1318
    have hG : 0 ≤ sc.G := le_trans (by linarith [sc.artin_galois_le_lem_1846]) sc.polynomial_rings_le_lem_1844
    have h_step_hyp_24194 : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R := by
      refine le_trans ?_ hR
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith
    have h_step_hyp_2664 : WittSubspaceNs982 (ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602) (R / t) (Fintype.card σ * sc.e) :=
      CombinatoricsGraphNs128.card_eq_lem_632           h_step_hyp_23598 (⇑(Equiv.refl (Box Q))) (PolynomialRingsNs52.convex_measure_eq_lem_4216 _) matrix_linear_exists_lem_1318 h_step_hyp_24194
    have h_step_hyp_36812 : IsInjNeZeroPred ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
      refine ⟨?_, fun v => ?_⟩
      · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
      · have := matrix_linear_exists_lem_288 v
        intro h
        apply this
        simp only at h
        linarith
    have hX : MatrixLinearNs1134 (fun o => e.ex a wi (X' o)) := convex_measure_eq_lem_5558 (e.convex_measure_prop_lem_310 ha wi) X' hX'
    have h1 := convex_measure_eq_of_inj_lem_52          hν h_step_hyp_36812 core_arithmetic_exists_lem_758 matrix_linear_exists_lem_1318 (ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602) h_step_hyp_2664 _ hX
    have h2 : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602).Y fun o => e.ex a wi (X' o))
        ((zmodDef_262 e ha (fun α   => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X') ≤
        20 * sc.e * Real.sqrt   (Fintype.card h_step_hyp_49496) := by
      rw [core_arithmetic_eq_of_zmod_lem_176 e matrixLinearDef_602 _ hX, core_arithmetic_eq_of_zmod_lem_78 e ha _ _ X' hX']
      have h_mem_hyp_3324 : MatrixLinearNs1134 fun o => absZmodDef_28 e a Q (X' o) :=
        convex_measure_eq_lem_5558                 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsCoreArithmeticPropPred40 e a Q)) X' hX'
      have hU : MatrixLinearNs1134 fun o => combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o)) :=
        convex_measure_eq_lem_5558                 (PolynomialRingsNs52.convex_measure_eq_lem_4216 (IsCoreArithmeticPropPred4 e Q)) _ hX
      obtain ⟨h_step_hyp_55952, h_step_hyp_10612⟩ := convex_measure_iff_lem_316.mp h_mem_hyp_3324
      obtain ⟨hUc, -⟩ := convex_measure_iff_lem_316.mp hU
      set MatrixLinearNs718 := IsAbsZmodEqPred6 e ha (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988) with h_step_hyp_39358
      have hx : ∀ β, ConvexMeasureConeNs2 (fun o => absZmodDef_28 e a Q (X' o) β)
          ((absZmodDef_36 e matrixLinearDef_602 β).Y fun o => combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o)) β) ∧
          ((absZmodDef_36 e matrixLinearDef_602 β).Y fun o => combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o)) β).integrable_integral_eq_of_tendsto_lem = 0 := by
        rintro (π | i)
        · exact isEmptyElim π
        · refine ⟨((absZmodDef_36 e matrixLinearDef_602 (.inr i)).fix _ (hUc _)).mono fun ω ω' h => ?_, (absZmodDef_36 e matrixLinearDef_602 (.inr i)).mean _ (hUc _)⟩
          show combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' ω)) (.inr i) = combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' ω')) (.inr i)
          have h' : absZmodDef_28 e a Q (X' ω) (.inr i) = absZmodDef_28 e a Q (X' ω') (.inr i) := h
          rw [zmod_eq_lem_724, zmod_eq_lem_724, h']
      have hx' : ∀ β, ConvexMeasureConeNs2 (fun o => absZmodDef_28 e a Q (X' o) β) ((MatrixLinearNs718 β).Y fun o => absZmodDef_28 e a Q (X' o) β) ∧
          ((MatrixLinearNs718 β).Y fun o => absZmodDef_28 e a Q (X' o) β).integrable_integral_eq_of_tendsto_lem = 0 :=
        fun β => ⟨(MatrixLinearNs718 β).fix _ (h_step_hyp_55952 β), (MatrixLinearNs718 β).mean _ (h_step_hyp_55952 β)⟩
      obtain ⟨hd, -, -⟩ := AnalyticZeroFree.sum_eq_lem_394 w.A h_step_hyp_10612 hx hx'
      have h_abs_hyp_36 : ∀ β, dist ((absZmodDef_36 e matrixLinearDef_602 β).Y fun o => combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o)) β)
          ((MatrixLinearNs718 β).Y fun o => absZmodDef_28 e a Q (X' o) β) ^ 2 ≤ (20 * sc.e) ^ 2 := by
        rintro (π | i)
        · exact isEmptyElim π
        · have hq : Q (e (Sum.inr i)) = e.matrix_linear_prop_lem_860 a Q (e (Sum.inr i)) := by
            simp [CombinatoricsGraphPairNs.matrix_linear_prop_lem_860]
          have hW : MatrixLinearNs1134 fun o => (absZmodDef_28 e a Q (X' o) (.inr i) : ZMod (e.matrix_linear_prop_lem_860 a Q (e (Sum.inr i)))) := h_step_hyp_55952 (.inr i)
          have core_arithmetic_eq_lem_3242 := zmod_le_lem_112 hq (hst i) (h_step_hyp_23598 (e (Sum.inr i))) (J' (e (Sum.inr i))) hW
          have h_eq_hyp_9734 : (fun o => combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o)) (.inr i)) =
              fun o => (((absZmodDef_28 e a Q (X' o) (.inr i) : ZMod (e.matrix_linear_prop_lem_860 a Q (e (Sum.inr i))))).val :
                ZMod (Q (e (Sum.inr i)))) := funext fun o => zmod_eq_lem_724 e Q a wi (X' o) i
          have h0 := dist_nonneg (x := (absZmodDef_36 e matrixLinearDef_602 (.inr i)).Y fun o => combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o)) (.inr i))
            (y := (MatrixLinearNs718 (.inr i)).Y fun o => absZmodDef_28 e a Q (X' o) (.inr i))
          have hle : dist ((absZmodDef_36 e matrixLinearDef_602 (.inr i)).Y fun o => combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o)) (.inr i))
              ((MatrixLinearNs718 (.inr i)).Y fun o => absZmodDef_28 e a Q (X' o) (.inr i)) ≤ 20 * sc.e := by
            show dist ((h_step_hyp_23598 (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o)) (.inr i))
              ((J' (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => absZmodDef_28 e a Q (X' o) (.inr i)) ≤ 20 * sc.e
            rw [h_eq_hyp_9734]
            exact core_arithmetic_eq_lem_3242
          exact pow_le_pow_left₀ h0 hle 2
      have hsum : dist ((ConvexMeasureNs1988.coreArithmeticDef_34 (absZmodDef_36 e matrixLinearDef_602)).Y fun o => combinatorics_graph_eq_lem_20 e Q (e.ex a wi (X' o)))
          ((ConvexMeasureNs1988.coreArithmeticDef_34 MatrixLinearNs718).Y fun o => absZmodDef_28 e a Q (X' o)) ^ 2 ≤ Fintype.card h_step_hyp_49496 * (20 * sc.e) ^ 2 := by
        calc _ = _ := hd
          _ ≤ ∑ _β : Pl ⊕ h_step_hyp_49496, (20 * sc.e) ^ 2 := Finset.sum_le_sum fun β _ => h_abs_hyp_36 β
          _ = _ := by simp [Fintype.card_sum]
      have hnn : 0 ≤ 20 * sc.e * Real.sqrt (Fintype.card h_step_hyp_49496) := by
        have := sc.polynomial_rings_lt_lem_40; positivity
      rw [← Real.sqrt_sq dist_nonneg (x := _), show 20 * sc.e * Real.sqrt (Fintype.card h_step_hyp_49496) =
        Real.sqrt (Fintype.card h_step_hyp_49496 * (20 * sc.e) ^ 2) by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by have := sc.polynomial_rings_lt_lem_40; positivity)]; ring]
      exact Real.sqrt_le_sqrt hsum
    have hn1 : (1 : ℝ) ≤ Fintype.card h_step_hyp_49496 := by exact_mod_cast hI
    have hsn : Real.sqrt (Fintype.card h_step_hyp_49496) ≤ Fintype.card h_step_hyp_49496 := by
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card h_step_hyp_49496))
      have h_eq_hyp_8490 : 1 ≤ Real.sqrt (Fintype.card h_step_hyp_49496) := Real.one_le_sqrt.mpr hn1
      nlinarith
    have he0 : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
    calc dist _ _ ≤ dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602).Y fun o => e.ex a wi (X' o))
            ((ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602).Y fun o => e.ex a wi (X' o)) +
          dist ((ConvexMeasureNs1988.coreArithmeticDef_34 matrixLinearDef_602).Y fun o => e.ex a wi (X' o))
            ((zmodDef_262 e ha (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X') :=
          dist_triangle _ _ _
      _ ≤ (2 * (Fintype.card σ * sc.e) + 22 / t) + 20 * sc.e * Real.sqrt (Fintype.card h_step_hyp_49496) := add_le_add h1 h2
      _ ≤ Fintype.card σ * (ConvexMeasureNs1482.tendstoDef sc 1 + 30 / t) := by
        rw [hσ]
        set n : ℝ := (Fintype.card h_step_hyp_49496 : ℝ)
        have linear_recurrence_eq_lem_486 : 20 * sc.e * Real.sqrt n ≤ 20 * sc.e * n := mul_le_mul_of_nonneg_left hsn (by positivity)
        have linear_recurrence_eq_lem_500 : n * (54 * sc.e) ≤ n * ConvexMeasureNs1482.tendstoDef sc 1 := mul_le_mul_of_nonneg_left he (by positivity)
        have linear_recurrence_eq_lem_320 : 22 / (t : ℝ) ≤ n * (30 / t) := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right h_norm_le_hyp_128]; nlinarith
        nlinarith [mul_nonneg he0 (by positivity : (0 : ℝ) ≤ n)]


end ArtinDedekindLSeries.CoreArithmeticBlocksNs
