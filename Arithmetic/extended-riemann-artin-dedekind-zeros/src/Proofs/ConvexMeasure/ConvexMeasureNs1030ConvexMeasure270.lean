module
public import Proofs.ConvexMeasure.CutOutInWeightConvexMeasureNs326
public import Proofs.ConvexMeasure.CoreArithmeticNs32ZmodEqPred6
public import Proofs.ConvexMeasure.ConvexMeasureNs820ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs440ConvexMeasureLe
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1030

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.CutOutInWeight

def convexMeasureDef_270 (β : ℝ) (r : ℕ) (l : Fin (convexMeasureDef_68 β r + 1)) : ℝ≥0 :=
  ((convexMeasureDef_68 β r - l + r : ℕ) : ℝ≥0) / (((convexMeasureDef_68 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r)

def IsConvexMeasureExistsPred54 {Φ : Type} (h η β : ℝ) (r : ℕ) (h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136) : ArtinGaloisNs1314 Φ β r → ℕ → ℝ → ℝ≥0 :=
  fun x => convexMeasureDef_270 β r x.2 • (h_step_hyp_58240 x.1).convex_measure_eq_lem_2594 h η

theorem convex_measure_eq_zero_lem_672 : ∃ c : ℕ, ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_hyp_43606 US zc : ℝ} {h_step_hyp_58240 : Φ × Fin (r + 1) → AbelianHeightsNs136} {Q : ℕ} [NeZero Q],
    CombinatoricsGraphNs h η β r k₀ → ConvexMeasureNs326 c Θ w sc h η β r Φ k₀ z lo U h_step_hyp_43606 US zc 0 0 0 0 0 →
    (∀ α j k, (h_step_hyp_58240 α j k : ℝ) ≤ r * ((h_step_hyp_58240 α j k : ℝ) - h_step_hyp_58240 α (j + 1) k)) →
    (∀ α j k, h_step_hyp_58240 α j k ≤ CoreArithmeticNs130.primePrimeDef_36 r η k₀ α.2 j k) → (∀ α j k, ¬ CoreArithmeticNs130.IsExpLePred24 η k → h_step_hyp_58240 α j k = 0) →
    h_step_hyp_43606 ≤ Real.log Q → Real.log Q ≤ US →
    ∀ J : ∀ α : Φ × Fin (r + 1), w.ConvexMeasureNs1206 sc Q ((h_step_hyp_58240 α).convex_measure_eq_lem_2594 h η),
      ∃ val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q (IsConvexMeasureExistsPred54 h η β r h_step_hyp_58240 x),
        MatrixLinearExpansionNs (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988)))
          (CoreArithmeticNs32.IsZmodPropPred18 (2 * r : ℝ≥0) val_fld_1388)
          ((convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))) := by
  refine ⟨0, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_hyp_43606 US zc h_step_hyp_58240 Q _ hN hR h_eq_hyp_7536 hle _ hlo hhi J
  have h_step_hyp_34028 : ∀ l : Fin (convexMeasureDef_68 β r + 1), convexMeasureDef_270 β r l ≤ 1 := fun l => by
    unfold convexMeasureDef_270
    refine div_le_one_of_le₀ ?_ (by positivity)
    exact_mod_cast (show convexMeasureDef_68 β r - (l : ℕ) + r ≤ convexMeasureDef_68 β r - (l : ℕ) + 2 * r by omega)
  have h_step_hyp_7150 : ∀ x : ArtinGaloisNs1314 Φ β r, (convexMeasureDef_270 β r x.2 • h_step_hyp_58240 x.1).ConvexMeasureSitesNs2 r k₀ (logDef_50 η) := fun x =>
    ConvexMeasureNs820.measurable_eq_lem_108 hN (i := x.1.2) _ (h_step_hyp_34028 x.2) (h_eq_hyp_7536 x.1) (hle x.1)
  have h_step_hyp_40812 : ∀ x : ArtinGaloisNs1314 Φ β r, Nonempty (w.ConvexMeasureNs1206 sc Q (IsConvexMeasureExistsPred54 h η β r h_step_hyp_58240 x)) := fun x => by
    have hs := (hR.abelian_heights_eq_lem_2442 _ (h_step_hyp_7150 x)).1 Q hlo hhi
    rw [ConvexMeasureNs820.sqrt_zmod_le_lem] at hs
    exact hs
  refine ⟨fun x => (h_step_hyp_40812 x).some, ?_⟩
  set val_fld_1388 : ∀ x : ArtinGaloisNs1314 Φ β r, w.ConvexMeasureNs1206 sc Q (IsConvexMeasureExistsPred54 h η β r h_step_hyp_58240 x) := fun x => (h_step_hyp_40812 x).some
  set s : ℝ := Real.sqrt (100 * sc.e * sc.T) with hs
  have hr1 := hN.prop_fld_2116
  have h_lt_hyp_894 : (convexMeasureDef_276 β r : ℝ≥0) ≠ 0 := by
    unfold convexMeasureDef_276; exact_mod_cast (show convexMeasureDef_68 β r + 2 * r ≠ 0 by omega)
  have hc : ∀ l : Fin (convexMeasureDef_68 β r + 1), (convexMeasureDef_276 β r : ℝ≥0) * convexMeasureDef_380 β r l = ((convexMeasureDef_68 β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold convexMeasureDef_380; rw [mul_div_cancel₀ _ h_lt_hyp_894]
  have hd : ∀ l : Fin (convexMeasureDef_68 β r + 1),
      (((convexMeasureDef_68 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) * convexMeasureDef_270 β r l = ((convexMeasureDef_68 β r - l + r : ℕ) : ℝ≥0) := fun l => by
    unfold convexMeasureDef_270; rw [mul_div_cancel₀]; positivity
  have h_step_hyp_47996 : ∀ x : ArtinGaloisNs1314 Φ β r,
      MatrixLinearExpansionNs (ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0) * convexMeasureDef_380 β r x.2) (J x.1).toArtinGaloisNs814.toConvexMeasureNs1988)
        (ConvexMeasureNs1988.smul ((((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) (val_fld_1388 x).toArtinGaloisNs814.toConvexMeasureNs1988)
        (2 * (convexMeasureDef_276 β r : ℝ) * s) := fun x X hX => by
    have hcd : ((convexMeasureDef_276 β r : ℝ≥0) * convexMeasureDef_380 β r x.2) • (h_step_hyp_58240 x.1).convex_measure_eq_lem_2594 h η =
        ((((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0)) + 2 * r) • IsConvexMeasureExistsPred54 h η β r h_step_hyp_58240 x := by
      show _ = _ • (convexMeasureDef_270 β r x.2 • _)
      rw [smul_smul, hc, hd]
    refine (ConvexMeasureNs820.sqrt_le_of_zmod_lem_2 (J x.1) (val_fld_1388 x) _ _ hcd hX).trans ?_
    have h1 : (((convexMeasureDef_276 β r : ℝ≥0) * convexMeasureDef_380 β r x.2 : ℝ≥0) : ℝ) ≤ convexMeasureDef_276 β r := by
      rw [hc]; unfold convexMeasureDef_276; push_cast; exact_mod_cast (show convexMeasureDef_68 β r - (x.2 : ℕ) + r ≤ convexMeasureDef_68 β r + 2 * r by omega)
    have h2 : ((((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ≥0) + 2 * r : ℝ≥0) : ℝ) ≤ convexMeasureDef_276 β r := by
      have h2' : ((convexMeasureDef_68 β r - (x.2 : ℕ) : ℕ) : ℝ) + 2 * r ≤ (convexMeasureDef_276 β r : ℝ) := by
        unfold convexMeasureDef_276; exact_mod_cast (show convexMeasureDef_68 β r - (x.2 : ℕ) + 2 * r ≤ convexMeasureDef_68 β r + 2 * r by omega)
      simpa only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat] using h2'
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    nlinarith
  have hL : ∀ X : towerBound → ArtinGaloisNs1314 Φ β r → ZMod Q, MatrixLinearNs1134 X →
      (ConvexMeasureNs1988.smul (convexMeasureDef_276 β r : ℝ≥0) (artinGaloisDef_42 (β := β) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988))).Y X =
        (ConvexMeasureNs1988.coreArithmeticDef_34 fun x : ArtinGaloisNs1314 Φ β r =>
          ConvexMeasureNs1988.smul ((convexMeasureDef_276 β r : ℝ≥0) * convexMeasureDef_380 β r x.2) (J x.1).toArtinGaloisNs814.toConvexMeasureNs1988).Y X := fun X hX => by
    show (convexMeasureDef_276 β r : ℝ≥0) • _ = _
    rw [ConvexMeasureNs440.convex_measure_prop_of_zmod_lem_190 _ X hX]
    show (convexMeasureDef_276 β r : ℝ≥0) • core_arithmetic_prop_lem_1546 Finset.univ _ = core_arithmetic_prop_lem_1546 Finset.univ _
    rw [AnalyticZeroFree.convex_measure_eq_lem_336]
    refine convex_measure_eq_lem_5068 fun x _ => ?_
    show (convexMeasureDef_276 β r : ℝ≥0) • (convexMeasureDef_380 β r x.2 • _) = ((convexMeasureDef_276 β r : ℝ≥0) * convexMeasureDef_380 β r x.2) • _
    rw [mul_smul]
  have h_sum_hyp_8 : 2 * s ≤ ConvexMeasureNs1482.tendstoDef sc 1 := by
    have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.artin_galois_le_lem_1846]
    have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
    have he : sc.e ≤ sc.T ^ (-20 : ℝ) := hR.env.polynomial_rings_exists_lem_300.2.2
    have h_le_hyp_4590 : (400 : ℝ) ≤ sc.T := le_trans (le_trans (by norm_num : (400 : ℝ) ≤ 10 ^ 3) (pow_le_pow_right₀ (by norm_num) (by norm_num))) hR.env.polynomial_rings_exists_lem_300.1
    have key : 400 * sc.e * sc.T ≤ sc.T ^ (-(2 / 3) : ℝ) := by
      have h_eq_hyp_1574 : sc.T ^ (-20 : ℝ) * sc.T = sc.T ^ (-19 : ℝ) := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add val_fld_2864, Real.rpow_one]
      have hsplit : sc.T ^ (-(2 / 3) : ℝ) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
        rw [← Real.rpow_add val_fld_2864]; norm_num
      have h_eq_hyp_6070 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
        calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
      have hpos : 0 ≤ sc.T ^ (-19 : ℝ) := (Real.rpow_pos_of_pos val_fld_2864 _).le
      calc 400 * sc.e * sc.T ≤ 400 * (sc.T ^ (-20 : ℝ) * sc.T) := by
            have := sc.polynomial_rings_lt_lem_40; nlinarith
        _ = sc.T ^ (-19 : ℝ) * 400 := by rw [h_eq_hyp_1574]; ring
        _ ≤ sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := mul_le_mul_of_nonneg_left (h_le_hyp_4590.trans h_eq_hyp_6070) hpos
        _ = _ := hsplit.symm
    have h2s : 2 * s = Real.sqrt (400 * sc.e * sc.T) := by
      have hA : (0 : ℝ) ≤ 100 * sc.e * sc.T := by have := sc.polynomial_rings_lt_lem_40; positivity
      rw [hs, show (400 : ℝ) * sc.e * sc.T = 2 ^ 2 * (100 * sc.e * sc.T) by ring,
        Real.sqrt_mul' (2 ^ 2) hA, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h2s]
    unfold ConvexMeasureNs1482.tendstoDef
    calc Real.sqrt (400 * sc.e * sc.T) ≤ Real.sqrt (sc.T ^ (-(2 / 3) : ℝ)) := Real.sqrt_le_sqrt key
      _ = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul val_fld_2864.le]; norm_num
  intro X hX
  rw [hL X hX]
  refine (PolynomialRingsNs52.MatrixLinearExpansionNs.coreArithmeticDef_34 h_step_hyp_47996 X hX).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hρ : (0 : ℝ) ≤ convexMeasureDef_276 β r := by positivity
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  rw [show (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) * (2 * (convexMeasureDef_276 β r : ℝ) * s) ^ 2 =
      (2 * (convexMeasureDef_276 β r : ℝ) * s) ^ 2 * (Fintype.card (ArtinGaloisNs1314 Φ β r) : ℝ) by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hcard : 0 ≤ Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := Real.sqrt_nonneg _
  calc 2 * (convexMeasureDef_276 β r : ℝ) * s * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r))
      = (convexMeasureDef_276 β r : ℝ) * (2 * s) * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by ring
    _ ≤ (convexMeasureDef_276 β r : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 * Real.sqrt (Fintype.card (ArtinGaloisNs1314 Φ β r)) := by gcongr

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs1030
