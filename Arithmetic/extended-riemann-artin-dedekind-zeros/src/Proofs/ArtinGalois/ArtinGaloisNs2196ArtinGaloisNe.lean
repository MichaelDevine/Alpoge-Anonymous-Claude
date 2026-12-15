module

public import Proofs.ArtinGalois.ArtinGaloisNs2196ZmodEq1040
public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs1680ArtinGaloisEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs2196
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332 AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150
open AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs1150.ArtinGaloisNs1440 ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : SchemesCurvesNs564 L)

theorem artin_galois_ne_of_card_lem_2 {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ z, NeZero (q z)]
    {X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)} (hX : E.IsArtinGaloisPropPred54 X) {x y : ι} (hxy : x ≠ y) (u : 𝓞 L)
    (hu : NumberField.house (u : L) ≤ E.sc.T ^ 62) (hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T)
    (hq : (q y : ℝ) * (8 * E.sc.T ^ 66 * E.g.β) ≤ q x) :
    card_abs_prod_le_lem (fun o => E.w.artinGaloisDef_1058 1 (E.w.zmodDef_188 1 (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o) o ≠
      E.w.artinGaloisDef_1058 1 (X x) o + u * E.w.artinGaloisDef_1058 1 (X y) o) ≤ E.sc.τ / 4 := by
  have hT := E.sc.artin_galois_le_lem_1846
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := by linarith
  have prop_fld_2202 : E.w.artinGaloisDef_1328 ^ 10 ≤ E.sc.T := E.exp_eventually_lem_18.2.2.2
  have h_eq_hyp_720 : E.w.artinGaloisDef_1328 ^ 2 ≤ E.sc.T := by
    rcases le_total |E.w.artinGaloisDef_1328| 1 with h | h
    · have : E.w.artinGaloisDef_1328 ^ 2 ≤ 1 := by
        rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h
      linarith
    · calc E.w.artinGaloisDef_1328 ^ 2 = |E.w.artinGaloisDef_1328| ^ 2 := (sq_abs _).symm
        _ ≤ |E.w.artinGaloisDef_1328| ^ 10 := pow_le_pow_right₀ h (by norm_num)
        _ = E.w.artinGaloisDef_1328 ^ 10 := by rw [pow_abs, abs_of_nonneg (by positivity)]
        _ ≤ E.sc.T := prop_fld_2202
  set r : ℝ := E.w.artinGaloisDef_1328 ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y with hr
  have hr0 : 0 ≤ r := by positivity
  have hB : ∀ o, coreArithmeticDef_548 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (u * E.w.artinGaloisDef_1058 1 (X y) o) ≤ ⌈r⌉₊ := by
    intro o
    unfold coreArithmeticDef_548
    refine Finset.sup_le fun i _ => ?_
    have h := ArtinGaloisNs172.ArtinGaloisNs1680.card_abs_le_lem_88 E.w u hu (X y o) i
    have h' : (((E.w.matrix_linear_eq_of_mvpoly_poly_lem 1).repr (u * E.w.artinGaloisDef_1058 1 (X y) o) i).natAbs : ℝ) ≤ r := by
      rw [Nat.cast_natAbs, Int.cast_abs]; exact h
    exact_mod_cast h'.trans (Nat.le_ceil r)
  have h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (X x) fun o => ((fun γ : CoreArithmeticNs706 x y => X γ.1 o), X y o)) := convex_measure_eq_lem_2132 hX hxy
  have hi : PlacedTensorLiouville.MatrixLinearNs370.Indep (X x) fun o => u * E.w.artinGaloisDef_1058 1 (X y) o := by
    refine ConvexMeasureNs72.convex_measure_eq_lem_5114 h.mvpoly_poly_val_le_lem fun o o' h_supp_eq_hyp_58 => ?_
    have h1 : X y o = X y o' := congrArg Prod.snd h_supp_eq_hyp_58
    simp only [CombinatoricsGraphNs232.artinGaloisDef_1058, h1]
  have h_eq_hyp_1326 := card_ne_lem_10 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) h.computable_eq_lem_10 hi hB
  refine le_trans (le_of_eq ?_) (h_eq_hyp_1326.trans ?_)
  · rfl
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q y := by
    have : 0 < q y := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q y := by linarith
  have hceil : (⌈r⌉₊ : ℝ) ≤ r + 1 := (Nat.ceil_lt_add_one hr0).le
  have hr' : r ≤ E.sc.T ^ 65 * q y := by
    calc r = E.w.artinGaloisDef_1328 ^ 2 * Fintype.card E.w.D * E.sc.T ^ 62 * q y := hr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y := by gcongr
      _ ≤ E.sc.T * E.sc.T * E.sc.T ^ 62 * q y * E.sc.T := le_mul_of_one_le_right (by positivity) val_fld_5822
      _ = E.sc.T ^ 65 * q y := by ring
  have h_step_hyp_5170 : (1 : ℝ) ≤ E.sc.T ^ 65 * q y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ val_fld_5822) polynomial_rings_eq_lem_774
  have hnum : (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := by
    calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ E.sc.T * (E.sc.T ^ 65 * q y + E.sc.T ^ 65 * q y) := by
          gcongr
          linarith
      _ = 2 * E.sc.T ^ 66 * q y := by ring
  have h_ne_zero_hyp_1696 : 0 < E.g.β := E.g.val_fld_5168
  have h_step_hyp_38728 : E.g.β⁻¹ ≤ E.sc.τ := E.exp_eventually_lem_18.1.1.2
  have hQx : (0 : ℝ) < q x := by
    have : 0 < q x := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  rw [div_le_iff₀ hQx]
  have h_le_hyp_8702 : 0 ≤ E.sc.τ / 4 := by linarith [E.sc.core_arithmetic_lt_lem_244]
  calc (Fintype.card E.w.D : ℝ) * (⌈r⌉₊ : ℝ) ≤ 2 * E.sc.T ^ 66 * q y := hnum
    _ = E.g.β⁻¹ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        field_simp
        ring
    _ ≤ E.sc.τ / 4 * (q y * (8 * E.sc.T ^ 66 * E.g.β)) := by
        gcongr
    _ ≤ E.sc.τ / 4 * q x := mul_le_mul_of_nonneg_left hq h_le_hyp_8702

end ArtinDedekindLSeries.ArtinGaloisNs2196

end
