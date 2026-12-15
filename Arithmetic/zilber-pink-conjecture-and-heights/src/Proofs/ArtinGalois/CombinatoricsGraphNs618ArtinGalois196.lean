module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MatrixLinearExpansion
public import Proofs.CoreArithmetic.PolynomialRingsNs2332CoreArithmeticLePart3
public import Proofs.CoreArithmetic.PolynomialRingsNs2332WittSubspace534
public import Proofs.CoreArithmetic.PolynomialRingsNs2332Swap
public import Proofs.CoreArithmetic.PolynomialRingsNs2332MatrixLinearLt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois1616
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart47
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogCardLePart3
public import Proofs.CoreArithmetic.CoreArithmeticNs824ConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2240CoreArithmeticLe
public import Proofs.CoreArithmetic.CoreArithmeticNs3558CoreArithmeticLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois94

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026 AnalyticZeroFree.Field AnalyticZeroFree.Field.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1760

variable {w : CombinatoricsGraphNs232 L} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_hyp_47426 h_step_hyp_44734 : Type} [Fintype h_step_hyp_47426] [DecidableEq h_step_hyp_47426] [Fintype h_step_hyp_44734] [DecidableEq h_step_hyp_44734] {N : ℕ} [NeZero N]
  {AlgebraicNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgebraicNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {p : CoreArithmeticNs226 L}
  (S : ArtinGaloisNs1760 w sc g c σ₀ h_step_hyp_47426 h_step_hyp_44734 N AlgebraicNumbers C p)

def artinGaloisDef_196 : ConvexMeasureNs1422 (primePrimeDef_4 p.1.P) (w.A.res p.1.P).M :=
  (ConvexMeasureNs1422.convexMeasureDef_12 (Λ := primePrimeDef_4 p.1.P) (M := (w.A.res p.1.P).M))^[artinGaloisDef_1386 p - 1] S.D.polynomialRingsDef_44

namespace ArtinGaloisNs902

include S in
theorem artin_galois_le_lem_1846 : 100 ≤ sc.T := by
  rw [S.T_eq]
  exact S.prop_fld_1224.trans (le_self_pow₀ (by linarith [S.prop_fld_1224]) (by norm_num))

include S in
theorem artin_galois_le_lem_1858 : 1 ≤ g.β := by
  obtain ⟨-, hW⟩ := S.D.exp_eventually_lem_18
  obtain ⟨⟨-, -, h3, -⟩, -⟩ := hW
  exact (one_le_pow₀ (by linarith [artin_galois_le_lem_1846 S])).trans h3

include S in
theorem artin_galois_le_lem_1322 : artinGaloisDef_1616 p ≤ sc.T := by
  obtain ⟨h1, h2⟩ := ArtinGaloisNs416.log_card_le_lem_156 p
  rw [S.D.card_eq] at h2
  have hC : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨S.D.c₀⟩
  have hP : 0 ≤ Real.log (artinGaloisDef_310 p : ℝ) := Real.log_nonneg (by exact_mod_cast p.1.P.2.one_lt.le)
  have : Real.log (artinGaloisDef_1616 p) ≤ Real.log (Fintype.card C) := by linarith
  exact ((Real.log_le_log_iff (by linarith) hC).mp this).trans S.D.card_le

theorem matrix_linear_eq_lem_13182 (s : OnePoint (PrimeZmodPrimeStruct p.1.P)) (z : (w.A.res p.1.P).M.F) (r : ℝ≥0) :
    ConvexMeasureNs1422.convex_measure_le_lem_46 s (r • z) S.artinGaloisDef_196 =
      artinGaloisDef_1616 p * ConvexMeasureNs1422.convex_measure_le_lem_46 ((primePrimeDef_4 p.1.P).up (artinGaloisDef_1386 p - 1) s) ((r / artinGaloisDef_94 p) • z) S.D.polynomialRingsDef_44 :=
  CoreArithmeticNs824.convex_measure_eq_lem_6368 _ _ _ _ _

theorem artin_galois_eq_lem_8842 (hτ : S.D.MatrixLinearNs2022.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.MatrixLinearNs2022.τ • a) ^ ((p.1.P : ℕ) ^ (artinGaloisDef_1386 p - 1)) = p.1.ι a) (v : C) :
    (primePrimeDef_4 p.1.P).up (artinGaloisDef_1386 p - 1) (S.E.IsConvexMeasureExistsPred2 v) = S.D.IsConvexMeasureExistsPred2 v := by
  unfold ArtinGaloisNs750.IsConvexMeasureExistsPred2
  rw [CoreArithmeticNs824.artin_galois_eq_lem_8842, hQ, hτ, one_smul, S.val_fld_4746]

theorem polynomial_rings_lt_lem_46 : S.D.IsConvexMeasureExistsPred2 S.D.c₀ = ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) := by
  unfold ArtinGaloisNs750.IsConvexMeasureExistsPred2
  rw [S.D.val_fld_3358, _root_.smul_zero, map_zero]

end ArtinGaloisNs902

theorem artin_galois_prop_lem_2680 (hτ : S.D.MatrixLinearNs2022.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.MatrixLinearNs2022.τ • a) ^ ((p.1.P : ℕ) ^ (artinGaloisDef_1386 p - 1)) = p.1.ι a) (IsFinrankExistsPred28 : ℝ≥0)
    (h_step_hyp_52242 : (IsFinrankExistsPred28 : ℝ) ≤ S.D.lo) (h_le_hyp_10156 : (IsFinrankExistsPred28 : ℝ) ≤ g.β * S.val_fld_3224 ^ 2) (hhi : 1 ≤ S.D.hi) :
    S.IsArtinGaloisLePred80 S.artinGaloisDef_196 IsFinrankExistsPred28 (artinGaloisDef_1616 p * S.D.hi).toNNReal S.D.mvpolyPolyProdDef_8 S.D.sumDef_106 := by
  have hT := ArtinGaloisNs902.artin_galois_le_lem_1846 S
  have hβ := ArtinGaloisNs902.artin_galois_le_lem_1858 S
  have h_step_hyp_9322 := ArtinGaloisNs902.artin_galois_le_lem_504 p
  have h_step_hyp_55370 := ArtinGaloisNs902.artin_galois_le_lem_1322 S
  have h_ne_zero_hyp_604 : 0 < artinGaloisDef_1616 p := by linarith
  have h_step_hyp_48448 : artinGaloisDef_1616 p ≠ 0 := h_ne_zero_hyp_604.ne'
  have h_coeff_sum_eq_hyp := S.prop_fld_1224
  have h_step_hyp_26376 := S.T_eq
  have h_le_hyp_1082 : artinGaloisDef_1616 p * S.D.o ≤ S.artinGaloisDef_392 := CoreArithmeticNs3558.core_arithmetic_le_lem_532 h_coeff_sum_eq_hyp h_step_hyp_26376 g.val_fld_5168 h_ne_zero_hyp_604.le h_step_hyp_55370
  have hx0 := convex_measure_eq_zero_lem_728 (w.primeDef_126 p (S.xs S.D.c₀))
  have hxs : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 ≤ S.val_fld_3224 ^ 6 := S.artin_galois_le_lem_128
  have hh : ∀ v, Real.log (1 + NumberField.house (S.D.ul v : L)) ≤ sc.T ^ 2 := fun v =>
    CoreArithmeticNs3558.log_le_lem_688 hT (NumberField.house_nonneg _) (S.D.inf_place_exp_le_lem_6 v)
  have h_lt_hyp_202 : 0 < S.D.hi := lt_of_lt_of_le g.val_fld_5168 (S.D.convex_measure_le_lem_1784.trans S.D.lo_le)
  have h_lt_hyp_1806 : 0 ≤ artinGaloisDef_1616 p * S.D.hi := mul_nonneg h_ne_zero_hyp_604.le h_lt_hyp_202.le
  have h_eq_hyp_3018 : (((artinGaloisDef_1616 p * S.D.hi).toNNReal : ℝ≥0) : ℝ) = artinGaloisDef_1616 p * S.D.hi := Real.coe_toNNReal _ h_lt_hyp_1806
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.val_fld_5168.le) (zpow_nonneg (by linarith) _)
  refine ⟨CoreArithmeticNs824.convex_measure_eq_lem_2858 _ S.D.convex_measure_eq_lem_2858, ?_, ?_, ?_, ?_, ?_⟩
  · have coreArithmeticDef_782 : norm_integral_eq_of_measurable_lem S.artinGaloisDef_196 = norm_integral_eq_of_measurable_lem S.D.polynomialRingsDef_44 := CoreArithmeticNs824.witt_subspace_eq_of_matrix_zmod_lem _ _
    obtain ⟨V₀, h_step_hyp_53970, hpr, hx⟩ := S.prop_fld_620 S.D.c₀
    have h1 := S.D.artin_galois_le_of_log_lem_2 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) (hh _) V₀ h_step_hyp_53970 hpr _ hx
    have h2 := CoreArithmeticNs3558.core_arithmetic_le_lem_1366 h_coeff_sum_eq_hyp h_step_hyp_26376 hx0 hxs
    rw [coreArithmeticDef_782]
    show norm_integral_eq_of_measurable_lem S.D.polynomialRingsDef_44 ^ 2 ≤ norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 + S.val_fld_3224 ^ (-200 : ℤ)
    linarith
  · have coreArithmeticDef_430 : S.artinGaloisDef_196.matrix_linear_le_lem_12 = artinGaloisDef_1616 p * S.D.polynomialRingsDef_44.matrix_linear_le_lem_12 := CoreArithmeticNs824.finrank_lt_lem_72 _ S.D.convex_measure_eq_lem_2858
    have h_step_hyp_46402 : S.E.CoreArithmeticNs2796 S.E.Y = S.D.CoreArithmeticNs2796 S.D.Y := congrArg (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P)) S.witt_subspace_eq_lem_2884
    rw [h_step_hyp_46402, ArtinGaloisNs902.matrix_linear_eq_lem_13182, coreArithmeticDef_430, CoreArithmeticNs824.artin_galois_eq_of_prime_lem, h_eq_hyp_3018]
    set r : ℝ≥0 := (artinGaloisDef_1616 p * S.D.hi).toNNReal / ArtinGaloisNs902.artinGaloisDef_94 p with hr'
    have hr : (r : ℝ) = S.D.hi := by
      rw [hr', NNReal.coe_div, ArtinGaloisNs902.artin_galois_le_lem_1528, h_eq_hyp_3018]
      field_simp
    have h := S.D.artin_galois_le_lem_3584 r (by rw [← NNReal.coe_le_coe, NNReal.coe_one, hr]; exact hhi) (by rw [hr])
      (by rw [hr]; exact S.D.sum_le_lem_802)
    rw [hr] at h
    have h' := mul_le_mul_of_nonneg_left h h_ne_zero_hyp_604.le
    linarith
  · intro v
    have h_step_hyp_14060 : S.E.zmodDef_102 v = S.D.zmodDef_102 v := by simp only [ArtinGaloisNs750.zmodDef_102, S.X_eq, S.val_fld_4746, S.witt_subspace_eq_lem_2884]
    have hF : S.E.CoreArithmeticNs2796 (fun o => (S.E.zmodDef_102 v o, S.E.MatrixLinearNs2022.T₀ o)) = S.D.CoreArithmeticNs2796 (fun o => (S.D.zmodDef_102 v o, S.D.MatrixLinearNs2022.T₀ o)) := by
      rw [h_step_hyp_14060, S.val_fld_5640]
    rw [hF, ArtinGaloisNs902.matrix_linear_eq_lem_13182, ArtinGaloisNs902.artin_galois_eq_lem_8842 S hτ hQ]
    set r : ℝ≥0 := IsFinrankExistsPred28 / ArtinGaloisNs902.artinGaloisDef_94 p with hr'
    have hr : (r : ℝ) = IsFinrankExistsPred28 / artinGaloisDef_1616 p := by rw [hr', NNReal.coe_div, ArtinGaloisNs902.artin_galois_le_lem_1528]
    have h := S.D.artin_galois_le_lem_948 v r (by rw [hr]; exact (div_le_self (NNReal.coe_nonneg IsFinrankExistsPred28) h_step_hyp_9322).trans h_step_hyp_52242)
    have h' := mul_le_mul_of_nonneg_left h h_ne_zero_hyp_604.le
    have e : artinGaloisDef_1616 p * ((r : ℝ) * S.D.mvpolyPolyProdDef_8) = IsFinrankExistsPred28 * S.D.mvpolyPolyProdDef_8 := by rw [hr]; field_simp
    linarith
  · intro v
    obtain ⟨V, hV, hp, hxv⟩ := S.prop_fld_620 v
    rw [ArtinGaloisNs902.matrix_linear_eq_lem_13182, ArtinGaloisNs902.artin_galois_eq_lem_8842 S hτ hQ]
    have hδ : (S.δ : ℝ) = S.val_fld_3224 ^ (-40 : ℤ) := Real.coe_toNNReal _ (zpow_nonneg (by linarith) _)
    set r : ℝ≥0 := S.δ * IsFinrankExistsPred28 / ArtinGaloisNs902.artinGaloisDef_94 p with hr'
    have hr : (r : ℝ) = S.val_fld_3224 ^ (-40 : ℤ) * IsFinrankExistsPred28 / artinGaloisDef_1616 p := by
      rw [hr', NNReal.coe_div, ArtinGaloisNs902.artin_galois_le_lem_1528, NNReal.coe_mul, hδ]
    have h_eq_hyp_5498 : S.val_fld_3224 ^ (-40 : ℤ) * IsFinrankExistsPred28 ≤ g.β := by
      have e : S.val_fld_3224 ^ (-40 : ℤ) * S.val_fld_3224 ^ 2 = S.val_fld_3224 ^ (-38 : ℤ) := by
        rw [← zpow_natCast, ← zpow_add₀ (ne_of_gt (by linarith))]
        norm_num
      have h_le_hyp_14880 : S.val_fld_3224 ^ (-38 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
      calc S.val_fld_3224 ^ (-40 : ℤ) * IsFinrankExistsPred28 ≤ S.val_fld_3224 ^ (-40 : ℤ) * (g.β * S.val_fld_3224 ^ 2) :=
            mul_le_mul_of_nonneg_left h_le_hyp_10156 (zpow_nonneg (by linarith) _)
        _ = g.β * (S.val_fld_3224 ^ (-40 : ℤ) * S.val_fld_3224 ^ 2) := by ring
        _ ≤ g.β * 1 := by rw [e]; exact mul_le_mul_of_nonneg_left h_le_hyp_14880 g.val_fld_5168.le
        _ = g.β := mul_one _
    have h_le_hyp_15302 : (r : ℝ) ≤ S.D.MatrixLinearNs2022.MatrixLinearNs298 := by
      rw [hr, S.val_fld_2194]
      exact (div_le_self (mul_nonneg (zpow_nonneg (by linarith) _) (NNReal.coe_nonneg IsFinrankExistsPred28)) h_step_hyp_9322).trans h_eq_hyp_5498
    have h := S.D.artin_galois_prop_of_log_lem_12 (S.D.ul v) (S.D.off v) (hh v) v rfl V hV hp (S.xs v) hxv r h_le_hyp_15302
    rw [S.artin_galois_eq_lem_6740 v] at h
    have h_sum_hyp_8 := CoreArithmeticNs3558.core_arithmetic_le_lem_420 h_coeff_sum_eq_hyp h_step_hyp_26376 g.val_fld_5168 (NNReal.coe_nonneg IsFinrankExistsPred28) h_le_hyp_10156 hx0 hxs
    have h' := mul_le_mul_of_nonneg_left h h_ne_zero_hyp_604.le
    have key : artinGaloisDef_1616 p * ((r : ℝ) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 -
        r * (norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        S.val_fld_3224 ^ (-40 : ℤ) * IsFinrankExistsPred28 * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 -
        S.val_fld_3224 ^ (-40 : ℤ) * IsFinrankExistsPred28 * ((norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) := by
      rw [hr]
      field_simp
    show ((S.δ * IsFinrankExistsPred28 : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 - g.β * S.val_fld_3224 ^ (-140 : ℤ) ≤
      artinGaloisDef_1616 p * ConvexMeasureNs1422.convex_measure_le_lem_46 (S.D.IsConvexMeasureExistsPred2 v) (r • w.primeDef_126 p (S.xs v)) S.D.polynomialRingsDef_44
    rw [NNReal.coe_mul, hδ]
    linarith
  · have combinatoricsGraphDef_556 : tensorLiouvilleDef_126 S.artinGaloisDef_196 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) (w.primeDef_126 p (S.B.mvpoly_poly_eq_lem_14 w.W))) =
        tensorLiouvilleDef_126 S.D.polynomialRingsDef_44 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 (primePrimeDef_4 p.1.P) (w.primeDef_126 p (S.B.mvpoly_poly_eq_lem_14 w.W))) := CoreArithmeticNs824.matrix_linear_eq_lem_6834 _ _ _
    rw [combinatoricsGraphDef_556, h_eq_hyp_3018]
    have h := S.D.artin_galois_le_lem_2224 S.B S.hB
    have h' := mul_le_mul_of_nonneg_left h h_lt_hyp_1806
    have h_mem_hyp_3552 : 0 < g.β * sc.T ^ 2 := mul_pos g.val_fld_5168 (pow_pos (by linarith) 2)
    have h_step_hyp_32836 : S.D.hi / (g.β * sc.T ^ 2) ≤ 1 := div_le_one_of_le₀ S.D.sum_le_lem_802 h_mem_hyp_3552.le
    have key : artinGaloisDef_1616 p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) ≤ artinGaloisDef_1616 p * S.D.o := by
      calc artinGaloisDef_1616 p * S.D.hi * (S.D.o / (g.β * sc.T ^ 2)) = artinGaloisDef_1616 p * S.D.o * (S.D.hi / (g.β * sc.T ^ 2)) := by ring
        _ ≤ artinGaloisDef_1616 p * S.D.o * 1 := mul_le_mul_of_nonneg_left h_step_hyp_32836 (mul_nonneg h_ne_zero_hyp_604.le ho)
        _ = artinGaloisDef_1616 p * S.D.o := mul_one _
    linarith

theorem artin_galois_le_of_exp_lem_4 (hτ : S.D.MatrixLinearNs2022.τ = 1)
    (hQ : ∀ a : 𝓞 L, p.1.ι (S.E.MatrixLinearNs2022.τ • a) ^ ((p.1.P : ℕ) ^ (artinGaloisDef_1386 p - 1)) = p.1.ι a)
    (hη : S.val_fld_3224⁻¹ ≤ g.η) (h_le_hyp_6070 : g.η ≤ 1) (hθ : S.E.hi ≤ Real.exp (-g.η) * S.D.lo * artinGaloisDef_1616 p)
    (h_le_hyp_10488 : 1 ≤ Real.exp (-g.η) * S.D.lo * artinGaloisDef_1616 p) (h_step_hyp_27948 : Real.exp (-g.η) * S.D.lo * artinGaloisDef_1616 p ≤ g.β * S.val_fld_3224 ^ 3) :
    tensorLiouvilleDef_126 S.artinGaloisDef_196 S.E.polynomialRingsDef_44 ≤ tensorLiouvilleDef_126 (w.primeDef_126 p S.u') (S.Φ S.D.c₀) + S.val_fld_3224 ^ (-31 : ℤ) := by
  haveI : Fact (p.1.P : ℕ).Prime := ⟨p.1.P.2⟩
  have hT := ArtinGaloisNs902.artin_galois_le_lem_1846 S
  have hβ := ArtinGaloisNs902.artin_galois_le_lem_1858 S
  have h_step_hyp_9322 := ArtinGaloisNs902.artin_galois_le_lem_504 p
  have h_ne_zero_hyp_604 : 0 < artinGaloisDef_1616 p := by linarith
  have h_step_hyp_48448 : artinGaloisDef_1616 p ≠ 0 := h_ne_zero_hyp_604.ne'
  have h_coeff_sum_eq_hyp := S.prop_fld_1224
  have h_step_hyp_26376 := S.T_eq
  have hlo : g.β ≤ S.D.lo := S.D.convex_measure_le_lem_1784
  have h_lt_hyp_1032 := g.val_fld_6058
  obtain ⟨h_step_hyp_356, h_norm_le_hyp_48⟩ : ∃ t : ℝ, t = Real.exp (-g.η) := ⟨_, rfl⟩
  rw [← h_norm_le_hyp_48] at hθ h_le_hyp_10488 h_step_hyp_27948
  have h_lt_hyp_564 : 0 < h_step_hyp_356 := h_norm_le_hyp_48 ▸ Real.exp_pos _
  have h_ne_zero_hyp_1202 : h_step_hyp_356 ≠ 0 := h_lt_hyp_564.ne'
  have h_lt_hyp_356 : h_step_hyp_356 < 1 := by
    have := Real.exp_lt_exp.mpr (show -g.η < 0 by linarith)
    rwa [Real.exp_zero, ← h_norm_le_hyp_48] at this
  have h_le_hyp_2416 : 1 / 3 ≤ h_step_hyp_356 := by
    have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h1 : Real.exp (-1) ≤ h_step_hyp_356 := h_norm_le_hyp_48 ▸ Real.exp_le_exp.mpr (by linarith)
    have h2 : (1 : ℝ) / 3 ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) h3.le
    linarith
  have h_le_hyp_4120 : 0 ≤ S.D.lo * artinGaloisDef_1616 p := mul_nonneg (g.val_fld_5168.le.trans hlo) h_ne_zero_hyp_604.le
  have h_le_hyp_12914 : S.D.lo * artinGaloisDef_1616 p ≤ 3 * g.β * S.val_fld_3224 ^ 3 := by
    have := mul_le_mul_of_nonneg_right h_le_hyp_2416 h_le_hyp_4120
    linarith
  have h_le_hyp_13352 : artinGaloisDef_1616 p ≤ 3 * S.val_fld_3224 ^ 3 := by
    have : g.β * artinGaloisDef_1616 p ≤ g.β * (3 * S.val_fld_3224 ^ 3) := by
      have := mul_le_mul_of_nonneg_right hlo h_ne_zero_hyp_604.le
      linarith
    exact le_of_mul_le_mul_left this g.val_fld_5168
  obtain ⟨θ, h_cont_hyp_32⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_step_hyp_356 := ⟨⟨h_step_hyp_356, h_lt_hyp_564.le⟩, rfl⟩
  obtain ⟨b, hbc⟩ : ∃ t : ℝ≥0, (t : ℝ) = g.β := ⟨⟨g.β, g.val_fld_5168.le⟩, rfl⟩
  obtain ⟨core_arithmetic_eq_lem_25240, h_eq_hyp_1834⟩ : ∃ t : ℝ≥0, (t : ℝ) = h_step_hyp_356 * S.D.lo * artinGaloisDef_1616 p :=
    ⟨⟨h_step_hyp_356 * S.D.lo * artinGaloisDef_1616 p, by have := mul_nonneg h_lt_hyp_564.le h_le_hyp_4120; linarith⟩, rfl⟩
  rw [← h_eq_hyp_1834] at hθ h_le_hyp_10488 h_step_hyp_27948
  have h_ne_zero_hyp_2022 : 0 < θ := NNReal.coe_pos.mp (h_cont_hyp_32 ▸ h_lt_hyp_564)
  have h_lt_hyp_768 : θ < 1 := NNReal.coe_lt_coe.mp (by rw [h_cont_hyp_32, NNReal.coe_one]; exact h_lt_hyp_356)
  obtain ⟨ε, h_deriv_coeff_eq_hyp_2⟩ : ∃ e : ℝ≥0, e = (1 - θ) * b := ⟨_, rfl⟩
  have h_step_hyp_10716 : (ε : ℝ) = (1 - h_step_hyp_356) * g.β := by
    rw [h_deriv_coeff_eq_hyp_2, NNReal.coe_mul, NNReal.coe_sub h_lt_hyp_768.le, NNReal.coe_one, h_cont_hyp_32, hbc]
  have h_step_hyp_58622 : g.β / (2 * S.val_fld_3224) ≤ (ε : ℝ) := by
    rw [h_step_hyp_10716, h_norm_le_hyp_48]
    exact exp_le_lem_28 (by linarith) hη h_le_hyp_6070 g.val_fld_5168.le
  have h_lt_hyp_1128 : (0 : ℝ) < ε := lt_of_lt_of_le (div_pos g.val_fld_5168 (by linarith)) h_step_hyp_58622
  have hε0 : 0 < ε := NNReal.coe_pos.mp h_lt_hyp_1128
  have matrix_linear_eq_lem_6442 : ε / (1 - θ) = b := by
    rw [h_deriv_coeff_eq_hyp_2]
    exact mul_div_cancel_left₀ b (tsub_pos_of_lt h_lt_hyp_768).ne'
  obtain ⟨V₀, h_step_hyp_53970, hpr, hx⟩ := S.prop_fld_620 S.D.c₀
  have hh := CoreArithmeticNs3558.log_le_lem_688 hT (NumberField.house_nonneg _) (S.D.inf_place_exp_le_lem_6 S.D.c₀)
  have h_step_hyp_42188 := ArtinGaloisNs902.polynomial_rings_lt_lem_46 S
  have h_norm_le_hyp_134 := CoreArithmeticNs824.tensor_liouville_eq_lem_944 (P := p.1.P) (artinGaloisDef_1386 p - 1)
  have hbx : w.primeDef_126 p (S.IsFinrankSubmoduleExistsPred4.top w.W) = S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X := (artin_galois_eq_lem_4882 w.toConvexMeasureReductionNs p S.IsFinrankSubmoduleExistsPred4).trans S.hBX.top
  have h_mem_hyp_3392 : S.E.CoreArithmeticNs2796 S.E.MatrixLinearNs2022.X = S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X := congrArg (IsMvpolyPolyIdealEqZeroPred12 (w.A.res p.1.P)) S.X_eq
  have hx0 := convex_measure_eq_zero_lem_728 (w.primeDef_126 p (S.xs S.D.c₀))
  have hxs : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 ≤ S.val_fld_3224 ^ 6 := S.artin_galois_le_lem_128
  have h_le_hyp_594 : (0 : ℝ) ≤ S.val_fld_3224 := by linarith
  have h_step_hyp_16180 : norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ≤ S.val_fld_3224 ^ 3 :=
    ArtinGaloisNs902.combinatorics_graph_le_lem_3158 hx0 (pow_nonneg h_le_hyp_594 3) (hxs.trans_eq (by ring))
  have hF0 := convex_measure_eq_zero_lem_728 (S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X)
  have h_le_hyp_9538 : norm_integral_eq_of_measurable_lem (S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) ≤ S.val_fld_3224 :=
    ArtinGaloisNs902.combinatorics_graph_le_lem_3158 hF0 h_le_hyp_594 (S.artin_galois_le_lem_562.trans (by nlinarith))
  have ho : 0 ≤ S.D.o := mul_nonneg (mul_nonneg (by norm_num) g.val_fld_5168.le) (zpow_nonneg (by linarith) _)
  have h_eq_hyp_7790 : (0 : ℝ) ≤ sc.T ^ (-8 : ℤ) := zpow_nonneg (by linarith) _
  obtain ⟨matrix_linear_mem_lem_2394, h_step_hyp_46588⟩ : ∃ o : ℝ, o = S.D.lo * artinGaloisDef_1616 p * S.matrix_linear_eq_lem_3834 + artinGaloisDef_1616 p * S.D.o +
      g.β * (norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ o : ℝ, o = (core_arithmetic_eq_lem_25240 : ℝ) * (S.D.sumDef_244 + S.matrix_linear_eq_lem_3834) := ⟨_, rfl⟩
  have h_step_hyp_41848 : 0 ≤ g.β * (norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) :=
    mul_nonneg (mul_nonneg g.val_fld_5168.le (by linarith)) h_eq_hyp_7790
  have h_le_hyp_13200 : 0 ≤ S.D.lo * artinGaloisDef_1616 p * S.matrix_linear_eq_lem_3834 := mul_nonneg h_le_hyp_4120 S.prop_fld_1604
  have h_le_hyp_4256 := mul_nonneg h_ne_zero_hyp_604.le ho
  have h1 : m / θ - matrix_linear_mem_lem_2394 ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (θ⁻¹ • (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X)) S.artinGaloisDef_196 := by
    rw [_root_.smul_smul, ArtinGaloisNs902.matrix_linear_eq_lem_13182, h_norm_le_hyp_134]
    have hr : ((θ⁻¹ * core_arithmetic_eq_lem_25240 / ArtinGaloisNs902.artinGaloisDef_94 p : ℝ≥0) : ℝ) = S.D.lo := by
      rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_inv, ArtinGaloisNs902.artin_galois_le_lem_1528, h_cont_hyp_32, h_eq_hyp_1834, div_eq_iff h_step_hyp_48448,
        ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_1202, one_mul]
    have hc := S.D.matrix_linear_eq_zero_lem_292 _ hr.le
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc h_ne_zero_hyp_604.le
    have em : m / (θ : ℝ) = S.D.lo * artinGaloisDef_1616 p * (S.D.sumDef_244 + S.matrix_linear_eq_lem_3834) := by
      rw [hm, h_eq_hyp_1834, h_cont_hyp_32, div_eq_iff h_ne_zero_hyp_1202]
      ring
    rw [em, h_step_hyp_46588]
    linarith
  have h2 : ((ε / (1 - θ) : ℝ≥0) : ℝ) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 - matrix_linear_mem_lem_2394 ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) ((ε / (1 - θ)) • w.primeDef_126 p (S.xs S.D.c₀)) S.artinGaloisDef_196 := by
    rw [matrix_linear_eq_lem_6442, ArtinGaloisNs902.matrix_linear_eq_lem_13182, h_norm_le_hyp_134, ← h_step_hyp_42188, hbc]
    have hr : ((b / ArtinGaloisNs902.artinGaloisDef_94 p : ℝ≥0) : ℝ) = g.β / artinGaloisDef_1616 p := by
      rw [NNReal.coe_div, ArtinGaloisNs902.artin_galois_le_lem_1528, hbc]
    have h_le_hyp_15302 : ((b / ArtinGaloisNs902.artinGaloisDef_94 p : ℝ≥0) : ℝ) ≤ S.D.MatrixLinearNs2022.MatrixLinearNs298 := by
      rw [hr, S.val_fld_2194]
      exact div_le_self g.val_fld_5168.le h_step_hyp_9322
    have hc := S.D.artin_galois_prop_of_log_lem_12 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ h_step_hyp_53970 hpr (S.xs S.D.c₀) hx _ h_le_hyp_15302
    rw [hr] at hc
    have hc' := mul_le_mul_of_nonneg_left hc h_ne_zero_hyp_604.le
    have key : artinGaloisDef_1616 p * (g.β / artinGaloisDef_1616 p * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 - g.β / artinGaloisDef_1616 p * (norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) =
        g.β * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 - g.β * (norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
      field_simp
    rw [h_step_hyp_46588]
    linarith
  have h3 : tensorLiouvilleDef_126 (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) (w.primeDef_126 p (S.xs S.D.c₀)) ≤ m := by
    rw [convex_measure_eq_lem_1146, convex_measure_eq_lem_500, hm]
    exact mul_le_mul_of_nonneg_left S.artin_galois_le_lem_3700 (NNReal.coe_nonneg core_arithmetic_eq_lem_25240)
  have h4 : dist (S.artinGaloisDef_196.convex_measure_eq_lem_120 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P))) (w.primeDef_126 p (S.xs S.D.c₀)) ≤ S.D.artinGaloisDef_346 := by
    have e : S.artinGaloisDef_196.convex_measure_eq_lem_120 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) = S.D.polynomialRingsDef_44.convex_measure_eq_lem_120 ((primePrimeDef_4 p.1.P).up (artinGaloisDef_1386 p - 1) ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P))) := CoreArithmeticNs824.convex_measure_eq_lem_120 _ _ _
    rw [e, h_norm_le_hyp_134, ← h_step_hyp_42188]
    exact S.D.artin_galois_prop_of_log_lem_6 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh S.D.c₀ rfl V₀ h_step_hyp_53970 hpr _ hx
  have G : (ε : ℝ) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 - matrix_linear_mem_lem_2394 - norm_integral_eq_of_measurable_lem (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) * S.D.artinGaloisDef_346 ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X ⊞₂ ε • w.primeDef_126 p (S.xs S.D.c₀)) S.artinGaloisDef_196 - ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) S.artinGaloisDef_196 :=
    wittSubspaceDef_534 (p.1.P : ℕ) ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) θ ε h_ne_zero_hyp_2022 h_lt_hyp_768 hε0 h1 h2 h3 h4
  have h_eq_hyp_3362 : FilteredRingGrading.ConvexMeasureShiftNs (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) (core_arithmetic_eq_lem_25240 • w.primeDef_126 p (S.IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W)) := by
    rw [← hbx]
    exact ArtinGaloisNs902.convex_measure_eq_zero_lem_706 S.val_fld_4514 core_arithmetic_eq_lem_25240
  have hk : FilteredRingGrading.WittSubspacePointsNs4 (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) (core_arithmetic_eq_lem_25240 • w.primeDef_126 p (S.IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W)) (w.primeDef_126 p (S.xs S.D.c₀)) := by
    rw [← hbx]
    exact ArtinGaloisNs902.convex_measure_eq_lem_3316 S.prop_fld_936 core_arithmetic_eq_lem_25240
  have h_eq_hyp_1620 : (ε : ℝ) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 - (matrix_linear_mem_lem_2394 + norm_integral_eq_of_measurable_lem (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) * S.D.artinGaloisDef_346) ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X ⊞₂ ε • w.primeDef_126 p (S.xs S.D.c₀)) S.artinGaloisDef_196 - ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) S.artinGaloisDef_196 := by
    linarith [G]
  have coreArithmeticDef_782 : norm_integral_eq_of_measurable_lem S.artinGaloisDef_196 = norm_integral_eq_of_measurable_lem S.D.polynomialRingsDef_44 := CoreArithmeticNs824.witt_subspace_eq_of_matrix_zmod_lem _ _
  have hζ : norm_integral_eq_of_measurable_lem S.artinGaloisDef_196 ^ 2 ≤ norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) ^ 2 + (norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ) := by
    rw [coreArithmeticDef_782]
    exact S.D.artin_galois_le_of_log_lem_2 (S.D.ul S.D.c₀) (S.D.off S.D.c₀) hh V₀ h_step_hyp_53970 hpr _ hx
  have htT : (core_arithmetic_eq_lem_25240 : ℝ) ≤ g.β * sc.T ^ 2 := by
    refine h_step_hyp_27948.trans (mul_le_mul_of_nonneg_left ?_ g.val_fld_5168.le)
    rw [h_step_hyp_26376, ← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have h_step_hyp_9710 : -S.E.o ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) S.E.polynomialRingsDef_44 - S.E.polynomialRingsDef_44.matrix_linear_le_lem_12 := by
    have := S.E.artin_galois_le_lem_2020 core_arithmetic_eq_lem_25240 (by rw [← NNReal.coe_le_coe, NNReal.coe_one]; exact h_le_hyp_10488) hθ htT
    rwa [h_mem_hyp_3392] at this
  have h_step_hyp_26934 := S.E.artin_galois_le_lem_3070 S.artin_galois_le_lem_130 S.u' S.val_fld_6248
  have hβ' : -((core_arithmetic_eq_lem_25240 : ℝ) * S.matrix_linear_eq_lem_3834) ≤ tensorLiouvilleDef_126 (w.primeDef_126 p S.u') (core_arithmetic_eq_lem_25240 • w.primeDef_126 p (S.IsFinrankSubmoduleExistsPred4.mvpoly_poly_eq_lem_14 w.W)) := by
    rw [convex_measure_eq_lem_5064]
    have := mul_le_mul_of_nonneg_left S.prop_fld_144 (NNReal.coe_nonneg core_arithmetic_eq_lem_25240)
    linarith
  have MatrixLinearNs2734 : (ε : ℝ) * tensorLiouvilleDef_126 S.artinGaloisDef_196 S.E.polynomialRingsDef_44 ≤ (ε : ℝ) * tensorLiouvilleDef_126 (w.primeDef_126 p S.u') (w.primeDef_126 p (S.xs S.D.c₀)) + (core_arithmetic_eq_lem_25240 : ℝ) * S.matrix_linear_eq_lem_3834 - -S.E.o +
      (S.E.artinGaloisDef_346 + √(2 * S.E.witt_subspace_eq_lem_2268 (6 * S.E.artinGaloisDef_346 * √sc.T) / S.E.cur.k) / S.E.MatrixLinearNs2022.MatrixLinearNs298) *
        (norm_integral_eq_of_measurable_lem (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) + (ε : ℝ) * norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀))) +
      norm_integral_eq_of_measurable_lem S.E.polynomialRingsDef_44 * √((ε : ℝ) ^ 2 *
        ((norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ)) + 2 * (ε : ℝ) * (matrix_linear_mem_lem_2394 + norm_integral_eq_of_measurable_lem (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) * S.D.artinGaloisDef_346)) :=
    swap (p.1.P : ℕ) ((0 : PrimeZmodPrimeStruct p.1.P) : OnePoint (PrimeZmodPrimeStruct p.1.P)) OnePoint.infty ε h_eq_hyp_3362 hk h_eq_hyp_1620 hζ S.E.convex_measure_eq_lem_2858 h_step_hyp_9710 h_step_hyp_26934 hβ'
  have h_step_hyp_21172 := convex_measure_eq_zero_lem_728 (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X)
  have hz : norm_integral_eq_of_measurable_lem (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) ≤ g.β * S.val_fld_3224 ^ 4 := by
    rw [convex_measure_eq_lem_6884]
    calc (core_arithmetic_eq_lem_25240 : ℝ) * norm_integral_eq_of_measurable_lem (S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) ≤ (g.β * S.val_fld_3224 ^ 3) * S.val_fld_3224 :=
          mul_le_mul h_step_hyp_27948 h_le_hyp_9538 hF0 (mul_nonneg g.val_fld_5168.le (pow_nonneg h_le_hyp_594 3))
      _ = g.β * S.val_fld_3224 ^ 4 := by ring
  have h_step_hyp_2520 := convex_measure_eq_zero_lem_728 S.E.polynomialRingsDef_44
  have h_step_hyp_56158 : norm_integral_eq_of_measurable_lem S.E.polynomialRingsDef_44 ≤ 2 * S.val_fld_3224 ^ 3 := by
    have h1 := S.E.artin_galois_le_lem_62 S.u' S.val_fld_6248
    have h2 := CoreArithmeticNs3558.core_arithmetic_le_lem_1366 h_coeff_sum_eq_hyp h_step_hyp_26376 (convex_measure_eq_zero_lem_728 (w.primeDef_126 p S.u')) S.artin_galois_le_lem_2656
    have h3 : S.val_fld_3224 ^ (-200 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by linarith) (by norm_num)
    have h4 : (1 : ℝ) ≤ S.val_fld_3224 ^ 6 := one_le_pow₀ (by linarith)
    refine ArtinGaloisNs902.combinatorics_graph_le_lem_3158 h_step_hyp_2520 (by have := pow_nonneg h_le_hyp_594 3; linarith) ?_
    have e : (2 * S.val_fld_3224 ^ 3) ^ 2 = 4 * S.val_fld_3224 ^ 6 := by ring
    rw [e]
    linarith [S.artin_galois_le_lem_2656]
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < S.E.cur.k := by
    rw [S.E.cur.hk]
    exact_mod_cast Nat.ceil_pos.mpr (pow_pos (by linarith) 60)
  have ho₂ : S.E.artinGaloisDef_346 + √(2 * S.E.witt_subspace_eq_lem_2268 (6 * S.E.artinGaloisDef_346 * √sc.T) / S.E.cur.k) / S.E.MatrixLinearNs2022.MatrixLinearNs298 ≤
      9 * sc.T ^ (-3 : ℤ) :=
    CoreArithmeticNs2240.core_arithmetic_le_lem_2738 hT hβ S.E.MatrixLinearNs2022.prop_fld_398 core_arithmetic_exists_lem_758
  have h_le_hyp_15152 : 0 ≤ S.E.artinGaloisDef_346 + √(2 * S.E.witt_subspace_eq_lem_2268 (6 * S.E.artinGaloisDef_346 * √sc.T) / S.E.cur.k) / S.E.MatrixLinearNs2022.MatrixLinearNs298 :=
    add_nonneg (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))
      (div_nonneg (Real.sqrt_nonneg _) (g.val_fld_5168.le.trans S.E.MatrixLinearNs2022.prop_fld_398))
  have hE := CoreArithmeticNs2240.core_arithmetic_prop_lem_2338 (polynomialRingsDef_896 := S.val_fld_3224) (T := sc.T) (β := g.β) (ε := (ε : ℝ)) (t := (core_arithmetic_eq_lem_25240 : ℝ))
    (nz := norm_integral_eq_of_measurable_lem (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X)) (artinGaloisDef_908 := norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀))) (h_norm_hyp_24 := norm_integral_eq_of_measurable_lem S.E.polynomialRingsDef_44)
    (o₂ := S.E.artinGaloisDef_346 + √(2 * S.E.witt_subspace_eq_lem_2268 (6 * S.E.artinGaloisDef_346 * √sc.T) / S.E.cur.k) / S.E.MatrixLinearNs2022.MatrixLinearNs298) (matrix_linear_eq_lem_3834 := S.matrix_linear_eq_lem_3834)
    (h_step_hyp_37518 := S.D.lo * artinGaloisDef_1616 p) (Q := artinGaloisDef_1616 p) (h_step_hyp_14802 := S.E.o) (o₁ := (norm_integral_eq_of_measurable_lem (w.primeDef_126 p (S.xs S.D.c₀)) + 1) * sc.T ^ (-8 : ℤ))
    (g := matrix_linear_mem_lem_2394 + norm_integral_eq_of_measurable_lem (core_arithmetic_eq_lem_25240 • S.D.CoreArithmeticNs2796 S.D.MatrixLinearNs2022.X) * S.D.artinGaloisDef_346) h_coeff_sum_eq_hyp h_step_hyp_26376 hβ h_step_hyp_58622 (NNReal.coe_nonneg core_arithmetic_eq_lem_25240) h_step_hyp_27948 h_step_hyp_21172 hz hx0 h_step_hyp_16180 h_step_hyp_2520 h_step_hyp_56158
    h_le_hyp_15152 ho₂ S.prop_fld_1604 S.prop_fld_2132 h_ne_zero_hyp_604.le h_le_hyp_13352 h_le_hyp_4120 h_le_hyp_12914 rfl (mul_nonneg (by linarith) h_eq_hyp_7790) le_rfl
    (add_nonneg (by rw [h_step_hyp_46588]; linarith) (mul_nonneg h_step_hyp_21172 (mul_nonneg (by norm_num) (zpow_nonneg (by linarith) _))))
    (le_of_eq (by subst h_step_hyp_46588; rfl))
  have hfin : (ε : ℝ) * tensorLiouvilleDef_126 S.artinGaloisDef_196 S.E.polynomialRingsDef_44 ≤ (ε : ℝ) * (tensorLiouvilleDef_126 (w.primeDef_126 p S.u') (w.primeDef_126 p (S.xs S.D.c₀)) + S.val_fld_3224 ^ (-31 : ℤ)) := by
    rw [mul_add]
    linarith [MatrixLinearNs2734, hE]
  exact le_of_mul_le_mul_left hfin h_lt_hyp_1128

end ArtinGaloisNs1760

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332
