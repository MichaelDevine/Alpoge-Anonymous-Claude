import Proofs.ConvexMeasure.ConvexMeasureNs864ConvexMeasureEq

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020.CutOutInWeight
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 MatrixLinearNs370.ConvexMeasureNs878
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l η' l' : ℝ} {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j}

class MeasurableTypeclass where
  S : Set ℝ
  measurable_exp_eq_of_cont_lem_2 : MeasurableSet S
variable [K : MeasurableTypeclass]
def IsSuppAbsLePred (η l : ℝ) : ℝ → ℝ≥0 := K.S.indicator (MatrixLinearNs370.IsSuppAbsLePred η l)
theorem integral_eq_lem_66 (η l : ℝ) : ConvexMeasureNs1140 p (IsSuppAbsLePred η l) := (MatrixLinearNs370.integral_eq_lem_66 η l).convex_measure_prop_of_measurable_lem_4 K.measurable_exp_eq_of_cont_lem_2
section h_step_hyp_25340
variable {h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0}
theorem convex_measure_eq_lem_1990 (hb : ConvexMeasureNs684 p η' l' h_step_hyp_14298 h_step_hyp_30060) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l')
    (i : ℕ) {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    IsConvexMeasureEqZeroPred18 η l j (primeCardDef p l') (K.S.indicator h_step_hyp_14298) i μ - matrixLinearDef_20 η' l' =
        IsConvexMeasureEqZeroPred18 η l j (PolynomialRingsNs1156 η' l') (IsSuppAbsLePred η' l') i μ ∧
      IsConvexMeasureEqZeroPred18 η l j (primeCardDef p l') (K.S.indicator h_step_hyp_30060) i μ - matrixLinearDef_20 η' l' =
          IsConvexMeasureEqZeroPred18 η l j (PolynomialRingsNs1156 η' l') 0 i μ := by
  obtain ⟨v₁, v₂⟩ := hb.val μ hμ
  have plus : K.S.indicator h_step_hyp_14298 μ - matrixLinearDef_20 η' l' = IsSuppAbsLePred η' l' μ := by
    by_cases hS : μ ∈ K.S <;> simp [IsSuppAbsLePred, hS, v₂]
  have minus : K.S.indicator h_step_hyp_30060 μ - matrixLinearDef_20 η' l' = 0 := by
    by_cases hS : μ ∈ K.S <;> simp [hS, tsub_eq_zero_of_le v₁]
  rw [prime_eq_lem_186 h']
  by_cases hw : μ ∈ coreArithmeticDef_804 η l
  · rcases lt_trichotomy i j with lt | rfl | gt
    · simp [IsConvexMeasureEqZeroPred18, convexMeasureDef_566, ite_apply, hw, lt, lt.ne]
    · simp [IsConvexMeasureEqZeroPred18, convexMeasureDef_566, ite_apply, hw, plus, minus]
    · simp [IsConvexMeasureEqZeroPred18, convexMeasureDef_566, ite_apply, hw, gt.ne', gt.not_gt]
  · by_cases i₀ : i = 0 <;> simp [IsConvexMeasureEqZeroPred18, convexMeasureDef_566, ite_apply, hw, i₀, plus, minus]
theorem convex_measure_eq_lem_150 (hb : ConvexMeasureNs684 p η' l' h_step_hyp_14298 h_step_hyp_30060) (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') {μ : ℝ}
    (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (K.S.indicator h_step_hyp_14298 μ * IsSuppAbsLePred η' l' μ : ℝ) =
        IsSuppAbsLePred η' l' μ * IsSuppAbsLePred η' l' μ + matrixLinearDef_20 η' l' * IsSuppAbsLePred η' l' μ := by
  by_cases hS : μ ∈ K.S
  · simpa [IsSuppAbsLePred, hS] using hb.convex_measure_eq_lem_150 h' (Set.subset_univ _) hμ
  · simp [IsSuppAbsLePred, hS]
end h_step_hyp_25340

def convexMeasureDef_500 (O : ConvexMeasureNs1798 D η l G) (η' l' : ℝ) (a b : IsSubmoduleIffPred42 p j) : O.T.N.F :=
  PolynomialRingsNs1156 η' l' • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (IsSuppAbsLePred η' l') (zmodZmodDef_66 a)
def IsConvexMeasureLePred150 (D : ConvexMeasureNs90 W) (η l : ℝ) (j : ℕ) (η' l' : ℝ) : W.M.F :=
  matrix_linear_le_lem_12 D η l j (PolynomialRingsNs1156 η' l') (IsSuppAbsLePred η' l') (zmodDef_278 p j 0) ⊞₂ matrix_linear_le_lem_12 D η l j (PolynomialRingsNs1156 η' l') 0 (zmodDef_278 p j 1)

variable [W.IsDense] (O : ConvexMeasureNs1798 D η l G) (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem integral_eq_lem_208 : norm_integral_eq_of_measurable_lem (convexMeasureDef_500 O η' l' (convexMeasureDef_40 0) (convexMeasureDef_40 1)) ^ 2 =
    PolynomialRingsNs1156 η' l' ^ 2 * (2 * (j * absDef_16 η)) + ∫ μ, (IsSuppAbsLePred η' l' μ * IsSuppAbsLePred η' l' μ : ℝ) ∂zmodDef_38 p := by
  rw [convexMeasureDef_500, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, mul_pow, integral_eq_lem_196 O h hG, ← convex_measure_eq_zero_lem_266 (O.Z.F _ _),
    O.Z.lin_indep_integral_zmod_eq_zero_lem_2 (integral_eq_lem_66 η' l') (integral_eq_lem_66 η' l') (matrix_linear_ne_zero_lem_162 0), O.schemes_curves_eq_lem_2 h hG, convex_measure_eq_lem_1146,
    ((zmod_eq_lem_130 O h hG (matrix_linear_ne_zero_lem_162 0) (matrix_linear_ne_zero_lem_162 1)).convex_measure_ne_zero_lem_166 (integral_eq_lem_66 η' l')).1 _ (matrix_linear_ne_zero_lem_162 0)]
  ring
omit hG in
theorem integral_eq_lem_406 : norm_integral_eq_of_measurable_lem (IsConvexMeasureLePred150 D η l j η' l') ^ 2 =
    PolynomialRingsNs1156 η' l' ^ 2 * (2 * (j * absDef_16 η)) + ∫ μ, (IsSuppAbsLePred η' l' μ * IsSuppAbsLePred η' l' μ : ℝ) ∂zmodDef_38 p := by
  have zero : ConvexMeasureNs1140 p 0 := ConvexMeasureNs1140.const 0
  rw [← convex_measure_eq_zero_lem_266, IsConvexMeasureLePred150, matrix_linear_le_lem_12, matrix_linear_le_lem_12, (convex_measure_eq_lem_4204 D (convex_measure_eq_lem_7244 (integral_eq_lem_66 η' l')) (convex_measure_eq_lem_7244 zero)
    (convex_measure_eq_lem_7244 (integral_eq_lem_66 η' l')) (convex_measure_eq_lem_7244 zero) (prime_disjoint_ne_lem_2 zero_ne_one).deriv_norm_eventually_lem).2,
        ← matrix_linear_le_lem_12, ← matrix_linear_le_lem_12,
    integral_eq_of_zmod_lem_4 h (integral_eq_lem_66 η' l') (integral_eq_lem_66 η' l') (convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem,
        integral_eq_of_zmod_lem_4 h zero zero (convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem]
  simp
  ring

variable {O} (h' : MatrixLinearNs370.ConvexMeasureNs1122 p η' l') {h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0} {u : W.M.F}
include h'
theorem convex_measure_prop_lem_1578 (hu : MatrixLinearNs606 G 1 (sumDef_346 {0, 1} (primeCardDef p l')) u) (i : ℕ) :
    MatrixLinearNs606 G 1 (sumDef_346 {0, 1} (PolynomialRingsNs1156 η' l')) (convexMeasureDef_874 j (matrixLinearDef_20 η' l') u i) := by
  refine matrix_linear_mem_lem_2004 h hG (convex_measure_eq_lem_4364 i) ?_
  have e : sumDef_346 {0, 1} (PolynomialRingsNs1156 η' l') = sumDef_346 {0, 1} (primeCardDef p l') +
      (matrixLinearDef_20 η' l' : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [matrix_linear_eq_lem_12558 zero_ne_one, matrix_linear_eq_lem_12558 zero_ne_one, prime_eq_lem_186 h', smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (matrix_linear_mem_lem_2004 h hG (convex_measure_eq_lem_4364 i).symm hu).box h hG ((convex_measure_prop_lem_832 h hG i).smul h hG (matrixLinearDef_20 η' l'))

theorem sum_le_lem_4 (hb : ConvexMeasureNs684 p η' l' h_step_hyp_14298 h_step_hyp_30060)
    (hu : CoreArithmeticNs2430 O (primeCardDef p l') (K.S.indicator h_step_hyp_14298) (K.S.indicator h_step_hyp_30060) u) (i : ℕ) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_500 O η' l' (convexMeasureDef_40 0) (convexMeasureDef_40 1)) ^ 2 ≤
            tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (convexMeasureDef_874 j (matrixLinearDef_20 η' l') u i)) (convexMeasureDef_500 O η' l' (convexMeasureDef_40 0) (convexMeasureDef_40 1)) := by
  have hψ := integral_eq_lem_66 (p := p) η' l'
  have g₀ := prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := convex_measure_iff_lem_102.1 g₀.deriv_norm_eventually_lem
  have abs_le_lem_984 := zmod_eq_lem_130 O h hG (matrix_linear_ne_zero_lem_162 0) (matrix_linear_ne_zero_lem_162 1)
  set V := O.G' (convexMeasureDef_40 0) ⊞₂ O.G' (convexMeasureDef_40 1) with hV
  set ψ := O.Z.F (IsSuppAbsLePred η' l') (zmodZmodDef_66 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j)) with h_step_hyp_51394
  set n := convexMeasureDef_128 W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * absDef_16 η)) ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 n) V := by
    rw [hV, convex_measure_eq_lem_784 O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (convex_measure_le_lem_2178 O _ _)
    have f₀ := (convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem u₀
    have f₁ := (convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem u₁
    have par : _ + _ = _ := convex_measure_eq_zero_lem_62 (W := W)
        (convex_measure_eq_lem_4428 (matrix_linear_eq_lem_11112 i) (convex_measure_prop_lem_528 (convex_measure_ne_lem_26 h hG).eqv (convex_measure_ne_lem_26 h hG).eqv g₀.deriv_norm_eventually_lem))
    rw [matrix_linear_eq_lem_5982, (matrix_linear_eq_lem_11112 i).top, convex_measure_eq_lem_500,
        convex_measure_eq_lem_2624 g₀.deriv_norm_eventually_lem (f₀.mono (convex_measure_eq_lem_7102 _ _)) (f₁.mono (inj_eq_lem_156 _ _)),
      (convex_measure_eq_zero_lem_1022 ind).1, convex_measure_eq_lem_3396 ind (convex_measure_eq_lem_3042 u₀.1) (convex_measure_eq_lem_6708 u₀.1) (convex_measure_eq_lem_6708 u₁.1) f₁, convex_measure_eq_lem_5090,
      convex_measure_eq_lem_3396 ind.symm (convex_measure_eq_lem_3042 u₁.1) (convex_measure_eq_lem_6708 u₁.1) (convex_measure_eq_lem_6708 u₀.1) f₀,
          (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [convex_measure_eq_lem_500]
    linarith
  have n₂ : -∫ μ, (IsSuppAbsLePred η' l' μ : ℝ) ∂zmodDef_38 p ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 n) ψ := by
    have m₀ := (O.mass_2 h hG hψ (matrixLinearDef_408 p j i) 0 0).2
    have m₁ := (O.mass_2 h hG hψ (matrixLinearDef_408 p j i) 1 0).2
    rw [(matrix_linear_ne_lem_46 i).2.2 0 (by omega) (by omega), O.schemes_curves_eq_lem_2 h hG] at m₀ m₁
    rw [hn, ← matrix_linear_eq_lem_5982, matrix_linear_eq_lem_11472 _ zero_ne_one, ConvexMeasureNs1798.matrixLinearDef_1292,
      (matrix_linear_eq_lem_7658 h hG O.T (matrix_linear_mem_lem_1918 (convex_measure_eq_lem_362 h hG _ 0)) (matrix_linear_mem_lem_1918 (convex_measure_eq_lem_362 h hG _ 1))).2.1,
          convex_measure_eq_lem_500]
    refine le_trans (le_of_eq ?_) (convex_measure_le_lem_3684 _ _ _)
    rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 ψ, m₀, m₁]
    simp
  have c₁ : primeCardDef p l' * (2 * (j * absDef_16 η)) ≤ tensorLiouvilleDef_126 V (O.matrixLinearDef_1292 u) := by
    rw [hu.matrixLinearDef_1292]
    refine le_trans ?_ ((add_le_add le_rfl (convex_measure_le_lem_3684 _ _ _)).trans (convex_measure_le_lem_3684 _ _ _))
    rw [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, integral_eq_lem_196 O h hG, (abs_le_lem_984.convex_measure_ne_zero_lem_166 (hb.hp.convex_measure_prop_of_measurable_lem_4 K.measurable_exp_eq_of_cont_lem_2)).1 _ (by simp),
      (abs_le_lem_984.convex_measure_ne_zero_lem_166 (hb.hm.convex_measure_prop_of_measurable_lem_4 K.measurable_exp_eq_of_cont_lem_2)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (IsSuppAbsLePred η' l' μ * IsSuppAbsLePred η' l' μ : ℝ) ∂zmodDef_38 p + matrixLinearDef_20 η' l' * ∫ μ,
      (IsSuppAbsLePred η' l' μ : ℝ) ∂zmodDef_38 p ≤
      tensorLiouvilleDef_126 ψ (O.matrixLinearDef_1292 u) := by
    rw [hu.matrixLinearDef_1292]
    refine le_trans ?_ ((add_le_add le_rfl (convex_measure_le_lem_3684 _ _ _)).trans (convex_measure_le_lem_3684 _ _ _))
    have hd : (Finsupp.single 0 1 : ArtinGaloisStruct14 p) ≠ 0 := by simp
    have hθ : ConvexMeasureNs1140 p fun _ => matrixLinearDef_20 η' l' := ConvexMeasureNs1140.const _
    have add := convex_measure_le_lem_3684 (O.Z.F (IsSuppAbsLePred η' l') (Finsupp.single 0 1))
        (O.Z.F (IsSuppAbsLePred η' l') (Finsupp.single 0 1))
      (O.Z.F (fun _ => matrixLinearDef_20 η' l') (Finsupp.single 0 1))
    rw [← O.Z.convex_measure_eq_lem_6122 hψ hθ hd, O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hψ hψ hd, O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hψ hθ hd, O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500, h_step_hyp_51394, (abs_le_lem_984.convex_measure_ne_zero_lem_166 hψ).1 _ (matrix_linear_ne_zero_lem_162 0), zmod_eq_lem_800,
      O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hψ (hb.hp.convex_measure_prop_of_measurable_lem_4 K.measurable_exp_eq_of_cont_lem_2) hd,
          O.Z.integral_ne_zero_of_lin_indep_zmod_lem hψ (hb.hm.convex_measure_prop_of_measurable_lem_4 K.measurable_exp_eq_of_cont_lem_2) (lin_indep_zmod_prop_lem_8 zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.schemes_curves_eq_lem_2 h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.convex_measure_eq_zero_lem_168] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [convex_measure_eq_lem_150 hb h' hμ]
  rw [convexMeasureDef_874, ConvexMeasureNs1798.matrixLinearDef_1292, (matrix_linear_eq_lem_7658 h hG O.T (matrix_linear_mem_lem_1918 (matrix_linear_mem_lem_2004 h hG (convex_measure_eq_lem_4364 i).symm hu.integral_eq_lem_192))
    (matrix_linear_mem_lem_1918 ((convex_measure_prop_lem_832 h hG i).smul h hG (matrixLinearDef_20 η' l')))).2.1, O.T.convex_measure_mem_lem_444, integral_eq_lem_208 O h hG,
        convex_measure_eq_lem_500]
  refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
  have b₁ := convex_measure_le_lem_3684 (O.matrixLinearDef_1292 u) (PolynomialRingsNs1156 η' l' • V) ψ
  have b₂ := convex_measure_le_lem_3684 (O.matrixLinearDef_1292 n) (PolynomialRingsNs1156 η' l' • V) ψ
  rw [convex_measure_eq_lem_5064] at b₁ b₂
  rw [convex_measure_eq_lem_5064, convexMeasureDef_500, ← hV, ← h_step_hyp_51394, convex_measure_eq_lem_500 _ (O.matrixLinearDef_1292 u), convex_measure_eq_lem_500 _ (O.matrixLinearDef_1292 n)]
  rw [convex_measure_eq_lem_500] at c₁ c₂
  rw [prime_eq_lem_186 h', NNReal.coe_add] at c₁
  have r := (PolynomialRingsNs1156 η' l').coe_nonneg
  have t := (matrixLinearDef_20 η' l').coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t,
      mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure MatrixLinearNs2860 (O : ConvexMeasureNs1798 D η l G) (η' l' : ℝ) (u Φ : W.M.F) : Prop where
  matrix_linear_eq_lem_2250 : Φ ∈ MatrixLinearFramesNs G 1 {0, 1} (PolynomialRingsNs1156 η' l')
  matrixLinearDef_1292 : O.matrixLinearDef_1292 Φ = convexMeasureDef_500 O η' l' (convexMeasureDef_40 0) (convexMeasureDef_40 1)
  on : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1) Φ
  sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs (convexMeasureDef_122 W j) Φ (IsConvexMeasureLePred150 D η l j η' l')
  cut : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) Φ → core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η' l') u = Φ

theorem tendsto_eq_lem_416 (hb : ConvexMeasureNs684 p η' l' h_step_hyp_14298 h_step_hyp_30060)
    (hu : CoreArithmeticNs2430 O (primeCardDef p l') (K.S.indicator h_step_hyp_14298) (K.S.indicator h_step_hyp_30060) u) : ∃ Φ, MatrixLinearNs2860 O η' l' u Φ := by
  have hp : 3 ≤ p := by linarith [h.val_fld_5902]
  have convex_measure_ne_zero_lem_166 := fun {a} (ha : ConvexMeasureNs1140 p a) =>
      convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := primeCardDef p l') ha
  obtain ⟨C, up⟩ := IsAbsPropPred D hp (convex_measure_ne_zero_lem_166 (hb.hp.convex_measure_prop_of_measurable_lem_4 K.measurable_exp_eq_of_cont_lem_2)) (convex_measure_ne_zero_lem_166 (hb.hm.convex_measure_prop_of_measurable_lem_4 K.measurable_exp_eq_of_cont_lem_2))
      (matrixLinearDef_20 η' l') hu.fix hu.sum_ne_zero_of_abs_lem
    (ξ := IsConvexMeasureLePred150 D η l j η' l') (by
      rw [IsConvexMeasureLePred150, matrix_linear_le_lem_12, matrix_linear_le_lem_12]
      congr 1
      · exact convex_measure_eq_lem_604 D (convex_measure_eq_lem_7244 (integral_eq_lem_66 η' l'))
          (fun i => (convex_measure_ne_zero_lem_166 (hb.hp.convex_measure_prop_of_measurable_lem_4 K.measurable_exp_eq_of_cont_lem_2) i).core_arithmetic_prop_lem_12 measurable_const)
          (fun i _ μ hμ => (convex_measure_eq_lem_1990 hb h' i hμ).1.symm) (convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem
      · exact convex_measure_eq_lem_604 D (convex_measure_eq_lem_7244 (ConvexMeasureNs1140.const 0))
          (fun i => (convex_measure_ne_zero_lem_166 (hb.hm.convex_measure_prop_of_measurable_lem_4 K.measurable_exp_eq_of_cont_lem_2) i).core_arithmetic_prop_lem_12 measurable_const)
          (fun i _ μ hμ => (convex_measure_eq_lem_1990 hb h' i hμ).2.symm) (convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem)
  set val_fld_48 := convexMeasureDef_500 O η' l' (convexMeasureDef_40 0) (convexMeasureDef_40 1)
  set β : ℕ → ℕ → W.M.F := fun m N => IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j (matrixLinearDef_20 η' l') u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have integral_eq_lem_192 : ∀ m N, MatrixLinearNs606 G 1 (sumDef_346 {0, 1} (PolynomialRingsNs1156 η' l')) (β m N) := fun m N =>
    MatrixLinearNs606.convex_measure_le_lem_2116 h hG (fun i => convex_measure_prop_lem_1578 h hG h' hu.integral_eq_lem_192 (m + i)) N
  have low : ∀ m N, norm_integral_eq_of_measurable_lem val_fld_48 ^ 2 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (β m N)) val_fld_48 := fun m N => by
    rw [hβ, ConvexMeasureNs1798.matrixLinearDef_1292, matrix_linear_eq_lem_6708 h hG O.T fun i => matrix_linear_mem_lem_1918 (convex_measure_prop_lem_1578 h hG h' hu.integral_eq_lem_192 (m + i))]
    exact tendsto_card_le_lem (fun i => sum_le_lem_4 h hG h' hb hu (m + i)) N
  have norm_le_lem_740 : ∀ m N, dist (O.matrixLinearDef_1292 (β m N)) val_fld_48 ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [integral_eq_lem_406 h, ← integral_eq_lem_208 O h hG] at this
    rw [abs_le_lem_16, convex_measure_eq_lem_6682]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have h_tendsto_hyp : ∀ m, Tendsto (fun N => O.matrixLinearDef_1292 (β m N)) atTop (𝓝 val_fld_48) :=
      fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg)
        (fun N => Real.le_sqrt_of_sq_le (by nlinarith [norm_le_lem_740 m N])) ε)
  have iso : ∀ {x y}, x ∈ IsAbsExistsPred384 G 1 → y ∈ IsAbsExistsPred384 G 1 → dist (O.matrixLinearDef_1292 x) (O.matrixLinearDef_1292 y) = dist x y :=
      fun hx hy =>
    (matrix_linear_eq_lem_7658 h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (h_tendsto_hyp 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (matrix_linear_mem_lem_1918 (integral_eq_lem_192 0 _)) (matrix_linear_mem_lem_1918 (integral_eq_lem_192 0 _))] using this
  have matrix_linear_eq_lem_2250 : Φ ∈ MatrixLinearFramesNs G 1 {0, 1} (PolynomialRingsNs1156 η' l') :=
      mem_closure_of_tendsto lim (Eventually.of_forall (integral_eq_lem_192 0))
  have matrixLinearDef_1292 : O.matrixLinearDef_1292 Φ = val_fld_48 := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (h_tendsto_hyp 0)
    simpa only [iso (matrix_linear_mem_lem_1918 (integral_eq_lem_192 0 _)) (MatrixLinearFramesNs.convex_measure_mem_lem_182 matrix_linear_eq_lem_2250)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← matrixLinearDef_1292, iso (matrix_linear_mem_lem_1918 (integral_eq_lem_192 m _)) (MatrixLinearFramesNs.convex_measure_mem_lem_182 matrix_linear_eq_lem_2250)] using
        tendsto_iff_dist_tendsto_zero.1 (h_tendsto_hyp m))
  have on : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := matrix_linear_eventually_of_zmod_lem (p := p) (j := j) I
    refine (closed_abs_mem_lem_4 {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (convex_measure_le_of_sum_lem_12 _ N).2.2.2 _ ((closed_abs_mem_lem_4 {γ}).1.convex_measure_eq_of_closed_lem (closed_abs_mem_lem_4 {γ}).2) fun i _ _ e => ?_
    exact e ▸ convex_measure_prop_lem_536 hu.fix _ (m + i) γ I hγ
        (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, matrix_linear_eq_lem_2250, matrixLinearDef_1292, on, le_antisymm ?_ (convex_measure_le_lem_3508 _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [norm_le_lem_740 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η' l') u = absDef_484 (coreArithmeticDef_2466 p j 0 1) (convexMeasureDef_874 j (matrixLinearDef_20 η' l') u i) :=
        fun i => by
      rw [abs_le_lem_1736 (matrix_linear_eq_lem_11112 i) hu.fix, matrix_linear_eq_lem_5982, convexMeasureDef_874]
    have cone := closed_abs_eq_lem_2 (X := W.M.F) (coreArithmeticDef_2466 p j 0 1)
    have h₁ : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η' l') u) ^ 2 ≤ tensorLiouvilleDef_126 Φ (core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η' l') u) :=
      convex_measure_le_of_tendsto_lem_38 lim fun N => tendsto_card_le_lem (fun i => by
          rw [pr (0 + i)]; exact (convex_measure_le_of_closed_lem cone.1 cone.2 _).2.1.ge) N
    have h₂ := (convex_measure_le_of_closed_lem cone.1 cone.2 (convexMeasureDef_874 j (matrixLinearDef_20 η' l') u 0)).2.2.2.2 Φ fix
    have h₃ := sum_le_lem_4 h hG h' hb hu 0
    rw [← absDef_484, ← pr 0] at h₂
    rw [show convexMeasureDef_500 O η' l' (convexMeasureDef_40 0) (convexMeasureDef_40 1) = O.matrixLinearDef_1292 Φ from matrixLinearDef_1292.symm, convex_measure_eq_lem_6682,
      (matrix_linear_eq_lem_7658 h hG O.T (matrix_linear_mem_lem_1918 (convex_measure_prop_lem_1578 h hG h' hu.integral_eq_lem_192 0)) (MatrixLinearFramesNs.convex_measure_mem_lem_182 matrix_linear_eq_lem_2250)).2.2] at h₃
    have h₄ := abs_le_lem_16 Φ (core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η' l') u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
        (le_antisymm (by linarith) (sq_nonneg _)))).symm

end Arithmetic2.E.CoreArithmeticNs4020.CutOutInWeight

end

end

section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020.CutOutInWeight
open PlacedTensorLiouville CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs370 MatrixLinearNs370.ConvexMeasureNs878
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l η' l' : ℝ} {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j}
variable [K : MeasurableTypeclass]

variable [W.IsDense] {O : ConvexMeasureNs1798 D η l G} (h : MatrixLinearNs370.ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
  {u Φ : W.M.F}
omit h hG in
theorem MatrixLinearNs2860.coreArithmeticDef_824 (hΦ : MatrixLinearNs2860 O η' l' u Φ) : ConvexMeasureConeNs14 Φ := by
  obtain ⟨Ξ, h_step_hyp_16826, R⟩ := convex_measure_exists_lem_546 W j 2
  have p₁ := convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η' l') (integral_eq_lem_66 (p := p) η' l')
  have p₂ := convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := PolynomialRingsNs1156 η' l') (ConvexMeasureNs1140.const (p := p) 0)
  have g₀ := prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one
  have sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs Ξ Φ (IsConvexMeasureLePred150 D η l j η' l') := (R.two 0 two_pos 1 one_lt_two zero_ne_one _ _ hΦ.on
    (g₀.convex_measure_prop_lem_1182 (convex_measure_prop_lem_528 (convex_measure_eq_lem_2480 p₁).eqv (convex_measure_eq_lem_2480 p₂).eqv g₀.deriv_norm_eventually_lem))).trans hΦ.sum_ne_zero_of_abs_lem
  simpa using sum_ne_zero_of_abs_lem.coreArithmeticDef_824 R.matrix_linear_eq_lem_3368 ((abs_prop_lem_42 R.matrix_linear_eq_lem_3368).box _ (R.convex_measure_prop_lem_670 D p₁ two_pos) _
      (R.convex_measure_prop_lem_670 D p₂ one_lt_two))
    (convex_measure_prop_lem_1776 (convex_measure_eq_lem_2480 p₁) (convex_measure_eq_lem_2480 p₂) g₀.deriv_norm_eventually_lem) R.inv 0

include h hG
theorem MatrixLinearNs2860.move (hΦ : MatrixLinearNs2860 O η' l' u Φ) (g : MatrixLinearNs806 p j) : rho _ convexMeasureDef_470 g • Φ ∈ MatrixLinearFramesNs G g {0, 1} (PolynomialRingsNs1156 η' l') ∧
    O.matrixLinearDef_1292 (rho _ convexMeasureDef_470 g • Φ) = convexMeasureDef_500 O η' l' (matrix_linear_exists_lem g 0) (matrix_linear_exists_lem g 1) ∧ (matrixLinearDef_534 g 0 1).ArtinGaloisNs2186 (rho _ convexMeasureDef_470 g • Φ) := by
  refine ⟨by simpa using MatrixLinearFramesNs.move h hG hΦ.matrix_linear_eq_lem_2250 g, ?_, by simpa [WittSubspaceNs122.ArtinGaloisNs2186, matrixLinearDef_534] using hΦ.on⟩
  rw [ConvexMeasureNs1798.matrixLinearDef_1292, ← convex_measure_eq_lem_3716, ← O.T.tendsto_eq_lem_162, ← ConvexMeasureNs1798.matrixLinearDef_1292, hΦ.matrixLinearDef_1292, convexMeasureDef_500, convexMeasureDef_500,
      ← matrix_linear_mem_lem_1320 h hG g (matrix_linear_ne_zero_lem_162 0),
    ← matrix_linear_mem_lem_1320 h hG g (matrix_linear_ne_zero_lem_162 1), ← O.core_arithmetic_eq_lem_21950 h hG (integral_eq_lem_66 η' l') g (matrix_linear_ne_zero_lem_162 0)]
  simp only [ConvexMeasureNs1594.convexMeasureDef_370, ConvexMeasureNs826.convex_measure_eq_lem_1150, ConvexMeasureNs826.convex_measure_eq_zero_lem_1064]

theorem matrix_linear_eq_lem_8574 (i : ℕ) :
    convexMeasureDef_500 O η' l' (convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2)) (convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3)) ⊞₂ convexMeasureDef_500 O η' l' (convexMeasureDef_40 (2 * i + 2))
            (convexMeasureDef_40 (2 * i + 3)) =
      convexMeasureDef_500 O η' l' (convexMeasureDef_40 0) (convexMeasureDef_40 1) ⊞₂ convexMeasureDef_500 O η' l' (convexMeasureDef_40 (2 * i + 2)) (convexMeasureDef_40 (2 * i + 3)) := by
  have hψ := integral_eq_lem_66 (p := p) η' l'
  obtain ⟨b₀, b₁, b₂⟩ := matrix_linear_ne_zero_lem_718 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have abs_le_lem_984 : ∀ {a b : IsSubmoduleIffPred42 p j}, zmodZmodDef_66 a ≠ 0 → zmodZmodDef_66 b ≠ 0 →
      O.Z.ConvexMeasureNs1268 (PolynomialRingsNs1156 η' l' • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.abs_ne_zero_lem_122.cone.smul _ _ (zmod_eq_lem_130 O h hG ha hb)
  have ind := lin_indep_zmod_eq_lem_8 (matrixLinearDef_762 p j i) (a := 0) (b := 2 * i + 2) (by omega)
  have matrix_linear_ne_zero_lem_490 : LinearIndependent (ZMod p) ![zmodZmodDef_66 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j), zmodZmodDef_66 (convexMeasureDef_40 (2 * i + 2) : IsSubmoduleIffPred42 p j)] :=
    lin_indep_zmod_eq_lem_8 1 (by omega)
  have V := matrix_linear_eq_lem_4738 (O := O) h hG (matrixLinearDef_762 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have V' := matrix_linear_eq_lem_4738 (O := O) h hG 1 0 1 (2 * i + 2) (2 * i + 3)
  have flat := (hG.zmod_lt_lem_36 h j.le_succ).2.1
  have e := convex_measure_prop_lem_1134 (convex_measure_ne_lem_26 h hG) (convex_measure_ne_lem_26 h hG) (convex_measure_ne_lem_26 h hG).eqv (convex_measure_ne_lem_26 h hG).eqv flat flat _ _
    ((prime_disjoint_ne_lem_2 zero_ne_one).mvpoly_poly_eq_lem_28 (prime_disjoint_ne_lem_2 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
        (disjoint_eq_lem_14 (by omega))).deriv_norm_eventually_lem
  rw [b₀, b₃] at ind
  rw [b₀, b₁, b₃, b₄, artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160, zmod_eq_lem_1160] at V
  rw [convexMeasureDef_500, convexMeasureDef_500, convexMeasureDef_500, matrix_linear_eq_of_lin_indep_zmod_lem_4 hψ (abs_le_lem_984 (b₀ ▸ matrix_linear_ne_zero_lem_426 _ 0) (b₁ ▸ matrix_linear_ne_zero_lem_426 _ 1))
      (abs_le_lem_984 (matrix_linear_ne_zero_lem_162 _) (matrix_linear_ne_zero_lem_162 _)) ind (i := 0) (by simp [zmod_eq_lem_568, zmod_eq_lem_800])
          (by simp [zmod_eq_lem_800]),
    matrix_linear_eq_of_lin_indep_zmod_lem_4 hψ (abs_le_lem_984 (matrix_linear_ne_zero_lem_162 _) (matrix_linear_ne_zero_lem_162 _)) (abs_le_lem_984 (matrix_linear_ne_zero_lem_162 _) (matrix_linear_ne_zero_lem_162 _)) matrix_linear_ne_zero_lem_490
        (i := 0)
      (by simp [zmod_eq_lem_800]) (by simp [zmod_eq_lem_800]), zmod_eq_lem_568, O.Z.convex_measure_eq_of_lin_indep_zmod_lem_2 hψ matrix_linear_ne_zero_lem_490, ← convex_measure_eq_lem_5054,
          ← convex_measure_eq_lem_5054, V]
  exact congrArg₂ (fun x y => PolynomialRingsNs1156 η' l' • x ⊞₂ y) ((congrArg O.matrixLinearDef_1292 e).trans V'.symm) rfl

theorem MatrixLinearNs2860.flat (hΦ : MatrixLinearNs2860 O η' l' u Φ) (i : ℕ) :
    rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) • Φ ⊞₂ rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j i) • Φ =
    Φ ⊞₂ rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j i) • Φ := by
  obtain ⟨a₀, a₁, -⟩ := matrix_linear_ne_lem_46 (p := p) (j := j) i
  obtain ⟨b₀, b₁, b₂⟩ := matrix_linear_ne_zero_lem_718 (p := p) (j := j) i
  obtain ⟨c₀, c₁, -⟩ := matrix_linear_ne_zero_lem_150 (p := p) (j := j) i
  have b₃ := b₂ (2 * i + 2) (by omega) (by omega)
  have b₄ := b₂ (2 * i + 3) (by omega) (by omega)
  have e₀ : matrix_linear_exists_lem (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) 0 = convexMeasureDef_40 0 + convexMeasureDef_40 (2 * i + 2) := by rw [matrix_linear_ne_lem_118, c₀, ← a₀]
  have e₁ : matrix_linear_exists_lem (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) 1 = convexMeasureDef_40 1 + convexMeasureDef_40 (2 * i + 3) := by rw [matrix_linear_ne_lem_118, c₁, ← a₁]
  obtain ⟨m₁, g₁, -⟩ := hΦ.move h hG (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i)
  obtain ⟨m₂, g₂, -⟩ := hΦ.move h hG (matrixLinearDef_1612 p j i)
  have lin_indep_submodule_disjoint_exists_lem : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by simp
  have m₃ := MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (e₀.trans b₀.symm) (e₁.trans b₁.symm)) m₁
  have m₄ := MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (c₀.trans b₃.symm) (c₁.trans b₄.symm)) m₂
  have h_eq_hyp_8108 := MatrixLinearFramesNs.coreArithmeticDef_62 h hG (matrix_linear_eq_lem_7228 (g' := 1) c₀ c₁) m₂
  have sp : IsMultiplicativeSpectrumPoint (matrixLinearDef_762 p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) =
      IsMultiplicativeSpectrumPoint 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have one := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
        supp_iff_lem_4 (1 : MatrixLinearNs806 p j) hl
    have core_arithmetic_eq_lem_3584 := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
        supp_iff_lem_4 (matrixLinearDef_762 p j i) hl
    refine matrix_linear_eq_lem_6746 ?_ ?_ <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_imp, forall_and,
          forall_eq] at one core_arithmetic_eq_lem_3584 ⊢
    · rw [b₀, b₁, b₃, b₄]
      exact ⟨⟨add_mem one.1.1 one.2.1, add_mem one.1.2 one.2.2⟩, one.2⟩
    · rw [b₀, b₁, b₃, b₄] at core_arithmetic_eq_lem_3584
      exact ⟨⟨(Submodule.add_mem_iff_left _ core_arithmetic_eq_lem_3584.2.1).1 core_arithmetic_eq_lem_3584.1.1,
        (Submodule.add_mem_iff_left _ core_arithmetic_eq_lem_3584.2.2).1 core_arithmetic_eq_lem_3584.1.2⟩, core_arithmetic_eq_lem_3584.2⟩
  rw [← dist_eq_zero, ← (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 (MatrixLinearFramesNs.coreArithmeticDef_62 h hG sp (MatrixLinearFramesNs.box h hG lin_indep_submodule_disjoint_exists_lem m₃ m₄)))
      (MatrixLinearFramesNs.convex_measure_mem_lem_182 (MatrixLinearFramesNs.box h hG lin_indep_submodule_disjoint_exists_lem hΦ.matrix_linear_eq_lem_2250 h_eq_hyp_8108))).1, (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 m₃) (MatrixLinearFramesNs.convex_measure_mem_lem_182 m₄)).2.1,
    (matrix_linear_eq_lem_7658 h hG O.T (MatrixLinearFramesNs.convex_measure_mem_lem_182 hΦ.matrix_linear_eq_lem_2250) (MatrixLinearFramesNs.convex_measure_mem_lem_182 h_eq_hyp_8108)).2.1, dist_eq_zero]
  change O.matrixLinearDef_1292 _ ⊞₂ O.matrixLinearDef_1292 _ = O.matrixLinearDef_1292 _ ⊞₂ O.matrixLinearDef_1292 _
  rw [g₁, g₂, hΦ.matrixLinearDef_1292, e₀, e₁, c₀, c₁, matrix_linear_eq_lem_8574 h hG]

theorem MatrixLinearNs2860.polynomial_rings_exists_lem (hΦ : MatrixLinearNs2860 O η' l' u Φ) : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) Φ := fun γ hγ => by
  obtain ⟨I, hI⟩ := γ.2
  obtain ⟨i, log_eventually_lem_8⟩ := matrix_linear_eventually_of_zmod_lem (p := p) (j := j) I
  replace log_eventually_lem_8 := log_eventually_lem_8 i le_rfl
  obtain ⟨a₀, a₁, a₂⟩ := matrix_linear_ne_lem_46 (p := p) (j := j) i
  obtain ⟨c₀, c₁, c₂, c₃, c₄⟩ := matrix_linear_ne_zero_lem_150 (p := p) (j := j) i
  have convexMeasureDef_456 := prime_disjoint_ne_lem_2 (p := p) (j := j) (a := 2 * i + 2) (b := 2 * i + 3) (by omega)
  have keep : ∀ {Γ : Type} {Z : towerBound → Γ}, convex_measure_eq_lem_1760 γ Z = Z → ∀ ω, Z (γ.1 ω) = Z ω := fun e ω => by
    simpa using (congrFun e (γ.1 ω)).symm
  have k₀ := keep hγ
  have k₁ := keep (Renaming.combinatorics_graph_eq_of_disjoint_lem_20 hI log_eventually_lem_8.symm convexMeasureDef_456.matrix_linear_eq_of_finrank_lem)
  have polynomial_rings_iff_lem_290 := matrix_linear_eq_lem_9986 (g := matrixLinearDef_1612 p j i) (by omega) c₂ c₃ c₄
  have cov' := matrix_linear_eq_lem_9986 (g := matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) (m := 2 * i + 2) (m' := 2 * i + 3) (by omega)
    (by rw [matrix_linear_ne_lem_118, c₂]; exact a₂ 0 (by omega) (by omega))
        (by rw [matrix_linear_ne_lem_118, c₃]; exact a₂ 1 (by omega) (by omega))
    fun l h₀ h₁ h₂ h₃ => by rw [matrix_linear_ne_lem_118, c₄ l h₀ h₁ h₂ h₃]; exact a₂ l h₂ h₃
  have is := matrix_linear_ne_lem_56 (matrixLinearDef_1612 p j i) zero_ne_one
  have is' := matrix_linear_ne_lem_56 (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) zero_ne_one
  rw [c₀, c₁] at is
  rw [matrix_linear_ne_lem_118, matrix_linear_ne_lem_118, c₀, c₁, ← matrix_linear_exists_lem, ← matrix_linear_exists_lem, a₀, a₁, artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160, zmod_eq_lem_1160] at is'
  have on : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j (2 * i + 2) (2 * i + 3)) (rho _ convexMeasureDef_470 (matrixLinearDef_1612 p j i) • Φ) :=
    convex_measure_iff_lem_40.1 ((WittSubspaceNs122.convex_measure_iff_lem_140 (is.symm.trans convexMeasureDef_456.is) polynomial_rings_iff_lem_290 _).1 (hΦ.move h hG _).2.2)
  have fixed : γ • rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) • Φ = rho _ convexMeasureDef_470 (matrixLinearDef_408 p j i * matrixLinearDef_1612 p j i) • Φ :=
    convex_measure_eq_lem_5144 (hΦ.move h hG _).2.2 (fun ω => is' ▸ Prod.ext
        (congrArg₂ (· + ·) (congrArg Prod.fst (k₀ ω)) (congrArg Prod.fst (k₁ ω)))
        (congrArg₂ (· + ·) (congrArg Prod.snd (k₀ ω)) (congrArg Prod.snd (k₁ ω))))
      fun a b e => cov' ▸ matrix_linear_prop_of_disjoint_lem_2 hI log_eventually_lem_8 (cov' ▸ e)
  have e := congrArg (γ • ·) (hΦ.flat h hG i)
  simp only [convex_measure_eq_lem_3814] at e
  rw [fixed, on γ I hI log_eventually_lem_8, hΦ.flat h hG i] at e
  have off := hΦ.on.IsTensorLiouvilleLtPred (W := W) (disjoint_eq_lem_14 (a := 2 * i + 2) (b := 2 * i + 3) (by omega))
  rw [← dist_eq_zero, ← (convex_measure_eq_lem_6892 (hΦ.coreArithmeticDef_824.g _) (convex_measure_iff_lem_40.2 on) (convex_measure_iff_lem_262.2 (off.g hI log_eventually_lem_8))
      (convex_measure_iff_lem_262.2 off)).1,
    convex_measure_eq_lem_5090, ← e, convex_measure_eq_lem_5090, dist_self]

end Arithmetic2.E.CoreArithmeticNs4020.CutOutInWeight

end

end
