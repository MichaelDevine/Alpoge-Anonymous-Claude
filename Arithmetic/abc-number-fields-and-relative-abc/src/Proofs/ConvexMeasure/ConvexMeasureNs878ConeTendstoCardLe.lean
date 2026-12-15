module

public import Proofs.MatrixLinear.ConvexMeasureNs878ShiftZmodEq748

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l : ℝ} {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j}

section Cone
variable {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem tendsto_card_le_lem (h : ∀ i, c ≤ tensorLiouvilleDef_126 (u i) z) (N : ℕ) : c ≤ tensorLiouvilleDef_126 (IsPolynomialRingsExistsPred102 u N) z := by
  refine le_trans ?_ ((convex_measure_le_of_sum_lem_12 u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ => h i
omit [CoreArithmeticNs176 X] in
theorem convex_measure_le_of_tendsto_lem_38 (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ tensorLiouvilleDef_126 (u i) z) : c ≤ tensorLiouvilleDef_126 x z :=
  ge_of_tendsto' ((cont_eq_lem_206.tendsto (x, z)).comp (lim.prodMk_nhds tendsto_const_nhds)) h
end Cone

def convexMeasureDef_500 (O : ConvexMeasureNs1798 D η l G) (a b : IsSubmoduleIffPred42 p j) : O.T.N.F :=
  PolynomialRingsNs1156 η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (IsSuppAbsLePred η l) (zmodZmodDef_66 a)
def IsConvexMeasureLePred150 (D : ConvexMeasureNs90 W) (η l : ℝ) (j : ℕ) : W.M.F :=
  matrix_linear_le_lem_12 D η l j (PolynomialRingsNs1156 η l) (IsSuppAbsLePred η l) (zmodDef_278 p j 0) ⊞₂ matrix_linear_le_lem_12 D η l j (PolynomialRingsNs1156 η l) 0 (zmodDef_278 p j 1)

theorem convex_measure_le_lem_2178 (O : ConvexMeasureNs1798 D η l G) (u u' : W.M.F) : tensorLiouvilleDef_126 u u' ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.matrixLinearDef_1292 u') :=
  (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ u u').1
theorem convex_measure_eq_lem_6682 (O : ConvexMeasureNs1798 D η l G) (u : W.M.F) : norm_integral_eq_of_measurable_lem (O.matrixLinearDef_1292 u) = norm_integral_eq_of_measurable_lem u := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ u u).2

variable [W.IsDense] (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem convex_measure_ne_lem_26 : ConvexMeasureStruct116 (G.up (j + 1)) := (hG.zmod_lt_lem_36 h j.le_succ).1
theorem convex_measure_eq_lem_784 {a b : ℕ} (hab : a ≠ b) :
    O.G' (convexMeasureDef_40 a) ⊞₂ O.G' (convexMeasureDef_40 b) = O.matrixLinearDef_1292 (G.up (j + 1) (zmodDef_278 p j a) ⊞₂ G.up (j + 1) (zmodDef_278 p j b)) :=
  (measurable_eq_lem_178 O h hG 1 hab).trans (by rw [convexMeasureDef_164, convex_measure_eq_lem_6586 hab]; rfl)
theorem zmod_eq_lem_130 {a b : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) (hb : zmodZmodDef_66 b ≠ 0) : O.Z.ConvexMeasureNs1268 (O.G' a ⊞₂ O.G' b) :=
  O.Z.abs_ne_zero_lem_122.cone.box _ (O.matrix_linear_eq_lem_3346 h hG ha) _ (O.matrix_linear_eq_lem_3346 h hG hb)
theorem zmod_eq_zero_lem_18 {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) : norm_integral_eq_of_measurable_lem (G.up (j + 1) L) ^ 2 = j * absDef_16 η :=
  hG.finrank_abs_zmod_eq_lem h (hL.comp (inj_zmod_eq_lem_18 j.le_succ))
theorem convex_measure_eq_zero_of_zmod_lem_48 {L L' : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    tensorLiouvilleDef_126 (G.up (j + 1) L) (G.up (j + 1) L') = 0 :=
  let ⟨u, u', i⟩ := convex_measure_iff_lem_102.1 hL
  convex_measure_eq_zero_lem_192 i ((convex_measure_ne_lem_26 h hG).coreArithmeticDef_824 L u) ((convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem u) ((convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem u')
theorem integral_eq_lem_196 : norm_integral_eq_of_measurable_lem (O.G' (convexMeasureDef_40 0) ⊞₂ O.G' (convexMeasureDef_40 1)) ^ 2 = 2 * (j * absDef_16 η) := by
  rw [convex_measure_eq_lem_784 O h hG zero_ne_one, convex_measure_eq_lem_6682, convex_measure_le_lem_3988, zmod_eq_zero_lem_18 h hG (convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem, zmod_eq_zero_lem_18 h hG (convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem,
    convex_measure_eq_zero_of_zmod_lem_48 h hG (prime_disjoint_ne_lem_2 zero_ne_one).deriv_norm_eventually_lem]
  ring
theorem integral_eq_lem_208 : norm_integral_eq_of_measurable_lem (convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)) ^ 2 =
    PolynomialRingsNs1156 η l ^ 2 * (2 * (j * absDef_16 η)) + ∫ μ, (IsSuppAbsLePred η l μ * IsSuppAbsLePred η l μ : ℝ) ∂zmodDef_38 p := by
  rw [convexMeasureDef_500, convex_measure_le_lem_3988, convex_measure_eq_lem_6884, mul_pow, integral_eq_lem_196 O h hG, ← convex_measure_eq_zero_lem_266 (O.Z.F _ _),
    O.Z.lin_indep_integral_zmod_eq_zero_lem_2 (integral_eq_lem_66 η l) (integral_eq_lem_66 η l) (matrix_linear_ne_zero_lem_162 0), O.schemes_curves_eq_lem_2 h hG, convex_measure_eq_lem_1146,
    ((zmod_eq_lem_130 O h hG (matrix_linear_ne_zero_lem_162 0) (matrix_linear_ne_zero_lem_162 1)).convex_measure_ne_zero_lem_166 (integral_eq_lem_66 η l)).1 _ (matrix_linear_ne_zero_lem_162 0)]
  ring
omit hG in
theorem integral_eq_lem_406 : norm_integral_eq_of_measurable_lem (IsConvexMeasureLePred150 D η l j) ^ 2 =
    PolynomialRingsNs1156 η l ^ 2 * (2 * (j * absDef_16 η)) + ∫ μ, (IsSuppAbsLePred η l μ * IsSuppAbsLePred η l μ : ℝ) ∂zmodDef_38 p := by
  have zero : ConvexMeasureNs1140 p 0 := ConvexMeasureNs1140.const 0
  rw [← convex_measure_eq_zero_lem_266, IsConvexMeasureLePred150, matrix_linear_le_lem_12, matrix_linear_le_lem_12, (convex_measure_eq_lem_4204 D (convex_measure_eq_lem_7244 (integral_eq_lem_66 η l)) (convex_measure_eq_lem_7244 zero)
    (convex_measure_eq_lem_7244 (integral_eq_lem_66 η l)) (convex_measure_eq_lem_7244 zero) (prime_disjoint_ne_lem_2 zero_ne_one).deriv_norm_eventually_lem).2, ← matrix_linear_le_lem_12, ← matrix_linear_le_lem_12,
    integral_eq_of_zmod_lem_4 h (integral_eq_lem_66 η l) (integral_eq_lem_66 η l) (convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem, integral_eq_of_zmod_lem_4 h zero zero (convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem]
  simp
  ring

theorem convex_measure_eq_lem_362 (g : MatrixLinearNs806 p j) (a : ℕ) : MatrixLinearNs606 G g (Finsupp.single a (-1)) ((convexMeasureDef_594 convexMeasureDef_470 g a).mvpoly_poly_eq_lem_14 W) := by
  have := matrix_linear_eq_lem_7606 h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rwa [supp_mem_lem_8, one_smul] at this
omit [Fact p.Prime] [W.IsDense] h hG in
theorem convex_measure_eq_lem_4364 (i : ℕ) : IsMultiplicativeSpectrumPoint (matrixLinearDef_408 p j i) {0, 1} = IsMultiplicativeSpectrumPoint 1 {0, 1} :=
  matrix_linear_eq_lem_7228 ((matrix_linear_ne_lem_46 i).2.2 0 (by omega) (by omega)) ((matrix_linear_ne_lem_46 i).2.2 1 (by omega) (by omega))
theorem convex_measure_prop_lem_832 (i : ℕ) : MatrixLinearNs606 G (matrixLinearDef_408 p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (convexMeasureDef_128 W j (2 * i + 2) (2 * i + 3)) := by
  rw [← matrix_linear_eq_lem_5982, matrix_linear_eq_lem_11472 _ zero_ne_one]
  exact (convex_measure_eq_lem_362 h hG _ 0).box h hG (convex_measure_eq_lem_362 h hG _ 1)

variable {O} {h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem convex_measure_prop_lem_1578 (hu : MatrixLinearNs606 G 1 (sumDef_346 {0, 1} (primeCardDef p l)) u) (i : ℕ) :
    MatrixLinearNs606 G 1 (sumDef_346 {0, 1} (PolynomialRingsNs1156 η l)) (convexMeasureDef_874 j (matrixLinearDef_20 η l) u i) := by
  refine matrix_linear_mem_lem_2004 h hG (convex_measure_eq_lem_4364 i) ?_
  have e : sumDef_346 {0, 1} (PolynomialRingsNs1156 η l) = sumDef_346 {0, 1} (primeCardDef p l) +
      (matrixLinearDef_20 η l : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [matrix_linear_eq_lem_12558 zero_ne_one, matrix_linear_eq_lem_12558 zero_ne_one, prime_eq_lem_186 h, smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (matrix_linear_mem_lem_2004 h hG (convex_measure_eq_lem_4364 i).symm hu).box h hG ((convex_measure_prop_lem_832 h hG i).smul h hG (matrixLinearDef_20 η l))

theorem sum_le_lem_4 (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (hS : MeasurableSet S) (hA : coreArithmeticDef_804 η l ⊆ S)
    (hu : CoreArithmeticNs2430 O (primeCardDef p l) (S.indicator h_step_hyp_14298) (S.indicator h_step_hyp_30060) u) (i : ℕ) :
    norm_integral_eq_of_measurable_lem (convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)) ^ 2 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (convexMeasureDef_874 j (matrixLinearDef_20 η l) u i)) (convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)) := by
  have hψ := integral_eq_lem_66 (p := p) η l
  have g₀ := prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := convex_measure_iff_lem_102.1 g₀.deriv_norm_eventually_lem
  have abs_le_lem_984 := zmod_eq_lem_130 O h hG (matrix_linear_ne_zero_lem_162 0) (matrix_linear_ne_zero_lem_162 1)
  set V := O.G' (convexMeasureDef_40 0) ⊞₂ O.G' (convexMeasureDef_40 1) with hV
  set ψ := O.Z.F (IsSuppAbsLePred η l) (zmodZmodDef_66 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j)) with h_step_hyp_51394
  set n := convexMeasureDef_128 W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * absDef_16 η)) ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 n) V := by
    rw [hV, convex_measure_eq_lem_784 O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (convex_measure_le_lem_2178 O _ _)
    have f₀ := (convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem u₀
    have f₁ := (convex_measure_ne_lem_26 h hG).eqv.polynomial_rings_exists_lem u₁
    have par : _ + _ = _ := convex_measure_eq_zero_lem_62 (W := W) (convex_measure_eq_lem_4428 (matrix_linear_eq_lem_11112 i) (convex_measure_prop_lem_528 (convex_measure_ne_lem_26 h hG).eqv (convex_measure_ne_lem_26 h hG).eqv g₀.deriv_norm_eventually_lem))
    rw [matrix_linear_eq_lem_5982, (matrix_linear_eq_lem_11112 i).top, convex_measure_eq_lem_500, convex_measure_eq_lem_2624 g₀.deriv_norm_eventually_lem (f₀.mono (convex_measure_eq_lem_7102 _ _)) (f₁.mono (inj_eq_lem_156 _ _)),
      (convex_measure_eq_zero_lem_1022 ind).1, convex_measure_eq_lem_3396 ind (convex_measure_eq_lem_3042 u₀.1) (convex_measure_eq_lem_6708 u₀.1) (convex_measure_eq_lem_6708 u₁.1) f₁, convex_measure_eq_lem_5090,
      convex_measure_eq_lem_3396 ind.symm (convex_measure_eq_lem_3042 u₁.1) (convex_measure_eq_lem_6708 u₁.1) (convex_measure_eq_lem_6708 u₀.1) f₀, (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [convex_measure_eq_lem_500]
    linarith
  have n₂ : -∫ μ, (IsSuppAbsLePred η l μ : ℝ) ∂zmodDef_38 p ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 n) ψ := by
    have m₀ := (O.mass_2 h hG hψ (matrixLinearDef_408 p j i) 0 0).2
    have m₁ := (O.mass_2 h hG hψ (matrixLinearDef_408 p j i) 1 0).2
    rw [(matrix_linear_ne_lem_46 i).2.2 0 (by omega) (by omega), O.schemes_curves_eq_lem_2 h hG] at m₀ m₁
    rw [hn, ← matrix_linear_eq_lem_5982, matrix_linear_eq_lem_11472 _ zero_ne_one, ConvexMeasureNs1798.matrixLinearDef_1292,
      (matrix_linear_eq_lem_7658 h hG O.T (matrix_linear_mem_lem_1918 (convex_measure_eq_lem_362 h hG _ 0)) (matrix_linear_mem_lem_1918 (convex_measure_eq_lem_362 h hG _ 1))).2.1, convex_measure_eq_lem_500]
    refine le_trans (le_of_eq ?_) (convex_measure_le_lem_3684 _ _ _)
    rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 ψ, m₀, m₁]
    simp
  have c₁ : primeCardDef p l * (2 * (j * absDef_16 η)) ≤ tensorLiouvilleDef_126 V (O.matrixLinearDef_1292 u) := by
    rw [hu.matrixLinearDef_1292]
    refine le_trans ?_ ((add_le_add le_rfl (convex_measure_le_lem_3684 _ _ _)).trans (convex_measure_le_lem_3684 _ _ _))
    rw [convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, integral_eq_lem_196 O h hG, (abs_le_lem_984.convex_measure_ne_zero_lem_166 (hb.hp.convex_measure_prop_of_measurable_lem_4 hS)).1 _ (by simp),
      (abs_le_lem_984.convex_measure_ne_zero_lem_166 (hb.hm.convex_measure_prop_of_measurable_lem_4 hS)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (IsSuppAbsLePred η l μ * IsSuppAbsLePred η l μ : ℝ) ∂zmodDef_38 p + matrixLinearDef_20 η l * ∫ μ, (IsSuppAbsLePred η l μ : ℝ) ∂zmodDef_38 p ≤ tensorLiouvilleDef_126 ψ (O.matrixLinearDef_1292 u) := by
    rw [hu.matrixLinearDef_1292]
    refine le_trans ?_ ((add_le_add le_rfl (convex_measure_le_lem_3684 _ _ _)).trans (convex_measure_le_lem_3684 _ _ _))
    have hd : (Finsupp.single 0 1 : ArtinGaloisStruct14 p) ≠ 0 := by simp
    have hθ : ConvexMeasureNs1140 p fun _ => matrixLinearDef_20 η l := ConvexMeasureNs1140.const _
    have add := convex_measure_le_lem_3684 (O.Z.F (IsSuppAbsLePred η l) (Finsupp.single 0 1)) (O.Z.F (IsSuppAbsLePred η l) (Finsupp.single 0 1))
      (O.Z.F (fun _ => matrixLinearDef_20 η l) (Finsupp.single 0 1))
    rw [← O.Z.convex_measure_eq_lem_6122 hψ hθ hd, O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hψ hψ hd, O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hψ hθ hd, O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500, h_step_hyp_51394, (abs_le_lem_984.convex_measure_ne_zero_lem_166 hψ).1 _ (matrix_linear_ne_zero_lem_162 0), zmod_eq_lem_800,
      O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hψ (hb.hp.convex_measure_prop_of_measurable_lem_4 hS) hd, O.Z.integral_ne_zero_of_lin_indep_zmod_lem hψ (hb.hm.convex_measure_prop_of_measurable_lem_4 hS) (lin_indep_zmod_prop_lem_8 zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.schemes_curves_eq_lem_2 h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.convex_measure_eq_zero_lem_168] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.convex_measure_eq_lem_150 h hA hμ]
  rw [convexMeasureDef_874, ConvexMeasureNs1798.matrixLinearDef_1292, (matrix_linear_eq_lem_7658 h hG O.T (matrix_linear_mem_lem_1918 (matrix_linear_mem_lem_2004 h hG (convex_measure_eq_lem_4364 i).symm hu.integral_eq_lem_192))
    (matrix_linear_mem_lem_1918 ((convex_measure_prop_lem_832 h hG i).smul h hG (matrixLinearDef_20 η l)))).2.1, O.T.convex_measure_mem_lem_444, integral_eq_lem_208 O h hG, convex_measure_eq_lem_500]
  refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
  have b₁ := convex_measure_le_lem_3684 (O.matrixLinearDef_1292 u) (PolynomialRingsNs1156 η l • V) ψ
  have b₂ := convex_measure_le_lem_3684 (O.matrixLinearDef_1292 n) (PolynomialRingsNs1156 η l • V) ψ
  rw [convex_measure_eq_lem_5064] at b₁ b₂
  rw [convex_measure_eq_lem_5064, convexMeasureDef_500, ← hV, ← h_step_hyp_51394, convex_measure_eq_lem_500 _ (O.matrixLinearDef_1292 u), convex_measure_eq_lem_500 _ (O.matrixLinearDef_1292 n)]
  rw [convex_measure_eq_lem_500] at c₁ c₂
  rw [prime_eq_lem_186 h, NNReal.coe_add] at c₁
  have r := (PolynomialRingsNs1156 η l).coe_nonneg
  have t := (matrixLinearDef_20 η l).coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t, mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure MatrixLinearNs2860 (O : ConvexMeasureNs1798 D η l G) (u Φ : W.M.F) : Prop where
  matrix_linear_eq_lem_2250 : Φ ∈ MatrixLinearFramesNs G 1 {0, 1} (PolynomialRingsNs1156 η l)
  matrixLinearDef_1292 : O.matrixLinearDef_1292 Φ = convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)
  on : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1) Φ
  sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs (convexMeasureDef_122 W j) Φ (IsConvexMeasureLePred150 D η l j)
  cut : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) Φ → core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η l) u = Φ

theorem tendsto_eq_lem_416 (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) (hS : MeasurableSet S) (hA : coreArithmeticDef_804 η l ⊆ S)
    (hu : CoreArithmeticNs2430 O (primeCardDef p l) (S.indicator h_step_hyp_14298) (S.indicator h_step_hyp_30060) u) : ∃ Φ, MatrixLinearNs2860 O u Φ := by
  have hp : 3 ≤ p := by linarith [h.val_fld_5902]
  have convex_measure_ne_zero_lem_166 := fun {a} (ha : ConvexMeasureNs1140 p a) => convex_measure_eq_lem_7244 (η := η) (l := l) (j := j) (ϱ := primeCardDef p l) ha
  obtain ⟨C, up⟩ := IsAbsPropPred D hp (convex_measure_ne_zero_lem_166 (hb.hp.convex_measure_prop_of_measurable_lem_4 hS)) (convex_measure_ne_zero_lem_166 (hb.hm.convex_measure_prop_of_measurable_lem_4 hS)) (matrixLinearDef_20 η l) hu.fix hu.sum_ne_zero_of_abs_lem
    (ξ := IsConvexMeasureLePred150 D η l j) (by
      rw [IsConvexMeasureLePred150, matrix_linear_le_lem_12, matrix_linear_le_lem_12]
      congr 1
      · exact convex_measure_eq_lem_604 D (convex_measure_eq_lem_7244 (integral_eq_lem_66 η l))
          (fun i => (convex_measure_ne_zero_lem_166 (hb.hp.convex_measure_prop_of_measurable_lem_4 hS) i).core_arithmetic_prop_lem_12 measurable_const)
          (fun i hi μ hμ => (hb.nat_deg_exists_lem_2 h hA hi hμ).1.symm) (convex_measure_eq_lem_2302 0).deriv_norm_eventually_lem
      · exact convex_measure_eq_lem_604 D (convex_measure_eq_lem_7244 (ConvexMeasureNs1140.const 0))
          (fun i => (convex_measure_ne_zero_lem_166 (hb.hm.convex_measure_prop_of_measurable_lem_4 hS) i).core_arithmetic_prop_lem_12 measurable_const)
          (fun i hi μ hμ => (hb.nat_deg_exists_lem_2 h hA hi hμ).2.symm) (convex_measure_eq_lem_2302 1).deriv_norm_eventually_lem)
  set val_fld_48 := convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1)
  set β : ℕ → ℕ → W.M.F := fun m N => IsPolynomialRingsExistsPred102 (fun i => convexMeasureDef_874 j (matrixLinearDef_20 η l) u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have integral_eq_lem_192 : ∀ m N, MatrixLinearNs606 G 1 (sumDef_346 {0, 1} (PolynomialRingsNs1156 η l)) (β m N) := fun m N =>
    MatrixLinearNs606.convex_measure_le_lem_2116 h hG (fun i => convex_measure_prop_lem_1578 h hG hu.integral_eq_lem_192 (m + i)) N
  have low : ∀ m N, norm_integral_eq_of_measurable_lem val_fld_48 ^ 2 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (β m N)) val_fld_48 := fun m N => by
    rw [hβ, ConvexMeasureNs1798.matrixLinearDef_1292, matrix_linear_eq_lem_6708 h hG O.T fun i => matrix_linear_mem_lem_1918 (convex_measure_prop_lem_1578 h hG hu.integral_eq_lem_192 (m + i))]
    exact tendsto_card_le_lem (fun i => sum_le_lem_4 h hG hb hS hA hu (m + i)) N
  have norm_le_lem_740 : ∀ m N, dist (O.matrixLinearDef_1292 (β m N)) val_fld_48 ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [integral_eq_lem_406 h, ← integral_eq_lem_208 O h hG] at this
    rw [abs_le_lem_16, convex_measure_eq_lem_6682]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have h_tendsto_hyp : ∀ m, Tendsto (fun N => O.matrixLinearDef_1292 (β m N)) atTop (𝓝 val_fld_48) := fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [norm_le_lem_740 m N])) ε)
  have iso : ∀ {x y}, x ∈ IsAbsExistsPred384 G 1 → y ∈ IsAbsExistsPred384 G 1 → dist (O.matrixLinearDef_1292 x) (O.matrixLinearDef_1292 y) = dist x y := fun hx hy =>
    (matrix_linear_eq_lem_7658 h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (h_tendsto_hyp 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (matrix_linear_mem_lem_1918 (integral_eq_lem_192 0 _)) (matrix_linear_mem_lem_1918 (integral_eq_lem_192 0 _))] using this
  have matrix_linear_eq_lem_2250 : Φ ∈ MatrixLinearFramesNs G 1 {0, 1} (PolynomialRingsNs1156 η l) := mem_closure_of_tendsto lim (Eventually.of_forall (integral_eq_lem_192 0))
  have matrixLinearDef_1292 : O.matrixLinearDef_1292 Φ = val_fld_48 := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (h_tendsto_hyp 0)
    simpa only [iso (matrix_linear_mem_lem_1918 (integral_eq_lem_192 0 _)) (MatrixLinearFramesNs.convex_measure_mem_lem_182 matrix_linear_eq_lem_2250)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← matrixLinearDef_1292, iso (matrix_linear_mem_lem_1918 (integral_eq_lem_192 m _)) (MatrixLinearFramesNs.convex_measure_mem_lem_182 matrix_linear_eq_lem_2250)] using tendsto_iff_dist_tendsto_zero.1 (h_tendsto_hyp m))
  have on : ConvexMeasureConeNs26 (IsPrimeIffPred4 p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := matrix_linear_eventually_of_zmod_lem (p := p) (j := j) I
    refine (closed_abs_mem_lem_4 {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (convex_measure_le_of_sum_lem_12 _ N).2.2.2 _ ((closed_abs_mem_lem_4 {γ}).1.convex_measure_eq_of_closed_lem (closed_abs_mem_lem_4 {γ}).2) fun i _ _ e => ?_
    exact e ▸ convex_measure_prop_lem_536 hu.fix _ (m + i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, matrix_linear_eq_lem_2250, matrixLinearDef_1292, on, le_antisymm ?_ (convex_measure_le_lem_3508 _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [norm_le_lem_740 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η l) u = absDef_484 (coreArithmeticDef_2466 p j 0 1) (convexMeasureDef_874 j (matrixLinearDef_20 η l) u i) := fun i => by
      rw [abs_le_lem_1736 (matrix_linear_eq_lem_11112 i) hu.fix, matrix_linear_eq_lem_5982, convexMeasureDef_874]
    have cone := closed_abs_eq_lem_2 (X := W.M.F) (coreArithmeticDef_2466 p j 0 1)
    have h₁ : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η l) u) ^ 2 ≤ tensorLiouvilleDef_126 Φ (core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η l) u) :=
      convex_measure_le_of_tendsto_lem_38 lim fun N => tendsto_card_le_lem (fun i => by rw [pr (0 + i)]; exact (convex_measure_le_of_closed_lem cone.1 cone.2 _).2.1.ge) N
    have h₂ := (convex_measure_le_of_closed_lem cone.1 cone.2 (convexMeasureDef_874 j (matrixLinearDef_20 η l) u 0)).2.2.2.2 Φ fix
    have h₃ := sum_le_lem_4 h hG hb hS hA hu 0
    rw [← absDef_484, ← pr 0] at h₂
    rw [show convexMeasureDef_500 O (convexMeasureDef_40 0) (convexMeasureDef_40 1) = O.matrixLinearDef_1292 Φ from matrixLinearDef_1292.symm, convex_measure_eq_lem_6682,
      (matrix_linear_eq_lem_7658 h hG O.T (matrix_linear_mem_lem_1918 (convex_measure_prop_lem_1578 h hG hu.integral_eq_lem_192 0)) (MatrixLinearFramesNs.convex_measure_mem_lem_182 matrix_linear_eq_lem_2250)).2.2] at h₃
    have h₄ := abs_le_lem_16 Φ (core_arithmetic_prop_lem_2 W (matrixLinearDef_20 η l) u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
