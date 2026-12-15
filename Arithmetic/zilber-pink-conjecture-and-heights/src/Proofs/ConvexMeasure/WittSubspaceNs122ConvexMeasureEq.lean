module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureEqPart6

import Proofs.MatrixLinear.WittSubspaceNs122MatrixLinearEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (move convex_measure_le_lem_2758)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace MatrixLinearNs580

theorem convex_measure_eq_zero_lem_354 {B : WittSubspaceNs122} {x : W.M.F} (hx : B.ArtinGaloisNs2186 x) : CoreArithmeticNs3666.ConvexMeasureNs1122 (B.mvpoly_poly_eq_lem_14 W) (B.top W) x := by
  exact ((WittSubspaceNs122.matrix_linear_eq_lem_3368 B).convex_measure_iff_lem_44.mp (WittSubspaceNs122.convex_measure_eq_lem_4804 hx)).symm

omit [W.IsDense] in
theorem matrix_linear_eq_zero_lem_628 (B : WittSubspaceNs122) : B.mvpoly_poly_eq_lem_14 W ⊞₂ B.top W = 0 := by
  exact (WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := W) B).symm

theorem convex_measure_eq_lem_6960 {B : WittSubspaceNs122} {x x' : W.M.F} (hx : B.ArtinGaloisNs2186 x) (hx' : B.ArtinGaloisNs2186 x')
    (e : x ⊞₂ x' = B.top W) : (x' ⊞₂ B.mvpoly_poly_eq_lem_14 W) ⊞₂ (x ⊞₂ B.mvpoly_poly_eq_lem_14 W) = B.mvpoly_poly_eq_lem_14 W := by
  have h0 := matrix_linear_eq_zero_lem_628 (W := W) B
  have ha := ConvexMeasureNs1122.box h0 (convex_measure_eq_zero_lem_354 hx') (convex_measure_eq_zero_lem_354 (WittSubspaceNs122.matrix_linear_eq_lem_3086 B).2)
  rw [← ConvexMeasureNs1122.convex_measure_eq_lem_18 h0 ha (convex_measure_eq_zero_lem_354 hx), convex_measure_eq_lem_5090 (x' ⊞₂ B.mvpoly_poly_eq_lem_14 W) x,
    ← ConvexMeasureNs1122.convex_measure_eq_lem_18 h0 (convex_measure_eq_zero_lem_354 hx) (convex_measure_eq_zero_lem_354 hx'), e, convex_measure_eq_lem_5090 (B.top W), h0, convex_measure_eq_lem_2438]

variable (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) (g : MatrixLinearNs806 p j) (i : ℕ)

include h hG

theorem convex_measure_eventually_lem_52 :
    ∀ᶠ n in atTop, FilteredRingGrading.WittSubspacePointsNs4 ((convexMeasureDef_594 convexMeasureDef_470 g i).top W) ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) (convexMeasureDef_100 G n) := by
  filter_upwards [matrix_linear_eventually_lem_68 h hG g i] with n hn
  have o := WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := W) (convexMeasureDef_594 convexMeasureDef_470 g i)
  rw [hn, o.convex_measure_iff_lem_44]
  exact ConvexMeasureNs1122.box o (o.convex_measure_iff_lem_44.mp (WittSubspaceNs122.convex_measure_eq_lem_4804 (matrix_linear_iff_lem_718 (matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g i)).2)))
    (o.convex_measure_iff_lem_44.mp (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (matrix_linear_eventually_lem_6 h hG g i _)))

theorem convex_measure_eventually_lem_84 : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) = -(j * absDef_16 η) ∧
    ∀ x, (convexMeasureDef_594 convexMeasureDef_470 g i).ArtinGaloisNs2186 x →
      tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (x ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) = tensorLiouvilleDef_126 (convexMeasureDef_100 G n) x - j * absDef_16 η := by
  filter_upwards [convex_measure_eventually_lem_52 h hG g i, matrix_linear_eventually_lem_10 h hG (matrix_linear_ne_zero_lem_426 g i)] with n hk hF
  have hp : CoreArithmeticNs3666.ConvexMeasureNs1122 ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) ((convexMeasureDef_594 convexMeasureDef_470 g i).top W) (convexMeasureDef_100 G n) :=
    ((WittSubspaceNs122.matrix_linear_eq_lem_3368 _).convex_measure_iff_lem_44.mp hk).symm
  have hn : tensorLiouvilleDef_126 (convexMeasureDef_100 G n) ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) = -(j * absDef_16 η) := by
    have := hp; rw [CoreArithmeticNs3666.ConvexMeasureNs1122, (matrix_linear_ne_zero_lem_40 g i).top] at this; linarith
  exact ⟨hn, fun x hx => by rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 (matrix_linear_eq_zero_lem_628 _) (convex_measure_eq_zero_lem_354 hx) hp, hn]; ring⟩

theorem convex_measure_eventually_lem_74 : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) = 0 :=
  (matrix_linear_eventually_lem_82 h hG g i).2.mono fun n hn => by rw [← matrix_linear_le_lem_1788 h hG]; exact (hn ⊥ bot_le).1

theorem convex_measure_eq_lem_4602 : convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) = (convexMeasureDef_594 convexMeasureDef_470 g i).top W := by
  rw [(matrix_linear_ne_zero_lem_40 g i).top]; exact CoreArithmeticNs3170.convex_measure_eq_lem_3322 h hG (matrix_linear_eq_lem_5208 g i)

theorem convex_measure_eq_lem_4154 :
    tensorLiouvilleDef_126 (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) =
      -(j * absDef_16 η) := by
  have hu := matrix_linear_eq_lem_5208 (p := p) g i
  have hp := convex_measure_eq_zero_lem_354 (matrix_linear_iff_lem_718 (matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g i)).2)
  rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 (matrix_linear_eq_zero_lem_628 _) (convex_measure_eq_zero_lem_354 (matrix_linear_iff_lem_718 (matrix_linear_ne_zero_lem_406 h hG (matrix_linear_ne_zero_lem_426 g i)).2)) hp, convex_measure_eq_lem_500,
    (CoreArithmeticNs3170.convex_measure_prop_lem_636 h hG hu).2.1]
  have hm := (CoreArithmeticNs3170.zmod_lt_lem_36 h hG (Nat.le_succ j)).2.2.2.2.1 _ hu
  rw [CoreArithmeticNs3666.ConvexMeasureNs1122, (matrix_linear_ne_zero_lem_40 g i).top, convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W _)] at hp
  linarith

end MatrixLinearNs580

namespace ConvexMeasureNs1798

variable (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : ConvexMeasureNs1140 p γ)

open MatrixLinearNs580

include h hG

theorem convex_measure_eq_lem_4392 (g : MatrixLinearNs806 p j) (i : ℕ) : O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 g i).top W) =
    (O.G' (matrix_linear_exists_lem g i) ⊞₂ O.Z.F 1 (zmodZmodDef_66 (matrix_linear_exists_lem g i))) ⊞₂ O.matrixLinearDef_1292 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) := by
  have hd := matrix_linear_ne_zero_lem_426 g i
  rw [← convex_measure_eq_lem_4602 h hG g i, ← submodule_zmod_eventually_lem_2 O h hG hd]
  refine (O.T.tensor_liouville_eq_lem_688 ?_).2
  filter_upwards [matrix_linear_eventually_lem_10 h hG hd, matrix_linear_eventually_lem_40 h hG hd, convex_measure_eventually_lem_74 h hG g i] with n a b c
  rw [convex_measure_eq_lem_4602 h hG g i, (matrix_linear_ne_zero_lem_40 g i).top, a, b, c]; ring

theorem convex_measure_eq_lem_5714 (g : MatrixLinearNs806 p j) (i : ℕ) : O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) =
    O.matrixLinearDef_1292 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) ⊞₂
      O.matrixLinearDef_1292 (convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) := by
  have hd := matrix_linear_ne_zero_lem_426 g i
  have hf := matrix_linear_iff_lem_718 (matrix_linear_ne_zero_lem_28 h hG hd).2
  have hC := matrix_linear_iff_lem_718 (matrix_linear_ne_zero_lem_406 h hG hd).2
  have e := convex_measure_eq_lem_6960 hf hC (convex_measure_eq_lem_4602 h hG g i)
  conv_lhs => rw [← e]
  refine (O.T.tensor_liouville_eq_lem_688 ?_).2
  filter_upwards [convex_measure_eventually_lem_84 h hG g i, matrix_linear_eventually_lem_40 h hG hd, convex_measure_eventually_lem_74 h hG g i] with n a b c
  rw [e, a.1, a.2 _ hf, a.2 _ hC, b, c]; ring

theorem convex_measure_eq_lem_2264 (i : ℕ) : O.matrixLinearDef_1292 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.matrixLinearDef_336 1 i := by
  have hd := matrix_linear_ne_zero_lem_426 (1 : MatrixLinearNs806 p j) i
  have hC := matrix_linear_iff_lem_718 (matrix_linear_ne_zero_lem_406 h hG hd).2
  have matrix_linear_eq_lem_3368 := O.matrix_linear_eq_lem_804 h hG 1 i
  have hy := convex_measure_eq_lem_7048 h hG (D := D) (η := η) (l := l) i
  have add : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂
      (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W)) =
      tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i))) +
        tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W) := by
    filter_upwards [convex_measure_eventually_lem_18 h hG (matrix_linear_eventually_lem_150 i), matrix_linear_eventually_lem_122 h hG hd, convex_measure_eventually_lem_84 h hG 1 i,
      convex_measure_eventually_lem_74 h hG 1 i] with n a b c e
    rw [matrix_linear_ne_zero_lem_858, ← hy, a, ← matrix_linear_ne_zero_lem_858, b, c.2 _ hC, e]; ring
  have k : FilteredRingGrading.WittSubspacePointsNs4 (O.G' (matrix_linear_exists_lem 1 i)) (O.matrixLinearDef_336 1 i)
      (O.matrixLinearDef_1292 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W)) := by
    have off := matrix_linear_eventually_lem_6 h hG 1 i
    have h₁ := O.convex_measure_le_lem_2178 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W)
      (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)))
    rw [convex_measure_eq_lem_500, convex_measure_eq_lem_4154 h hG] at h₁
    have h₂ := O.matrix_linear_le_lem_628 h hG 1 i (r := j * absDef_16 η)
        (u := LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W) <| by
      filter_upwards [convex_measure_eventually_lem_84 h hG 1 i, convex_measure_eventually_lem_74 h hG 1 i] with n a c
      have coreArithmeticDef_584 := (WittSubspaceNs122.matrix_linear_eq_lem_3368 (W := W) (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i)).convex_measure_iff_lem_44.mp
        (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (off (Finset.range n)))
      rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 (matrix_linear_eq_zero_lem_628 _) (convex_measure_eq_zero_lem_354 hC) coreArithmeticDef_584.symm, a.2 _ hC, c,
        convex_measure_eq_lem_500, disjoint_eq_zero_lem_6 (matrix_linear_ne_zero_lem_406 h hG hd).1 hC (off _), convex_measure_eq_lem_500,
        disjoint_eq_zero_lem_6 (WittSubspaceNs122.coreArithmeticDef_824 (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i)).2 (WittSubspaceNs122.matrix_linear_eq_lem_3086 _).2 (off _)]
      linarith
    rw [matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330]
    linarith [matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 (O.matrixLinearDef_1292 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W))]
  rw [O.prop_fld_692 _ (matrix_linear_eventually_lem_150 i), hy, ← matrix_linear_ne_zero_lem_858, (O.T.tensor_liouville_eq_lem_688 add).2, convex_measure_eq_lem_5090 (O.matrixLinearDef_1292 _),
    matrix_linear_eq_lem_3368.convex_measure_eq_lem_4070 k]

include hγ

theorem convex_measure_eq_lem_1214 (i i' : ℕ) :
    tensorLiouvilleDef_126 (O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    tensorLiouvilleDef_126 (O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have hd' : (Finsupp.single i' 1 : ArtinGaloisStruct14 p) ≠ 0 := by simp
  have e₁ : zmodZmodDef_66 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) i) = Finsupp.single i 1 := by rw [matrix_linear_ne_zero_lem_858, zmod_eq_lem_800]
  have hd := matrix_linear_ne_zero_lem_426 (1 : MatrixLinearNs806 p j) i
  have hC := matrix_linear_iff_lem_718 (matrix_linear_ne_zero_lem_406 h hG hd).2
  have matrix_eq_lem_224 := (closed_abs_eq_lem_8 (convexMeasureDef_594 convexMeasureDef_470 1 i)).1.box _ (matrix_linear_iff_lem_718 (matrix_linear_ne_zero_lem_28 h hG hd).2) _ (WittSubspaceNs122.matrix_linear_eq_lem_3086 _).2
  have h_step_hyp_8276 := O.matrix_linear_eq_zero_lem_1682 h hG hγ 1 i hd'
  have MatrixLinearNs1222 := ((O.matrix_linear_eq_lem_804 h hG 1 i).polynomial_rings_iff_lem_330 _).1 h_step_hyp_8276.1
  have submoduleDef_248 := (matrix_linear_eventually_lem_82 h hG 1 i).2
  have abelianHeightsDef_792 := O.matrix_linear_le_lem_2328 h hG hγ hC (submoduleDef_248.mono fun n hn ComplexAnalyticNs18 hB => (hn ComplexAnalyticNs18 hB).1) hd'
  have pf := O.matrix_linear_le_lem_2328 h hG hγ matrix_eq_lem_224 (submoduleDef_248.mono fun n hn ComplexAnalyticNs18 hB => (hn ComplexAnalyticNs18 hB).2) hd'
  have coreArithmeticDef_2528 : tensorLiouvilleDef_126 (O.Z.F 1 (Finsupp.single i 1)) (O.Z.F γ (Finsupp.single i' 1)) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with hi
    · subst hi; rw [O.Z.lin_indep_integral_zmod_eq_zero_lem_2 (γ := 1) (γ' := γ) (ConvexMeasureNs1140.const 1) hγ hd']; simp
    · exact O.Z.integral_ne_zero_of_lin_indep_zmod_lem (γ := 1) (γ' := γ) (ConvexMeasureNs1140.const 1) hγ (lin_indep_zmod_prop_lem_8 hi)
  have IsDiffExistsPred6 : tensorLiouvilleDef_126 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
    split_ifs with hi
    · subst hi
      rw [O.Z.integral_eq_lem_466 (γ := γ) (γ' := 1) hγ (ConvexMeasureNs1140.const 1) (matrix_linear_eventually_lem_150 i) (by simp)]; simp
    · rw [O.Z.integral_eq_zero_lem_22 (γ := γ) (γ' := 1) hγ (ConvexMeasureNs1140.const 1) (matrix_linear_eventually_lem_150 i) hd'
        (by simp [hi]), neg_zero]
  have matrix_linear_eq_lem_3368 : O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).top W) ⊞₂ O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W) =
      0 := by
    rw [← (O.T.tensor_liouville_eq_lem_688 ?_).2, WittSubspaceNs122.matrix_linear_eq_lem_3368]
    · exact ConvexMeasureNs826.ConvexMeasureNs2184.convex_measure_eq_zero_lem_500 _
    filter_upwards [convex_measure_eventually_lem_84 h hG 1 i, matrix_linear_eventually_lem_10 h hG hd] with n a b
    rw [WittSubspaceNs122.matrix_linear_eq_lem_3368, convex_measure_eq_zero_lem_128, (matrix_linear_ne_zero_lem_40 1 i).top, b, a.1]; ring
  have s := convex_measure_le_lem_3018 matrix_linear_eq_lem_3368 (O.Z.F γ (Finsupp.single i' 1))
  have t₁ := convex_measure_le_lem_3684 (O.Z.F γ (Finsupp.single i' 1))
    (O.G' (matrix_linear_exists_lem 1 i) ⊞₂ O.Z.F 1 (zmodZmodDef_66 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) i))) (O.matrixLinearDef_1292 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i))))
  have t₂ := convex_measure_le_lem_3684 (O.Z.F γ (Finsupp.single i' 1)) (O.G' (matrix_linear_exists_lem 1 i))
    (O.Z.F 1 (zmodZmodDef_66 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) i)))
  have n₁ := convex_measure_le_lem_3684 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.matrixLinearDef_336 1 i)
    (O.matrixLinearDef_1292 (convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W))
  have n₂ := convex_measure_le_lem_3684 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) (O.matrixLinearDef_336 1 i)
  rw [← convex_measure_eq_lem_4392 O h hG, e₁] at t₁
  rw [e₁, convex_measure_eq_lem_500 (O.Z.F γ _) (O.Z.F 1 _), coreArithmeticDef_2528] at t₂
  rw [← convex_measure_eq_lem_2264 O h hG, ← convex_measure_eq_lem_5714 O h hG] at n₁
  rw [IsDiffExistsPred6, ← convex_measure_eq_lem_2264 O h hG] at n₂
  rw [convex_measure_eq_lem_500] at h_step_hyp_8276
  rw [convex_measure_eq_lem_500 (O.matrixLinearDef_1292 _), convex_measure_eq_lem_500 (O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W))]
  constructor <;> linarith [h_step_hyp_8276.2]

theorem mass_2 (g : MatrixLinearNs806 p j) (i i' : ℕ) :
    tensorLiouvilleDef_126 (O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 g i).top W)) (O.Z.F γ (zmodZmodDef_66 (matrix_linear_exists_lem g i'))) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    tensorLiouvilleDef_126 (O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W)) (O.Z.F γ (zmodZmodDef_66 (matrix_linear_exists_lem g i'))) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have h_cont_hyp_126 : convexMeasureDef_594 convexMeasureDef_470 g i = (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).move (rho _ convexMeasureDef_470 g) := by
    simp only [convexMeasureDef_594, WittSubspaceNs122.move, map_one, mul_one]
  have hd' : zmodZmodDef_66 (convexMeasureDef_40 i' : IsSubmoduleIffPred42 p j) ≠ 0 := by rw [zmod_eq_lem_800]; simp
  have IsArtinGaloisLtPred82 : O.Z.F γ (zmodZmodDef_66 (matrix_linear_exists_lem g i')) = O.T.b.convexMeasureDef_370 g (O.Z.F γ (Finsupp.single i' 1)) := by
    rw [← zmod_eq_lem_800, O.core_arithmetic_eq_lem_21950 h hG hγ g hd']
  have measurableDef_2 : O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 g i).top W) = O.T.b.convexMeasureDef_370 g (O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).top W)) := by
    rw [O.T.tendsto_eq_lem_162, convex_measure_eq_lem_3716, h_cont_hyp_126, (WittSubspaceNs122.convex_measure_le_lem_2758 _ _).1]
  have en : O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) = O.T.b.convexMeasureDef_370 g (O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W)) := by
    rw [O.T.tendsto_eq_lem_162, convex_measure_eq_lem_3716, h_cont_hyp_126, (WittSubspaceNs122.convex_measure_le_lem_2758 _ _).2]
  rw [IsArtinGaloisLtPred82, measurableDef_2, en, convex_measure_eq_lem_706, convex_measure_eq_lem_706]; exact O.convex_measure_eq_lem_1214 h hG hγ i i'

end ConvexMeasureNs1798

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
