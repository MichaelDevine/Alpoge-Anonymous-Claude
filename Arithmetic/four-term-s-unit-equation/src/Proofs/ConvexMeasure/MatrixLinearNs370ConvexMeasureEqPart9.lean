module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureEqPart2
import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEqPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}
variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace MatrixLinearNs580
theorem convex_measure_eq_zero_lem_354 {B : WittSubspaceNs122} {x : W.M.F} (hx : B.ArtinGaloisNs2186 x) : CoreArithmeticNs3666.ConvexMeasureNs1122 (B.mvpoly_poly_eq_lem_14 W) (B.top W) x :=
  CoreArithmeticNs3666.ConvexMeasureNs1122.symm ((B.matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 x).1 (WittSubspaceNs122.convex_measure_eq_lem_4804 hx))

omit [W.IsDense] in
theorem matrix_linear_eq_zero_lem_628 (B : WittSubspaceNs122) : B.mvpoly_poly_eq_lem_14 W ⊞₂ B.top W = 0 := (convex_measure_eq_lem_5090 _ _).trans B.matrix_linear_eq_lem_3368

theorem convex_measure_eq_lem_6960 {B : WittSubspaceNs122} {x x' : W.M.F} (hx : B.ArtinGaloisNs2186 x) (hx' : B.ArtinGaloisNs2186 x') (e : x ⊞₂ x' = B.top W) :
    (x' ⊞₂ B.mvpoly_poly_eq_lem_14 W) ⊞₂ (x ⊞₂ B.mvpoly_poly_eq_lem_14 W) = B.mvpoly_poly_eq_lem_14 W := by
  have matrix_linear_eq_lem_3368 := matrix_linear_eq_zero_lem_628 (W := W) B
  rw [← ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 (ConvexMeasureNs1122.box matrix_linear_eq_lem_3368 (convex_measure_eq_zero_lem_354 hx') (convex_measure_eq_lem_1828 matrix_linear_eq_lem_3368)) (convex_measure_eq_zero_lem_354 hx), convex_measure_eq_lem_5090 _ x,
    ← ConvexMeasureNs1122.convex_measure_eq_lem_18 matrix_linear_eq_lem_3368 (convex_measure_eq_zero_lem_354 hx) (convex_measure_eq_zero_lem_354 hx'), e, B.matrix_linear_eq_lem_3368, convex_measure_eq_lem_2438]

variable (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) (g : MatrixLinearNs806 p j) (i : ℕ)
include h hG

theorem convex_measure_eventually_lem_52 : ∀ᶠ n in atTop, FilteredRingGrading.WittSubspacePointsNs4 ((convexMeasureDef_594 convexMeasureDef_470 g i).top W) ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) (convexMeasureDef_100 G n) := by
  filter_upwards [matrix_linear_eventually_lem_68 h hG g i] with n hn
  have matrix_linear_eq_lem_3368 := (convexMeasureDef_594 convexMeasureDef_470 g i).matrix_linear_eq_lem_3368 (W := W)
  rw [hn, matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330]
  exact ConvexMeasureNs1122.box matrix_linear_eq_lem_3368 (convex_measure_eq_zero_lem_354 (matrix_linear_iff_lem_718 (matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g i)).2)).symm
    ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (WittSubspaceNs122.convex_measure_prop_of_zmod_lem_20 (matrix_linear_eventually_lem_6 h hG g i _)))

theorem convex_measure_eventually_lem_84 : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) = -(j * absDef_16 η) ∧
    ∀ x, (convexMeasureDef_594 convexMeasureDef_470 g i).ArtinGaloisNs2186 x → tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (x ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) = tensorLiouvilleDef_126 (convexMeasureDef_100 G n) x - j * absDef_16 η := by
  filter_upwards [convex_measure_eventually_lem_52 h hG g i, matrix_linear_eventually_lem_10 h hG (matrix_linear_ne_zero_lem_426 g i)] with n hn e
  have par := ((convexMeasureDef_594 convexMeasureDef_470 g i).matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 hn
  have e' : tensorLiouvilleDef_126 (convexMeasureDef_100 G n) ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) = -(j * absDef_16 η) := by
    rw [(matrix_linear_ne_zero_lem_40 g i).top, e] at par
    linarith
  exact ⟨e', fun x hx => by rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 (matrix_linear_eq_zero_lem_628 _) (convex_measure_eq_zero_lem_354 hx) (CoreArithmeticNs3666.ConvexMeasureNs1122.symm par), e', sub_eq_add_neg]⟩

theorem convex_measure_eventually_lem_74 : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) = 0 :=
  (matrix_linear_eventually_lem_82 h hG g i).2.mono fun _ hn => by rw [← matrix_linear_le_lem_1788 h hG, (hn _ bot_le).1]

theorem convex_measure_eq_lem_4602 : convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) = (convexMeasureDef_594 convexMeasureDef_470 g i).top W := by
  rw [(matrix_linear_ne_zero_lem_40 g i).top, hG.convex_measure_eq_lem_3322 h (matrix_linear_eq_lem_5208 g i)]

theorem convex_measure_eq_lem_4154 : tensorLiouvilleDef_126 (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) =
    -(j * absDef_16 η) := by
  have par := convex_measure_eq_zero_lem_354 (matrix_linear_iff_lem_718 (matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g i)).2)
  rw [ConvexMeasureNs1122.convex_measure_le_lem_3684 (matrix_linear_eq_zero_lem_628 _) (convex_measure_eq_zero_lem_354 (matrix_linear_iff_lem_718 (matrix_linear_ne_zero_lem_406 h hG (matrix_linear_ne_zero_lem_426 g i)).2)) par, convex_measure_eq_lem_500,
    (hG.convex_measure_prop_lem_636 h (matrix_linear_eq_lem_5208 g i)).2.1]
  rw [CoreArithmeticNs3666.ConvexMeasureNs1122, (matrix_linear_ne_zero_lem_40 g i).top, convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W _),
    (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.1 _ (matrix_linear_eq_lem_5208 g i)] at par
  linarith
end MatrixLinearNs580

namespace ConvexMeasureNs1798
variable (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
open MatrixLinearNs580
include h hG

theorem convex_measure_eq_lem_4392 (g : MatrixLinearNs806 p j) (i : ℕ) : O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 g i).top W) =
    (O.G' (matrix_linear_exists_lem g i) ⊞₂ O.Z.F 1 (zmodZmodDef_66 (matrix_linear_exists_lem g i))) ⊞₂ O.matrixLinearDef_1292 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) := by
  have ha := matrix_linear_ne_zero_lem_426 g i
  rw [← O.submodule_zmod_eventually_lem_2 h hG ha, ← convex_measure_eq_lem_4602 h hG]
  refine (O.T.tensor_liouville_eq_lem_688 ?_).2
  filter_upwards [matrix_linear_eventually_lem_10 h hG ha, matrix_linear_eventually_lem_40 h hG ha, convex_measure_eventually_lem_74 h hG g i] with n e₁ e₂ e₃
  rw [convex_measure_eq_lem_4602 h hG, (matrix_linear_ne_zero_lem_40 g i).top, e₁, e₂, e₃, add_zero]

theorem convex_measure_eq_lem_5714 (g : MatrixLinearNs806 p j) (i : ℕ) : O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) =
    O.matrixLinearDef_1292 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) ⊞₂ O.matrixLinearDef_1292 (convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) := by
  have ha := matrix_linear_ne_zero_lem_426 g i
  have hf := matrix_linear_iff_lem_718 (matrix_linear_ne_zero_lem_28 h hG ha).2
  have hC := matrix_linear_iff_lem_718 (matrix_linear_ne_zero_lem_406 h hG ha).2
  have e := convex_measure_eq_lem_6960 hf hC (convex_measure_eq_lem_4602 h hG g i)
  refine (congrArg _ e.symm).trans (O.T.tensor_liouville_eq_lem_688 ?_).2
  filter_upwards [convex_measure_eventually_lem_84 h hG g i, matrix_linear_eventually_lem_40 h hG ha, convex_measure_eventually_lem_74 h hG g i] with n e₁ e₂ e₃
  rw [e, e₁.1, e₁.2 _ hf, e₁.2 _ hC, e₂, e₃]
  ring

theorem convex_measure_eq_lem_2264 (i : ℕ) : O.matrixLinearDef_1292 (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W) =
    O.Z.H 1 (Finsupp.lapply i) ⊞₂ O.matrixLinearDef_336 1 i := by
  have ha := matrix_linear_ne_zero_lem_426 (1 : MatrixLinearNs806 p j) i
  have hf := matrix_linear_ne_zero_lem_28 h hG ha
  have hC := matrix_linear_ne_zero_lem_406 h hG ha
  obtain ⟨-, hN, hon, -⟩ := val_mem_lem ⟨hf.1, matrix_linear_iff_lem_718 hf.2⟩ ⟨hC.1, matrix_linear_iff_lem_718 hC.2⟩ (convex_measure_eq_lem_4602 h hG 1 i)
  have h_le_hyp_10430 := convex_measure_eq_lem_4154 h hG 1 i
  have coreArithmeticDef_2818 : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W) =
      -(j * absDef_16 η) := by
    filter_upwards [convex_measure_eventually_lem_84 h hG 1 i, convex_measure_eventually_lem_74 h hG 1 i] with n e₁ e₂
    rw [e₁.2 _ (matrix_linear_iff_lem_718 hC.2), e₂, zero_sub]
  have coreArithmeticDef_776 : IsMatrixLinearExistsPred62 D η l G (Finsupp.lapply i) =
      G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W) := convex_measure_eq_lem_7048 h hG i
  generalize LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W = v at *
  obtain ⟨iso, add⟩ := O.T.tensor_liouville_eq_lem_688 (u := G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i))) (u' := v) (by
    filter_upwards [convex_measure_eventually_lem_18 h hG (matrix_linear_eventually_lem_150 i), matrix_linear_eventually_lem_122 h hG ha, coreArithmeticDef_2818] with n e₁ e₂ e₃
    rw [← coreArithmeticDef_776, e₁, e₂, e₃, add_neg_cancel])
  have matrix_linear_eq_lem_3368 := O.matrix_linear_eq_lem_804 h hG 1 i
  have h₁ : tensorLiouvilleDef_126 (O.matrixLinearDef_1292 v) (O.G' (matrix_linear_exists_lem 1 i)) = -(j * absDef_16 η) := by
    rw [convex_measure_eq_lem_500, tensorLiouvilleDef_126, O.convex_measure_eq_lem_6682, O.convex_measure_eq_lem_6682, iso]
    exact h_le_hyp_10430
  have h₂ : j * absDef_16 η ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 v) (O.matrixLinearDef_336 1 i) := O.matrix_linear_le_lem_628 h hG 1 i (coreArithmeticDef_2818.mono fun n hn => by
    rw [hn, convex_measure_eq_lem_500, disjoint_eq_zero_lem_6 hN hon (matrix_linear_eventually_lem_6 h hG 1 i _), zero_sub, neg_neg])
  have par : CoreArithmeticNs3666.ConvexMeasureNs1122 (O.G' (matrix_linear_exists_lem 1 i)) (O.matrixLinearDef_336 1 i) (O.matrixLinearDef_1292 v) := le_antisymm (matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 _) (by linarith)
  rw [O.prop_fld_692 _ (matrix_linear_eventually_lem_150 i), coreArithmeticDef_776, add, convex_measure_eq_lem_5090 _ (O.T.matrixLinearDef_1292.convexMeasureDef_370 v)]
  exact (ConvexMeasureNs1122.witt_subspace_prop_lem_2 matrix_linear_eq_lem_3368 par).symm

include hγ
theorem convex_measure_eq_lem_1214 (i i' : ℕ) :
    tensorLiouvilleDef_126 (O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).top W)) (O.Z.F γ (Finsupp.single i' 1)) =
      (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    tensorLiouvilleDef_126 (O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).mvpoly_poly_eq_lem_14 W)) (O.Z.F γ (Finsupp.single i' 1)) =
      -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have ha := matrix_linear_ne_zero_lem_426 (1 : MatrixLinearNs806 p j) i
  have hd : (Finsupp.single i' 1 : ArtinGaloisStruct14 p) ≠ 0 := by simp
  have one : ConvexMeasureNs1140 p 1 := ConvexMeasureNs1140.const 1
  have matrix_linear_eq_zero_lem_1342 := (matrix_linear_eventually_lem_82 h hG 1 i).2
  have IsArtinGaloisLtPred82 : tensorLiouvilleDef_126 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.F 1 (zmodZmodDef_66 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) i))) =
      if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    rw [matrix_linear_ne_zero_lem_858, zmod_eq_lem_800]
    split_ifs with e
    · simp [e, O.Z.lin_indep_integral_zmod_eq_zero_lem_2 hγ one hd]
    · exact O.Z.integral_ne_zero_of_lin_indep_zmod_lem hγ one (lin_indep_zmod_prop_lem_8 (Ne.symm e))
  have coreArithmeticDef_776 : tensorLiouvilleDef_126 (O.Z.F γ (Finsupp.single i' 1)) (O.Z.H 1 (Finsupp.lapply i)) =
      -if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0 := by
    split_ifs with e
    · rw [O.Z.integral_eq_lem_466 hγ one (matrix_linear_eventually_lem_150 i) (by simp [e])]
      simp
    · rw [O.Z.integral_eq_zero_lem_22 hγ one (matrix_linear_eventually_lem_150 i) hd (by simp [e]), neg_zero]
  have h_le_hyp_10430 := ((O.matrix_linear_eq_lem_3346 h hG ha).convex_measure_ne_zero_lem_166 hγ).1 _ hd
  have h_eq_hyp_3680 := (O.matrix_linear_eq_zero_lem_1682 h hG hγ 1 i hd).2
  have abelianHeightsDef_792 := O.matrix_linear_le_lem_2328 h hG hγ (matrix_linear_iff_lem_718 (matrix_linear_ne_zero_lem_406 h hG ha).2) (matrix_linear_eq_zero_lem_1342.mono fun _ hn ComplexAnalyticNs18 hB => (hn ComplexAnalyticNs18 hB).1) hd
  have pf := O.matrix_linear_le_lem_2328 h hG hγ ((closed_abs_eq_lem_8 _).1.box _ (matrix_linear_iff_lem_718 (matrix_linear_ne_zero_lem_28 h hG ha).2) _ (WittSubspaceNs122.matrix_linear_eq_lem_3086 _).2)
    (matrix_linear_eq_zero_lem_1342.mono fun _ hn ComplexAnalyticNs18 hB => (hn ComplexAnalyticNs18 hB).2) hd
  have le := (O.T.tensor_liouville_eventually_lem_72 (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).matrix_linear_eq_lem_3368 (convex_measure_eventually_lem_52 h hG 1 i)).1.convex_measure_iff_lem_230 (O.Z.F γ (Finsupp.single i' 1))
  have top := O.convex_measure_eq_lem_4392 h hG 1 i
  have neg := O.convex_measure_eq_lem_5714 h hG 1 i
  rw [O.convex_measure_eq_lem_2264 h hG] at neg
  rw [convex_measure_eq_lem_500] at h_le_hyp_10430 h_eq_hyp_3680
  generalize O.Z.F γ (Finsupp.single i' 1) = z at *
  have t₁ := convex_measure_le_lem_3684 z (O.G' (matrix_linear_exists_lem 1 i)) (O.Z.F 1 (zmodZmodDef_66 (matrix_linear_exists_lem (1 : MatrixLinearNs806 p j) i)))
  have t₂ := (convex_measure_le_lem_3684 z _ _).trans_eq (congrArg (tensorLiouvilleDef_126 z) top.symm)
  have n₁ := convex_measure_le_lem_3684 z (O.Z.H 1 (Finsupp.lapply i)) (O.matrixLinearDef_336 1 i)
  have n₂ := (convex_measure_le_lem_3684 z _ _).trans_eq (congrArg (tensorLiouvilleDef_126 z) neg.symm)
  rw [convex_measure_eq_lem_500 _ z, convex_measure_eq_lem_500 _ z]
  constructor <;> linarith

theorem mass_2 (g : MatrixLinearNs806 p j) (i i' : ℕ) :
    tensorLiouvilleDef_126 (O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 g i).top W)) (O.Z.F γ (zmodZmodDef_66 (matrix_linear_exists_lem g i'))) = (if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) ∧
    tensorLiouvilleDef_126 (O.matrixLinearDef_1292 ((convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W)) (O.Z.F γ (zmodZmodDef_66 (matrix_linear_exists_lem g i'))) = -(if i = i' then ∫ μ, (γ μ : ℝ) ∂O.Z.m else 0) := by
  have core_arithmetic_eq_lem_17920 : convexMeasureDef_594 convexMeasureDef_470 g i = (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i).move (rho _ convexMeasureDef_470 g) := by simp [convexMeasureDef_594, WittSubspaceNs122.move]
  obtain ⟨top, neg⟩ := WittSubspaceNs122.convex_measure_le_lem_2758 (W := W) (rho _ convexMeasureDef_470 g) (convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) i)
  have act := O.core_arithmetic_eq_lem_21950 h hG hγ g (matrix_linear_ne_zero_lem_426 1 i')
  rw [matrix_linear_ne_zero_lem_858, zmod_eq_lem_800] at act
  rw [core_arithmetic_eq_lem_17920, top, neg, ← convex_measure_eq_lem_3716, ← convex_measure_eq_lem_3716, matrixLinearDef_1292, matrixLinearDef_1292, ← O.T.tendsto_eq_lem_162, ← O.T.tendsto_eq_lem_162, ← act, convex_measure_eq_lem_706, convex_measure_eq_lem_706]
  exact O.convex_measure_eq_lem_1214 h hG hγ i i'
end ConvexMeasureNs1798

end PlacedTensorLiouville.MatrixLinearNs370
