module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureEqPart5

import Proofs.MatrixLinear.WittSubspaceNs122MatrixLinearEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (abs_le_lem_2308 abs_prop_lem abs_exists_lem_396 convex_measure_eq_lem_1150 convex_measure_eq_lem_2520 convex_measure_eq_lem_5174)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_zero_lem_1064 convex_measure_eq_zero_lem_734)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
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

namespace MatrixLinearNs580

variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} {Γ : Type} [Group Γ] (a : ConvexMeasureNs1594 Γ M) (g : Γ)

theorem convex_measure_eq_lem_706 (x y : M.F) : tensorLiouvilleDef_126 (a.convexMeasureDef_370 g x) (a.convexMeasureDef_370 g y) = tensorLiouvilleDef_126 x y := convex_measure_eq_lem_2520 _ _ x y

theorem core_arithmetic_eq_of_prime_lem_124 : ConvexMeasureNs372 {x : M.F × M.F | a.convexMeasureDef_370 g x.1 = x.2} := by
  refine ⟨convex_measure_eq_zero_lem_734 _ _, fun c x x' (hx : a.convexMeasureDef_370 g x = x') => hx ▸ convex_measure_eq_zero_lem_1064 _ _ c x,
    fun x x' y y' (hx : a.convexMeasureDef_370 g x = x') (hy : a.convexMeasureDef_370 g y = y') => hx ▸ hy ▸ convex_measure_eq_lem_1150 _ _ x y,
    isClosed_eq ((convex_measure_eq_lem_5174 _ _).continuous.comp continuous_fst) continuous_snd,
    fun N z z' s hz => (convex_measure_prop_lem_1358 p _ _ _ (a.hom g) (a.matrixLinearDef_900 g Unit)).symm.trans
      (convex_measure_eq_zero_lem_892 p _ _ _ _ fun v core_arithmetic_eq_lem_15176 => ?_)⟩
  obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 core_arithmetic_eq_lem_15176
  rw [Function.leftInverse_invFun (linear_recurrence_le_lem p).injective]
  exact hz w hw

end MatrixLinearNs580

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace ConvexMeasureNs1798

variable (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : ConvexMeasureNs1140 p γ)

open MatrixLinearNs580

include h hG

theorem matrix_linear_eq_lem_12112 (g : MatrixLinearNs806 p j) {c : MatrixLinearNs2728 p} (hc : ∀ a, c.1 (zmodZmodDef_66 a) = zmodZmodDef_66 (g.1 a)) {d : ArtinGaloisStruct14 p}
    (hd : d ≠ 0) :
    O.T.b.convexMeasureDef_370 g (O.Z.F 1 d) = O.Z.F 1 (c.1 d) := by
  have hcd : c.1 d ≠ 0 := fun h0 => hd (c.1.injective (h0.trans (map_zero _).symm))
  rw [O.submodule_zmod_ne_zero_fld _ hd, O.submodule_zmod_ne_zero_fld _ hcd, O.T.prop_fld_298 g _ (submodule_zmod_eq_lem_18 h hG d)]
  refine (O.T.abs_eq_zero_lem_146 (submodule_zmod_eq_lem_18 h hG (c.1 d)) ?_).symm
  filter_upwards [MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, submodule_zmod_eventually_lem d] with n hn hB
  rw [convex_measure_eq_lem_3716, matrix_linear_eq_lem_968 h hG hB hn]
  intro a
  rw [← hc a, Submodule.mem_span_singleton, Submodule.mem_span_singleton]
  exact exists_congr fun r => by rw [← map_smul, c.1.injective.eq_iff]

theorem matrix_linear_eq_lem_6932 {g : MatrixLinearNs806 p j} {i : ℕ} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g i) {φ : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ)
    (hi : IsAbsZmodEqZeroPred p i φ) : O.T.b.convexMeasureDef_370 g (O.Z.H 1 φ) = O.Z.H 1 φ := by
  obtain ⟨I, hI, hy⟩ := disjoint_exists_lem_2 h hG hφ hi
  rw [O.prop_fld_692 φ hφ, O.T.tendsto_eq_lem_162, convex_measure_eq_lem_3716, hy _ _ (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 prime_zmod_le_lem_6 hg) hI.symm]

theorem matrix_linear_le_lem_1378 (g : MatrixLinearNs806 p j) (i : ℕ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    0 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_336 g i) (O.Z.F 1 d) := by
  have h_step_hyp_31806 := matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g i)
  have hw := zmod_eq_zero_lem_18 h hG (matrix_linear_ne_zero_lem_426 g i)
  have key : ∀ᶠ n in atTop, dist (convexMeasureDef_164 G g ((Finset.range n).erase i)) (convexMeasureDef_100 G n) = √(j * absDef_16 η) ∧
      dist (convexMeasureDef_164 G g ((Finset.range n).erase i)) (zmodZmodDef_114 G (Submodule.span (ZMod p) {d}) n) ≤
        √(Real.log p + j * absDef_16 η) := by
    filter_upwards [matrix_linear_eventually_lem_68 h hG g i, MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, eventually_gt_atTop i,
      submodule_zmod_eventually_lem d] with n hV hn hi hB
    set x := convexMeasureDef_164 G g ((Finset.range n).erase i)
    have h0 : tensorLiouvilleDef_126 (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) x = 0 := disjoint_eq_zero_lem_6 h_step_hyp_31806.1 (matrix_linear_iff_lem_718 h_step_hyp_31806.2) (matrix_linear_eventually_lem_6 h hG g i _)
    have hxx : norm_integral_eq_of_measurable_lem x ^ 2 = n * (j * absDef_16 η) - j * absDef_16 η := by
      have h_exp_le_hyp_62 := submodule_zmod_le_lem_4 h hG (G := G) n; rw [convex_measure_eq_zero_lem_266, hV, convex_measure_le_lem_3988, h0, hw] at h_exp_le_hyp_62; linarith
    have hxV : tensorLiouvilleDef_126 x (convexMeasureDef_100 G n) = norm_integral_eq_of_measurable_lem x ^ 2 := by
      rw [hV, (abs_exists_lem_396 (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) x).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
        ⟨0, 1, by simp⟩, convex_measure_eq_lem_500, h0, convex_measure_eq_zero_lem_266, zero_add]
    have hsum : (n - 1 : ℝ) * (j * absDef_16 η) ≤ tensorLiouvilleDef_126 (zmodZmodDef_114 G (Submodule.span (ZMod p) {d}) n) x := by
      refine le_trans (le_of_eq ?_) (abs_sum_le_lem_160 _ _ _)
      rw [Finset.sum_congr rfl fun l hl => matrix_linear_eq_of_supp_lem_6 h hG hB (matrix_linear_ne_zero_lem_426 g l)
        (hn.2 l (Finset.mem_range.1 (Finset.mem_of_mem_erase hl))), Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_range.2 hi), Finset.card_range, nsmul_eq_mul,
        Nat.cast_pred (by omega)]
    refine ⟨?_, Real.le_sqrt_of_sq_le (by rw [abs_le_lem_16, hxx, submodule_log_zmod_eq_lem h hG hd hB, convex_measure_eq_lem_500]; linarith)⟩
    rw [← Real.sqrt_sq dist_nonneg, abs_le_lem_16, hxV, ← convex_measure_eq_zero_lem_266 (convexMeasureDef_100 G n), submodule_zmod_le_lem_4 h hG]
    congr 1; linarith
  have hwn : 0 ≤ j * absDef_16 η := hw ▸ sq_nonneg _
  have hsq := pow_le_pow_left₀ dist_nonneg (show dist (O.matrixLinearDef_336 g i) _ ≤ _ from O.submodule_zmod_ne_zero_fld d hd ▸
    O.T.tensor_liouville_le_lem_234 (matrix_linear_eq_lem_4078 h hG g i) (submodule_zmod_eq_lem_18 h hG d) (key.mono fun _ hn => hn.2)) 2
  rw [abs_le_lem_16, show norm_integral_eq_of_measurable_lem (O.matrixLinearDef_336 g i) = _ from O.T.tensor_liouville_eq_lem_952 (matrix_linear_eq_lem_4078 h hG g i)
    (key.mono fun _ hn => hn.1), O.log_eq_lem_126 h hG hd, Real.sq_sqrt hwn,
    Real.sq_sqrt (by positivity)] at hsq
  linarith

include hγ

theorem core_arithmetic_eq_lem_21950 (g : MatrixLinearNs806 p j) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    O.T.b.convexMeasureDef_370 g (O.Z.F γ (zmodZmodDef_66 a)) = O.Z.F γ (zmodZmodDef_66 (g.1 a)) := by
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_11928 g
  obtain ⟨n, hn⟩ := (MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).exists
  have hcone := O.Z.convex_measure_ne_zero_lem_28 O.Z (core_arithmetic_eq_of_prime_lem_124 O.T.b g) c n ?_ ?_ hγ
  · exact hc a ▸ hcone.1 (zmodZmodDef_66 a) ha
  · exact fun d hd => O.matrix_linear_eq_lem_12112 h hG g hc (by rintro rfl; exact hd (by simp [IsSuppSubsetPred2]))
  · intro φ hφ val_fld_1804
    show O.T.b.convexMeasureDef_370 g (O.Z.H 1 φ) = O.Z.H 1 (φ ∘ₗ c.1.symm.toLinearMap)
    rw [matrix_linear_eq_lem_8322 hn hc val_fld_1804]
    exact O.matrix_linear_eq_lem_6932 h hG hn hφ val_fld_1804

theorem matrix_linear_le_of_submodule_zmod_lem {i : ℕ} {u : W.M.F} (hu : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 i) u)
    (hz : ∀ d, ¬ IsSuppSubsetPred2 p i d → ∀ᶠ n in atTop,
      tensorLiouvilleDef_126 (convexMeasureDef_100 G n) u ≤ tensorLiouvilleDef_126 (zmodZmodDef_114 G (Submodule.span (ZMod p) {d}) n) u)
    {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : 0 ≤ tensorLiouvilleDef_126 (O.Z.F γ d) (O.matrixLinearDef_1292 u) := by
  have hcone := O.Z.cone_2 (abs_le_lem_2308 O.T.mass (O.matrixLinearDef_1292 u)) i ?_ ?_ hγ
  · rw [convex_measure_eq_lem_500]; exact hcone.1 d hd
  · exact fun d' hd' =>
      O.matrix_linear_le_of_submodule_zmod_lem_2 h hG (by rintro rfl; exact hd' (by simp [IsSuppSubsetPred2])) (hz d' hd')
  · intro φ hφ val_fld_1804
    show 0 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.Z.H 1 φ)
    rw [O.prop_fld_692 φ hφ]
    obtain ⟨I, hdisj, h_step_hyp_23722⟩ := disjoint_exists_lem_2 h hG hφ val_fld_1804
    have h0 : tensorLiouvilleDef_126 u (IsMatrixLinearExistsPred62 D η l G φ) = 0 :=
      (convex_measure_eq_lem_500 _ _).trans (convex_measure_eq_zero_of_disjoint_lem_2 hdisj.symm (convex_measure_eq_zero_lem_294 h hG hφ).1 h_step_hyp_23722 hu)
    exact h0 ▸ O.convex_measure_le_lem_2178 u (IsMatrixLinearExistsPred62 D η l G φ)

theorem nat_deg_exists_lem_2 {i : ℕ} {u : W.M.F} (hu : ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 i)) u) {d : ArtinGaloisStruct14 p}
    (hd : d ≠ 0) :
    0 ≤ tensorLiouvilleDef_126 (O.Z.F γ d) (O.matrixLinearDef_1292 u) := by
  refine O.matrix_linear_le_of_submodule_zmod_lem h hG hγ (hu.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)) (fun d' hd' => ?_) hd
  obtain ⟨a, rfl⟩ := zmod_exists_lem_34 (j := j) d'
  obtain ⟨g, hga, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := matrix_linear_lt_lem_92 hd'
  filter_upwards [submodule_zmod_eventually_lem_4 h hG (matrix_linear_prop_lem_1592 polynomial_rings_le_of_mvpoly_poly_lem_152 hu)] with n hn
  exact hga ▸ hn.1.ge

theorem matrix_linear_le_lem_2328 {g : MatrixLinearNs806 p j} {i : ℕ} {u : W.M.F} (hu : (convexMeasureDef_594 convexMeasureDef_470 g i).ArtinGaloisNs2186 u)
    (hz : ∀ᶠ n in atTop, ∀ ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p n, tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 n) u = 0) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    0 ≤ tensorLiouvilleDef_126 (O.Z.F γ d) (O.matrixLinearDef_1292 u) := by
  obtain ⟨n, hn, hi⟩ := ((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).and (eventually_gt_atTop i)).exists
  refine O.matrix_linear_le_of_submodule_zmod_lem h hG hγ (matrix_linear_prop_lem_1618 hn hi hu) (fun d' _ => ?_) hd
  filter_upwards [hz, submodule_zmod_eventually_lem d'] with m hm hB
  rw [← matrix_linear_le_lem_1788 h hG, hm _ bot_le, hm _ hB]

theorem matrix_linear_eq_zero_lem_1682 (g : MatrixLinearNs806 p j) (i : ℕ) {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) :
    FilteredRingGrading.WittSubspacePointsNs4 (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_336 g i) (O.Z.F γ d) ∧ tensorLiouvilleDef_126 (O.matrixLinearDef_336 g i) (O.Z.F γ d) = 0 := by
  obtain ⟨h_eq_hyp_3362, hoff⟩ := O.matrix_linear_eq_zero_lem_436 h hG g i
  have h_step_hyp_54034 := O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_426 g i)
  obtain ⟨n, hn, core_arithmetic_prop_lem_2620⟩ := ((MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g).and (eventually_gt_atTop i)).exists
  have hcone := O.Z.cone_2 (abs_prop_lem O.T.mass h_eq_hyp_3362) n ?_ ?_ hγ
  · refine ⟨hcone.1 d hd, ?_⟩
    have h0 := (h_step_hyp_54034.convex_measure_ne_zero_lem_166 hγ).1 d hd
    rw [convex_measure_eq_lem_500] at h0 ⊢
    linarith [(h_eq_hyp_3362.polynomial_rings_iff_lem_330 _).1 (hcone.1 d hd)]
  · intro d' hd'
    have core_arithmetic_exists_lem_828 : d' ≠ 0 := by rintro rfl; exact hd' (by simp [IsSuppSubsetPred2])
    have h0 := (h_step_hyp_54034.convex_measure_ne_zero_lem_166 ConvexMeasureNs524.convex_measure_eq_lem_5646).1 d' core_arithmetic_exists_lem_828
    have h1 := O.matrix_linear_le_lem_1378 h hG g i core_arithmetic_exists_lem_828
    rw [convex_measure_eq_lem_500] at h0 h1
    exact (h_eq_hyp_3362.polynomial_rings_iff_lem_330 _).2 (by linarith [h_eq_hyp_3362.convex_measure_iff_lem_230 (O.Z.F 1 d')])
  · intro φ hφ val_fld_1804
    show FilteredRingGrading.WittSubspacePointsNs4 (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_336 g i) (O.Z.H 1 φ)
    rw [O.prop_fld_692 φ hφ]
    obtain ⟨I, hdisj, h_step_hyp_23722⟩ := disjoint_exists_lem_2 h hG hφ val_fld_1804
    exact (hoff _ (matrix_linear_prop_of_disjoint_lem hn core_arithmetic_prop_lem_2620 hdisj h_step_hyp_23722)).1

end ConvexMeasureNs1798

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
