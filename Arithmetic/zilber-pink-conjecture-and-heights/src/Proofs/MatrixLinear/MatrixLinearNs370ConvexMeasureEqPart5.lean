module

public import Proofs.MatrixLinear.CombinatoricsGraphNs618ConvexMeasureNs1798
import Proofs.MatrixLinear.WittSubspaceNs122MatrixLinearEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (disjoint_eq_zero_lem_6 tensor_liouville_eventually_lem_46)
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
variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace ConvexMeasureNs1798
variable (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {γ : ℝ → ℝ≥0}
  (hγ : ConvexMeasureNs1140 p γ)
open MatrixLinearNs580

private theorem convex_measure_eq_lem_5946 (x y : W.M.F) : tensorLiouvilleDef_126 (x ⊞₂ y) x = norm_integral_eq_of_measurable_lem x ^ 2 + tensorLiouvilleDef_126 x y := by
  rw [convex_measure_eq_lem_500, tensorLiouvilleDef_126, convex_measure_le_lem_3988, convex_measure_le_lem_3588]; ring
omit [W.IsDense] in
theorem convex_measure_eq_lem_6682 (u : W.M.F) : norm_integral_eq_of_measurable_lem (O.matrixLinearDef_1292 u) = norm_integral_eq_of_measurable_lem u :=
  O.T.matrixLinearDef_1292.convex_measure_eq_lem_6048 u
omit [W.IsDense] in
theorem convex_measure_le_lem_2178 (u u' : W.M.F) : tensorLiouvilleDef_126 u u' ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.matrixLinearDef_1292 u') :=
  O.T.matrixLinearDef_1292.convex_measure_iff_lem_230 u u'
include h hG
theorem matrix_linear_le_of_submodule_zmod_lem_2 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) u ≤ tensorLiouvilleDef_126 (zmodZmodDef_114 G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.Z.F 1 d) := by
  rw [convex_measure_eq_lem_500, O.submodule_zmod_ne_zero_fld d hd]
  exact O.T.tensor_liouville_le_lem_168 (submodule_zmod_eq_lem_18 h hG d) u (hu.mono fun n hn => sub_nonneg.2 hn)
theorem log_eq_lem_126 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : norm_integral_eq_of_measurable_lem (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.submodule_zmod_ne_zero_fld d hd, O.T.tensor_liouville_eq_lem_952 (submodule_zmod_eq_lem_18 h hG d) (r := √(Real.log p)),
    Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [submodule_zmod_eventually_lem d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, abs_le_lem_16, submodule_log_zmod_eq_lem h hG hd hn, ← convex_measure_eq_zero_lem_266, submodule_zmod_le_lem_4 h hG n, convex_measure_eq_lem_500,
    matrix_linear_le_lem_306 h hG hn]
  ring_nf
theorem log_ne_zero_lem : O.Z.m.real Set.univ = Real.log p := by
  have e := O.Z.lin_indep_integral_zmod_eq_zero_lem_2 (ConvexMeasureNs1140.const 1) (ConvexMeasureNs1140.const 1) (matrix_linear_ne_zero_lem_426 (1 : MatrixLinearNs806 p j) 0)
  erw [convex_measure_eq_zero_lem_266, O.log_eq_lem_126 h hG (matrix_linear_ne_zero_lem_426 _ 0)] at e
  simp [e, Measure.real]
theorem matrix_linear_eq_lem_3346 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : O.Z.ConvexMeasureNs1268 (O.G' a) := by
  refine O.Z.convex_measure_prop_lem_204 (fun d hd => O.matrix_linear_le_of_submodule_zmod_lem_2 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [matrix_linear_eventually_lem_122 h hG ha, submodule_zmod_eventually_lem d, supp_eventually_lem_10 a] with n e hn hs
    exact (e.trans (matrix_linear_eq_of_supp_lem_6 h hG hn ha hs).symm).le
  obtain ⟨n, hn⟩ := eventually_atTop.1 (hφ.2.and (supp_eventually_lem_10 a))
  have hs := (hn n le_rfl).2
  obtain ⟨matrix_linear_eq_lem_3368, -, -, -, h_step_hyp_8276⟩ := supp_ne_zero_lem_6 h hG (MatrixLinearNs2036.matrix_linear_le_lem_66 n)
  have := (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (h_step_hyp_8276 a ha hs)
  rw [matrixLinearDef_644, convex_measure_eq_lem_500 _ (zmodZmodDef_114 G _ n), matrix_linear_eq_of_supp_lem_6 h hG le_rfl ha hs] at this
  rw [O.prop_fld_692 φ hφ, convex_measure_eq_lem_4614 h hG hφ fun i hi => (hn i hi).1, matrixLinearDef_254]
  refine le_trans ?_ ((convex_measure_le_lem_3684 _ _ _).trans (O.convex_measure_le_lem_2178 _ _))
  rw [convex_measure_eq_lem_500, matrix_linear_eq_of_supp_lem_6 h hG inf_le_right ha hs]
  linarith
theorem matrix_linear_eq_lem_10584 {y : W.M.F} (hy : MatrixLinearNs1824 p j y) : O.Z.ConvexMeasureNs1268 (O.matrixLinearDef_1292 y) := by
  obtain ⟨I, hI, hoff⟩ := hy
  have norm_exists_of_closed_lem : ∀ n, Disjoint (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 n) I := fun n =>
    Finset.disjoint_left.2 (by simp [IsZmodLePred12, hoff])
  refine O.Z.convex_measure_prop_lem_204 (fun d hd => O.matrix_linear_le_of_submodule_zmod_lem_2 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [submodule_zmod_eventually_lem d] with n hn
    rw [← matrix_linear_le_lem_1788 h hG,
      convex_measure_eq_zero_of_disjoint_lem_2 (norm_exists_of_closed_lem n) (matrix_linear_le_lem_966 h hG bot_le).1 (MatrixLinearNs2036.matrix_linear_prop_of_submodule_zmod_lem h hG bot_le) hI,
      convex_measure_eq_zero_of_disjoint_lem_2 (norm_exists_of_closed_lem n) (matrix_linear_le_lem_966 h hG hn).1 (MatrixLinearNs2036.matrix_linear_prop_of_submodule_zmod_lem h hG hn) hI]
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 hφ.2
  rw [O.prop_fld_692 φ hφ, convex_measure_eq_lem_500]
  exact (convex_measure_eq_zero_of_disjoint_lem_2 (norm_exists_of_closed_lem d₀) (convex_measure_eq_zero_lem_294 h hG hφ).1 ((convex_measure_eq_zero_lem_294 h hG hφ).2 _ fun i hi =>
    hd₀ i (by simpa using hi)) hI).ge.trans (O.convex_measure_le_lem_2178 _ _)
theorem matrix_linear_eq_lem_804 (g : MatrixLinearNs806 p j) (i : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_336 g i) := by
  have hV := matrix_linear_eventually_lem_68 h hG g i
  have core_arithmetic_mem_lem_248 : ConvexMeasureNs1540 (convexMeasureDef_100 G) fun n => convexMeasureDef_164 G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) :=
    (tensor_liouville_eventually_lem_46 (convexMeasureDef_100 G) 0).congr (hV.mono fun n hn => by rw [convex_measure_eq_lem_2438, hn, convex_measure_eq_lem_5090])
  rw [FilteredRingGrading.ConvexMeasureShiftNs, matrixLinearDef_336, convex_measure_eq_lem_5090, O.T.tensor_liouville_eq_lem_222 (matrix_linear_eq_lem_4078 h hG g i) core_arithmetic_mem_lem_248 (hV.mono fun n hn => by
    rw [convex_measure_eq_lem_5090, hn, convex_measure_eq_zero_lem_266, convex_measure_le_lem_3988, convex_measure_eq_lem_5946, convex_measure_eq_lem_5090, convex_measure_eq_lem_5946, convex_measure_eq_lem_500]; ring),
    ← O.T.tensor_liouville_eq_zero_lem_74]
  exact O.T.abs_eq_zero_lem_146 core_arithmetic_mem_lem_248 (hV.mono fun n hn => (convex_measure_eq_lem_5090 _ _).trans hn.symm)
theorem matrix_linear_le_lem_628 (g : MatrixLinearNs806 p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ tensorLiouvilleDef_126 (convexMeasureDef_164 G g ((Finset.range n).erase i)) u - tensorLiouvilleDef_126 (convexMeasureDef_100 G n) u) :
    r ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.matrixLinearDef_336 g i) := by
  rw [convex_measure_eq_lem_500, matrixLinearDef_336]
  exact O.T.tensor_liouville_le_lem_168 (matrix_linear_eq_lem_4078 h hG g i) u hu
theorem matrix_linear_eq_zero_lem_436 (g : MatrixLinearNs806 p j) (i : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_336 g i) ∧
    ∀ u, (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W u →
      FilteredRingGrading.WittSubspacePointsNs4 (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_336 g i) (O.matrixLinearDef_1292 u) ∧ tensorLiouvilleDef_126 (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_1292 u) = 0 := by
  have matrix_linear_eq_lem_3368 := O.matrix_linear_eq_lem_804 h hG g i
  refine ⟨matrix_linear_eq_lem_3368, fun u hu => ?_⟩
  have h_eq_hyp_696 := matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g i)
  have h₁ := (disjoint_eq_zero_lem_6 h_eq_hyp_696.1 (matrix_linear_iff_lem_718 h_eq_hyp_696.2) hu).ge.trans (O.convex_measure_le_lem_2178 _ u)
  have h₂ := O.matrix_linear_le_lem_628 h hG g i ((submodule_zmod_eventually_lem_4 h hG hu).mono fun n hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 (O.matrixLinearDef_1292 u)
  rw [convex_measure_eq_lem_500] at h₃
  exact ⟨(matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (by rw [convex_measure_eq_lem_500]; linarith), by linarith⟩
theorem submodule_zmod_eventually_lem_2 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : O.matrixLinearDef_1292 (convexMeasureDef_394 G (artinGaloisDef_1418 a)) = O.G' a ⊞₂ O.Z.F 1 (zmodZmodDef_66 a) := by
  obtain ⟨g, rfl⟩ := matrix_linear_eq_lem_1358 ha
  have key : ∀ᶠ n in atTop, convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) ⊞₂ convexMeasureDef_100 G n =
      zmodZmodDef_114 G (Submodule.span (ZMod p) {zmodZmodDef_66 (matrix_linear_exists_lem g 0)}) n ⊞₂ G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) := by
    filter_upwards [matrix_linear_eventually_lem_128 h hG g, MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, eventually_gt_atTop 0] with n hV hg h0
    have h_deriv_hyp_28 := Finset.mem_range.2 h0
    erw [matrix_linear_exists_lem_874 h hG (g := g) (s := {0}) ⟨hg, by simpa using h0, by simp⟩, MatrixLinearNs2036.matrix_linear_mem_lem_286,
      hV.2, convexMeasureDef_164,
      convex_measure_eq_lem_5090, (MatrixLinearNs2036.convex_measure_eq_lem_6024 (MatrixLinearNs2036.lin_indep_zmod_eq_lem_8 g _)
        (fun k _ => MatrixLinearNs2036.artin_galois_mem_lem_414 h hG (c := False) (MatrixLinearNs2036.matrix_linear_eq_lem_2208 g k)) h_deriv_hyp_28
        (MatrixLinearNs2036.matrix_linear_eq_lem_1246 h hG (c' := True) (MatrixLinearNs2036.matrix_linear_eq_lem_2208 g 0))).2,
      (MatrixLinearNs2036.convex_measure_eq_lem_6024 (MatrixLinearNs2036.lin_indep_zmod_eq_lem_8 g _)
        (fun k _ => MatrixLinearNs2036.artin_galois_mem_lem_414 h hG (c := k ∈ ({0} : Finset ℕ))
          (MatrixLinearNs2036.matrix_linear_eq_lem_2208 g k)) h_deriv_hyp_28
        (MatrixLinearNs2036.matrix_linear_eq_lem_1246 h hG (c' := False) (MatrixLinearNs2036.matrix_linear_eq_lem_2208 g 0))).2]
    exact convex_measure_eq_lem_5068 fun k _ => by split_ifs <;> simp_all [MatrixLinearNs2036.IsConvexMeasureExistsPred2, convex_measure_eq_lem_5090]
  have e := O.T.tensor_liouville_eq_lem_222 (submodule_zmod_eq_lem_18 h hG (zmodZmodDef_66 (matrix_linear_exists_lem g 0))) ((tensor_liouville_eventually_lem_46 _ _).congr key) (by
    filter_upwards [key, submodule_zmod_eventually_lem (zmodZmodDef_66 (matrix_linear_exists_lem g 0)), matrix_linear_eventually_lem_40 h hG ha, matrix_linear_eventually_lem_122 h hG ha]
      with n hk hB e₁ e₂
    rw [← hk, convex_measure_eq_lem_5090 _ (convexMeasureDef_100 G n), convex_measure_eq_lem_500, convex_measure_eq_lem_5946, ← convex_measure_eq_zero_lem_266, submodule_zmod_le_lem_4 h hG n, e₁,
      matrix_linear_le_lem_306 h hG hB, e₂])
  rw [O.submodule_zmod_ne_zero_fld _ ha, convex_measure_eq_lem_5090, e, ← O.T.abs_eq_zero_lem_146 (tensor_liouville_eventually_lem_46 _ _) key]
  exact O.T.log_height_finrank_ne_zero_of_mvpoly_poly_lem _
end ConvexMeasureNs1798

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
