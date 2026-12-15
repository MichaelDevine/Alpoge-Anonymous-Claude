module

public import Proofs.MatrixLinear.MatrixLinearNs370ConvexMeasureNs1798
import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearEqPart3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}
variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

namespace ConvexMeasureNs1798
variable (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
open MatrixLinearNs580

omit [W.IsDense] in
theorem convex_measure_eq_lem_6682 (u : W.M.F) : norm_integral_eq_of_measurable_lem (O.matrixLinearDef_1292 u) = norm_integral_eq_of_measurable_lem u := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ u u).2
omit [W.IsDense] in
theorem convex_measure_le_lem_2178 (u u' : W.M.F) : tensorLiouvilleDef_126 u u' ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.matrixLinearDef_1292 u') := (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ u u').1

include h hG
theorem matrix_linear_le_of_submodule_zmod_lem_2 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) {u : W.M.F}
    (hu : ∀ᶠ n in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G n) u ≤ tensorLiouvilleDef_126 (zmodZmodDef_114 G (Submodule.span (ZMod p) {d}) n) u) :
    0 ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.Z.F 1 d) := by
  rw [O.submodule_zmod_ne_zero_fld d hd, convex_measure_eq_lem_500]
  exact O.T.tensor_liouville_le_lem_168 (submodule_zmod_eq_lem_18 h hG d) u (hu.mono fun _ => sub_nonneg.2)

theorem log_eq_lem_126 {d : ArtinGaloisStruct14 p} (hd : d ≠ 0) : norm_integral_eq_of_measurable_lem (O.Z.F 1 d) ^ 2 = Real.log p := by
  rw [O.submodule_zmod_ne_zero_fld d hd, O.T.tensor_liouville_eq_lem_952 (submodule_zmod_eq_lem_18 h hG d) (r := √(Real.log p)), Real.sq_sqrt (Real.log_natCast_nonneg p)]
  filter_upwards [submodule_zmod_eventually_lem d] with n hn
  rw [← Real.sqrt_sq dist_nonneg, abs_le_lem_16, submodule_log_zmod_eq_lem h hG hd hn, ← convex_measure_eq_zero_lem_266, submodule_zmod_le_lem_4 h hG, convex_measure_eq_lem_500, matrix_linear_le_lem_306 h hG hn]
  congr 1
  ring

theorem log_ne_zero_lem : O.Z.m.real Set.univ = Real.log p := by
  have hd : (Finsupp.single 0 1 : ArtinGaloisStruct14 p) ≠ 0 := by simp
  have := O.Z.lin_indep_integral_zmod_eq_zero_lem_2 (γ := 1) (γ' := 1) (ConvexMeasureNs1140.const 1) (ConvexMeasureNs1140.const 1) hd
  rw [convex_measure_eq_zero_lem_266, O.log_eq_lem_126 h hG hd] at this
  simp [this]

theorem matrix_linear_eq_lem_3346 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : O.Z.ConvexMeasureNs1268 (O.G' a) := by
  refine O.Z.convex_measure_prop_lem_204 (fun d hd => O.matrix_linear_le_of_submodule_zmod_lem_2 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [submodule_zmod_eventually_lem d, supp_eventually_lem_10 a, matrix_linear_eventually_lem_122 h hG ha] with n hn ha' e
    rw [e, matrix_linear_eq_of_supp_lem_6 h hG hn ha ha']
  · obtain ⟨n, hn, ha'⟩ := ((MatrixLinearNs2146.matrix_linear_eventually_lem hφ).and (supp_eventually_lem_10 a)).exists
    have one : MatrixLinearDigitsNs.ArtinGaloisNs846 (1 : MatrixLinearNs806 p j) n :=
      ⟨fun _ _ => rfl, fun k hk => Finsupp.support_single_subset.trans (by simpa using hk)⟩
    obtain ⟨matrix_linear_eq_lem_3368, -, -, -, polynomial_rings_prop_lem_2038⟩ := supp_ne_zero_lem_6 h hG one
    have e := (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (polynomial_rings_prop_lem_2038 a ha ha')
    have e₁ : tensorLiouvilleDef_126 (G.up (j + 1) (artinGaloisDef_1418 a)) (matrixLinearDef_644 G n) = j * absDef_16 η := by rw [convex_measure_eq_lem_500, matrixLinearDef_644, matrix_linear_eq_of_supp_lem_6 h hG le_rfl ha ha']
    have e₂ : tensorLiouvilleDef_126 (G.up (j + 1) (artinGaloisDef_1418 a)) (zmodZmodDef_114 G (LinearMap.ker φ ⊓ MatrixLinearNs2008 p n) n) = j * absDef_16 η := by
      rw [convex_measure_eq_lem_500, matrix_linear_eq_of_supp_lem_6 h hG inf_le_right ha ha']
    rw [O.prop_fld_692 φ hφ, convex_measure_eq_lem_4614 h hG hφ hn]
    refine le_trans (le_trans ?_ (convex_measure_le_lem_3684 _ _ _)) (O.convex_measure_le_lem_2178 _ _)
    linarith

theorem matrix_linear_eq_lem_10584 {y : W.M.F} (hy : MatrixLinearNs1824 p j y) : O.Z.ConvexMeasureNs1268 (O.matrixLinearDef_1292 y) := by
  obtain ⟨I, hI, hn⟩ := hy
  have lin_indep_submodule_disjoint_exists_lem : ∀ s : Finset ℕ, Disjoint (s.image fun i => val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 i)) I := fun s => by
    rw [Finset.disjoint_left]
    intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    exact hn _
  have zero : ∀ n, ∀ ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p n, tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 n) y = 0 := fun n ComplexAnalyticNs18 hB =>
    convex_measure_eq_zero_of_disjoint_lem_2 (lin_indep_submodule_disjoint_exists_lem _) (matrix_linear_le_lem_966 h hG hB).1 ((matrix_linear_le_lem_966 h hG hB).2.1.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)) hI
  refine O.Z.convex_measure_prop_lem_204 (fun d hd => O.matrix_linear_le_of_submodule_zmod_lem_2 h hG hd ?_) fun φ hφ => ?_
  · filter_upwards [submodule_zmod_eventually_lem d] with n hn
    rw [← matrix_linear_le_lem_1788 h hG, zero n _ hn, zero n _ bot_le]
  · obtain ⟨n, hn⟩ := (MatrixLinearNs2146.matrix_linear_eventually_lem hφ).exists
    have on := (convex_measure_eq_zero_lem_294 h hG hφ).2 (Finset.range n) fun i hi => hn i (by simpa using hi)
    rw [O.prop_fld_692 φ hφ, convex_measure_eq_lem_500]
    exact (convex_measure_eq_zero_of_disjoint_lem_2 (lin_indep_submodule_disjoint_exists_lem _) (convex_measure_eq_zero_lem_294 h hG hφ).1 on hI).ge.trans (O.convex_measure_le_lem_2178 _ _)

theorem matrix_linear_eq_lem_804 (g : MatrixLinearNs806 p j) (i : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_336 g i) := by
  have hG' := matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g i)
  have h_step_hyp_12790 : ConvexMeasureNs1540 (convexMeasureDef_100 G) (convexMeasureDef_100 G) := (tensor_liouville_eventually_lem_46 (convexMeasureDef_100 G) 0).congr (Eventually.of_forall fun _ => convex_measure_eq_lem_2438 _)
  have e : ∀ᶠ n in atTop, convexMeasureDef_100 G n = convexMeasureDef_164 G g ((Finset.range n).erase i) ⊞₂ G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) :=
    (matrix_linear_eventually_lem_68 h hG g i).mono fun _ hn => hn.trans (convex_measure_eq_lem_5090 _ _)
  rw [FilteredRingGrading.ConvexMeasureShiftNs, convex_measure_eq_lem_5090, matrixLinearDef_336, O.T.tensor_liouville_eq_lem_222 (matrix_linear_eq_lem_4078 h hG g i) (h_step_hyp_12790.congr e), ← O.T.abs_eq_zero_lem_146 h_step_hyp_12790 e,
    O.T.tensor_liouville_eq_zero_lem_74]
  refine e.mono fun n hn => ?_
  rw [hn]
  exact (abs_exists_lem_396 (convexMeasureDef_164 G g ((Finset.range n).erase i)) (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i)))).add _ ⟨1, 0, by simp⟩ _
    ⟨0, 1, by simp⟩ _ ⟨1, 1, by simp⟩

theorem matrix_linear_le_lem_628 (g : MatrixLinearNs806 p j) (i : ℕ) {u : W.M.F} {r : ℝ}
    (hu : ∀ᶠ n in atTop, r ≤ tensorLiouvilleDef_126 (convexMeasureDef_164 G g ((Finset.range n).erase i)) u - tensorLiouvilleDef_126 (convexMeasureDef_100 G n) u) :
    r ≤ tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.matrixLinearDef_336 g i) := by
  rw [convex_measure_eq_lem_500]
  exact O.T.tensor_liouville_le_lem_168 (matrix_linear_eq_lem_4078 h hG g i) u hu

theorem matrix_linear_eq_zero_lem_436 (g : MatrixLinearNs806 p j) (i : ℕ) : FilteredRingGrading.ConvexMeasureShiftNs (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_336 g i) ∧
    ∀ u, (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W u → FilteredRingGrading.WittSubspacePointsNs4 (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_336 g i) (O.matrixLinearDef_1292 u) ∧ tensorLiouvilleDef_126 (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_1292 u) = 0 := by
  have matrix_linear_eq_lem_3368 := O.matrix_linear_eq_lem_804 h hG g i
  refine ⟨matrix_linear_eq_lem_3368, fun u hu => ?_⟩
  have hG' := matrix_linear_prop_lem_2292 h hG (matrix_linear_ne_zero_lem_426 g i)
  have h₁ : 0 ≤ tensorLiouvilleDef_126 (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_1292 u) := (disjoint_eq_zero_lem_6 hG'.1 (matrix_linear_iff_lem_718 hG'.2) hu).ge.trans (O.convex_measure_le_lem_2178 _ _)
  have h₂ := O.matrix_linear_le_lem_628 h hG g i ((submodule_zmod_eventually_lem_4 h hG hu).mono fun _ hn => (sub_eq_zero.2 hn.2).ge)
  have h₃ := matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 (O.matrixLinearDef_1292 u)
  rw [matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330, convex_measure_eq_lem_500 (O.G' _)] at *
  constructor <;> linarith

theorem submodule_zmod_eventually_lem_2 {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) : O.matrixLinearDef_1292 (convexMeasureDef_394 G (artinGaloisDef_1418 a)) = O.G' a ⊞₂ O.Z.F 1 (zmodZmodDef_66 a) := by
  have e : ∀ᶠ n in atTop, convexMeasureDef_394 G (artinGaloisDef_1418 a) ⊞₂ convexMeasureDef_100 G n =
      zmodZmodDef_114 G (Submodule.span (ZMod p) {zmodZmodDef_66 a}) n ⊞₂ G.up (j + 1) (artinGaloisDef_1418 a) :=
    (supp_eventually_lem_10 a).mono fun _ => submodule_zmod_eq_of_supp_lem h hG ha
  rw [convex_measure_eq_lem_5090, O.submodule_zmod_ne_zero_fld _ ha, O.T.tensor_liouville_eq_lem_222 (submodule_zmod_eq_lem_18 h hG _) ((tensor_liouville_eventually_lem_46 _ _).congr e), ← O.T.abs_eq_zero_lem_146 (tensor_liouville_eventually_lem_46 _ _) e,
    ← O.T.log_height_finrank_ne_zero_of_mvpoly_poly_lem]
  filter_upwards [e, matrix_linear_eventually_lem_40 h hG ha, matrix_linear_eventually_lem_122 h hG ha, submodule_zmod_eventually_lem (zmodZmodDef_66 a)] with n hn hf hG' hB
  rw [← hn, hG', matrix_linear_le_lem_306 h hG hB, (abs_exists_lem_396 (convexMeasureDef_394 G (artinGaloisDef_1418 a)) (convexMeasureDef_100 G n)).add _ ⟨1, 0, by simp⟩ _ ⟨0, 1, by simp⟩ _
    ⟨0, 1, by simp⟩, hf, submodule_zmod_le_lem_4 h hG, add_comm]
end ConvexMeasureNs1798

end PlacedTensorLiouville.MatrixLinearNs370
