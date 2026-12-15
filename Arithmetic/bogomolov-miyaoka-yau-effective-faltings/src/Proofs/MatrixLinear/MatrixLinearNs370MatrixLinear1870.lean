module

public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearNe

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j d : ℕ}

namespace MatrixLinearNs2036
theorem matrix_linear_prop_lem_1870 [W.IsDense] {I : Finset CombinatoricsGraphNs16} {y : W.M.F} (hy : ConvexMeasureConeNs26 I y) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (convexMeasureDef_424 W I) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) y := CoreArithmeticNs3666.ConvexMeasureNs1122.symm (((disjoint_eq_lem_36 I).polynomial_rings_iff_lem_330 y).1 hy.polynomial_rings_prop_lem_2038)
theorem matrix_linear_eq_zero_lem_628 (I : Finset CombinatoricsGraphNs16) : convexMeasureDef_424 W I ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) = 0 := (convex_measure_eq_lem_5090 _ _).trans (disjoint_eq_lem_36 I)
theorem matrix_linear_eq_lem_3702 [W.IsDense] {I : Finset CombinatoricsGraphNs16} {x y : W.M.F} (hx : ConvexMeasureConeNs26 I x) (hy : ConvexMeasureConeNs26 I y) :
    x ⊞₂ (y ⊞₂ convexMeasureDef_424 W I) = x ⊞₂ y ⊞₂ convexMeasureDef_424 W I := (CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (matrix_linear_eq_zero_lem_628 I) (matrix_linear_prop_lem_1870 hx) (matrix_linear_prop_lem_1870 hy)).symm
theorem matrix_linear_eq_lem_12784 {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {i : ℕ} (hi : i < d) : (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W =
    core_arithmetic_prop_lem_1546 ((Finset.range d).erase i) (fun i' => IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))) ⊞₂ convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) := by
  have names : injDef_114 (p ^ (j + 1)) convexMeasureDef_470 {i} ∪ injDef_114 (p ^ (j + 1)) convexMeasureDef_470 ((Finset.range d).erase i) =
      IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d := by
    rw [← Finset.image_union, ← Finset.insert_eq, Finset.insert_erase (Finset.mem_range.2 hi), IsZmodLePred12]
  rw [← matrix_linear_eq_lem_3336, ← (matrix_linear_eq_lem_4366 (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 (polynomial_rings_le_lem_14 p j) hg)).2, ← convex_measure_eq_lem_3814, ← names,
    ← convex_measure_eq_of_disjoint_lem_68 (disjoint_supp_zmod_subset_lem (by simp)), injDef_114, Finset.image_singleton, WittSubspaceNs122.mvpoly_poly_eq_lem_14, convexMeasureDef_594]

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G) {g : MatrixLinearNs806 p j}
include h hG
theorem zmod_eq_lem_932 {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) : ConvexMeasureConeNs14 (LinearRecurrenceNatNs8 D η l j L) ∧ ConvexMeasureConeNs2 L (LinearRecurrenceNatNs8 D η l j L) :=
  ⟨(hG.convex_measure_eq_lem_7404 h).coreArithmeticDef_824 L hL, (hG.convex_measure_eq_lem_7404 h).eqv.polynomial_rings_exists_lem hL⟩
theorem supp_mem_of_zmod_lem {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) : ConvexMeasureFlatNs L (convexMeasureDef_394 G L) (LinearRecurrenceNatNs8 D η l j L) :=
  ⟨(hG.convex_measure_eq_lem_4822 h).coreArithmeticDef_824 L hL, (zmod_eq_lem_932 h hG hL).1, hG.convex_measure_eq_lem_3322 h hL ▸ convex_measure_eq_lem_3042 hL.1, (hG.convex_measure_eq_lem_4822 h).eqv.polynomial_rings_exists_lem hL,
    (zmod_eq_lem_932 h hG hL).2⟩
theorem matrix_linear_eq_of_supp_lem_16 (g : MatrixLinearNs806 p j) (s : Finset ℕ) {t : Finset ℕ} (ht : ∀ i ∈ s, (matrix_linear_exists_lem g i).support ⊆ t) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s fun i => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ∧
      ConvexMeasureConeNs2 (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)) (core_arithmetic_prop_lem_1546 s fun i => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) :=
  ⟨(sum_mem_lem_718 (Z := fun i => artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (lin_indep_zmod_eq_lem_8 g s) fun i _ => (supp_mem_of_zmod_lem h hG (matrix_linear_eq_lem_2208 g i)).symm).1,
    (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun i hi =>
      (zmod_eq_lem_932 h hG (matrix_linear_eq_lem_2208 g i)).2.mono (combinatorics_graph_eq_lem_6060 (matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 (ht i hi)))⟩
theorem matrix_linear_eq_lem_9114 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : matrixLinearDef_644 G d = core_arithmetic_prop_lem_1546 (Finset.range d) fun i => convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) :=
  (matrix_linear_exists_lem_874 h hG (combinatorics_graph_eq_lem_5020 hg)).trans (convex_measure_eq_lem_5068 fun _ hi => ite_eq_left hi)
theorem matrix_linear_eq_lem_11756 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : matrixLinearDef_644 G d ⊞₂ core_arithmetic_prop_lem_1546 (Finset.range d) (fun i => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) =
    IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) := by
  rw [matrix_linear_eq_lem_9114 h hG hg, matrix_linear_eq_lem_8422 convexMeasureDef_470 hg, (sum_mem_lem_718 (Z := fun i => artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (lin_indep_zmod_eq_lem_8 g _)
    fun i _ => supp_mem_of_zmod_lem h hG (matrix_linear_eq_lem_2208 g i)).2.2]
  exact convex_measure_eq_lem_5068 fun i _ => hG.convex_measure_eq_lem_3322 h (matrix_linear_eq_lem_2208 g i)
theorem matrix_linear_prop_of_submodule_zmod_lem {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) :
    ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) (zmodZmodDef_114 G ComplexAnalyticNs18 d) := (matrix_linear_le_lem_966 h hG hB).2.1.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)
end MatrixLinearNs2036
open MatrixLinearNs2036

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem supp_ne_zero_lem_6 {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) : FilteredRingGrading.ConvexMeasureShiftNs (matrixLinearDef_644 G d) (matrixLinearDef_200 D η l g d) ∧ ConvexMeasureConeNs14 (matrixLinearDef_200 D η l g d) ∧
    ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) (matrixLinearDef_200 D η l g d) ∧
    (∀ ComplexAnalyticNs18 d', ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d → d ≤ d' → FilteredRingGrading.WittSubspacePointsNs4 (matrixLinearDef_644 G d) (matrixLinearDef_200 D η l g d) (zmodZmodDef_114 G ComplexAnalyticNs18 d')) ∧
    ∀ a : IsSubmoduleIffPred42 p j, zmodZmodDef_66 a ≠ 0 → a.support ⊆ Finset.range d →
      FilteredRingGrading.WittSubspacePointsNs4 (matrixLinearDef_644 G d) (matrixLinearDef_200 D η l g d) (G.up (j + 1) (artinGaloisDef_1418 a)) := by
  obtain ⟨cN, cF⟩ := matrix_linear_eq_of_supp_lem_16 h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have hV : ConvexMeasureConeNs14 (matrixLinearDef_644 G d) ∧ (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)).ArtinGaloisNs2186 (matrixLinearDef_644 G d) :=
    ⟨(matrix_linear_le_lem_966 h hG le_rfl).1, matrix_linear_iff_lem_1192.2 (matrix_linear_prop_of_submodule_zmod_lem h hG le_rfl)⟩
  obtain ⟨matrix_linear_eq_lem_3368, coreArithmeticDef_824, on, polynomial_rings_prop_lem_2038⟩ := val_mem_lem hV ⟨cN, matrix_linear_iff_lem_1192.2 (cF.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _))⟩ (matrix_linear_eq_lem_11756 h hG hg)
  rw [matrix_linear_iff_lem_1050] at matrix_linear_eq_lem_3368 coreArithmeticDef_824 on polynomial_rings_prop_lem_2038
  have read := hG.zmod_lt_lem_36 h j.le_succ
  refine ⟨matrix_linear_eq_lem_3368, coreArithmeticDef_824, matrix_linear_iff_lem_1192.1 on, fun ComplexAnalyticNs18 d' hB hd => ?_, fun a ha matrix_det_le_of_cont_lem => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base =>
      refine (polynomial_rings_prop_lem_2038 _ (matrix_linear_iff_lem_1192.2 (matrix_linear_prop_of_submodule_zmod_lem h hG hB))).2 ?_
      rw [matrix_linear_eq_lem_13914, matrix_linear_eq_lem_8780 h hG hB]
      exact le_add_of_nonneg_right ((matrix_linear_le_lem_966 h hG hB).2.2 _ ⟨_, cF⟩)
    | succ d' hd ih =>
      have log_eventually_lem_8 : ConvexMeasureConeNs26 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 {d'}) (G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 d'))) :=
        (read.1.eqv.polynomial_rings_exists_lem (matrix_linear_eq_lem_2208 1 d')).convex_measure_prop_lem_1182 (matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 Finsupp.support_single_subset)
      have off : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)).MatrixLinearNs2764 W (G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 d'))) := by
        rw [WittSubspaceNs122.MatrixLinearNs2764, WittSubspaceNs122.core_arithmetic_le_lem_6, inv_one, one_smul]
        exact log_eventually_lem_8.IsTensorLiouvilleLtPred (disjoint_supp_zmod_subset_lem (by simpa using hd))
      rw [matrix_linear_eq_lem_5720 h hG (hB.trans (supp_iff_lem_18 hd))]
      exact (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (CoreArithmeticNs3666.ConvexMeasureNs1122.box matrix_linear_eq_lem_3368 ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 ih)
        ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (convex_measure_eq_zero_lem_976 matrix_linear_eq_lem_3368 hV ⟨coreArithmeticDef_824, on⟩ off).1))
  · refine (polynomial_rings_prop_lem_2038 _ (matrix_linear_iff_lem_1192.2 ((read.1.eqv.polynomial_rings_exists_lem (submodule_zmod_eq_lem_20 ha)).convex_measure_prop_lem_1182 (matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_470 matrix_det_le_of_cont_lem)))).2 ?_
    rw [matrix_linear_eq_lem_13914, convex_measure_eq_lem_500, matrix_linear_eq_of_supp_lem_30 h hG ha matrix_det_le_of_cont_lem, convex_measure_eq_lem_500, matrixLinearDef_644, matrix_linear_eq_of_supp_lem_6 h hG le_rfl ha matrix_det_le_of_cont_lem]
    exact le_add_of_nonneg_right (convex_measure_le_lem_1746 read.1 read.2.1 (submodule_zmod_eq_lem_20 ha) ⟨_, cF⟩)

theorem MatrixLinearNs2036.matrix_linear_eq_lem_360 {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {i : ℕ} (hi : i < d) : ∃ c : W.M.F,
    ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) c ∧
      convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W = (matrixLinearDef_644 G d ⊞₂ c) ⊞₂ convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) := by
  have u := matrix_linear_eq_lem_2208 g
  have mem := Finset.mem_range.2 hi
  have fixed : ∀ i' ∈ Finset.range d, ∀ y : W.M.F, ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g i')) y → ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) y :=
    fun i' hi' y hy => hy.mono (combinatorics_graph_eq_lem_6060 (matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_470 (hg.2 i' (Finset.mem_range.1 hi'))))
  have h_eq_hyp_6636 : ∀ i', ConvexMeasureFlatNs (artinGaloisDef_1418 (matrix_linear_exists_lem g i')) (convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))) (if i' = i then 0 else LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))) := by
    intro i'
    split_ifs
    exacts [convex_measure_eq_lem_7538 (supp_mem_of_zmod_lem h hG (u i')).coreArithmeticDef_824 (supp_mem_of_zmod_lem h hG (u i')).fix, supp_mem_of_zmod_lem h hG (u i')]
  have prod := (sum_mem_lem_718 (Z := fun i => artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (lin_indep_zmod_eq_lem_8 g (Finset.range d)) fun i' _ => h_eq_hyp_6636 i').2.2
  have flat := convex_measure_eq_lem_4064 (Z := fun i => artinGaloisDef_1418 (matrix_linear_exists_lem g i)) (lin_indep_zmod_eq_lem_8 g (Finset.range d)) fun i' _ =>
    ⟨(h_eq_hyp_6636 i').box, (closed_abs_eq_lem_2 _).1.box _ (h_eq_hyp_6636 i').fix _ (h_eq_hyp_6636 i').fix'⟩
  have IsCombinatoricsGraphLtPred14 : ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) (core_arithmetic_prop_lem_1546 ((Finset.range d).erase i) fun i' => IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))) :=
    (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun i' hi' => fixed i' (Finset.mem_of_mem_erase hi') _ (convex_measure_eq_lem_6708 (u i').1)
  refine ⟨core_arithmetic_prop_lem_1546 (Finset.range d) fun i' => if i' = i then 0 else LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i')),
    (closed_abs_eq_lem_2 _).1.core_arithmetic_prop_lem_1546 fun i' hi' => fixed i' hi' _ (h_eq_hyp_6636 i').fix', ?_⟩
  rw [matrix_linear_eq_lem_12784 hg hi, matrix_linear_eq_lem_3702 ((fixed i mem _ (h_eq_hyp_6636 i).fix).convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _))
    (IsCombinatoricsGraphLtPred14.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)), matrix_linear_eq_lem_9114 h hG hg, prod, flat.erase mem, ite_eq_left rfl, convex_measure_eq_lem_2852]
  refine congrArg (fun y => convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ y ⊞₂ convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) (convex_measure_eq_lem_5068 fun i' hi' => ?_)
  rw [ite_eq_right (Finset.ne_of_mem_erase hi'), hG.convex_measure_eq_lem_3322 h (u i')]

theorem matrix_linear_eventually_lem_82 (g : MatrixLinearNs806 p j) (i : ℕ) :
    FilteredRingGrading.ConvexMeasureShiftNs (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) (convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) ∧
    ∀ᶠ d in atTop, ∀ ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d, tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) = 0 ∧
      tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) = 0 := by
  have u := matrix_linear_eq_lem_2208 g i
  have h_eq_hyp_6636 := supp_mem_of_zmod_lem h hG u
  have is := matrix_linear_ne_zero_lem_40 g i
  have matrix_linear_eq_lem_3368 := (val_mem_lem ⟨h_eq_hyp_6636.val_fld_2454, h_eq_hyp_6636.fix'.on is.ge⟩ ⟨h_eq_hyp_6636.coreArithmeticDef_824, h_eq_hyp_6636.fix.on is.ge⟩
    (by rw [convex_measure_eq_lem_5090, hG.convex_measure_eq_lem_3322 h u, is.top])).1
  refine ⟨matrix_linear_eq_lem_3368, ?_⟩
  filter_upwards [MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, eventually_gt_atTop i] with d hg hi ComplexAnalyticNs18 hB
  obtain ⟨c, hc, e⟩ := matrix_linear_eq_lem_360 h hG hg hi
  have pos := (matrix_linear_le_lem_966 h hG hB).2.2
  have par := matrix_linear_prop_lem_1870 (matrix_linear_prop_of_submodule_zmod_lem h hG hB)
  have h₁ := pos _ (h_eq_hyp_6636.fix'.convex_measure_eq_lem_7594 u.1)
  have h₂ := matrix_linear_eq_lem_3368.convex_measure_iff_lem_230 (zmodZmodDef_114 G ComplexAnalyticNs18 d)
  have h₃ := convex_measure_le_lem_3684 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (matrixLinearDef_644 G d) c
  have h₄ := pos c ⟨_, hc⟩
  have h₅ := CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 (matrix_linear_eq_zero_lem_628 _) (matrix_linear_prop_lem_1870 ((closed_disjoint_abs_exists_lem _).1.box _ (matrix_linear_prop_of_submodule_zmod_lem h hG le_rfl) _
    (hc.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6710 _)))) par
  rw [CoreArithmeticNs3666.ConvexMeasureNs1122, matrix_linear_eq_lem_8780 h hG hB] at par
  rw [← matrixLinearDef_644, ← e] at h₅
  constructor <;> linarith

end PlacedTensorLiouville.MatrixLinearNs370
