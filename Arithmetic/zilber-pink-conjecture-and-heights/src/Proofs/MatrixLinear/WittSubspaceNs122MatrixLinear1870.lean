module

public import Proofs.MatrixLinear.MatrixLinearNs370MatrixLinearNePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (MatrixLinearNs2764)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 (convex_measure_prop_of_disjoint_lem_6)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2 (IsTensorLiouvilleLtPred)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs2
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22 (core_arithmetic_prop_lem_1546)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs22
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_mem_lem_294 convex_measure_eq_lem_5106)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036.ConvexMeasureFlatNs
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036.ConvexMeasureFlatNs (symm)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036.ConvexMeasureFlatNs
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036 (convex_measure_eq_lem_7538)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036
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

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j d : ℕ}

namespace MatrixLinearNs2036
open _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearNs2036

theorem matrix_linear_prop_lem_1870 [W.IsDense] {I : Finset CombinatoricsGraphNs16} {y : W.M.F} (hy : ConvexMeasureConeNs26 I y) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (convexMeasureDef_424 W I) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I)) y := by
  have hk := WittSubspaceNs122.convex_measure_eq_lem_4804 (W := W) (matrix_linear_iff_lem_1192.2 hy)
  rw [matrix_linear_eq_lem_13914, matrix_linear_iff_lem_1050] at hk
  exact ((disjoint_eq_lem_36 I).convex_measure_iff_lem_44.1 hk).symm

theorem matrix_linear_eq_zero_lem_628 (I : Finset CombinatoricsGraphNs16) : convexMeasureDef_424 W I ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 I) = 0 :=
  (disjoint_eq_lem_36 I).symm

theorem matrix_linear_eq_lem_3702 [W.IsDense] {I : Finset CombinatoricsGraphNs16} {x y : W.M.F} (hx : ConvexMeasureConeNs26 I x)
    (hy : ConvexMeasureConeNs26 I y) : x ⊞₂ (y ⊞₂ convexMeasureDef_424 W I) = x ⊞₂ y ⊞₂ convexMeasureDef_424 W I :=
  (CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (matrix_linear_eq_zero_lem_628 I) (matrix_linear_prop_lem_1870 hx) (matrix_linear_prop_lem_1870 hy)).symm

theorem matrix_linear_eq_lem_12784 {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {i : ℕ} (hi : i < d) : (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W =
    core_arithmetic_prop_lem_1546 ((Finset.range d).erase i) (fun i' => IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))) ⊞₂
      convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) := by
  have hq := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow j.succ_ne_zero p)
  have hdis : Disjoint ({val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 i)} : Finset CombinatoricsGraphNs16)
      (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 ((Finset.range d).erase i)) := by
    rw [Finset.disjoint_singleton_left, injDef_114, Finset.mem_image]
    rintro ⟨a, ha, e⟩
    exact (Finset.mem_erase.1 ha).1 (convexMeasureDef_470.injective (by simpa [val_iff_lem_8] using congrArg Prod.snd e))
  have h_nat_deg_hyp_74 : ({val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 i)} : Finset CombinatoricsGraphNs16) ∪
      injDef_114 (p ^ (j + 1)) convexMeasureDef_470 ((Finset.range d).erase i) = IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d := by
    rw [← Finset.insert_eq, IsZmodLePred12]
    conv_rhs => rw [← Finset.insert_erase (Finset.mem_range.2 hi)]
    rw [Finset.image_insert]
  show (rho _ convexMeasureDef_470 g) • convexMeasureDef_424 W {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 i)} = _
  rw [convex_measure_eq_of_disjoint_lem_68 hdis, h_nat_deg_hyp_74, convex_measure_eq_lem_3814, matrix_linear_eq_lem_3336]
  exact congrArg _ (ConvexMeasureNs524.matrix_linear_eq_lem_4152 (matrix_linear_eq_of_zmod_lem_96 convexMeasureDef_470 hq hg))

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j}
  (hG : CoreArithmeticNs3170 D η l j G) {g : MatrixLinearNs806 p j}

include h hG

theorem zmod_eq_lem_932 {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    ConvexMeasureConeNs14 (LinearRecurrenceNatNs8 D η l j L) ∧ ConvexMeasureConeNs2 L (LinearRecurrenceNatNs8 D η l j L) :=
  ⟨(CoreArithmeticNs3170.convex_measure_eq_lem_7404 h hG).coreArithmeticDef_824 L hL, Eqv.polynomial_rings_exists_lem (CoreArithmeticNs3170.convex_measure_eq_lem_7404 h hG).eqv hL⟩

theorem supp_mem_of_zmod_lem {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) : ConvexMeasureFlatNs L (convexMeasureDef_394 G L) (LinearRecurrenceNatNs8 D η l j L) :=
  ⟨(CoreArithmeticNs3170.convex_measure_eq_lem_4822 h hG).coreArithmeticDef_824 L hL, (zmod_eq_lem_932 h hG hL).1,
    by rw [CoreArithmeticNs3170.convex_measure_eq_lem_3322 h hG hL]; exact convex_measure_eq_lem_1964.coreArithmeticDef_824 L hL, Eqv.polynomial_rings_exists_lem (CoreArithmeticNs3170.convex_measure_eq_lem_4822 h hG).eqv hL,
    (zmod_eq_lem_932 h hG hL).2⟩

theorem matrix_linear_eq_of_supp_lem_16 (g : MatrixLinearNs806 p j) (s : Finset ℕ) {t : Finset ℕ}
    (ht : ∀ i ∈ s, (matrix_linear_exists_lem g i).support ⊆ t) :
    ConvexMeasureConeNs14 (core_arithmetic_prop_lem_1546 s fun i => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) ∧
      ConvexMeasureConeNs2 (IsPrimeLePred116 (injDef_114 (p ^ (j + 1)) convexMeasureDef_470 t)) (core_arithmetic_prop_lem_1546 s fun i => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) :=
  ⟨(sum_mem_lem_718 (lin_indep_zmod_eq_lem_8 g s) fun i _ => ConvexMeasureFlatNs.symm (supp_mem_of_zmod_lem h hG (matrix_linear_eq_lem_2208 g i))).1,
    ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 (closed_abs_eq_lem_2 _).1 fun i hi =>
      ConvexMeasureConeNs2.mono (zmod_eq_lem_932 h hG (matrix_linear_eq_lem_2208 g i)).2 (combinatorics_graph_eq_lem_6060 (matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 (ht i hi)))⟩

theorem matrix_linear_eq_lem_9114 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) :
    matrixLinearDef_644 G d = core_arithmetic_prop_lem_1546 (Finset.range d) fun i => convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) := by
  show zmodZmodDef_114 G (MatrixLinearNs2008 p d) d = _
  rw [matrix_linear_exists_lem_874 h hG (combinatorics_graph_eq_lem_5020 hg), matrix_linear_mem_lem_286]
  exact convex_measure_eq_lem_5068 fun i hi => congrFun (matrix_linear_eq_lem_11336 G hi) _

theorem matrix_linear_eq_lem_11756 (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) :
    matrixLinearDef_644 G d ⊞₂ core_arithmetic_prop_lem_1546 (Finset.range d) (fun i => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) =
      IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) := by
  rw [matrix_linear_eq_lem_9114 h hG hg, matrix_linear_eq_lem_8422 convexMeasureDef_470 hg,
    (sum_mem_lem_718 (lin_indep_zmod_eq_lem_8 g _) fun i _ => supp_mem_of_zmod_lem h hG (matrix_linear_eq_lem_2208 g i)).2.2]
  exact convex_measure_eq_lem_5068 fun i _ => CoreArithmeticNs3170.convex_measure_eq_lem_3322 h hG (matrix_linear_eq_lem_2208 g i)

theorem matrix_linear_prop_of_submodule_zmod_lem {ComplexAnalyticNs18 : Submodule (ZMod p) (ArtinGaloisStruct14 p)} (hB : ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d) :
    ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) (zmodZmodDef_114 G ComplexAnalyticNs18 d) :=
  ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (matrix_linear_le_lem_966 h hG hB).2.1 (convex_measure_eq_lem_6710 _)

end MatrixLinearNs2036

open MatrixLinearNs2036

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} (h : ConvexMeasureNs1122 p η l) {G : ConvexMeasureNs1340 W j}
  (hG : CoreArithmeticNs3170 D η l j G)

include h hG

private theorem matrix_linear_prop_lem_1526 {n : ℕ} (hn : d ≤ n) :
    WittSubspaceNs122.MatrixLinearNs2764 W (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) (G.up (j + 1) (artinGaloisDef_1418 (convexMeasureDef_40 n))) := by
  have hU : MatrixLinearNs1134 (artinGaloisDef_1418 (convexMeasureDef_40 (p := p) (j := j) n)) :=
    submodule_zmod_eq_lem_20 (by rw [zmod_eq_lem_800]; exact Finsupp.single_ne_zero.2 one_ne_zero)
  refine ConvexMeasureConeNs2.IsTensorLiouvilleLtPred (Eqv.polynomial_rings_exists_lem (CoreArithmeticNs3170.zmod_lt_lem_36 h hG j.le_succ).1.eqv hU)
    (CombinatoricsGraphNs104.convex_measure_prop_of_disjoint_lem_6 ?_ (matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 (s := {n}) ?_))
  · simp only [IsZmodLePred12, injDef_114, Finset.disjoint_left, Finset.mem_image, Finset.mem_range,
      Finset.mem_singleton]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, rfl, e⟩
    have := convexMeasureDef_470.injective (by simpa [val_iff_lem_8] using congrArg Prod.snd e)
    omega
  · rw [convexMeasureDef_40]; exact Finsupp.support_single_subset

theorem supp_ne_zero_lem_6 {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) :
    FilteredRingGrading.ConvexMeasureShiftNs (matrixLinearDef_644 G d) (matrixLinearDef_200 D η l g d) ∧ ConvexMeasureConeNs14 (matrixLinearDef_200 D η l g d) ∧
    ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) (matrixLinearDef_200 D η l g d) ∧
    (∀ ComplexAnalyticNs18 d', ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d → d ≤ d' → FilteredRingGrading.WittSubspacePointsNs4 (matrixLinearDef_644 G d) (matrixLinearDef_200 D η l g d) (zmodZmodDef_114 G ComplexAnalyticNs18 d')) ∧
    ∀ a : IsSubmoduleIffPred42 p j, zmodZmodDef_66 a ≠ 0 → a.support ⊆ Finset.range d →
      FilteredRingGrading.WittSubspacePointsNs4 (matrixLinearDef_644 G d) (matrixLinearDef_200 D η l g d) (G.up (j + 1) (artinGaloisDef_1418 a)) := by
  obtain ⟨h_det_le_hyp, h_step_hyp_13070⟩ :=
    matrix_linear_eq_of_supp_lem_16 h hG g (Finset.range d) fun i hi => hg.2 i (Finset.mem_range.1 hi)
  have h_step_hyp_4658 : ConvexMeasureConeNs14 (matrixLinearDef_644 G d) ∧ (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)).ArtinGaloisNs2186 (matrixLinearDef_644 G d) :=
    ⟨(matrix_linear_le_lem_966 h hG le_rfl).1, matrix_linear_iff_lem_1192.2 (matrix_linear_prop_of_submodule_zmod_lem h hG le_rfl)⟩
  have hc := val_mem_lem h_step_hyp_4658 ⟨h_det_le_hyp, matrix_linear_iff_lem_1192.2 (ConvexMeasureConeNs2.convex_measure_prop_lem_1182 h_step_hyp_13070 (convex_measure_eq_lem_6710 _))⟩
    (by rw [matrix_linear_eq_lem_13914]; exact matrix_linear_eq_lem_11756 h hG hg)
  rw [matrix_linear_iff_lem_1050, matrix_linear_eq_lem_13914] at hc; obtain ⟨h_eq_hyp_3362, hN, hon, h_witt_le_hyp⟩ := hc
  refine ⟨h_eq_hyp_3362, hN, matrix_linear_iff_lem_1192.1 hon, fun ComplexAnalyticNs18 d' hB hd => ?_, fun a ha hs => ?_⟩
  · induction d', hd using Nat.le_induction with
    | base => exact (h_witt_le_hyp _ (matrix_linear_iff_lem_1192.2 (matrix_linear_prop_of_submodule_zmod_lem h hG hB))).2 (by
        rw [matrix_linear_eq_lem_8780 h hG hB]; linarith [(matrix_linear_le_lem_966 h hG hB).2.2 _ ⟨_, h_step_hyp_13070⟩])
    | succ n hn ih =>
      rw [matrix_linear_eq_lem_5720 h hG (hB.trans (supp_iff_lem_18 hn))]
      exact h_eq_hyp_3362.convex_measure_eq_lem_6714 ih (convex_measure_eq_zero_lem_976 h_eq_hyp_3362 h_step_hyp_4658 ⟨hN, hon⟩ (matrix_linear_prop_lem_1526 h hG hn)).1
  obtain ⟨g', s', i, matrix_det_le_of_cont_lem, hi, rfl⟩ :=
    combinatorics_graph_exists_of_supp_lem (bot_le : (⊥ : Submodule (ZMod p) (ArtinGaloisStruct14 p)) ≤ MatrixLinearNs2008 p d) ha hs
  have mvpoly_poly_ideal_exists_lem_42 := CoreArithmeticNs3170.zmod_lt_lem_36 h hG j.le_succ
  have h_step_hyp_40784 := matrix_linear_eq_lem_2208 g' i
  have hfix : ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g' i)) (ConvexMeasureNs1340.up (j + 1) G (artinGaloisDef_1418 (matrix_linear_exists_lem g' i))) := Eqv.polynomial_rings_exists_lem mvpoly_poly_ideal_exists_lem_42.1.eqv h_step_hyp_40784
  refine (h_witt_le_hyp _ (matrix_linear_iff_lem_1192.2 (ConvexMeasureConeNs2.convex_measure_prop_lem_1182 hfix (matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 hs)))).2 ?_
  have htop : CoreArithmeticNs3666.tensorLiouvilleDef_126 (ConvexMeasureNs1340.up (j + 1) G (artinGaloisDef_1418 (matrix_linear_exists_lem g' i))) (IsMvpolyPolyIdealEqZeroPred12 W (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d))) =
      j * absDef_16 η := by
    rw [matrix_linear_eq_lem_8422 convexMeasureDef_470 matrix_det_le_of_cont_lem.1, convex_measure_eq_lem_500,
      (convex_measure_eq_lem_6024 (lin_indep_zmod_eq_lem_8 g' (Finset.range d))
        (fun i' _ => ⟨convex_measure_eq_lem_1964.coreArithmeticDef_824 _ (matrix_linear_eq_lem_2208 g' i'), Eqv.polynomial_rings_exists_lem convex_measure_eq_lem_1964.eqv (matrix_linear_eq_lem_2208 g' i')⟩)
        (Finset.mem_range.2 hi) (ConvexMeasureFlatNs.symm (matrix_linear_prop_lem_840 h_step_hyp_40784 ⟨mvpoly_poly_ideal_exists_lem_42.1.coreArithmeticDef_824 _ h_step_hyp_40784, hfix⟩))).1]
    exact mvpoly_poly_ideal_exists_lem_42.2.2.2.2.1 _ h_step_hyp_40784
  have core_arithmetic_eq_lem_15176 : CoreArithmeticNs3666.tensorLiouvilleDef_126 (matrixLinearDef_644 G d) (ConvexMeasureNs1340.up (j + 1) G (artinGaloisDef_1418 (matrix_linear_exists_lem g' i))) = j * absDef_16 η :=
    matrix_linear_eq_of_supp_lem_6 h hG le_rfl ha hs
  rw [htop, convex_measure_eq_lem_500 _ (matrixLinearDef_644 G d), core_arithmetic_eq_lem_15176]
  linarith [convex_measure_le_lem_1746 mvpoly_poly_ideal_exists_lem_42.1 mvpoly_poly_ideal_exists_lem_42.2.1 h_step_hyp_40784 (⟨_, h_step_hyp_13070⟩ : ConvexMeasureNs956 _)]

theorem MatrixLinearNs2036.matrix_linear_eq_lem_360 {g : MatrixLinearNs806 p j} (hg : MatrixLinearDigitsNs.ArtinGaloisNs846 g d) {i : ℕ} (hi : i < d) :
    ∃ c : W.M.F, ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) c ∧
      convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W =
        (matrixLinearDef_644 G d ⊞₂ c) ⊞₂ convexMeasureDef_424 W (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d) := by
  have hfi := fun i' => supp_mem_of_zmod_lem h hG (matrix_linear_eq_lem_2208 g i')
  have h_step_hyp_51326 : ∀ i' ∈ Finset.range d, ∀ x : W.M.F, ConvexMeasureConeNs2 (artinGaloisDef_1418 (matrix_linear_exists_lem g i')) x →
      ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) x := fun i' hi' x hx =>
    ConvexMeasureConeNs2.mono hx (combinatorics_graph_eq_lem_6060 (matrix_linear_prop_of_supp_zmod_lem convexMeasureDef_470 (hg.2 i' (Finset.mem_range.1 hi'))))
  let u := fun i' => if i' = i then convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i')) else IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))
  let c' := fun i' => if i' = i then 0 else LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))
  refine ⟨core_arithmetic_prop_lem_1546 (Finset.range d) c', ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 (closed_abs_eq_lem_2 _).1 fun i' hi' => ?_, ?_⟩
  · dsimp only [c']; split_ifs
    exacts [(closed_abs_eq_lem_2 _).1.zero, h_step_hyp_51326 i' hi' _ (zmod_eq_lem_932 h hG (matrix_linear_eq_lem_2208 g i')).2]
  obtain ⟨K, hK, h_le_hyp_10896, -⟩ := convex_measure_mem_lem_294 (lin_indep_zmod_eq_lem_8 g (Finset.range d)) (x := fun a => u a) fun a => by
    dsimp only [u]; split_ifs
    exacts [⟨(hfi a).coreArithmeticDef_824, (hfi a).fix⟩,
      ⟨convex_measure_eq_lem_1964.coreArithmeticDef_824 _ (matrix_linear_eq_lem_2208 g a), Eqv.polynomial_rings_exists_lem convex_measure_eq_lem_1964.eqv (matrix_linear_eq_lem_2208 g a)⟩]
  have h_mem_hyp_2722 := convex_measure_eq_lem_5106 hK (Finset.notMem_erase i (Finset.range d)) (u := u) fun i' hi' =>
    h_le_hyp_10896 ⟨i', Finset.insert_erase (Finset.mem_range.2 hi) ▸ hi'⟩
  rw [Finset.insert_erase (Finset.mem_range.2 hi)] at h_mem_hyp_2722
  have hL : ConvexMeasureConeNs26 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)
      (core_arithmetic_prop_lem_1546 ((Finset.range d).erase i) fun i' => IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))) :=
    ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (ConvexMeasureConeNs22.core_arithmetic_prop_lem_1546 (closed_abs_eq_lem_2 _).1 fun i' hi' => h_step_hyp_51326 i' (Finset.mem_of_mem_erase hi') _
      (Eqv.polynomial_rings_exists_lem convex_measure_eq_lem_1964.eqv (matrix_linear_eq_lem_2208 g i'))) (convex_measure_eq_lem_6710 _)
  rw [matrix_linear_eq_lem_12784 hg hi,
    matrix_linear_eq_lem_3702 (ConvexMeasureConeNs2.convex_measure_prop_lem_1182 (h_step_hyp_51326 i (Finset.mem_range.2 hi) _ (hfi i).fix) (convex_measure_eq_lem_6710 _)) hL,
    matrix_linear_eq_lem_9114 h hG hg,
    (sum_mem_lem_718 (Z := fun i' => artinGaloisDef_1418 (matrix_linear_exists_lem g i')) (lin_indep_zmod_eq_lem_8 g (Finset.range d)) fun i' _ => ?_).2.2]
  · congr 1
    rw [show (core_arithmetic_prop_lem_1546 ((Finset.range d).erase i) fun i' => IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))) =
        core_arithmetic_prop_lem_1546 ((Finset.range d).erase i) u from
      convex_measure_eq_lem_5068 fun i' hi' => by simp [u, Finset.ne_of_mem_erase hi'],
      ← show u i = convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) by simp [u], ← h_mem_hyp_2722]
    exact convex_measure_eq_lem_5068 fun i' _ => by by_cases e : i' = i <;>
      simp [u, c', e, CoreArithmeticNs3666.convex_measure_eq_lem_5090 _ (0 : W.M.F), CoreArithmeticNs3666.convex_measure_eq_lem_2438,
        CoreArithmeticNs3170.convex_measure_eq_lem_3322 h hG (matrix_linear_eq_lem_2208 g i')]
  · dsimp only [c']; split_ifs
    exacts [convex_measure_eq_lem_7538 (hfi i').coreArithmeticDef_824 (hfi i').fix, supp_mem_of_zmod_lem h hG (matrix_linear_eq_lem_2208 g i')]

theorem matrix_linear_eventually_lem_82 (g : MatrixLinearNs806 p j) (i : ℕ) :
    FilteredRingGrading.ConvexMeasureShiftNs (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) (convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) ∧
    ∀ᶠ d in atTop, ∀ ComplexAnalyticNs18 ≤ MatrixLinearNs2008 p d, tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) = 0 ∧
      tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W) = 0 := by
  have matrix_eq_lem_224 := supp_mem_of_zmod_lem h hG (matrix_linear_eq_lem_2208 g i)
  have complex_analytic_eq_lem_858 := (val_mem_lem ⟨matrix_eq_lem_224.val_fld_2454, matrix_eq_lem_224.fix'.on (matrix_linear_ne_zero_lem_40 g i).ge⟩ ⟨matrix_eq_lem_224.coreArithmeticDef_824, matrix_eq_lem_224.fix.on (matrix_linear_ne_zero_lem_40 g i).ge⟩
      (by rw [CoreArithmeticNs3666.convex_measure_eq_lem_5090, CoreArithmeticNs3170.convex_measure_eq_lem_3322 h hG (matrix_linear_eq_lem_2208 g i), (matrix_linear_ne_zero_lem_40 g i).top])).1
  refine ⟨complex_analytic_eq_lem_858, ?_⟩
  filter_upwards [MatrixLinearDigitsNs.matrix_linear_eventually_lem_166 g, eventually_gt_atTop i] with d hg hi ComplexAnalyticNs18 hB
  have hz := matrix_linear_le_lem_966 h hG hB
  have hnn : ∀ i' ∈ Finset.range d, 0 ≤ tensorLiouvilleDef_126 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))) :=
    fun i' _ => hz.2.2 _ ((zmod_eq_lem_932 h hG (matrix_linear_eq_lem_2208 g i')).2.convex_measure_eq_lem_7594 (matrix_linear_ne_zero_lem_40 g i').core_arithmetic_eq_lem_236)
  have hsum := abs_sum_le_lem_160 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (Finset.range d) fun i' => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))
  have h2 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (matrixLinearDef_644 G d)
    (core_arithmetic_prop_lem_1546 (Finset.range d) fun i' => LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i')))
  rw [matrix_linear_eq_lem_11756 h hG hg, matrix_linear_eq_lem_8780 h hG hB] at h2
  have ha := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 (by linarith [Finset.sum_nonneg hnn]) i
    (Finset.mem_range.2 hi)
  refine ⟨ha, le_antisymm ?_ ?_⟩
  · have h3 := CoreArithmeticNs3666.convex_measure_le_lem_3684 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (matrix_linear_exists_lem g i)))
      (convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) ⊞₂ (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W)
    rw [show _ ⊞₂ _ = (0 : W.M.F) from complex_analytic_eq_lem_858, CoreArithmeticNs3666.convex_measure_eq_zero_lem_128] at h3; linarith
  · obtain ⟨c, hc, e⟩ := matrix_linear_eq_lem_360 h hG hg hi
    have hVc : ConvexMeasureConeNs2 (IsPrimeLePred116 (IsZmodLePred12 (p ^ (j + 1)) convexMeasureDef_470 d)) (matrixLinearDef_644 G d ⊞₂ c) :=
      (closed_abs_eq_lem_2 _).1.box _ (matrix_linear_le_lem_966 h hG le_rfl).2.1 _ hc
    have hp := matrix_linear_prop_lem_1870 (W := W) (matrix_linear_prop_of_submodule_zmod_lem h hG hB); unfold CoreArithmeticNs3666.ConvexMeasureNs1122 at hp
    rw [e, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 (matrix_linear_eq_zero_lem_628 _) (matrix_linear_prop_lem_1870 (ConvexMeasureConeNs2.convex_measure_prop_lem_1182 hVc (convex_measure_eq_lem_6710 _)))
      (matrix_linear_prop_lem_1870 (matrix_linear_prop_of_submodule_zmod_lem h hG hB))]
    linarith [CoreArithmeticNs3666.convex_measure_le_lem_3684 (zmodZmodDef_114 G ComplexAnalyticNs18 d) (matrixLinearDef_644 G d) c, hz.2.2 c ⟨_, hc⟩, matrix_linear_eq_lem_8780 h hG hB]

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
