module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasure1822
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExists

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

abbrev ConvexMeasureNs1340 (W : primeZmodDef_40 p) (j : ℕ) : Type := (towerBound → ZMod (p ^ j)) → W.M.F
def matrixDerivDef_4 (W : primeZmodDef_40 p) (j : ℕ) : ConvexMeasureNs1340 W j := fun E => core_arithmetic_prop_lem_1546 (Finset.range j) fun i => IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ E)
def convexMeasureDef_666 (W : primeZmodDef_40 p) (j : ℕ) (B : WittSubspaceNs122) : ConvexMeasureNs1340 W j := fun E =>
  core_arithmetic_prop_lem_1546 (Finset.range j) fun i => IsMvpolyPolyIdealEqZeroPred12 W (fun ω => (E ω).val / p ^ i) ⊞₂ B.mvpoly_poly_eq_lem_14 W
def convexMeasureDef_818 (D : ConvexMeasureNs90 W) (j : ℕ) (γ : ℕ → ℝ → ℝ≥0) : ConvexMeasureNs1340 W j := fun E =>
  core_arithmetic_prop_lem_1546 (Finset.range j) fun i => D.zmod_eq_of_measurable_lem_2 (γ i) (zmodZmodDef_58 p i ∘ E)
abbrev ConvexMeasureNs1340.up {j : ℕ} (n : ℕ) (x : ConvexMeasureNs1340 W j) : ConvexMeasureNs1340 W n := fun E => x (zmodZmodDef p j ∘ E)
def convexMeasureDef_394 {j : ℕ} (G : ConvexMeasureNs1340 W j) : ConvexMeasureNs1340 W (j + 1) := fun L => IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ G (zmodZmodDef_138 p j ∘ L)
variable (D : ConvexMeasureNs90 W) (η l : ℝ)
def convexMeasureDef_670 (j : ℕ) : ConvexMeasureNs1340 W j := convexMeasureDef_818 D j fun _ => convexMeasureDef_566 η l
def MatrixLinearNs1998 (j : ℕ) : ConvexMeasureNs1340 W j := convexMeasureDef_818 D j fun _ => 1 - convexMeasureDef_566 η l
def LinearRecurrenceNatNs8 (j : ℕ) : ConvexMeasureNs1340 W (j + 1) := fun L => MatrixLinearNs1998 D η l j (zmodZmodDef_138 p j ∘ L)
def IsConvexMeasureEqZeroPred18 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (i : ℕ) : ℝ → ℝ≥0 :=
  (if i < j then ϱ • convexMeasureDef_566 η l else 0) + (if i = 0 then γ * (1 - convexMeasureDef_566 η l) else 0) + if i = j then γ * convexMeasureDef_566 η l else 0
def matrix_linear_le_lem_12 (j : ℕ) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) : ConvexMeasureNs1340 W (j + 1) := convexMeasureDef_818 D (j + 1) (IsConvexMeasureEqZeroPred18 η l j ϱ γ)

structure CoreArithmeticNs3170 (j : ℕ) (G : ConvexMeasureNs1340 W j) : Prop where
  convex_measure_eq_lem_1910 : ConvexMeasureStruct116 G
  unit : ∀ (β : (ZMod (p ^ j))ˣ) E, MatrixLinearNs1134 E → G (fun ω => β * E ω) = G E
  flat : Le G G
  sum_ne_zero_of_abs_lem : ∀ E, MatrixLinearNs1134 E → MatrixLinearExpansionNs (matrixDerivDef_4 W j E) (G E) (convexMeasureDef_670 D η l j E)
  mass : ∀ E, MatrixLinearNs1134 E → tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (G E) = j * absDef_16 η
  val_fld_1738 : Le (G.up (j + 1)) (convexMeasureDef_394 G)

variable {D η l} [W.IsDense]
set_option linter.unusedSectionVars false
open CombinatoricsGraphVarNs
private theorem polynomial_rings_mem_lem_152 {i j : ℕ} (h : i ∈ Finset.range j) : Finset.range i ⊆ Finset.range j :=
  Finset.range_subset_range.2 (Finset.mem_range.1 h).le
omit [W.IsDense] in
private theorem convex_measure_eq_lem_6630 {j i : ℕ} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureConeNs2 (zmodZmodDef_58 p i ∘ E) (D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p i ∘ E)) := (D.eqv γ hγ).polynomial_rings_exists_lem (combinatorics_graph_subset_lem_4 hE hi)
omit [W.IsDense] in
private theorem zmod_eq_lem_958 {j : ℕ} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs2 E (matrixDerivDef_4 W j E) :=
  (closed_abs_eq_lem_2 E).1.core_arithmetic_prop_lem_1546 fun _ _ => (convex_measure_eq_lem_6708 (hE.1.comp _)).mono (convex_measure_exists_lem_434 _ E)

theorem convex_measure_prop_of_zmod_lem_252 {j : ℕ} {B : WittSubspaceNs122} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) (hB : B.Is E) :
    FilteredRingGrading.ConvexMeasureShiftNs (matrixDerivDef_4 W j E) (convexMeasureDef_666 W j B E) ∧ (ConvexMeasureConeNs14 (matrixDerivDef_4 W j E) ∧ ConvexMeasureConeNs2 E (matrixDerivDef_4 W j E)) ∧
      (ConvexMeasureConeNs14 (convexMeasureDef_666 W j B E) ∧ B.ArtinGaloisNs2186 (convexMeasureDef_666 W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, ConvexMeasureNs1140 p (γ i)) → FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W j E) (convexMeasureDef_666 W j B E) (convexMeasureDef_818 D j γ E)) ∧
      ∀ y, B.MatrixLinearNs2764 W y → FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W j E) (convexMeasureDef_666 W j B E) y := by
  have matrixLinearDef_1292 := fun i (hi : i ∈ Finset.range j) => combinatorics_graph_eq_zero_lem_406 (W := W) hE hB (polynomial_rings_mem_lem_152 hi)
    (combinatorics_graph_le_lem_2476 (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.mvpoly_poly_eq_lem_14 W) (combinatorics_graph_eq_lem_5148 (Finset.mem_range.1 hi).le))
  obtain ⟨matrix_linear_eq_lem_3368, coreArithmeticDef_824, val_fld_2454, polynomial_rings_prop_lem_2038⟩ := combinatorics_graph_eq_zero_lem_420 (Finset.range j) (fun i hi => (matrixLinearDef_1292 i hi).1)
    (fun i hi k hk => by
      obtain ⟨matrix_linear_eq_lem_3368, -, -, digit, neg, -⟩ := matrixLinearDef_1292 i hi
      have mem := fun s => combinatorics_graph_mem_lem_396 hE (s := s) (abs_eq_zero_lem_236 matrix_linear_eq_lem_3368) fun a ha => digit a ha _ (convex_measure_eq_lem_6708 (hE.1.comp _))
      rw [combinatorics_graph_le_lem_2476 (Finset.mem_range.1 hk).le, combinatorics_graph_eq_lem_5148 (Finset.mem_range.1 hk).le]
      exact ⟨mem _ (polynomial_rings_mem_lem_152 hk), ConvexMeasureNs1122.box matrix_linear_eq_lem_3368 (mem _ Finset.sdiff_subset) neg⟩)
    (fun i hi => (matrixLinearDef_1292 i hi).2.1) fun i hi => (matrixLinearDef_1292 i hi).2.2.1
  have matrix_linear_eq_zero_lem_88 : FilteredRingGrading.ConvexMeasureShiftNs (matrixDerivDef_4 W j E) (convexMeasureDef_666 W j B E) := matrix_linear_eq_lem_3368
  refine ⟨matrix_linear_eq_lem_3368, ⟨coreArithmeticDef_824, zmod_eq_lem_958 hE⟩, ⟨val_fld_2454, (closed_abs_eq_lem_8 B).1.core_arithmetic_prop_lem_1546 fun i _ => (closed_abs_eq_lem_8 B).1.box _ ?_ _ B.matrix_linear_eq_lem_3086.2⟩,
    fun γ hγ => (matrix_linear_eq_zero_lem_88.polynomial_rings_iff_lem_330 _).2 (polynomial_rings_prop_lem_2038 _ fun i hi => ?_),
    fun y hy => (matrix_linear_eq_zero_lem_88.polynomial_rings_iff_lem_330 _).2 (polynomial_rings_prop_lem_2038 _ fun i hi => (matrixLinearDef_1292 i hi).2.2.2.2.2 y hy)⟩
  · have fn := convex_measure_exists_lem_434 (fun x : ZMod (p ^ j) => x.val / p ^ i) E
    exact ((convex_measure_eq_lem_6708 (hE.1.convex_measure_eq_lem_7476 fn)).mono fn).on hB.ge
  · exact (abs_eq_zero_lem_236 (matrixLinearDef_1292 i hi).1).core_arithmetic_prop_lem_1546 fun a ha => (matrixLinearDef_1292 i hi).2.2.2.1 a (Finset.mem_range.1 ha) _
      (convex_measure_eq_lem_6630 hE (Finset.mem_range.1 ha) (hγ a))
theorem zmod_eq_lem_108 (j : ℕ) : Eqv (matrixDerivDef_4 W j) := fun g E hE => by
  rw [matrixDerivDef_4, abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun i _ => convex_measure_eq_lem_5350 g (hE.1.comp _)

private theorem core_arithmetic_prop_of_zmod_lem_16 {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    MatrixLinearNs1134 (zmodZmodDef_58 p 0 ∘ L) ∧ MatrixLinearNs1134 (zmodZmodDef_138 p j ∘ L) ∧ Indep (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_138 p j ∘ L) :=
  convex_measure_iff_lem_102.1 (convex_measure_prop_of_bij_lem_18 hL (zmod_exists_of_bij_lem j))
private theorem convex_measure_eq_of_zmod_lem_600 {j : ℕ} (i : ℕ) (L : towerBound → ZMod (p ^ (j + 1))) :
    zmodZmodDef_58 p i ∘ zmodZmodDef_138 p j ∘ L = zmodZmodDef_58 p (i + 1) ∘ L := funext fun _ => zmod_eq_lem_1126 i j _
omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_76 {i j : ℕ} (hi : i ≤ j) {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p (i + 1) ∘ L) = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ zmodZmodDef_138 p j ∘ L) := by
  rw [← (convex_measure_eq_zero_lem_1022 ((core_arithmetic_prop_of_zmod_lem_16 hL).2.2.mono (fun _ _ e => e) (convex_measure_exists_lem_434 _ _))).1]
  refine convex_measure_eq_lem_5488 (fun _ _ e => (combinatorics_graph_iff_of_zmod_lem_6 (by omega)).2 fun a ha => ?_) fun _ _ e => ?_
  · rcases a with _ | a
    · exact congrArg Prod.fst e
    · simpa only [Function.comp, zmod_eq_lem_1126] using (combinatorics_graph_iff_of_zmod_lem_6 hi).1 (congrArg Prod.snd e) a (by omega)
  · have e := (combinatorics_graph_iff_of_zmod_lem_6 (by omega)).1 e
    exact Prod.ext (e 0 (by omega)) ((combinatorics_graph_iff_of_zmod_lem_6 hi).2 fun a ha => by
      simpa only [Function.comp, zmod_eq_lem_1126] using e (a + 1) (by omega))
omit [W.IsDense] in
private theorem convex_measure_le_of_log_zmod_lem_8 {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    IsMvpolyPolyIdealEqZeroPred12 W L = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_138 p j ∘ L) := by
  simpa only [Function.comp_def, zmod_le_lem_66] using convex_measure_eq_of_zmod_lem_76 (W := W) le_rfl hL

theorem convex_measure_eq_of_zmod_lem_510 {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    matrixDerivDef_4 W (j + 1) L = (j : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ matrixDerivDef_4 W j (zmodZmodDef_138 p j ∘ L) ∧
    matrixDerivDef_4 W (j + 1) L = matrixDerivDef_4 W j (zmodZmodDef p j ∘ L) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ L) := by
  obtain ⟨𝒦, flat, digit⟩ := combinatorics_graph_lt_lem_542 (W := W) hL
  have low : ∀ i < j + 1, IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ L) ∈ 𝒦 := fun i hi =>
    combinatorics_graph_le_lem_2476 (W := W) (E := L) hi.le ▸ combinatorics_graph_mem_lem_396 hL (abs_mem_lem_326 flat) digit (Finset.range_subset_range.2 hi.le)
  have high : ∀ i ∈ Finset.range j, IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ zmodZmodDef_138 p j ∘ L) ∈ 𝒦 := fun i hi => by
    rw [combinatorics_graph_le_lem_2476 (Finset.mem_range.1 hi).le]
    exact combinatorics_graph_mem_lem_396 (core_arithmetic_prop_of_zmod_lem_16 hL).2.1 (abs_mem_lem_326 flat)
      (fun a ha => convex_measure_eq_of_zmod_lem_600 a L ▸ digit (a + 1) (by omega)) (polynomial_rings_mem_lem_152 hi)
  constructor
  · rw [matrixDerivDef_4, combinatorics_graph_eq_lem_1084 flat low, combinatorics_graph_le_lem_2476 (Nat.zero_le _), Finset.range_zero, combinatorics_graph_eq_zero_lem_444, convex_measure_eq_lem_2438,
      convex_measure_eq_lem_5068 fun i hi => convex_measure_eq_of_zmod_lem_76 (Finset.mem_range.1 hi).le hL,
      convex_measure_eq_lem_5844 flat (fun _ _ => digit 0 (by omega)) high, card_eq_lem_654 flat (digit 0 (by omega)), Finset.card_range]
    rfl
  · rw [matrixDerivDef_4, combinatorics_graph_eq_lem_2848 flat low]
    refine congrArg (· ⊞₂ _) (convex_measure_eq_lem_5068 fun i hi => congrArg _ (funext fun ω => ?_))
    exact (zmod_iff_lem_56 (Finset.mem_range.1 hi).le j.le_succ _).symm

private theorem convex_measure_lt_of_zmod_lem_14 (D : ConvexMeasureNs90 W) {j : ℕ} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ γ, ConvexMeasureNs1140 p γ → ∀ i < j, D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p i ∘ E) ∈ 𝒦) ∧ ∀ x ∈ 𝒦, ConvexMeasureConeNs14 x :=
  let ⟨𝒦, flat, mem, coreArithmeticDef_824, _⟩ := D.flat (combinatorics_graph_lt_lem_636 hE)
  ⟨𝒦, flat, fun γ hγ i hi => mem γ ⟨i, hi⟩ hγ, fun x hx => (coreArithmeticDef_824 x hx).1⟩

theorem convex_measure_eq_lem_2480 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, ConvexMeasureNs1140 p (γ i)) : ConvexMeasureStruct116 (convexMeasureDef_818 D j γ) := by
  refine ⟨fun g E hE => ?_, fun E hE => ?_⟩
  · rw [convexMeasureDef_818, abs_eq_lem_178]
    exact convex_measure_eq_lem_5068 fun i hi => D.eqv _ (h i) g _ (combinatorics_graph_subset_lem_4 hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, flat, mem, coreArithmeticDef_824⟩ := convex_measure_lt_of_zmod_lem_14 D hE
    exact coreArithmeticDef_824 _ ((abs_mem_lem_326 flat).core_arithmetic_prop_lem_1546 fun i hi => mem _ (h i) i (Finset.mem_range.1 hi))
theorem sum_integral_mem_of_zmod_lem_6 {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, ConvexMeasureNs1140 p (γ i)) (h' : ∀ i, ConvexMeasureNs1140 p (γ' i)) (c : ℝ≥0)
    {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : convexMeasureDef_818 D j (γ + γ') E = convexMeasureDef_818 D j γ E ⊞₂ convexMeasureDef_818 D j γ' E ∧
      convexMeasureDef_818 D j (c • γ) E = c • convexMeasureDef_818 D j γ E ∧
      tensorLiouvilleDef_126 (convexMeasureDef_818 D j γ E) (convexMeasureDef_818 D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := convex_measure_lt_of_zmod_lem_14 D hE
  have m := fun i (hi : i ∈ Finset.range j) => mem _ (h i) i (Finset.mem_range.1 hi)
  have m' := fun i (hi : i ∈ Finset.range j) => mem _ (h' i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) => combinatorics_graph_subset_lem_4 hE (Finset.mem_range.1 hi)
  unfold convexMeasureDef_818
  refine ⟨?_, ?_, ?_⟩
  · rw [← convex_measure_eq_lem_5844 flat m m']
    exact convex_measure_eq_lem_5068 fun i hi => D.add (h i) (h' i) (u i hi)
  · rw [convex_measure_eq_lem_336]
    exact convex_measure_eq_lem_5068 fun i hi => D.smul (h i) (u i hi) c
  · rw [sum_mem_lem_1902 flat ((abs_mem_lem_326 flat).core_arithmetic_prop_lem_1546 m) m']
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [convex_measure_eq_lem_500, sum_mem_lem_1902 flat (m' i hi) m, Finset.sum_eq_single_of_mem i hi, convex_measure_eq_lem_500, D.integral_eq_lem_164 (h i) (h' i) (u i hi)]
    intro k hk hki
    exact convex_measure_eq_zero_lem_192 (combinatorics_graph_eq_lem_2614 hE (Finset.mem_range.1 hi) (Finset.mem_range.1 hk) hki.symm)
      ((D.convex_measure_eq_lem_1910 (h' i)).coreArithmeticDef_824 _ (u i hi)) ((D.eqv _ (h' i)).polynomial_rings_exists_lem (u i hi)) ((D.eqv _ (h k)).polynomial_rings_exists_lem (u k hk))
theorem convex_measure_eq_of_zmod_lem_620 {j : ℕ} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : convexMeasureDef_818 D j (fun _ => 1) E = IsMvpolyPolyIdealEqZeroPred12 W E := by
  obtain ⟨𝒦, flat, digit⟩ := combinatorics_graph_lt_lem_542 (W := W) hE
  rw [combinatorics_graph_exists_lem_500, combinatorics_graph_eq_lem_446 hE flat digit subset_rfl]
  exact convex_measure_eq_lem_5068 fun i hi => D.one _ (combinatorics_graph_subset_lem_4 hE (Finset.mem_range.1 hi))
theorem convex_measure_lt_of_zmod_lem_18 {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) {E : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 E) : (convexMeasureDef_818 D j γ).up n E = convexMeasureDef_818 D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, flat, mem, -⟩ := convex_measure_lt_of_zmod_lem_14 D hE
  unfold ConvexMeasureNs1340.up convexMeasureDef_818
  beta_reduce
  rw [combinatorics_graph_eq_lem_394 flat h (fun i hi => by rw [ite_eq_left hi]; exact mem _ (hγ i) i (hi.trans_le h))
    fun i hi hi' => by rw [ite_eq_right hi.not_gt, D.mvpoly_poly_eq_lem_20 (combinatorics_graph_subset_lem_4 hE hi')]]
  refine convex_measure_eq_lem_5068 fun i hi => ?_
  rw [ite_eq_left (Finset.mem_range.1 hi)]
  exact congrArg _ (funext fun ω => zmod_eq_lem_558 (Finset.mem_range.1 hi) h _)
private theorem convex_measure_eq_of_zmod_lem_250 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) {L : towerBound → ZMod (p ^ (j + 1))}
    (hL : MatrixLinearNs1134 L) : convexMeasureDef_818 D (j + 1) γ L =
      D.zmod_eq_of_measurable_lem_2 (γ 0) (zmodZmodDef_58 p 0 ∘ L) ⊞₂ convexMeasureDef_818 D j (fun i => γ (i + 1)) (zmodZmodDef_138 p j ∘ L) := by
  obtain ⟨𝒦, flat, mem, -⟩ := convex_measure_lt_of_zmod_lem_14 D hL
  unfold convexMeasureDef_818
  simp only [convex_measure_eq_of_zmod_lem_600]
  exact combinatorics_graph_eq_lem_1084 flat fun i hi => mem _ (hγ i) i hi
theorem zmod_eq_lem_698 {j n : ℕ} (h : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {x x' : W.M.F}
    (hx : ConvexMeasureConeNs2 (zmodZmodDef p j ∘ E) x) (hx' : ConvexMeasureConeNs2 (zmodZmodDef p j ∘ E) x') (hn : MatrixLinearExpansionNs (matrixDerivDef_4 W j (zmodZmodDef p j ∘ E)) x x') :
    MatrixLinearExpansionNs (matrixDerivDef_4 W n E) x x' := by
  induction n, h using Nat.le_induction with
  | base => simpa only [Function.comp_def, zmod_le_lem_66] using hn
  | succ n h ih =>
    have h_exp_le_hyp_114 : MatrixLinearNs1134 (zmodZmodDef p n ∘ E) := hE.comp (inj_zmod_eq_lem_18 n.le_succ)
    have e : zmodZmodDef p j ∘ E = zmodZmodDef p j ∘ zmodZmodDef p n ∘ E := funext fun ω => (zmod_iff_lem_56 h n.le_succ _).symm
    rw [e] at hx hx' hn
    obtain ⟨B, hB⟩ := matrix_linear_eq_lem_10900 h_exp_le_hyp_114
    have polynomial_rings_prop_lem_2038 : ∀ {y : W.M.F}, ConvexMeasureConeNs2 (zmodZmodDef p n ∘ E) y → FilteredRingGrading.WittSubspacePointsNs4 (B.top W) (B.mvpoly_poly_eq_lem_14 W) y := fun hy =>
      WittSubspaceNs122.convex_measure_eq_lem_4804 (hy.on hB.ge)
    rw [(convex_measure_eq_of_zmod_lem_510 hE).2, ← hB.top]
    exact convex_measure_prop_lem_1298 (ih h_exp_le_hyp_114 hx hx' hn) B.matrix_linear_eq_lem_3368 B.matrix_linear_eq_lem_3368 (polynomial_rings_prop_lem_2038 (hx.mono (convex_measure_exists_lem_434 _ _))) (polynomial_rings_prop_lem_2038 (zmod_eq_lem_958 h_exp_le_hyp_114))
      (polynomial_rings_prop_lem_2038 (hx'.mono (convex_measure_exists_lem_434 _ _))) (polynomial_rings_prop_lem_2038 (zmod_eq_lem_958 h_exp_le_hyp_114))
theorem MatrixLinearExpansionNs.zmodZmodDef_58 {j : ℕ} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) {x : W.M.F} (h : MatrixLinearExpansionNs (matrixDerivDef_4 W j E) x (convexMeasureDef_818 D j γ E)) :
    (∀ t : ℝ≥0, ConvexMeasureConeNs14 (x ⊞₂ t • matrixDerivDef_4 W j E)) ∧ ConvexMeasureExactNs2 x := by
  obtain ⟨B, hB⟩ := matrix_linear_eq_lem_10900 hE
  obtain ⟨matrix_linear_eq_lem_3368, n, n', polynomial_rings_prop_lem_2038, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  refine ⟨MatrixLinearExpansionNs.coreArithmeticDef_824 matrix_linear_eq_lem_3368 (polynomial_rings_prop_lem_2038 γ hγ) h ((convex_measure_eq_lem_2480 hγ).coreArithmeticDef_824 E hE) fun q hq => ?_, ?_⟩
  · exact (convex_measure_eq_zero_lem_154 matrix_linear_eq_lem_3368 ⟨n.1, n.2.convex_measure_eq_lem_4508 hE.1⟩ ⟨n'.1, n'.2.convex_measure_eq_lem_4508⟩ hq).imp_right And.left
  · obtain ⟨𝒦, flat, mem, -⟩ := convex_measure_lt_of_zmod_lem_14 D hE
    have sub := D.convex_measure_prop_lem_1822 hp (combinatorics_graph_lt_lem_636 hE) (fun i => γ i) fun i => hγ i
    rw [← combinatorics_graph_eq_lem_3778 flat fun i hi => mem _ (hγ i) i hi] at sub
    rw [ConvexMeasureExactNs2, h.schemes_curves_eq_lem_2.1, h.schemes_curves_eq_lem_2.2.1]
    exact sub

omit [Fact p.Prime] in
private theorem convex_measure_eq_zero_lem_1098 (η l μ : ℝ) : convexMeasureDef_566 η l μ = 0 ∨ convexMeasureDef_566 η l μ = 1 := by
  by_cases h : μ ∈ coreArithmeticDef_804 η l <;> simp [convexMeasureDef_566, h]
private theorem convex_measure_eq_lem_5646 : ConvexMeasureNs1140 p 1 := ConvexMeasureNs1140.const 1
private theorem convex_measure_eq_lem_5600 (η l : ℝ) : ConvexMeasureNs1140 p (1 - convexMeasureDef_566 η l) := convex_measure_eq_lem_5646.core_arithmetic_prop_lem_12 (convex_measure_eq_lem_6614 (p := p) η l).1
private theorem abs_lt_lem_220 (η l : ℝ) : convexMeasureDef_566 η l + (1 - convexMeasureDef_566 η l) = 1 :=
  funext fun μ => by rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h]
theorem convex_measure_eq_lem_7244 {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : ConvexMeasureNs1140 p γ) (i : ℕ) : ConvexMeasureNs1140 p (IsConvexMeasureEqZeroPred18 η l j ϱ γ i) := by
  have ite : ∀ (c : Prop) [Decidable c] {γ : ℝ → ℝ≥0}, ConvexMeasureNs1140 p γ → ConvexMeasureNs1140 p (if c then γ else 0) := fun c _ γ h => by
    split_ifs
    exacts [h, ConvexMeasureNs1140.const 0]
  exact ((ite _ ((convex_measure_eq_lem_6614 η l).smul ϱ)).add (ite _ (hγ.mul (convex_measure_eq_lem_5600 η l)))).add
    (ite _ (hγ.mul (convex_measure_eq_lem_6614 η l)))
private theorem integrable_eq_lem_228 (D : ConvexMeasureNs90 W) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨fin, supp, -⟩ := D.log_eq_zero_lem_28
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [show Set.Ico 1 (p : ℝ) ∈ ae D.m from supp] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem integrable_abs_integral_eq_lem (D : ConvexMeasureNs90 W) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := integrable_eq_lem_228 D (hγ.mul hγ')
private theorem sum_mem_lem_2032 (j : ℕ) (ϱ h_step_hyp_29182 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (IsConvexMeasureEqZeroPred18 η l j ϱ γ i μ * IsConvexMeasureEqZeroPred18 η l j h_step_hyp_29182 γ' i μ : ℝ) =
      ϱ * h_step_hyp_29182 * (j * convexMeasureDef_566 η l μ) + γ μ * γ' μ := by
  rcases convex_measure_eq_zero_lem_1098 η l μ with h | h
  · rw [Finset.sum_eq_single_of_mem 0 (by simp) fun i _ hi => by simp [IsConvexMeasureEqZeroPred18, ite_apply, h, hi]]
    simp [IsConvexMeasureEqZeroPred18, ite_apply, h]
  · rw [Finset.sum_range_succ, Finset.sum_congr rfl (g := fun _ => (ϱ * h_step_hyp_29182 : ℝ)) fun i hi => by
      simp [IsConvexMeasureEqZeroPred18, ite_apply, h, Finset.mem_range.1 hi, (Finset.mem_range.1 hi).ne]]
    simp [IsConvexMeasureEqZeroPred18, ite_apply, h, mul_comm]
omit [Fact p.Prime] in
private theorem ConvexMeasureNs1122.primeCardDef (h : ConvexMeasureNs1122 p η l) : 3 ≤ p := le_trans (by norm_num) h.val_fld_5902
theorem integral_eq_of_zmod_lem_4 (h : ConvexMeasureNs1122 p η l) {j : ℕ} {ϱ h_step_hyp_29182 : ℝ≥0} {γ γ'} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
    {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) : tensorLiouvilleDef_126 (matrix_linear_le_lem_12 D η l j ϱ γ L) (matrix_linear_le_lem_12 D η l j h_step_hyp_29182 γ' L) =
      ϱ * h_step_hyp_29182 * (j * absDef_16 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂zmodDef_38 p := by
  rw [matrix_linear_le_lem_12, matrix_linear_le_lem_12, (sum_integral_mem_of_zmod_lem_6 (convex_measure_eq_lem_7244 hγ) (convex_measure_eq_lem_7244 hγ') 0 hL).2.2, ← integral_finsetSum _ fun i _ =>
    integrable_abs_integral_eq_lem D (convex_measure_eq_lem_7244 hγ i) (convex_measure_eq_lem_7244 hγ' i)]
  simp only [sum_mem_lem_2032]
  rw [integral_add (((integrable_eq_lem_228 D (convex_measure_eq_lem_6614 η l)).const_mul _).const_mul _) (integrable_abs_integral_eq_lem D hγ hγ'),
    integral_const_mul, integral_const_mul, D.convex_measure_eq_lem_2316 h.primeCardDef, h.integral_eq_lem_82.1]

section h_step_hyp_11526
variable {j : ℕ} {E : towerBound → ZMod (p ^ j)}
private theorem convex_measure_eq_lem_1132 : ConvexMeasureStruct116 (convexMeasureDef_670 D η l j) := convex_measure_eq_lem_2480 fun _ => convex_measure_eq_lem_6614 η l
private theorem convex_measure_eq_lem_6398 : ConvexMeasureStruct116 (MatrixLinearNs1998 D η l j) := convex_measure_eq_lem_2480 fun _ => convex_measure_eq_lem_5600 η l
private theorem convex_measure_eq_lem_5728 (hE : MatrixLinearNs1134 E) : convexMeasureDef_670 D η l j E ⊞₂ MatrixLinearNs1998 D η l j E = IsMvpolyPolyIdealEqZeroPred12 W E := by
  rw [← convex_measure_eq_of_zmod_lem_620 (D := D) hE, ← abs_lt_lem_220 η l]
  exact (sum_integral_mem_of_zmod_lem_6 (fun _ => convex_measure_eq_lem_6614 η l) (fun _ => convex_measure_eq_lem_5600 η l) 0 hE).1.symm
private theorem abs_eq_zero_lem_328 (hE : MatrixLinearNs1134 E) : tensorLiouvilleDef_126 (convexMeasureDef_670 D η l j E) (MatrixLinearNs1998 D η l j E) = 0 := by
  rw [convexMeasureDef_670, MatrixLinearNs1998, (sum_integral_mem_of_zmod_lem_6 (fun _ => convex_measure_eq_lem_6614 η l) (fun _ => convex_measure_eq_lem_5600 η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ => integral_eq_zero_of_ae (.of_forall fun μ => ?_)
  rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h]
private theorem convex_measure_eq_lem_3326 (h : ConvexMeasureNs1122 p η l) (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (convexMeasureDef_670 D η l j E) ^ 2 = j * absDef_16 η := by
  have sq : ∀ μ, (convexMeasureDef_566 η l μ * convexMeasureDef_566 η l μ : ℝ) = convexMeasureDef_566 η l μ := fun μ => by
    rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h]
  rw [← convex_measure_eq_zero_lem_266, convexMeasureDef_670, (sum_integral_mem_of_zmod_lem_6 (fun _ => convex_measure_eq_lem_6614 η l) (fun _ => convex_measure_eq_lem_6614 η l) 0 hE).2.2]
  simp [sq, D.convex_measure_eq_lem_2316 h.primeCardDef, h.integral_eq_lem_82.1]
private theorem convex_measure_eq_lem_252 (hE : MatrixLinearNs1134 E) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (MatrixLinearNs1998 D η l j E) = norm_integral_eq_of_measurable_lem (MatrixLinearNs1998 D η l j E) ^ 2 := by
  have compl := fun _ : ℕ => convex_measure_eq_lem_5600 (p := p) η l
  rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_of_zmod_lem_620 (D := D) hE, MatrixLinearNs1998, (sum_integral_mem_of_zmod_lem_6 (fun _ => convex_measure_eq_lem_5646) compl 0 hE).2.2,
    (sum_integral_mem_of_zmod_lem_6 compl compl 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (.of_forall fun μ => ?_)
  rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h]
end h_step_hyp_11526

section F
variable {j : ℕ} {A A' : ConvexMeasureNs1340 W j}
private theorem convex_measure_lt_lem_178 (hA : ConvexMeasureStruct116 A) : ConvexMeasureStruct116 (convexMeasureDef_394 A) := by
  refine ⟨fun g L hL => ?_, fun L hL => ?_⟩ <;> obtain ⟨e, L₁, ind⟩ := core_arithmetic_prop_of_zmod_lem_16 hL
  · rw [convexMeasureDef_394, convex_measure_eq_lem_3814, convex_measure_eq_lem_5350 g e.1, hA.eqv g _ L₁]
    rfl
  · exact (convex_measure_eq_lem_350 ind (convex_measure_eq_lem_3042 e.1) (convex_measure_eq_lem_6708 e.1) (hA.eqv.polynomial_rings_exists_lem L₁)).2 (hA.coreArithmeticDef_824 _ L₁)
omit [W.IsDense] in
private theorem convex_measure_eq_lem_662 {n : ℕ} (h : j ≤ n) (A : ConvexMeasureNs1340 W j) : (convexMeasureDef_394 A).up (n + 1) = convexMeasureDef_394 (A.up n) := funext fun L => by
  have e₁ : zmodZmodDef_58 p 0 ∘ zmodZmodDef p (j + 1) ∘ L = zmodZmodDef_58 p 0 ∘ L := funext fun ω => zmod_eq_lem_558 (by omega) (by omega) _
  have e₂ : zmodZmodDef_138 p j ∘ zmodZmodDef p (j + 1) ∘ L = zmodZmodDef p j ∘ zmodZmodDef_138 p n ∘ L := funext fun ω => (combinatorics_graph_eq_of_zmod_lem_108 h _).symm
  simp only [ConvexMeasureNs1340.up, convexMeasureDef_394, e₁, e₂]
private theorem convex_measure_eq_of_zmod_lem_622 {L L' : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) {x y : W.M.F}
    (hx : ConvexMeasureConeNs2 (zmodZmodDef_138 p j ∘ L) x) (hy : ConvexMeasureConeNs2 (zmodZmodDef_138 p j ∘ L') y) :
    (IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ x) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L') ⊞₂ y) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) = (IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) ⊞₂ x) ⊞₂ y ∧
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ L) (zmodZmodDef_138 p j ∘ L')) ∧
    Indep (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ L) (zmodZmodDef_138 p j ∘ L')) := by
  have all : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ L) (zmodZmodDef_138 p j ∘ L'))) :=
    (convex_measure_prop_of_bij_lem_18 hL ((zmod_exists_of_bij_lem j).prodMap (zmod_exists_of_bij_lem j))).comp
      (convex_measure_eq_lem_4216 (Equiv.prodProdProdComm _ _ _ _))
  obtain ⟨low, high, ind⟩ := convex_measure_iff_lem_102.1 all
  obtain ⟨e, e', matrix_linear_ne_zero_lem_490⟩ := convex_measure_iff_lem_102.1 low
  have hx := hx.mono (convex_measure_eq_lem_7102 _ (zmodZmodDef_138 p j ∘ L'))
  have hy := hy.mono (inj_eq_lem_156 (zmodZmodDef_138 p j ∘ L) _)
  refine ⟨?_, (convex_measure_eq_lem_3186 ind (convex_measure_eq_lem_3042 low.1) (convex_measure_eq_lem_6708 low.1) hx hy).2, high, ind⟩
  rw [(convex_measure_eq_zero_lem_1022 matrix_linear_ne_zero_lem_490).1]
  exact (convex_measure_eq_lem_7626 ind (convex_measure_eq_lem_3042 e.1) (convex_measure_eq_lem_3042 e'.1) ((convex_measure_eq_zero_lem_1022 (W := W) matrix_linear_ne_zero_lem_490).1 ▸ convex_measure_eq_lem_3042 low.1)
    ((convex_measure_eq_lem_6708 e.1).mono (convex_measure_eq_lem_7102 _ _)) ((convex_measure_eq_lem_6708 e'.1).mono (inj_eq_lem_156 _ _)) hx hy).2.2
private theorem convex_measure_eq_lem_7424 (hA : Eqv A) (hF : Le A (IsMvpolyPolyIdealEqZeroPred12 W)) (hA' : Eqv A') (h : Le A A') : Le (convexMeasureDef_394 A) (convexMeasureDef_394 A') := by
  intro L L' hL
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_78 (p := p) j
  have hS := convex_measure_eq_lem_792 hL
  have high := fun {M : towerBound → ZMod (p ^ (j + 1))} (hM : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 M L')) =>
    convex_measure_iff_lem_102.1 (combinatorics_graph_prop_lem_866 hM (bij_zmod_eq_lem_8 j) (bij_zmod_eq_lem_8 j))
  have fix' := hA'.polynomial_rings_exists_lem (high hL).2.1
  obtain ⟨s₁, s₂, -, -⟩ := convex_measure_eq_of_zmod_lem_622 hS (hA.polynomial_rings_exists_lem (high hS).1) fix'
  obtain ⟨t₁, -, u, ind⟩ := convex_measure_eq_of_zmod_lem_622 hL (hA.polynomial_rings_exists_lem (high hL).1) fix'
  have sum := (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 u)).1
  have fn : IsConvexMeasureEqPred184 (fun ω => (zmodZmodDef_138 p j ∘ L) ω + (zmodZmodDef_138 p j ∘ L') ω) (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ L) (zmodZmodDef_138 p j ∘ L')) :=
    convex_measure_exists_lem_434 (fun c : _ × _ => c.1 + c.2) _
  have low : IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ fun ω => L ω + L' ω) (zmodZmodDef_58 p 0 ∘ L')) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) := by
    refine convex_measure_eq_lem_5488 (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Prod.mk.injEq, Function.comp, zmod_eq_lem_190] at e ⊢
    exacts [⟨by rw [e.1, e.2], e.2⟩, ⟨add_right_cancel (e.2 ▸ e.1), e.2⟩]
  have carry := combinatorics_graph_eq_lem_2574 hA hF sum (ind.symm.mono fn fun _ _ e => e) fun c => κ c.1 c.2
  have loc := ind.1
  rw [convexMeasureDef_394, convexMeasureDef_394, convexMeasureDef_394, s₁, s₂, t₁, low, ← h _ _ u, (convex_measure_eq_lem_3186 ind (convex_measure_eq_lem_3042 loc) (convex_measure_eq_lem_6708 loc)
    ((hA.polynomial_rings_exists_lem sum).mono fn) (fix'.mono (inj_eq_lem_156 _ _))).2, ← carry]
  simp only [Function.comp_def, hκ]
end F

set_option linter.unusedVariables false in
theorem submodule_sum_mem_lem (h : ConvexMeasureNs1122 p η l) : CoreArithmeticNs3170 D η l 0 fun _ => 0 where
  convex_measure_eq_lem_1910 := ⟨fun g _ _ => convex_measure_eq_zero_lem_972 g, fun _ _ => combinatorics_graph_eq_lem_170⟩
  unit _ _ _ := rfl
  flat _ _ _ := rfl
  sum_ne_zero_of_abs_lem _ _ := convex_measure_iff_lem_332 (t := 0) (congrArg (· ⊞₂ _) (convex_measure_eq_zero_lem_830 _).symm)
  mass _ _ := by simp
  val_fld_1738 _ _ _ := rfl
namespace CoreArithmeticNs3170
variable (h : ConvexMeasureNs1122 p η l) {j : ℕ} {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem finrank_abs_zmod_eq_lem {E} (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (G E) ^ 2 = j * absDef_16 η := by rw [(hG.sum_ne_zero_of_abs_lem E hE).schemes_curves_eq_lem_2.2.1, convex_measure_eq_lem_3326 h hE]
theorem convex_measure_eq_of_measurable_lem_2 {E} (hE : MatrixLinearNs1134 E) : G E ⊞₂ MatrixLinearNs1998 D η l j E = IsMvpolyPolyIdealEqZeroPred12 W E ∧ tensorLiouvilleDef_126 (G E) (MatrixLinearNs1998 D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := matrix_linear_eq_lem_10900 hE
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  have le := convex_measure_le_lem_2950 (x := G E) matrix_linear_eq_lem_3368 (polynomial_rings_prop_lem_2038 _ fun _ => convex_measure_eq_lem_6614 η l) (polynomial_rings_prop_lem_2038 _ fun _ => convex_measure_eq_lem_5600 η l)
  change tensorLiouvilleDef_126 (G E) (MatrixLinearNs1998 D η l j E) ≤ tensorLiouvilleDef_126 (convexMeasureDef_670 D η l j E) (MatrixLinearNs1998 D η l j E) + convexMeasureDef_746 _ _ (convexMeasureDef_670 D η l j E) * _ at le
  rw [hG.sum_ne_zero_of_abs_lem E hE, zero_mul, add_zero, abs_eq_zero_lem_328 hE] at le
  have top := convex_measure_le_lem_3988 (convexMeasureDef_670 D η l j E) (MatrixLinearNs1998 D η l j E)
  rw [convex_measure_eq_lem_5728 hE, abs_eq_zero_lem_328 hE, convex_measure_eq_lem_3326 h hE] at top
  have sq := abs_le_lem_16 (IsMvpolyPolyIdealEqZeroPred12 W E) (G E ⊞₂ MatrixLinearNs1998 D η l j E)
  rw [convex_measure_eq_lem_2624 hE (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem hE) (convex_measure_eq_lem_6398.eqv.polynomial_rings_exists_lem hE), convex_measure_le_lem_3988, hG.finrank_abs_zmod_eq_lem h hE, hG.mass E hE, convex_measure_eq_lem_252 hE,
    top] at sq
  have nonneg := sq_nonneg (dist (IsMvpolyPolyIdealEqZeroPred12 W E) (G E ⊞₂ MatrixLinearNs1998 D η l j E))
  exact ⟨(dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))).symm, by linarith⟩
theorem abs_eq_lem_1510 : Le G (IsMvpolyPolyIdealEqZeroPred12 W) :=
  combinatorics_graph_eq_lem_6370 (exp_le_lem_350 hG.convex_measure_eq_lem_1910 hG.convex_measure_eq_lem_1910.eqv convex_measure_eq_lem_6398.eqv hG.flat) (fun _ _ => rfl) fun _ hE => (hG.convex_measure_eq_of_measurable_lem_2 h hE).1
theorem zmod_lt_lem_36 {n : ℕ} (hn : j ≤ n) : ConvexMeasureStruct116 (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (IsMvpolyPolyIdealEqZeroPred12 W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, MatrixLinearNs1134 E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, MatrixLinearNs1134 E → tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (G.up n E) = j * absDef_16 η) ∧
    ∀ E, MatrixLinearNs1134 E → MatrixLinearExpansionNs (matrixDerivDef_4 W n E) (G.up n E) (convexMeasureDef_818 D n (fun i => if i < j then convexMeasureDef_566 η l else 0) E) := by
  have low := fun {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) => hE.comp (inj_zmod_eq_lem_18 hn)
  refine ⟨combinatorics_graph_eq_lem_3812 hG.convex_measure_eq_lem_1910 (inj_zmod_eq_lem_18 hn), combinatorics_graph_eq_lem_1052 hG.flat (inj_zmod_eq_lem_18 hn) (zmod_le_lem_42 hn), fun E E' hE => ?_,
    fun β E hE => ?_, fun E hE => ?_, fun E hE => ?_⟩
  · obtain ⟨u, -, ind⟩ := convex_measure_iff_lem_102.1 hE
    have := combinatorics_graph_eq_lem_2574 hG.convex_measure_eq_lem_1910.eqv (hG.abs_eq_lem_1510 h) (low u) (ind.mono (convex_measure_exists_lem_434 _ _) fun _ _ e => e) (zmodZmodDef p j)
    rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (G.up n E)]
    simpa only [ConvexMeasureNs1340.up, Function.comp_def, zmod_le_lem_42 hn] using this
  · obtain ⟨β', hβ⟩ := zmod_iff_lem_34 hn β.isUnit
    simpa only [ConvexMeasureNs1340.up, Function.comp_def, zmod_le_lem_74 hn, hβ] using hG.unit β' _ (low hE)
  · obtain ⟨B, hB⟩ := matrix_linear_eq_lem_10900 hE
    obtain ⟨B₁, B₂, split, h₁, h₂⟩ := combinatorics_graph_exists_lem_42 hE hB (Finset.range_subset_range.2 hn)
    obtain ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 (combinatorics_graph_prop_lem_412 hE (Finset.range_subset_range.2 hn))
    have fix : ConvexMeasureConeNs2 (IsZmodZmodLtPred10 p (Finset.range j) E) (G.up n E) := (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (low hE)).mono
      (combinatorics_graph_prop_lem_1318 fun _ _ e => (combinatorics_graph_iff_of_zmod_lem_6 hn).2 (by simpa using e))
    rw [← hB.top, split.coreArithmeticDef_324.1, h₁.top, h₂.top, convex_measure_eq_lem_5090, combinatorics_graph_eq_lem_4000 ind.symm (convex_measure_eq_lem_3042 u'.1) (convex_measure_eq_lem_6708 u'.1)
      (convex_measure_eq_lem_6708 u.1) fix, ← combinatorics_graph_le_lem_2476 hn, hG.mass _ (low hE)]
  · rw [← convex_measure_lt_of_zmod_lem_18 hn (fun _ => convex_measure_eq_lem_6614 η l) hE]
    exact zmod_eq_lem_698 hn hE (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (low hE)) (convex_measure_eq_lem_1132.eqv.polynomial_rings_exists_lem (low hE)) (hG.sum_ne_zero_of_abs_lem _ (low hE))
theorem convex_measure_eq_lem_4822 : ConvexMeasureStruct116 (convexMeasureDef_394 G) := convex_measure_lt_lem_178 hG.convex_measure_eq_lem_1910
theorem convex_measure_eq_lem_3322 {L} (hL : MatrixLinearNs1134 L) : convexMeasureDef_394 G L ⊞₂ LinearRecurrenceNatNs8 D η l j L = IsMvpolyPolyIdealEqZeroPred12 W L := by
  obtain ⟨e, L₁, ind⟩ := core_arithmetic_prop_of_zmod_lem_16 hL
  rw [convexMeasureDef_394, LinearRecurrenceNatNs8, ← (convex_measure_eq_lem_3186 ind (convex_measure_eq_lem_3042 e.1) (convex_measure_eq_lem_6708 e.1) (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem L₁) (convex_measure_eq_lem_6398.eqv.polynomial_rings_exists_lem L₁)).2,
    (hG.convex_measure_eq_of_measurable_lem_2 h L₁).1, convex_measure_le_of_log_zmod_lem_8 hL]
theorem log_eq_lem_234 {L} (hL : MatrixLinearNs1134 L) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W L) (convexMeasureDef_394 G L) = Real.log p + j * absDef_16 η ∧
    norm_integral_eq_of_measurable_lem (convexMeasureDef_394 G L) ^ 2 = Real.log p + j * absDef_16 η := by
  obtain ⟨e, L₁, ind⟩ := core_arithmetic_prop_of_zmod_lem_16 hL
  have prod := fun {y : W.M.F} (hy : ConvexMeasureConeNs2 (zmodZmodDef_138 p j ∘ L) y) =>
    (convex_measure_eq_lem_2958 ind (convex_measure_eq_lem_3042 e.1) (convex_measure_eq_lem_6708 e.1) hy (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem L₁) 1 1).1
  simp only [one_smul, NNReal.coe_one, one_mul, convex_measure_eq_lem_5852 e.1, e.H, ZMod.card] at prod
  rw [convex_measure_le_of_log_zmod_lem_8 hL, ← convex_measure_eq_zero_lem_266, convexMeasureDef_394, prod (convex_measure_eq_lem_6708 L₁.1), prod (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem L₁), hG.mass _ L₁, convex_measure_eq_zero_lem_266,
    hG.finrank_abs_zmod_eq_lem h L₁]
  exact ⟨rfl, rfl⟩
theorem convex_measure_eq_of_zmod_lem_456 (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : MatrixLinearNs1134 L) : convexMeasureDef_394 G (fun ω => β * L ω) = convexMeasureDef_394 G L := by
  obtain ⟨e, L₁, ind⟩ := core_arithmetic_prop_of_zmod_lem_16 hL
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_720 j (β : ZMod (p ^ (j + 1)))
  obtain ⟨β', hβ⟩ := zmod_iff_lem_34 j.le_succ β.isUnit
  obtain ⟨u, matrix_linear_ne_zero_lem_490⟩ := ind.symm.wittSubspaceDef_454 L₁ fun _ => β'.mulLeft
  have low : IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ fun ω => (β : ZMod (p ^ (j + 1))) * L ω) = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) := by
    refine convex_measure_eq_lem_5488 (fun _ _ e => ?_) fun _ _ e => ?_ <;> simp only [Function.comp, zmod_le_lem_16] at e ⊢
    exacts [by rw [e], mul_left_cancel₀ ((prime_zmod_iff_lem_2 _).1 β.isUnit) e]
  have carry := combinatorics_graph_eq_lem_2574 hG.convex_measure_eq_lem_1910.eqv (hG.abs_eq_lem_1510 h) u matrix_linear_ne_zero_lem_490 κ
  rw [convexMeasureDef_394, convexMeasureDef_394, low, ← hG.unit β' _ L₁]
  simpa only [Function.comp_def, hκ, ← hβ, Units.mulLeft_apply] using carry
theorem convex_measure_eq_lem_6112 : Le (convexMeasureDef_394 G) (convexMeasureDef_394 G) := convex_measure_eq_lem_7424 hG.convex_measure_eq_lem_1910.eqv (hG.abs_eq_lem_1510 h) hG.convex_measure_eq_lem_1910.eqv hG.flat
theorem zmod_eq_lem_384 : Le (convexMeasureDef_394 G) (IsMvpolyPolyIdealEqZeroPred12 W) :=
  combinatorics_graph_eq_lem_6370 (convex_measure_eq_lem_7424 hG.convex_measure_eq_lem_1910.eqv (hG.abs_eq_lem_1510 h) convex_measure_eq_zero_lem_496 (hG.abs_eq_lem_1510 h)) (fun _ _ => rfl) fun _ hL => (convex_measure_le_of_log_zmod_lem_8 hL).symm
theorem convex_measure_eq_of_zmod_lem_124 {L L' : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    convexMeasureDef_394 G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' = convexMeasureDef_394 G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨u, -, h_step_hyp_13374⟩ := convex_measure_iff_lem_102.1 hL
  obtain ⟨e, L₁, ind⟩ := core_arithmetic_prop_of_zmod_lem_16 u
  have high := combinatorics_graph_prop_lem_866 hL (bij_zmod_eq_lem_8 j) (inj_zmod_eq_lem_18 j.le_succ)
  obtain ⟨-, low, matrix_linear_ne_zero_lem_490⟩ := convex_measure_iff_lem_102.1 high
  have h_step_hyp_10376 : Indep (zmodZmodDef_58 p 0 ∘ L) (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ L) (zmodZmodDef p j ∘ L')) :=
    ((h_step_hyp_13374.symm.mono (convex_measure_exists_lem_434 (zmodZmodDef p j) L') (convex_measure_exists_lem_434 (fun x => (zmodZmodDef_58 p 0 x, zmodZmodDef_138 p j x)) L)).convex_measure_eq_lem_18 ind).2.mono
      (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)
  have cancel := fun {y : W.M.F} hy => (convex_measure_eq_lem_3186 (y := y) h_step_hyp_10376 (convex_measure_eq_lem_3042 e.1) (convex_measure_eq_lem_6708 e.1) hy
    ((hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem low).mono (inj_eq_lem_156 _ _))).2
  have shift : convexMeasureDef_394 G (fun ω => L ω + p * L' ω) =
      IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ G fun ω => (zmodZmodDef_138 p j ∘ L) ω + (zmodZmodDef p j ∘ L') ω := by
    simp only [convexMeasureDef_394, Function.comp_def, ← sum_zmod_exists_lem, matrix_linear_eq_of_zmod_lem_42]
  rw [shift, convexMeasureDef_394, ConvexMeasureNs1340.up, ← cancel ((hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem L₁).mono (convex_measure_eq_lem_7102 _ _)), ← hG.flat _ _ high,
    cancel ((hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 high)).1).mono (convex_measure_exists_lem_434 (fun c : _ × _ => c.1 + c.2) _))]
omit h hG in
private theorem convex_measure_eq_zero_lem_862 : ConvexMeasureStruct116 (LinearRecurrenceNatNs8 D η l j) := combinatorics_graph_eq_lem_3812 convex_measure_eq_lem_6398 (bij_zmod_eq_lem_8 j)
theorem convex_measure_prop_lem_636 {L} (hL : MatrixLinearNs1134 L) : tensorLiouvilleDef_126 (convexMeasureDef_394 G L) (G.up (j + 1) L) = j * absDef_16 η ∧
    tensorLiouvilleDef_126 (LinearRecurrenceNatNs8 D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, ConvexMeasureConeNs14 (a • convexMeasureDef_394 G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨convex_measure_eq_lem_1910, flat, le, -, mass, -⟩ := hG.zmod_lt_lem_36 h j.le_succ
  have fix := (hG.convex_measure_eq_lem_4822 h).eqv.polynomial_rings_exists_lem hL
  have complex_analytic_mem_lem_166 := (convex_measure_eq_zero_lem_862 (D := D) (η := η) (l := l)).eqv.polynomial_rings_exists_lem hL
  have h₂ := convex_measure_le_lem_2224 convex_measure_eq_lem_1910 (ϱ := 1) (by simpa only [one_smul] using le) hL.1 (f := id) hL fix (combinatorics_graph_eq_lem_5912 hG.val_fld_1738 hL)
  rw [Function.id_comp, zero_mul, sub_zero, ConvexMeasureNs1340.up, hG.finrank_abs_zmod_eq_lem h (hL.comp (inj_zmod_eq_lem_18 j.le_succ))] at h₂
  have h₀ := convex_measure_le_lem_1746 convex_measure_eq_lem_1910 flat hL (complex_analytic_mem_lem_166.convex_measure_eq_lem_7594 hL.1)
  have h₁ := convex_measure_le_lem_3684 (G.up (j + 1) L) (convexMeasureDef_394 G L) (LinearRecurrenceNatNs8 D η l j L)
  rw [hG.convex_measure_eq_lem_3322 h hL, convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W L), mass L hL] at h₁
  have e₁ : tensorLiouvilleDef_126 (G.up (j + 1) L) (convexMeasureDef_394 G L) = j * absDef_16 η := by linarith
  have e₂ : tensorLiouvilleDef_126 (G.up (j + 1) L) (LinearRecurrenceNatNs8 D η l j L) = 0 := by linarith
  refine ⟨(convex_measure_eq_lem_500 _ _).trans e₁, (convex_measure_eq_lem_500 _ _).trans e₂, fun a b => ?_⟩
  obtain ⟨B, hB⟩ := matrix_linear_eq_lem_10900 hL
  obtain ⟨matrix_linear_eq_lem_3368, coreArithmeticDef_824, on, polynomial_rings_prop_lem_2038⟩ := val_mem_lem ⟨(hG.convex_measure_eq_lem_4822 h).coreArithmeticDef_824 L hL, fix.on hB.ge⟩ ⟨convex_measure_eq_zero_lem_862.coreArithmeticDef_824 L hL, complex_analytic_mem_lem_166.on hB.ge⟩
    ((hG.convex_measure_eq_lem_3322 h hL).trans hB.top.symm)
  have abs_le_lem_984 := (polynomial_rings_prop_lem_2038 _ ((convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem hL).on hB.ge)).2 (by rw [hB.top, convex_measure_eq_lem_500, mass L hL, e₁, e₂, add_zero])
  rw [convex_measure_eq_lem_5090]
  exact (convex_measure_prop_lem_938 matrix_linear_eq_lem_3368 ⟨(hG.convex_measure_eq_lem_4822 h).coreArithmeticDef_824 L hL, fix.convex_measure_eq_lem_4508 hL.1⟩ ⟨coreArithmeticDef_824, on.convex_measure_eq_lem_4508⟩ ((convex_measure_eq_lem_1910.coreArithmeticDef_824 L hL).smul b)
    ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).2 (ConvexMeasureNs1122.smul ((matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 abs_le_lem_984) b)) a).1
theorem convex_measure_eq_lem_7404 : ConvexMeasureStruct116 (LinearRecurrenceNatNs8 D η l j) := convex_measure_eq_zero_lem_862
theorem convex_measure_prop_lem_672 {L} (hL : MatrixLinearNs1134 L) : MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (convexMeasureDef_394 G L) (matrix_linear_le_lem_12 D η l j 1 1 L) ∧
    MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (G.up (j + 1) L) (matrix_linear_le_lem_12 D η l j 1 0 L) := by
  obtain ⟨e, L₁, ind⟩ := core_arithmetic_prop_of_zmod_lem_16 hL
  constructor
  · have first : IsConvexMeasureEqZeroPred18 η l j 1 1 0 = 1 := by
      refine Eq.trans ?_ (abs_lt_lem_220 η l)
      rcases j with _ | j <;> simp [IsConvexMeasureEqZeroPred18, add_comm]
    have IsCombinatoricsGraphLtPred14 : convexMeasureDef_818 D j (fun i => IsConvexMeasureEqZeroPred18 η l j 1 1 (i + 1)) (zmodZmodDef_138 p j ∘ L) = convexMeasureDef_670 D η l j (zmodZmodDef_138 p j ∘ L) := by
      refine convex_measure_eq_lem_5068 fun i hi => congrArg (D.zmod_eq_of_measurable_lem_2 · _) ?_
      rcases (Nat.succ_le_of_lt (Finset.mem_range.1 hi)).lt_or_eq with hj | hj
      · simp [IsConvexMeasureEqZeroPred18, hj, hj.ne]
      · simp [IsConvexMeasureEqZeroPred18, ← hj]
    rw [matrix_linear_le_lem_12, convex_measure_eq_of_zmod_lem_250 (convex_measure_eq_lem_7244 convex_measure_eq_lem_5646) hL, first, IsCombinatoricsGraphLtPred14, D.one _ e, (convex_measure_eq_of_zmod_lem_510 hL).1]
    exact convex_measure_prop_lem_824 ind (convex_measure_eq_lem_3042 e.1) (convex_measure_eq_lem_6708 e.1) (zmod_eq_lem_958 L₁) (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem L₁) (convex_measure_eq_lem_1132.eqv.polynomial_rings_exists_lem L₁) j
      (hG.sum_ne_zero_of_abs_lem _ L₁)
  · have convex_measure_ne_zero_lem_166 : IsConvexMeasureEqZeroPred18 η l j 1 0 = fun i => if i < j then convexMeasureDef_566 η l else 0 := funext fun i => by simp [IsConvexMeasureEqZeroPred18]
    rw [matrix_linear_le_lem_12, convex_measure_ne_zero_lem_166]
    exact (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.2 L hL
set_option linter.unusedVariables false in
theorem convex_measure_prop_lem_898 {G' : ConvexMeasureNs1340 W (j + 1)} (hG' : ConvexMeasureStruct116 G') (hF : Le G' (IsMvpolyPolyIdealEqZeroPred12 W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (convexMeasureDef_394 G)) : Le (G'.up (j + 2)) (convexMeasureDef_394 G') := by
  obtain ⟨convex_measure_eq_lem_1910, -, le, -⟩ := hG.zmod_lt_lem_36 h j.le_succ
  have up : Le (G'.up (j + 2)) ((convexMeasureDef_394 G).up (j + 2)) :=
    combinatorics_graph_eq_lem_1052 h₂ (inj_zmod_eq_lem_18 (j + 1).le_succ) (zmod_le_lem_42 (j + 1).le_succ)
  rw [convex_measure_eq_lem_662 j.le_succ] at up
  exact Le.trans (hG'.eqv.comp (inj_zmod_eq_lem_18 (j + 1).le_succ)) (convex_measure_lt_lem_178 convex_measure_eq_lem_1910) (convex_measure_lt_lem_178 hG').eqv up
    (convex_measure_eq_lem_7424 convex_measure_eq_lem_1910.eqv le hG'.eqv h₁)
end CoreArithmeticNs3170

end PlacedTensorLiouville.MatrixLinearNs370
