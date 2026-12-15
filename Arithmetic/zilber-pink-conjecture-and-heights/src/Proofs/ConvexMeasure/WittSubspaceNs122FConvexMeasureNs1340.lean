module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure1822
public import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmetic2Part2
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
export _root_.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122 (convex_measure_eq_lem_4804)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.WittSubspaceNs122
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
export _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs (abs_mem_lem_326)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Indep (wittSubspaceDef_454)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Indep
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1140
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1140 (add)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1140
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Le
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Le (trans)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Le
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureNs352 convex_measure_eq_lem_350 convex_measure_eq_lem_3186 convex_measure_eq_lem_7626 convex_measure_eq_zero_lem_192 MatrixLinearExpansionNs)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (ConvexMeasureExactNs2 bij_zmod_eq_lem_8 inj_zmod_eq_lem_18 zmod_exists_of_bij_lem val_mem_lem closed_abs_eq_lem_2)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (zmodZmodDef_58 zmod_eq_lem_1126 zmod_eq_lem_558 zmod_eq_lem_190 zmod_le_lem_16 convex_measure_eq_zero_lem_496)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (abs_eq_lem_178 zmodZmodDef_138 zmod_eq_lem_78 matrix_linear_eq_of_zmod_lem_42 zmod_eq_lem_720 convex_measure_le_lem_1746)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (prime_zmod_iff_lem_2 zmod_iff_lem_34 convex_measure_prop_lem_1298 convex_measure_le_lem_3902 convex_measure_iff_lem_332 convex_measure_le_lem_2224)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (zmodZmodDef zmod_le_lem_42 zmod_le_lem_74 zmod_iff_lem_56 zmod_le_lem_66 sum_zmod_exists_lem)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26 (IsTensorLiouvilleLtPred)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureConeNs26
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearExpansionNs
export _root_.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearExpansionNs (coreArithmeticDef_824)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.MatrixLinearExpansionNs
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
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p}

abbrev ConvexMeasureNs1340 (W : primeZmodDef_40 p) (j : ℕ) : Type := (towerBound → ZMod (p ^ j)) → W.M.F
def matrixDerivDef_4 (W : primeZmodDef_40 p) (j : ℕ) : ConvexMeasureNs1340 W j := fun E => core_arithmetic_prop_lem_1546 (Finset.range j) fun i => IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘
    E)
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
  (if i < j then ϱ • convexMeasureDef_566 η l else 0) + (if i = 0 then γ * (1 - convexMeasureDef_566 η l) else 0) + if i = j then γ
      * convexMeasureDef_566 η l else 0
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
  Finset.range_mono (Finset.mem_range.1 h).le
private theorem convex_measure_eq_lem_6630 {j i : ℕ} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) (hi : i < j) {γ : ℝ → ℝ≥0}
    (hγ : ConvexMeasureNs1140 p γ) : ConvexMeasureConeNs2 (zmodZmodDef_58 p i ∘ E) (D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p i ∘ E)) :=
  (D.eqv γ hγ).polynomial_rings_exists_lem (combinatorics_graph_subset_lem_4 hE hi)
private theorem zmod_eq_lem_958 {j : ℕ} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs2 E (matrixDerivDef_4 W j E) :=
  (closed_abs_eq_lem_2 E).1.core_arithmetic_prop_lem_1546 fun i _ ↦ (convex_measure_eq_lem_6708 (hE.1.comp _)).mono fun _ _ e ↦ congrArg (zmodZmodDef p i) e
theorem convex_measure_prop_of_zmod_lem_252 {j : ℕ} {B : WittSubspaceNs122} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) (hB : B.Is E) :
    FilteredRingGrading.ConvexMeasureShiftNs (matrixDerivDef_4 W j E) (convexMeasureDef_666 W j B E) ∧ (ConvexMeasureConeNs14 (matrixDerivDef_4 W j E) ∧ ConvexMeasureConeNs2 E (matrixDerivDef_4 W j E)) ∧
      (ConvexMeasureConeNs14 (convexMeasureDef_666 W j B E) ∧ B.ArtinGaloisNs2186 (convexMeasureDef_666 W j B E)) ∧
      (∀ γ : ℕ → ℝ → ℝ≥0, (∀ i, ConvexMeasureNs1140 p (γ i)) → FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W j E) (convexMeasureDef_666 W j B E) (convexMeasureDef_818 D j
          γ E)) ∧
      ∀ y, B.MatrixLinearNs2764 W y → FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W j E) (convexMeasureDef_666 W j B E) y := by
  have matrixLinearDef_1292 := fun i (hi : i ∈ Finset.range j) ↦ combinatorics_graph_eq_zero_lem_406 (W := W) hE hB (polynomial_rings_mem_lem_152 hi)
    (combinatorics_graph_le_lem_2476 (Finset.mem_range.1 hi).le) (congrArg (· ⊞₂ B.mvpoly_poly_eq_lem_14 W) (combinatorics_graph_eq_lem_5148 (Finset.mem_range.1
        hi).le))
  have pc := fun i hi ↦ abs_eq_zero_lem_236 (matrixLinearDef_1292 i hi).1
  have pm := fun i hi s (hs : s ⊆ Finset.range j) ↦ combinatorics_graph_mem_lem_396 hE (pc i hi)
    (fun k hk ↦ (matrixLinearDef_1292 i hi).2.2.2.1 k hk _ (convex_measure_eq_lem_6708 (hE.1.comp (zmodZmodDef_58 p k)))) hs
  obtain ⟨o, prop_fld_2348, h_eq_hyp_3230, bp⟩ := combinatorics_graph_eq_zero_lem_420 (Finset.range j) (fun i hi ↦ (matrixLinearDef_1292 i hi).1)
    (fun i hi l hl ↦ ⟨by rw [combinatorics_graph_le_lem_2476 (Finset.mem_range.1 hl).le]; exact pm i hi _ (polynomial_rings_mem_lem_152 hl),
      (pc i hi).box _
        (by rw [combinatorics_graph_eq_lem_5148 (Finset.mem_range.1 hl).le]; exact pm i hi _ Finset.sdiff_subset) _
        (matrixLinearDef_1292 i hi).2.2.2.2.1⟩)
    (fun i hi ↦ (matrixLinearDef_1292 i hi).2.1) fun i hi ↦ (matrixLinearDef_1292 i hi).2.2.1
  refine ⟨o, ⟨prop_fld_2348, zmod_eq_lem_958 hE⟩, ⟨h_eq_hyp_3230, (closed_abs_eq_lem_8 B).1.core_arithmetic_prop_lem_1546 fun i _ ↦ (closed_abs_eq_lem_8 B).1.box _
    (((convex_measure_eq_lem_6708 (hE.1.comp fun x : ZMod (p ^ j) ↦ x.val / p ^ i)).mono fun _ _ e ↦
        by simp [e]).on
      hB.ge) _ B.matrix_linear_eq_lem_3086.2⟩, fun γ hγ ↦ (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 o _).2 (bp _ fun i hi ↦ (pc i hi).core_arithmetic_prop_lem_1546
          fun k hk ↦
    (matrixLinearDef_1292 i hi).2.2.2.1 k (Finset.mem_range.1 hk) _ (convex_measure_eq_lem_6630 hE (Finset.mem_range.1 hk) (hγ k))),
    fun y hy ↦ (FilteredRingGrading.ConvexMeasureShiftNs.polynomial_rings_iff_lem_330 o _).2 (bp _ fun i hi ↦ (matrixLinearDef_1292 i hi).2.2.2.2.2 y hy)⟩
theorem zmod_eq_lem_108 (j : ℕ) : Eqv (matrixDerivDef_4 W j) := by
  intro g E hE
  simp only [matrixDerivDef_4, abs_eq_lem_178]
  exact convex_measure_eq_lem_5068 fun i _ ↦ convex_measure_eq_lem_5350 g (hE.1.comp _)
private theorem core_arithmetic_prop_of_zmod_lem_16 {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    MatrixLinearNs1134 (zmodZmodDef_58 p 0 ∘ L) ∧ MatrixLinearNs1134 (zmodZmodDef_138 p j ∘ L) ∧ Indep (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_138 p j ∘ L) :=
  convex_measure_iff_lem_102.1 (convex_measure_prop_of_bij_lem_18 hL (zmod_exists_of_bij_lem j))
omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_254 {i j : ℕ} (hi : i ≤ j) (L : towerBound → ZMod (p ^ (j + 1))) :
    IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ zmodZmodDef_138 p j ∘ L) = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.Ico 1 (i + 1)) L) := by
  refine convex_measure_eq_lem_5488 (combinatorics_graph_prop_lem_1318 fun ω ω' h ↦ (combinatorics_graph_iff_of_zmod_lem_6 hi).2 fun l hl ↦ by
    simpa [zmod_eq_lem_1126] using h (l + 1) (by simp; omega)) (combinatorics_graph_iff_lem_84.2 fun ω ω' h k hk ↦ ?_)
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by simp at hk; omega⟩
  simpa [zmod_eq_lem_1126] using (combinatorics_graph_iff_of_zmod_lem_6 hi).1 h l (by simp at hk; omega)
omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_76 {i j : ℕ} (hi : i ≤ j) {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p (i + 1) ∘ L) = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ zmodZmodDef_138 p j ∘ L) := by
  rw [convex_measure_eq_of_zmod_lem_254 hi, combinatorics_graph_le_lem_2476 (by omega : i + 1 ≤ j + 1), ← combinatorics_graph_eq_lem_3016 (s := Finset.Ico
      1 (i + 1)) hL
    (by simp) fun x ↦ by simp; omega, show Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1))
        by ext; simp; omega]
omit [W.IsDense] in
private theorem convex_measure_le_of_log_zmod_lem_8 {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    IsMvpolyPolyIdealEqZeroPred12 W L = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_138 p j ∘ L) := by
  simpa [zmod_le_lem_66, Function.comp_def] using convex_measure_eq_of_zmod_lem_76 le_rfl hL
theorem convex_measure_eq_of_zmod_lem_510 {j : ℕ} {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    matrixDerivDef_4 W (j + 1) L = (j : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ matrixDerivDef_4 W j (zmodZmodDef_138 p j ∘ L) ∧
    matrixDerivDef_4 W (j + 1) L = matrixDerivDef_4 W j (zmodZmodDef p j ∘ L) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ L) := by
  obtain ⟨𝒦, h_step_hyp_13302, hd⟩ := combinatorics_graph_lt_lem_542 (W := W) hL
  have m := fun s (hs : s ⊆ Finset.range (j + 1)) ↦ combinatorics_graph_mem_lem_396 hL (abs_mem_lem_326 h_step_hyp_13302) hd hs
  have hr : ∀ i ≤ j + 1, IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p i ∘ L) ∈ 𝒦 := fun i hi ↦ by
    rw [combinatorics_graph_le_lem_2476 hi]; exact m _ fun x ↦ by simp; omega
  unfold matrixDerivDef_4
  refine ⟨?_, ?_⟩
  · rw [combinatorics_graph_eq_lem_1084 h_step_hyp_13302 fun i hi ↦ hr i hi.le, combinatorics_graph_le_lem_2476 (Nat.zero_le _), Finset.range_zero,
      combinatorics_graph_eq_zero_lem_444, convex_measure_eq_lem_2438, convex_measure_eq_lem_5068 fun i hi ↦ convex_measure_eq_of_zmod_lem_76 (Finset.mem_range.1 hi).le hL,
      convex_measure_eq_lem_5844 h_step_hyp_13302 (fun _ _ ↦ hd 0 (by omega)) fun i hi ↦ by
        rw [convex_measure_eq_of_zmod_lem_254 (Finset.mem_range.1 hi).le]; exact m _ fun x ↦ by simp at hi ⊢; omega,
      card_eq_lem_654 h_step_hyp_13302 (hd 0 (by omega)), Finset.card_range]
  · rw [combinatorics_graph_eq_lem_2848 h_step_hyp_13302 fun i hi ↦ hr i hi.le]
    exact congrArg (· ⊞₂ _) (convex_measure_eq_lem_5068 fun i hi ↦ congrArg (IsMvpolyPolyIdealEqZeroPred12 W)
      (funext fun ω ↦ (zmod_iff_lem_56 (Finset.mem_range.1 hi).le (Nat.le_succ j) (L ω)).symm))
private theorem convex_measure_lt_of_zmod_lem_14 (D : ConvexMeasureNs90 W) {j : ℕ} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) :
    ∃ 𝒦 : Set W.M.F, CoreArithmeticNs488 𝒦 ∧ (∀ γ, ConvexMeasureNs1140 p γ → ∀ i < j, D.zmod_eq_of_measurable_lem_2 γ (zmodZmodDef_58 p i ∘ E) ∈ 𝒦) ∧ ∀ x
        ∈ 𝒦, ConvexMeasureConeNs14 x := by
  obtain ⟨𝒦, h_step_hyp_13302, hb, hN, -⟩ := D.flat (σ := Fin j) (E := fun i ↦ zmodZmodDef_58 p i ∘ E) (combinatorics_graph_lt_lem_636 hE)
  exact ⟨𝒦, h_step_hyp_13302, fun γ hγ i hi ↦ hb γ ⟨i, hi⟩ hγ, fun x hx ↦ (hN x hx).1⟩
theorem convex_measure_eq_lem_2480 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (h : ∀ i, ConvexMeasureNs1140 p (γ i)) : ConvexMeasureStruct116 (convexMeasureDef_818 D j γ) := by
  refine ⟨fun g E hE ↦ ?_, fun E hE ↦ ?_⟩
  · simp only [convexMeasureDef_818, abs_eq_lem_178]
    exact convex_measure_eq_lem_5068 fun i hi ↦ D.eqv _ (h i) g _ (combinatorics_graph_subset_lem_4 hE (Finset.mem_range.1 hi))
  · obtain ⟨𝒦, h_step_hyp_13302, hb, hN⟩ := convex_measure_lt_of_zmod_lem_14 D hE
    exact hN _ ((CombinatoricsGraphVarNs.abs_mem_lem_326 h_step_hyp_13302).core_arithmetic_prop_lem_1546 fun i hi ↦ hb _ (h i) i (Finset.mem_range.1 hi))
theorem sum_integral_mem_of_zmod_lem_6 {j : ℕ} {γ γ' : ℕ → ℝ → ℝ≥0} (h : ∀ i, ConvexMeasureNs1140 p (γ i)) (h' : ∀ i, ConvexMeasureNs1140 p (γ'
    i)) (c : ℝ≥0)
    {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : convexMeasureDef_818 D j (γ + γ') E = convexMeasureDef_818 D j γ E ⊞₂ convexMeasureDef_818 D j γ'
        E ∧
      convexMeasureDef_818 D j (c • γ) E = c • convexMeasureDef_818 D j γ E ∧
      tensorLiouvilleDef_126 (convexMeasureDef_818 D j γ E) (convexMeasureDef_818 D j γ' E) = ∑ i ∈ Finset.range j, ∫ μ, (γ i μ * γ' i μ : ℝ)
               ∂D.m := by
  obtain ⟨𝒦, h_step_hyp_13302, hb, -⟩ := convex_measure_lt_of_zmod_lem_14 D hE
  have m := fun {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) i (hi : i ∈ Finset.range j) ↦
    hb _ (hγ i) i (Finset.mem_range.1 hi)
  have u := fun i (hi : i ∈ Finset.range j) ↦ combinatorics_graph_subset_lem_4 hE (Finset.mem_range.1 hi)
  unfold convexMeasureDef_818
  refine ⟨(convex_measure_eq_lem_5068 fun i hi ↦ D.add (h i) (h' i) (u i hi)).trans (convex_measure_eq_lem_5844 h_step_hyp_13302 (m h) (m h')),
    (convex_measure_eq_lem_5068 fun i hi ↦ D.smul (h i) (u i hi) c).trans (convex_measure_eq_lem_336 _ _ _).symm, ?_⟩
  rw [sum_mem_lem_1902 h_step_hyp_13302 ((abs_mem_lem_326 h_step_hyp_13302).core_arithmetic_prop_lem_1546 (m h)) (m h')]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [convex_measure_eq_lem_500, sum_mem_lem_1902 h_step_hyp_13302 (m h' k hk) (m h), Finset.sum_eq_single k (fun i hi hik ↦
    convex_measure_eq_zero_lem_192 (combinatorics_graph_eq_lem_2614 hE (Finset.mem_range.1 hk) (Finset.mem_range.1 hi) (Ne.symm hik))
      ((D.convex_measure_eq_lem_1910 (h' k)).coreArithmeticDef_824 _ (u k hk)) (convex_measure_eq_lem_6630 hE (Finset.mem_range.1 hk) (h' k))
      (convex_measure_eq_lem_6630 hE (Finset.mem_range.1 hi) (h i))) (absurd hk), convex_measure_eq_lem_500]
  exact D.integral_eq_lem_164 (h k) (h' k) (u k hk)
theorem convex_measure_eq_of_zmod_lem_620 {j : ℕ} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) : convexMeasureDef_818 D j (fun _ => 1) E = IsMvpolyPolyIdealEqZeroPred12 W
    E := by
  obtain ⟨𝒦, h_step_hyp_13302, hb, -⟩ := convex_measure_lt_of_zmod_lem_14 D hE
  have hd : ∀ i < j, IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p i ∘ E) ∈ 𝒦 := fun i hi ↦ D.one _ (combinatorics_graph_subset_lem_4 hE hi) ▸ hb 1
      (ConvexMeasureNs1140.const 1) i hi
  rw [combinatorics_graph_exists_lem_500, combinatorics_graph_eq_lem_446 hE h_step_hyp_13302 hd subset_rfl]
  exact convex_measure_eq_lem_5068 fun i hi ↦ D.one _ (combinatorics_graph_subset_lem_4 hE (Finset.mem_range.1 hi))
theorem convex_measure_lt_of_zmod_lem_18 {j n : ℕ} (h : j ≤ n) {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) {E : towerBound → ZMod
    (p ^ n)}
    (hE : MatrixLinearNs1134 E) : (convexMeasureDef_818 D j γ).up n E = convexMeasureDef_818 D n (fun i => if i < j then γ i else 0) E := by
  obtain ⟨𝒦, h_step_hyp_13302, hb, -⟩ := convex_measure_lt_of_zmod_lem_14 D hE
  unfold ConvexMeasureNs1340.up convexMeasureDef_818
  rw [combinatorics_graph_eq_lem_394 h_step_hyp_13302 h
    (fun i hi ↦ hb _ (by simp [hi, hγ i]) i (hi.trans_le h)) fun i hi core_arithmetic_prop_lem_2620 ↦ by
      simp [not_lt.2 hi, D.mvpoly_poly_eq_lem_20 (combinatorics_graph_subset_lem_4 hE core_arithmetic_prop_lem_2620)]]
  exact convex_measure_eq_lem_5068 fun i hi ↦ by
    simp [Finset.mem_range.1 hi, Function.comp_def, zmod_eq_lem_558 (Finset.mem_range.1 hi) h]
private theorem convex_measure_eq_of_zmod_lem_250 {j : ℕ} {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) {L : towerBound → ZMod (p
    ^ (j + 1))}
    (hL : MatrixLinearNs1134 L) : convexMeasureDef_818 D (j + 1) γ L =
      D.zmod_eq_of_measurable_lem_2 (γ 0) (zmodZmodDef_58 p 0 ∘ L) ⊞₂ convexMeasureDef_818 D j (fun i => γ (i + 1)) (zmodZmodDef_138 p j ∘ L) := by
  obtain ⟨𝒦, h_step_hyp_13302, hb, -⟩ := convex_measure_lt_of_zmod_lem_14 D hL
  refine (combinatorics_graph_eq_lem_1084 h_step_hyp_13302 fun i hi ↦ hb _ (hγ i) i hi).trans ?_
  congr 1
  refine convex_measure_eq_lem_5068 fun i _ ↦ ?_
  congr 1
  exact funext fun ω ↦ (zmod_eq_lem_1126 i j (L ω)).symm
theorem zmod_eq_lem_698 {j n : ℕ} (h : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {x x' : W.M.F}
    (hx : ConvexMeasureConeNs2 (zmodZmodDef p j ∘ E) x) (hx' : ConvexMeasureConeNs2 (zmodZmodDef p j ∘ E) x') (hn : MatrixLinearExpansionNs (matrixDerivDef_4 W j (zmodZmodDef p j ∘ E)) x x')
        :
    MatrixLinearExpansionNs (matrixDerivDef_4 W n E) x x' := by
  have key : ∀ m, j ≤ m → m ≤ n → MatrixLinearExpansionNs (matrixDerivDef_4 W m (zmodZmodDef p m ∘ E)) x x' := fun m hjm ↦ by
    induction m, hjm using Nat.le_induction with
    | base => exact fun _ => hn
    | succ m hjm ih =>
      intro hmn
      have hm := Nat.le_of_succ_le hmn
      obtain ⟨B', hB'⟩ := matrix_linear_eq_lem_10900 (hE.comp (inj_zmod_eq_lem_18 hm))
      have polynomial_rings_iff_lem_218 : IsConvexMeasureEqPred184 (zmodZmodDef p j ∘ E) (zmodZmodDef p m ∘ E) := fun ω ω' e ↦ by
        simpa [zmod_iff_lem_56 hjm hm] using congrArg (zmodZmodDef p j) e
      have linear_recurrence_eq_lem_320 := WittSubspaceNs122.convex_measure_eq_lem_4804 ((zmod_eq_lem_958 (W := W) (hE.comp (inj_zmod_eq_lem_18 hm))).on hB'.ge)
      rw [(convex_measure_eq_of_zmod_lem_510 (hE.comp (inj_zmod_eq_lem_18 hmn))).2, show zmodZmodDef p m ∘ zmodZmodDef p (m + 1) ∘ E = zmodZmodDef
          p m ∘ E from
        funext fun ω ↦ zmod_iff_lem_56 (Nat.le_succ m) hmn (E ω), ← hB'.top]
      exact convex_measure_prop_lem_1298 (ih hm) B'.matrix_linear_eq_lem_3368 B'.matrix_linear_eq_lem_3368 (WittSubspaceNs122.convex_measure_eq_lem_4804 ((hx.mono polynomial_rings_iff_lem_218).on hB'.ge)) linear_recurrence_eq_lem_320
        (WittSubspaceNs122.convex_measure_eq_lem_4804 ((hx'.mono polynomial_rings_iff_lem_218).on hB'.ge)) linear_recurrence_eq_lem_320
  simpa [Function.comp_def, zmod_le_lem_66] using key n h le_rfl
theorem MatrixLinearExpansionNs.zmodZmodDef_58 {j : ℕ} {E : towerBound → ZMod (p ^ j)} (hE : MatrixLinearNs1134 E) (hp : 3 ≤ p) {γ : ℕ → ℝ → ℝ≥0}
    (hγ : ∀ i, ConvexMeasureNs1140 p (γ i)) {x : W.M.F} (h : MatrixLinearExpansionNs (matrixDerivDef_4 W j E) x (convexMeasureDef_818 D j γ E)) :
    (∀ t : ℝ≥0, ConvexMeasureConeNs14 (x ⊞₂ t • matrixDerivDef_4 W j E)) ∧ ConvexMeasureExactNs2 x := by
  obtain ⟨B, hB⟩ := matrix_linear_eq_lem_10900 hE
  obtain ⟨ho, ⟨prop_fld_2348, combinatorics_graph_mem_lem_228⟩, -, hk, hoff⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  obtain ⟨𝒦, h_step_hyp_13302, hb, -⟩ := convex_measure_lt_of_zmod_lem_14 D hE
  refine ⟨MatrixLinearExpansionNs.coreArithmeticDef_824 ho (hk γ hγ) h ((convex_measure_eq_lem_2480 hγ).coreArithmeticDef_824 E hE)
    fun q hq ↦ ⟨hoff q ?_, prop_fld_2348.convex_measure_eq_zero_lem_634 (combinatorics_graph_mem_lem_228.convex_measure_eq_lem_4508 hE.1) hq⟩, ?_⟩
  · show ConvexMeasureNs352 W B.I (B.g⁻¹ • q)
    rw [hq]; exact ConvexMeasureConeNs26.IsTensorLiouvilleLtPred (fun g _ _ _ ↦ hq g) (Finset.disjoint_empty_right _)
  have hy : ConvexMeasureExactNs2 (convexMeasureDef_818 D j γ E) :=
    (show convexMeasureDef_818 D j γ E = _ from combinatorics_graph_eq_lem_3778 h_step_hyp_13302 fun i hi ↦ hb _ (hγ i) i hi) ▸
    D.convex_measure_prop_lem_1822 hp (combinatorics_graph_lt_lem_636 hE) (γ ·) fun i ↦ hγ i
  unfold ConvexMeasureExactNs2 at hy ⊢
  rwa [h.schemes_curves_eq_lem_2.1, h.schemes_curves_eq_lem_2.2.1]
private theorem convex_measure_eq_zero_lem_1098 (η l μ : ℝ) : convexMeasureDef_566 η l μ = 0 ∨ convexMeasureDef_566 η l μ = 1 := by
  unfold convexMeasureDef_566
  by_cases h : μ ∈ coreArithmeticDef_804 η l <;> simp [h]
private theorem convex_measure_eq_lem_5600 (η l : ℝ) : ConvexMeasureNs1140 p (1 - convexMeasureDef_566 η l) :=
  (ConvexMeasureNs1140.const 1).core_arithmetic_prop_lem_12 (convex_measure_eq_lem_6614 (p := p) η l).1
theorem convex_measure_eq_lem_7244 {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : ConvexMeasureNs1140 p γ) (i : ℕ) : ConvexMeasureNs1140 p (IsConvexMeasureEqZeroPred18 η l j ϱ
    γ i) := by
  unfold IsConvexMeasureEqZeroPred18
  refine ConvexMeasureNs1140.add (ConvexMeasureNs1140.add ?_ ?_) ?_ <;> split_ifs
  exacts [(convex_measure_eq_lem_6614 η l).smul ϱ, ConvexMeasureNs1140.const 0, hγ.mul (convex_measure_eq_lem_5600 η l), ConvexMeasureNs1140.const 0,
    hγ.mul (convex_measure_eq_lem_6614 η l), ConvexMeasureNs1140.const 0]
private theorem integrable_eq_lem_228 (D : ConvexMeasureNs90 W) {γ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) :
    Integrable (fun μ => (γ μ : ℝ)) D.m := by
  obtain ⟨hfin, hsupp, -⟩ := D.log_eq_zero_lem_28
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  have hae : ∀ᵐ μ ∂D.m, μ ∈ Set.Ico (1 : ℝ) p := by rw [ae_iff]; exact hsupp
  filter_upwards [hae] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
private theorem integrable_abs_integral_eq_lem (D : ConvexMeasureNs90 W) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p
    γ') :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) D.m := by
  simpa [Pi.mul_apply, NNReal.coe_mul] using integrable_eq_lem_228 D (hγ.mul hγ')
private theorem sum_mem_lem_2032 (j : ℕ) (ϱ h_step_hyp_29182 : ℝ≥0) (γ γ' : ℝ → ℝ≥0) (μ : ℝ) :
    ∑ i ∈ Finset.range (j + 1), (IsConvexMeasureEqZeroPred18 η l j ϱ γ i μ * IsConvexMeasureEqZeroPred18 η l j h_step_hyp_29182 γ' i μ : ℝ) =
      ϱ * h_step_hyp_29182 * (j * convexMeasureDef_566 η l μ) + γ μ * γ' μ := by
  have key : ∀ i ∈ Finset.range (j + 1), (IsConvexMeasureEqZeroPred18 η l j ϱ γ i μ * IsConvexMeasureEqZeroPred18 η l j h_step_hyp_29182 γ' i μ : ℝ) =
      (if i < j then (ϱ : ℝ) * h_step_hyp_29182 * convexMeasureDef_566 η l μ else 0) +
        ((if i = 0 then (γ μ : ℝ) * γ' μ * (1 - convexMeasureDef_566 η l μ) else 0) +
          if i = j then (γ μ : ℝ) * γ' μ * convexMeasureDef_566 η l μ else 0) := by
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [IsConvexMeasureEqZeroPred18, Pi.add_apply]
    rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> split_ifs <;> simp_all <;> omega
  rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', Finset.sum_range_succ, if_neg (lt_irrefl j), add_zero,
    Finset.sum_congr rfl fun i hi ↦ if_pos (Finset.mem_range.1 hi)]
  simp
  ring
private theorem ConvexMeasureNs1122.primeCardDef (h : ConvexMeasureNs1122 p η l) : 3 ≤ p := by
  have := h.val_fld_5902
  omega
theorem integral_eq_of_zmod_lem_4 (h : ConvexMeasureNs1122 p η l) {j : ℕ} {ϱ h_step_hyp_29182 : ℝ≥0} {γ γ'} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
    {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) : tensorLiouvilleDef_126 (matrix_linear_le_lem_12 D η l j ϱ γ L) (matrix_linear_le_lem_12 D η l j h_step_hyp_29182 γ' L) =
      ϱ * h_step_hyp_29182 * (j * absDef_16 η) + ∫ μ, (γ μ * γ' μ : ℝ) ∂zmodDef_38 p := by
  have hA := integrable_eq_lem_228 D (convex_measure_eq_lem_6614 η l)
  unfold matrix_linear_le_lem_12
  rw [(sum_integral_mem_of_zmod_lem_6 (convex_measure_eq_lem_7244 hγ) (convex_measure_eq_lem_7244 (j := j) hγ') 0
      hL).2.2,
    ← integral_finset_sum _ fun i _ ↦ integrable_abs_integral_eq_lem D (convex_measure_eq_lem_7244 hγ i) (convex_measure_eq_lem_7244 hγ' i)]
  simp_rw [sum_mem_lem_2032]
  rw [integral_add ((hA.const_mul (j : ℝ)).const_mul ((ϱ : ℝ) * h_step_hyp_29182)) (integrable_abs_integral_eq_lem D hγ hγ'),
    integral_const_mul, integral_const_mul, D.convex_measure_eq_lem_2316 (ConvexMeasureNs1122.primeCardDef h), (ConvexMeasureNs1122.integral_eq_lem_82 h).1]
section h_step_hyp_11526
variable {j : ℕ} {E : towerBound → ZMod (p ^ j)}
private theorem convex_measure_eq_lem_1132 (D : ConvexMeasureNs90 W) (η l : ℝ) : ConvexMeasureStruct116 (convexMeasureDef_670 D η l j) :=
  convex_measure_eq_lem_2480 fun _ ↦ convex_measure_eq_lem_6614 η l
private theorem convex_measure_eq_lem_6398 (D : ConvexMeasureNs90 W) (η l : ℝ) : ConvexMeasureStruct116 (MatrixLinearNs1998 D η l j) :=
  convex_measure_eq_lem_2480 fun _ ↦ convex_measure_eq_lem_5600 η l
private theorem convex_measure_eq_lem_5728 (hE : MatrixLinearNs1134 E) : convexMeasureDef_670 D η l j E ⊞₂ MatrixLinearNs1998 D η l j E = IsMvpolyPolyIdealEqZeroPred12 W E := by
  unfold convexMeasureDef_670 MatrixLinearNs1998
  rw [← (sum_integral_mem_of_zmod_lem_6 (fun _ ↦ convex_measure_eq_lem_6614 η l) (fun _ ↦ convex_measure_eq_lem_5600 η l) 0 hE).1,
    show ((fun _ : ℕ ↦ convexMeasureDef_566 η l) + fun _ ↦ 1 - convexMeasureDef_566 η l) = fun _ ↦ 1 from funext fun _ ↦ funext
        fun μ ↦ by
      rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h], convex_measure_eq_of_zmod_lem_620 hE]
private theorem abs_eq_zero_lem_328 (hE : MatrixLinearNs1134 E) : tensorLiouvilleDef_126 (convexMeasureDef_670 D η l j E) (MatrixLinearNs1998 D η l j E) = 0 := by
  unfold convexMeasureDef_670 MatrixLinearNs1998
  rw [(sum_integral_mem_of_zmod_lem_6 (fun _ ↦ convex_measure_eq_lem_6614 η l) (fun _ ↦ convex_measure_eq_lem_5600 η l) 0 hE).2.2]
  refine Finset.sum_eq_zero fun i _ ↦ integral_eq_zero_of_ae (Filter.Eventually.of_forall fun μ ↦
      ?_)
  rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h]
private theorem convex_measure_eq_lem_3326 (h : ConvexMeasureNs1122 p η l) (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (convexMeasureDef_670 D η l j E) ^ 2 = j * absDef_16 η := by
  rw [← convex_measure_eq_zero_lem_266]
  unfold convexMeasureDef_670
  rw [(sum_integral_mem_of_zmod_lem_6 (fun _ ↦ convex_measure_eq_lem_6614 η l) (fun _ ↦ convex_measure_eq_lem_6614 η l) 0 hE).2.2, D.convex_measure_eq_lem_2316 (ConvexMeasureNs1122.primeCardDef
      h)]
  have e : ∀ μ, (convexMeasureDef_566 η l μ : ℝ) * convexMeasureDef_566 η l μ = convexMeasureDef_566 η l μ := fun μ ↦ by
    rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h]
  simp only [e, (ConvexMeasureNs1122.integral_eq_lem_82 h).1, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
private theorem convex_measure_eq_lem_252 (D : ConvexMeasureNs90 W) (η l : ℝ) (hE : MatrixLinearNs1134 E) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (MatrixLinearNs1998 D η l j E) = norm_integral_eq_of_measurable_lem
    (MatrixLinearNs1998 D η l j E) ^ 2 := by
  rw [← convex_measure_eq_zero_lem_266, ← convex_measure_eq_of_zmod_lem_620 (D := D) hE]
  unfold MatrixLinearNs1998
  rw [(sum_integral_mem_of_zmod_lem_6 (γ := fun _ ↦ 1) (fun _ ↦ ConvexMeasureNs1140.const 1) (fun _ ↦ convex_measure_eq_lem_5600 η l) 0 hE).2.2,
    (sum_integral_mem_of_zmod_lem_6 (fun _ ↦ convex_measure_eq_lem_5600 η l) (fun _ ↦ convex_measure_eq_lem_5600 η l) 0 hE).2.2]
  refine Finset.sum_congr rfl fun i _ ↦ integral_congr_ae (Filter.Eventually.of_forall fun μ ↦ ?_)
  rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;> simp [h]
end h_step_hyp_11526

section F
variable {j : ℕ} {A A' : ConvexMeasureNs1340 W j}
private theorem convex_measure_lt_lem_178 (hA : ConvexMeasureStruct116 A) : ConvexMeasureStruct116 (convexMeasureDef_394 A) := by
  refine ⟨fun g L hL ↦ ?_, fun L hL ↦ ?_⟩ <;> obtain ⟨h0, h1, hi⟩ := core_arithmetic_prop_of_zmod_lem_16 hL
  · simp only [convexMeasureDef_394, convex_measure_eq_lem_3814, convex_measure_eq_lem_5350 g h0.1, hA.eqv g _ h1] <;> rfl
  · exact (convex_measure_eq_lem_350 hi (convex_measure_eq_lem_3042 h0.1) (convex_measure_eq_lem_6708 h0.1) (hA.eqv.polynomial_rings_exists_lem h1)).2 (hA.coreArithmeticDef_824 _ h1)
private theorem convex_measure_eq_lem_662 {n : ℕ} (h : j ≤ n) (A : ConvexMeasureNs1340 W j) : (convexMeasureDef_394 A).up (n + 1) = convexMeasureDef_394 (A.up n) := by
  funext L
  show IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ zmodZmodDef p (j + 1) ∘ L) ⊞₂ A (zmodZmodDef_138 p j ∘ zmodZmodDef p (j + 1) ∘ L) =
    IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ A (zmodZmodDef p j ∘ zmodZmodDef_138 p n ∘ L)
  simp only [Function.comp_def, zmod_eq_lem_558 (Nat.succ_pos j) (by omega : j + 1 ≤ n + 1), combinatorics_graph_eq_of_zmod_lem_108 h]
private theorem convex_measure_eq_of_zmod_lem_622 {L L' : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) {x y : W.M.F}
    (hx : ConvexMeasureConeNs2 (zmodZmodDef_138 p j ∘ L) x) (hy : ConvexMeasureConeNs2 (zmodZmodDef_138 p j ∘ L') y) :
    (IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ x) ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L') ⊞₂ y) =
      IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ L) (zmodZmodDef_138 p j ∘ L')) ∧
    Indep (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ L) (zmodZmodDef_138 p j ∘ L')) := by
  let e := Equiv.ofBijective _ (zmod_exists_of_bij_lem (p := p) j)
  obtain ⟨hd, hh, hi⟩ := (convex_measure_iff_lem_102 (E := mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L'))
    (E' := mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ L) (zmodZmodDef_138 p j ∘ L'))).1
    (convex_measure_prop_of_bij_lem_18 hL ((e.prodCongr e).trans (Equiv.prodProdProdComm _ _ _ _)).bijective)
  have h_diff_on_diff_hyp_6 := (convex_measure_iff_lem_102.1 hd).2.2
  have fx := hx.mono (convex_measure_eq_lem_7102 _ (zmodZmodDef_138 p j ∘ L'))
  have polynomial_rings_eq_lem_7266 := hy.mono (inj_eq_lem_156 (zmodZmodDef_138 p j ∘ L) _)
  refine ⟨?_, hh, hi⟩
  rw [(convex_measure_eq_zero_lem_1022 h_diff_on_diff_hyp_6).1]
  exact (convex_measure_eq_lem_7626 hi (convex_measure_eq_lem_3042 h_diff_on_diff_hyp_6.1) (convex_measure_eq_lem_3042 h_diff_on_diff_hyp_6.2.1) ((convex_measure_eq_zero_lem_1022 (W := W) h_diff_on_diff_hyp_6).1 ▸ convex_measure_eq_lem_3042 hd.1)
    ((convex_measure_eq_lem_6708 h_diff_on_diff_hyp_6.1).mono (convex_measure_eq_lem_7102 _ _)) ((convex_measure_eq_lem_6708 h_diff_on_diff_hyp_6.2.1).mono (inj_eq_lem_156 _ _)) fx polynomial_rings_eq_lem_7266).2.2
private theorem convex_measure_eq_lem_7424 (hA : Eqv A) (hF : Le A (IsMvpolyPolyIdealEqZeroPred12 W)) (hA' : Eqv A') (h : Le A A') : Le (convexMeasureDef_394 A)
    (convexMeasureDef_394 A') := by
  intro L L' h_finrank_le_hyp_46
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_78 (p := p) j
  have u := core_arithmetic_prop_of_zmod_lem_16 (convex_measure_iff_lem_102.1 h_finrank_le_hyp_46).1
  have polynomial_rings_eq_lem_7266 := hA'.polynomial_rings_exists_lem (core_arithmetic_prop_of_zmod_lem_16 (convex_measure_iff_lem_102.1 h_finrank_le_hyp_46).2.1).2.1
  have polynomialRingsDef_94 := convex_measure_eq_of_zmod_lem_622 h_finrank_le_hyp_46 (hA.polynomial_rings_exists_lem u.2.1) polynomial_rings_eq_lem_7266
  have hUV := convex_measure_iff_lem_102.1 polynomialRingsDef_94.2.1
  have hU := (polynomialRingsDef_94.2.2.convex_measure_eq_lem_18 hUV.2.2).2
  obtain ⟨h1, h2⟩ := Indep.wittSubspaceDef_454 hUV.1 hU fun w ↦ Equiv.addRight (κ w.1.1 w.1.2)
  replace h1 : MatrixLinearNs1134 fun ω ↦ zmodZmodDef_138 p j (L ω) + κ (zmodZmodDef_58 p 0 (L ω)) (zmodZmodDef_58 p 0 (L' ω)) := h1
  have IsConvexMeasureExistsPred82 := polynomialRingsDef_94.2.2.mono (fun _ _ ↦ id) (inj_eq_lem_156 _ (zmodZmodDef_138 p j ∘ L'))
  unfold convexMeasureDef_394
  rw [(convex_measure_eq_of_zmod_lem_622 (convex_measure_eq_lem_792 h_finrank_le_hyp_46) (hA.polynomial_rings_exists_lem (core_arithmetic_prop_of_zmod_lem_16 (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 h_finrank_le_hyp_46)).1).2.1)
      polynomial_rings_eq_lem_7266).1, polynomialRingsDef_94.1,
    convex_measure_eq_lem_5488 (Z := mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ fun ω ↦ L ω + L' ω) (zmodZmodDef_58 p 0 ∘ L')) (Z' := mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L)
        (zmodZmodDef_58 p 0 ∘ L'))
      (fun _ _ e ↦ by simp_all [mvpoly_poly_eq_lem_28, zmod_eq_lem_190]) fun _ _ e ↦ by
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, Function.comp_apply, zmod_eq_lem_190] at e ⊢
        exact ⟨by simpa [e.2] using e.1, e.2⟩,
    show zmodZmodDef_138 p j ∘ (fun ω ↦ L ω + L' ω) = fun ω ↦ (zmodZmodDef_138 p j (L ω) + κ (zmodZmodDef_58 p 0 (L ω)) (zmodZmodDef_58 p 0 (L'
        ω))) +
      (zmodZmodDef_138 p j ∘ L') ω from funext fun ω ↦ (hκ _ _).trans (add_right_comm _ _ _),
    h _ _ (convex_measure_iff_lem_102.2 ⟨h1, hUV.2.1, h2.mono (fun _ _ ↦ id) (inj_eq_lem_156 _ _)⟩),
    (convex_measure_eq_lem_3186 (h2.convex_measure_eq_lem_18 IsConvexMeasureExistsPred82).2 (convex_measure_eq_lem_3042 IsConvexMeasureExistsPred82.1) (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82.1) ((hA.polynomial_rings_exists_lem h1).mono (convex_measure_eq_lem_7102 _ _))
      (polynomial_rings_eq_lem_7266.mono (inj_eq_lem_156 _ _))).2,
    (convex_measure_eq_lem_3186 polynomialRingsDef_94.2.2 (convex_measure_eq_lem_3042 IsConvexMeasureExistsPred82.1) (convex_measure_eq_lem_6708 IsConvexMeasureExistsPred82.1) ((hA.polynomial_rings_exists_lem u.2.1).mono (convex_measure_eq_lem_7102 _ _)) (polynomial_rings_eq_lem_7266.mono
        (inj_eq_lem_156 _ _))).2]
  exact congrArg (· ⊞₂ _) (combinatorics_graph_eq_lem_2574 hA hF u.2.1 (hU.mono (fun _ _ ↦ id) (convex_measure_eq_lem_7102 _ _)) fun z ↦ κ
      z.1 z.2)
end F

set_option linter.unusedVariables false in
theorem submodule_sum_mem_lem (h : ConvexMeasureNs1122 p η l) : CoreArithmeticNs3170 D η l 0 fun _ => 0 := by
  refine ⟨⟨fun g E _ ↦ convex_measure_eq_zero_lem_972 g, fun _ _ ↦ combinatorics_graph_eq_lem_170⟩, fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl,
    fun E _ ↦ ?_, fun E _ ↦ ?_, fun _ _ _ ↦ rfl⟩
  · have e : convexMeasureDef_670 D η l 0 E = 0 := by unfold convexMeasureDef_670 convexMeasureDef_818; rw [Finset.range_zero, convex_measure_eq_zero_lem_830]
    rw [e]; exact convex_measure_iff_lem_332 (t := 0)        rfl
  · simp
namespace CoreArithmeticNs3170
variable (h : ConvexMeasureNs1122 p η l) {j : ℕ} {G : ConvexMeasureNs1340 W j} (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem finrank_abs_zmod_eq_lem {E} (hE : MatrixLinearNs1134 E) : norm_integral_eq_of_measurable_lem (G E) ^ 2 = j * absDef_16 η := by
  rw [(hG.sum_ne_zero_of_abs_lem E hE).schemes_curves_eq_lem_2.2.1]; exact convex_measure_eq_lem_3326 h hE
theorem convex_measure_eq_of_measurable_lem_2 {E} (hE : MatrixLinearNs1134 E) : G E ⊞₂ MatrixLinearNs1998 D η l j E = IsMvpolyPolyIdealEqZeroPred12 W E ∧ tensorLiouvilleDef_126 (G E) (MatrixLinearNs1998 D η l j E) = 0 := by
  obtain ⟨B, hB⟩ := matrix_linear_eq_lem_10900 hE
  have X := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  have h0 : tensorLiouvilleDef_126 (G E) (MatrixLinearNs1998 D η l j E) = 0 := le_antisymm ((convex_measure_le_lem_3902 X.1 (X.2.2.2.1 _ fun _ ↦
      convex_measure_eq_lem_6614 η l)
    (X.2.2.2.1 _ fun _ ↦ convex_measure_eq_lem_5600 η l) (hG.sum_ne_zero_of_abs_lem E hE) (convex_measure_iff_lem_332 (t := 0) rfl)).1.trans_eq
        (abs_eq_zero_lem_328 hE))
    (convex_measure_le_lem_1746 hG.convex_measure_eq_lem_1910 hG.flat hE (((convex_measure_eq_lem_6398 D η l).eqv.polynomial_rings_exists_lem hE).convex_measure_eq_lem_7594 hE.1))
  have e1 := convex_measure_le_lem_3988 (G E) (MatrixLinearNs1998 D η l j E)
  have e2 := convex_measure_le_lem_3988 (convexMeasureDef_670 D η l j E) (MatrixLinearNs1998 D η l j E)
  rw [convex_measure_eq_lem_5728 hE, abs_eq_zero_lem_328 hE, convex_measure_eq_lem_3326 h hE] at e2
  rw [hG.finrank_abs_zmod_eq_lem h hE, h0] at e1
  refine ⟨(convex_measure_eq_lem_7478 ?_ ?_).symm, h0⟩
  · nlinarith [convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 W E), convex_measure_eq_zero_lem_728 (G E ⊞₂ MatrixLinearNs1998 D η l j E)]
  · linarith [hG.mass E hE, convex_measure_eq_lem_252 D η l hE]
theorem abs_eq_lem_1510 : Le G (IsMvpolyPolyIdealEqZeroPred12 W) :=
  combinatorics_graph_eq_lem_6370 (exp_le_lem_350 hG.convex_measure_eq_lem_1910 hG.convex_measure_eq_lem_1910.eqv (convex_measure_eq_lem_6398 D η l).eqv hG.flat)
    (fun _ _ ↦ rfl) fun E hE ↦ (hG.convex_measure_eq_of_measurable_lem_2 h hE).1
omit h hG in
private theorem zmod_eq_lem_540 {n : ℕ} (hn : j ≤ n) :
    Le (fun E : towerBound → ZMod (p ^ n) => IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ E)) (IsMvpolyPolyIdealEqZeroPred12 W) := by
  intro E E' h
  show IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ fun ω ↦ E ω + E' ω) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W E' = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ E) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W E'
  rw [← (convex_measure_eq_zero_lem_1022 ((convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 h)).2.2.mono (Y := zmodZmodDef p j ∘ fun ω ↦ E ω + E' ω)
      (fun _ _ e ↦ congrArg (zmodZmodDef p j) e) fun _ _ e ↦ e)).1, ← (convex_measure_eq_zero_lem_1022 ((convex_measure_iff_lem_102.1 h).2.2.mono
      (Y := zmodZmodDef p j ∘ E) (fun _ _ e ↦ congrArg (zmodZmodDef p j) e) fun _ _ e ↦ e)).1]
  exact convex_measure_eq_lem_5488 (fun _ _ e ↦ by simp_all [mvpoly_poly_eq_lem_28, zmod_le_lem_42 hn]) fun _ _ e ↦ by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, Function.comp_apply, zmod_le_lem_42 hn] at e ⊢
    exact ⟨by simpa [e.2] using e.1, e.2⟩
omit h hG in
private theorem convex_measure_eq_of_zmod_lem_576 {n : ℕ} (hn : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) :
    IsMvpolyPolyIdealEqZeroPred12 W E = IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.range n \ Finset.range j) E) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ E) ∧
      Indep (IsZmodZmodLtPred10 p (Finset.range n \ Finset.range j) E) (zmodZmodDef p j ∘ E) := by
  have hi := (combinatorics_graph_prop_of_disjoint_lem_6 (t := Finset.range j) hE Finset.sdiff_subset
    (fun x hx ↦ by simp at hx ⊢; omega) Finset.sdiff_disjoint).mono (fun _ _ e ↦ e)
    (combinatorics_graph_prop_lem_1318 fun ω ω' h ↦ (combinatorics_graph_iff_of_zmod_lem_6 hn).2 fun l hl ↦ h l (by simpa using hl))
  refine ⟨(convex_measure_eq_lem_5488 (Z' := mvpoly_poly_eq_lem_28 (IsZmodZmodLtPred10 p (Finset.range n \ Finset.range j) E) (zmodZmodDef p j ∘ E))
    (fun ω ω' e ↦ zmod_iff_lem_80 fun i hi' ↦ ?_) fun _ _ e ↦ by unfold IsZmodZmodLtPred10; simp [e]).trans (convex_measure_eq_zero_lem_1022
        hi).1, hi⟩
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 e
  by_cases hij : i < j
  · exact (combinatorics_graph_iff_of_zmod_lem_6 hn).1 h2 i hij
  · exact congrFun h1 ⟨i, by simp; omega⟩
theorem zmod_lt_lem_36 {n : ℕ} (hn : j ≤ n) : ConvexMeasureStruct116 (G.up n) ∧ Le (G.up n) (G.up n) ∧ Le (G.up n) (IsMvpolyPolyIdealEqZeroPred12 W) ∧
    (∀ (β : (ZMod (p ^ n))ˣ) E, MatrixLinearNs1134 E → G.up n (fun ω => β * E ω) = G.up n E) ∧
    (∀ E, MatrixLinearNs1134 E → tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (G.up n E) = j * absDef_16 η) ∧
    ∀ E, MatrixLinearNs1134 E → MatrixLinearExpansionNs (matrixDerivDef_4 W n E) (G.up n E) (convexMeasureDef_818 D n (fun i => if i < j then convexMeasureDef_566 η l else 0)
        E) := by
  have b := inj_zmod_eq_lem_18 (p := p) hn
  have hr : ∀ {E : towerBound → ZMod (p ^ n)}, MatrixLinearNs1134 E → MatrixLinearNs1134 (zmodZmodDef p j ∘ E) := (·.comp b)
  refine ⟨combinatorics_graph_eq_lem_3812 hG.convex_measure_eq_lem_1910 b, combinatorics_graph_eq_lem_1052 hG.flat b (zmod_le_lem_42 hn), (combinatorics_graph_eq_lem_1052 (hG.abs_eq_lem_1510 h) b (zmod_le_lem_42
      hn)).trans
    (hG.convex_measure_eq_lem_1910.eqv.comp b) (combinatorics_graph_eq_lem_3812 convex_measure_eq_lem_1964 b) convex_measure_eq_zero_lem_496 (zmod_eq_lem_540 hn), fun β E hE ↦ ?_, fun E hE ↦ ?_,
    fun E hE ↦ ?_⟩
  · unfold ConvexMeasureNs1340.up
    rw [← hG.unit (zmod_iff_lem_34 hn β.isUnit).unit _ (hr hE)]
    congr 1; funext ω; simp [zmod_le_lem_74 hn]
  · obtain ⟨e, hi⟩ := convex_measure_eq_of_zmod_lem_576 (W := W) hn hE
    rw [e, combinatorics_graph_eq_lem_4000 hi (convex_measure_eq_lem_3042 hi.1) (convex_measure_eq_lem_6708 hi.1) (convex_measure_eq_lem_6708 hi.2.1) (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (hr hE))]
    exact hG.mass _ (hr hE)
  · have := zmod_eq_lem_698 hn hE (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (hr hE)) ((convex_measure_eq_lem_1132 D η l).eqv.polynomial_rings_exists_lem (hr hE)) (hG.sum_ne_zero_of_abs_lem _ (hr
      hE))
    rwa [show convexMeasureDef_670 D η l j (zmodZmodDef p j ∘ E) = _ from convex_measure_lt_of_zmod_lem_18 hn (fun _ ↦ convex_measure_eq_lem_6614 η l) hE] at this
theorem convex_measure_eq_lem_4822 : ConvexMeasureStruct116 (convexMeasureDef_394 G) :=
  convex_measure_lt_lem_178 hG.convex_measure_eq_lem_1910
theorem convex_measure_eq_lem_3322 {L} (hL : MatrixLinearNs1134 L) : convexMeasureDef_394 G L ⊞₂ LinearRecurrenceNatNs8 D η l j L = IsMvpolyPolyIdealEqZeroPred12 W L := by
  obtain ⟨h0, h1, hi⟩ := core_arithmetic_prop_of_zmod_lem_16 hL
  unfold convexMeasureDef_394 LinearRecurrenceNatNs8
  rw [← (convex_measure_eq_lem_3186 hi (convex_measure_eq_lem_3042 h0.1) (convex_measure_eq_lem_6708 h0.1) (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h1)
      ((convex_measure_eq_lem_6398 D η l).eqv.polynomial_rings_exists_lem h1)).2, (hG.convex_measure_eq_of_measurable_lem_2 h h1).1, convex_measure_le_of_log_zmod_lem_8 hL]
theorem log_eq_lem_234 {L} (hL : MatrixLinearNs1134 L) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W L) (convexMeasureDef_394 G L) = Real.log p + j * absDef_16 η ∧
    norm_integral_eq_of_measurable_lem (convexMeasureDef_394 G L) ^ 2 = Real.log p + j * absDef_16 η := by
  obtain ⟨h0, h1, hi⟩ := core_arithmetic_prop_of_zmod_lem_16 hL
  have hH : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L)) ^ 2 = Real.log p := by rw [convex_measure_eq_lem_5852 h0.1, h0.H, ZMod.card]
  have hN := convex_measure_eq_zero_lem_192 hi (convex_measure_eq_lem_3042 h0.1) (convex_measure_eq_lem_6708 h0.1) (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h1)
  have h2 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L)) := by
    rw [← one_smul ℝ≥0 (IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L)), convex_measure_mem_lem_142]; exact (convex_measure_eq_lem_3042 h0.1).smul _
  unfold convexMeasureDef_394
  constructor
  · rw [convex_measure_le_of_log_zmod_lem_8 hL, (convex_measure_eq_lem_7626 hi (convex_measure_eq_lem_3042 h0.1) (convex_measure_eq_lem_3042 h0.1) h2 (convex_measure_eq_lem_6708 h0.1) (convex_measure_eq_lem_6708 h0.1)
      (convex_measure_eq_lem_6708 h1.1) (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h1)).2.1, convex_measure_eq_zero_lem_266, hH, hG.mass _ h1]
  · rw [convex_measure_le_lem_3988, hH, hG.finrank_abs_zmod_eq_lem h h1, hN]; ring
theorem convex_measure_eq_of_zmod_lem_456 (β : (ZMod (p ^ (j + 1)))ˣ) {L} (hL : MatrixLinearNs1134 L) : convexMeasureDef_394 G (fun ω => β * L ω) = convexMeasureDef_394 G
    L := by
  obtain ⟨h0, h1, hi⟩ := core_arithmetic_prop_of_zmod_lem_16 hL
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_720 j β.1
  let u := (zmod_iff_lem_34 (Nat.le_succ j) β.isUnit).unit
  unfold convexMeasureDef_394
  rw [show zmodZmodDef_58 p 0 ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ zmodZmodDef_58 p 0 (β : ZMod (p ^ (j +
      1))) * (zmodZmodDef_58 p 0 ∘ L) ω from
      funext fun _ ↦ zmod_le_lem_16 _ _, ConvexMeasureNs524.lin_indep_zmod_eq_lem_2 ((prime_zmod_iff_lem_2 _).1 β.isUnit),
    show zmodZmodDef_138 p j ∘ (fun ω ↦ β.1 * L ω) = fun ω ↦ u.1 * zmodZmodDef_138 p j (L ω) + κ ((zmodZmodDef_58
        p 0 ∘ L) ω) from
      funext fun ω ↦ hκ (L ω), combinatorics_graph_eq_lem_2574 hG.convex_measure_eq_lem_1910.eqv (hG.abs_eq_lem_1510 h) (E := fun ω ↦ u.1 * zmodZmodDef_138 p j (L ω))
          (convex_measure_prop_of_bij_lem_18 h1 (Units.mulLeft u).bijective)
      (hi.symm.mono (fun _ _ e ↦ congrArg (u.1 * ·) e) fun _ _ e ↦ e) κ]
  exact congrArg (_ ⊞₂ ·) (hG.unit u _ h1)
theorem convex_measure_eq_lem_6112 : Le (convexMeasureDef_394 G) (convexMeasureDef_394 G) :=
  convex_measure_eq_lem_7424 hG.convex_measure_eq_lem_1910.eqv (hG.abs_eq_lem_1510 h) hG.convex_measure_eq_lem_1910.eqv hG.flat
omit h hG in
private theorem convex_measure_eq_zero_lem_862 (D : ConvexMeasureNs90 W) (η l : ℝ) (j : ℕ) : ConvexMeasureStruct116 (LinearRecurrenceNatNs8 D η l j) :=
  combinatorics_graph_eq_lem_3812 (convex_measure_eq_lem_6398 D η l) (bij_zmod_eq_lem_8 j)
theorem zmod_eq_lem_384 : Le (convexMeasureDef_394 G) (IsMvpolyPolyIdealEqZeroPred12 W) :=
  combinatorics_graph_eq_lem_6370 (exp_le_lem_350 (hG.convex_measure_eq_lem_4822 h) (hG.convex_measure_eq_lem_4822 h).eqv
    (convex_measure_eq_zero_lem_862 D η l j).eqv
    (hG.convex_measure_eq_lem_6112 h)) (fun _ _ ↦ rfl) fun L hL ↦ hG.convex_measure_eq_lem_3322 h hL
theorem convex_measure_eq_of_zmod_lem_124 {L L' : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    convexMeasureDef_394 G (fun ω => L ω + p * L' ω) ⊞₂ G.up (j + 1) L' =
      convexMeasureDef_394 G L ⊞₂ G.up (j + 1) L' := by
  obtain ⟨-, h_step_hyp_14518, tensorLiouvilleDef_188⟩ := (convex_measure_iff_lem_102 (E := zmodZmodDef_58 p 0 ∘ L) (E' := mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ L) (zmodZmodDef p j ∘
      L'))).1
    (convex_measure_prop_of_bij_lem_18 (combinatorics_graph_prop_lem_866 hL (convex_measure_eq_lem_4216 (.ofBijective _ (zmod_exists_of_bij_lem j)))
      (inj_zmod_eq_lem_18 (Nat.le_succ j))) (Equiv.prodAssoc _ _ _).bijective)
  have u := convex_measure_iff_lem_102.1 h_step_hyp_14518
  have artinGaloisDef_1580 := (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem u.2.1).mono (inj_eq_lem_156 (zmodZmodDef_138 p j ∘ L) _)
  unfold convexMeasureDef_394 ConvexMeasureNs1340.up
  rw [show zmodZmodDef_58 p 0 ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) = zmodZmodDef_58 p 0 ∘ L from
      funext fun ω ↦ by rw [Function.comp_apply, ← sum_zmod_exists_lem, (matrix_linear_eq_of_zmod_lem_42 j _ _).2]; rfl,
    show zmodZmodDef_138 p j ∘ (fun ω ↦ L ω + (p : ZMod _) * L' ω) =
      fun ω ↦ (zmodZmodDef_138 p j ∘ L) ω + (zmodZmodDef p j ∘ L') ω from
      funext fun ω ↦ by rw [Function.comp_apply, ← sum_zmod_exists_lem, (matrix_linear_eq_of_zmod_lem_42 j _ _).1]; rfl,
    ← (convex_measure_eq_lem_3186 tensorLiouvilleDef_188 (convex_measure_eq_lem_3042 tensorLiouvilleDef_188.1) (convex_measure_eq_lem_6708 tensorLiouvilleDef_188.1) ((hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792
        h_step_hyp_14518)).1).mono
      fun _ _ e ↦ congrArg (fun q ↦ q.1 + q.2) e) artinGaloisDef_1580).2, hG.flat _ _ h_step_hyp_14518,
    (convex_measure_eq_lem_3186 tensorLiouvilleDef_188 (convex_measure_eq_lem_3042 tensorLiouvilleDef_188.1) (convex_measure_eq_lem_6708 tensorLiouvilleDef_188.1) ((hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem u.1).mono (convex_measure_eq_lem_7102 _ _)) artinGaloisDef_1580).2]
theorem convex_measure_prop_lem_636 {L} (hL : MatrixLinearNs1134 L) : tensorLiouvilleDef_126 (convexMeasureDef_394 G L) (G.up (j + 1) L) = j * absDef_16 η ∧
    tensorLiouvilleDef_126 (LinearRecurrenceNatNs8 D η l j L) (G.up (j + 1) L) = 0 ∧
    ∀ a b : ℝ≥0, ConvexMeasureConeNs14 (a • convexMeasureDef_394 G L ⊞₂ b • G.up (j + 1) L) := by
  obtain ⟨combinatoricsGraphDef_88, norm_le_lem_972, prod_eq_of_mvpoly_poly_lem_28, -, core_arithmetic_eq_lem_13686, -⟩ := hG.zmod_lt_lem_36 h (Nat.le_succ j)
  have fN := hG.convex_measure_eq_lem_4822 h
  have cN := convex_measure_eq_zero_lem_862 D η l j
  have h1 := convex_measure_le_lem_2224 (δ := 0) (f := id) combinatoricsGraphDef_88
    (combinatorics_graph_eq_lem_6370 prod_eq_of_mvpoly_poly_lem_28 (fun _ _ ↦ rfl) fun E _ ↦ (one_smul ℝ≥0 (IsMvpolyPolyIdealEqZeroPred12 W E)).symm)
    hL.1 hL (fN.eqv.polynomial_rings_exists_lem hL) (combinatorics_graph_eq_lem_5912 hG.val_fld_1738 hL)
  have h2 := convex_measure_le_lem_1746 combinatoricsGraphDef_88 norm_le_lem_972 hL ((cN.eqv.polynomial_rings_exists_lem hL).convex_measure_eq_lem_7594 hL.1)
  have h3 := convex_measure_le_lem_3684 (G.up (j + 1) L) (convexMeasureDef_394 G L) (LinearRecurrenceNatNs8 D η l j L)
  rw [hG.convex_measure_eq_lem_3322 h hL, convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W L), core_arithmetic_eq_lem_13686 L hL] at h3
  rw [zero_mul, sub_zero, Function.id_comp, show norm_integral_eq_of_measurable_lem (G.up (j + 1) L) ^ 2 = j * absDef_16 η from
    hG.finrank_abs_zmod_eq_lem h (hL.comp (inj_zmod_eq_lem_18 (Nat.le_succ j)))] at h1
  obtain ⟨B, hB⟩ := matrix_linear_eq_lem_10900 hL
  have mvpolyPolyInjDef_2 := (fN.eqv.polynomial_rings_exists_lem hL).on hB.ge
  obtain ⟨ho, h_le_hyp_2026, h_mem_hyp_2236, hk⟩ := val_mem_lem ⟨fN.coreArithmeticDef_824 L hL, mvpolyPolyInjDef_2⟩ ⟨cN.coreArithmeticDef_824 L hL, (cN.eqv.polynomial_rings_exists_lem hL).on hB.ge⟩
    ((hG.convex_measure_eq_lem_3322 h hL).trans hB.top.symm)
  refine ⟨by rw [convex_measure_eq_lem_500]; linarith, by rw [convex_measure_eq_lem_500]; linarith, fun a b ↦ ?_⟩
  rw [convex_measure_eq_lem_5090]
  refine (convex_measure_prop_lem_938 ho ⟨fN.coreArithmeticDef_824 L hL, mvpolyPolyInjDef_2.convex_measure_eq_lem_4508⟩ ⟨h_le_hyp_2026, h_mem_hyp_2236.convex_measure_eq_lem_4508⟩ ((combinatoricsGraphDef_88.coreArithmeticDef_824 L hL).smul b)
    ((hk _ ((closed_abs_eq_lem_8 B).1.smul b _ ((combinatoricsGraphDef_88.eqv.polynomial_rings_exists_lem hL).on hB.ge))).2 ?_) a).1
  rw [hB.top, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_1146, convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W L), core_arithmetic_eq_lem_13686 L hL]
  nlinarith [mul_nonneg b.2 (sub_nonneg.2 h1), mul_nonneg b.2 h2]
theorem convex_measure_eq_lem_7404 : ConvexMeasureStruct116 (LinearRecurrenceNatNs8 D η l j) :=
  convex_measure_eq_zero_lem_862 D η l j
theorem convex_measure_prop_lem_672 {L} (hL : MatrixLinearNs1134 L) : MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (convexMeasureDef_394 G L) (matrix_linear_le_lem_12 D η l j 1 1 L) ∧
    MatrixLinearExpansionNs (matrixDerivDef_4 W (j + 1) L) (G.up (j + 1) L) (matrix_linear_le_lem_12 D η l j 1 0 L) := by
  obtain ⟨h0, h1, hi⟩ := core_arithmetic_prop_of_zmod_lem_16 hL
  refine ⟨?_, ?_⟩
  · rw [(convex_measure_eq_of_zmod_lem_510 hL).1, show matrix_linear_le_lem_12 D η l j 1 1 L = IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ convexMeasureDef_670 D η l j (zmodZmodDef_138 p j ∘ L) by
      rw [matrix_linear_le_lem_12, convex_measure_eq_of_zmod_lem_250 (convex_measure_eq_lem_7244 (γ := 1) (.const 1)) hL, show IsConvexMeasureEqZeroPred18 η l j 1 1
          0 = 1 by
        funext μ; simp only [IsConvexMeasureEqZeroPred18, Pi.add_apply]; rcases convex_measure_eq_zero_lem_1098 η l μ with h | h <;>
            split_ifs <;> simp_all,
        D.one _ h0]
      congr 1
      exact convex_measure_eq_lem_5068 fun i hi ↦ congrArg (D.zmod_eq_of_measurable_lem_2 · _) (funext fun μ ↦ by
        simp only [IsConvexMeasureEqZeroPred18, Pi.add_apply]; split_ifs <;> simp_all <;> omega)]
    exact convex_measure_prop_lem_824 hi (convex_measure_eq_lem_3042 h0.1) (convex_measure_eq_lem_6708 h0.1) (zmod_eq_lem_958 h1) (hG.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem h1) ((convex_measure_eq_lem_1132 D η
        l).eqv.polynomial_rings_exists_lem h1) _
      (hG.sum_ne_zero_of_abs_lem _ h1)
  · convert (hG.zmod_lt_lem_36 h (Nat.le_add_right j 1)).2.2.2.2.2 L hL using 2
    unfold matrix_linear_le_lem_12; congr 1; funext i μ; simp only [IsConvexMeasureEqZeroPred18, Pi.add_apply]; split_ifs <;> simp_all <;>
        omega
set_option linter.unusedVariables false in
theorem convex_measure_prop_lem_898 {G' : ConvexMeasureNs1340 W (j + 1)} (hG' : ConvexMeasureStruct116 G') (hF : Le G' (IsMvpolyPolyIdealEqZeroPred12 W)) (h₁ : Le (G.up (j + 1)) G')
    (h₂ : Le G' (convexMeasureDef_394 G)) : Le (G'.up (j + 2)) (convexMeasureDef_394 G') := by
  obtain ⟨combinatoricsGraphDef_88, -, prod_eq_of_mvpoly_poly_lem_28, -⟩ := hG.zmod_lt_lem_36 h (Nat.le_succ j)
  have h' : Le ((convexMeasureDef_394 G).up (j + 1 + 1)) (convexMeasureDef_394 G') := by
    rw [convex_measure_eq_lem_662 (Nat.le_succ j) G]; exact convex_measure_eq_lem_7424 combinatoricsGraphDef_88.eqv prod_eq_of_mvpoly_poly_lem_28 hG'.eqv h₁
  exact Le.trans (hG'.eqv.comp (inj_zmod_eq_lem_18 (Nat.le_succ (j + 1))))
    (combinatorics_graph_eq_lem_3812 (hG.convex_measure_eq_lem_4822 h) (inj_zmod_eq_lem_18 (Nat.le_succ (j + 1)))) (convex_measure_lt_lem_178 hG').eqv
    (combinatorics_graph_eq_lem_1052 h₂ (inj_zmod_eq_lem_18 (Nat.le_succ (j + 1))) (zmod_le_lem_42 (Nat.le_succ (j + 1)))) h'
end CoreArithmeticNs3170

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
