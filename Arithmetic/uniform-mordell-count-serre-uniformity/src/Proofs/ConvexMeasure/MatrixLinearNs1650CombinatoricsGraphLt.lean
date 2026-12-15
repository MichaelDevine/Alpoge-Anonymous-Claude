module
public import Proofs.MatrixLinear.MatrixLinearNs1650ModulesCoreArithmeticNs3798
public import Proofs.CoreArithmetic.MatrixLinearNs1650WittSubspaceNs1120
public import Proofs.ConvexMeasure.MatrixLinearNs370SumMem1968
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExists
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLe
import Proofs.MatrixLinear.MatrixLinearNs370Conj

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

def IsCombinatoricsGraphLtPred14 (D : ConvexMeasureNs90 W) (n : ℕ) : ConvexMeasureNs1340 W n := convexMeasureDef_818 D n fun _ => 1 - primeDef_52 p

open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs in
private theorem convex_measure_eq_of_zmod_lem_256 [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E) {x : W.M.F}
    (hx : ConvexMeasureConeNs2 (zmodZmodDef p j ∘ E) x) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) x = tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ E)) x := by
  obtain ⟨B, hB⟩ := hE.matrix_linear_eq_lem_10900
  obtain ⟨B₁, B₂, split, h₁, h₂⟩ := combinatorics_graph_exists_lem_42 hE hB (Finset.range_subset_range.2 hj)
  obtain ⟨u, u', ind⟩ := convex_measure_iff_lem_102.1 (combinatorics_graph_prop_lem_412 hE (Finset.range_subset_range.2 hj))
  have fix : ConvexMeasureConeNs2 (IsZmodZmodLtPred10 p (Finset.range j) E) x :=
    hx.mono (combinatorics_graph_prop_lem_1318 fun _ _ e => (combinatorics_graph_iff_of_zmod_lem_6 hj).2 (by simpa using e))
  rw [← hB.top, split.coreArithmeticDef_324.1, h₁.top, h₂.top, convex_measure_eq_lem_5090,
    combinatorics_graph_eq_lem_4000 ind.symm (convex_measure_eq_lem_3042 u'.1) (convex_measure_eq_lem_6708 u'.1) (convex_measure_eq_lem_6708 u.1) fix, ← combinatorics_graph_le_lem_2476 hj]

namespace WittSubspaceNs1120
variable (S : WittSubspaceNs1120 D)

def complex_analytic_eq_lem_98 (n : ℕ) (E : towerBound → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, CombinatoricsGraphNs812 p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = IsCombinatoricsGraphLtPred14 D n E ∨ x = IsMvpolyPolyIdealEqZeroPred12 W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : ConvexMeasureNs1340 W n := fun E =>
  S.Z (lam • primeDef_52 p - γ) n E ⊞₂ lam • IsCombinatoricsGraphLtPred14 D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : towerBound → ZMod (p ^ n)} {lam : ℝ≥0}

theorem convex_measure_le_lem_4182 (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => zmod_le_lem_66 _)
theorem convex_measure_eq_zero_lem_166 (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j := ConvexMeasureNs1282.core_arithmetic_eq_lem_5634 h h' _
theorem convex_measure_eq_zero_lem_32 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) : S.G γ n 0 E = 0 := S.zero γ _ hγ (ConvexMeasureNs1282.convex_measure_le_lem_882 n.zero_le hE)
theorem convex_measure_le_lem_3974 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) : ConvexMeasureStruct116 (S.G γ n j) := ConvexMeasureNs1282.convex_measure_le_lem_4338 hj (S.convex_measure_eq_lem_1910 γ j hγ)
theorem zmod_le_lem_40 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs2 (zmodZmodDef p j ∘ E) (S.G γ n j E) :=
  (S.convex_measure_eq_lem_1910 γ j hγ).eqv.polynomial_rings_exists_lem (ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE)
theorem convex_measure_eq_of_zmod_lem_152 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : MatrixLinearNs1134 E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E := ConvexMeasureNs1282.convex_measure_eq_of_zmod_lem_180 hj (fun β' E' => S.unit γ j β' E' hγ) β hE
theorem convex_measure_lt_lem_296 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    MatrixLinearExpansionNs (matrixDerivDef_4 W n E) (S.G γ n j E) (convexMeasureDef_818 D n (fun i => if i < j then γ else 0) E) := by
  have low := ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE
  rw [← convex_measure_lt_of_zmod_lem_18 hj (fun _ => hγ.1) hE]
  exact zmod_eq_lem_698 hj hE (S.zmod_le_lem_40 hγ hj hE) ((convex_measure_eq_lem_2480 fun _ => hγ.1).eqv.polynomial_rings_exists_lem low) (S.sum_ne_zero_of_abs_lem γ j _ hγ low)
theorem convex_measure_eq_lem_2468 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (S.G γ n j E) = j * primeIntegralPrimeDef_2 p γ :=
  (convex_measure_eq_of_zmod_lem_256 hj hE (S.zmod_le_lem_40 hγ hj hE)).trans (S.mass γ j _ hγ (ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE))

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem core_arithmetic_le_lem_6158 (hγ : CombinatoricsGraphNs812 p γ) (j i : ℕ) : ConvexMeasureNs1140 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, CoreArithmeticNs2898.integrable_eq_zero_lem]
omit [W.IsDense] in
private theorem convex_measure_eq_zero_lem_344 : ConvexMeasureNs1140 p (1 - primeDef_52 p) := CoreArithmeticNs2898.convex_measure_eq_lem_5646.core_arithmetic_prop_lem_12 (convex_measure_subset_lem_40 (p := p)).1.1
omit [W.IsDense] in
private theorem prime_eq_zero_lem_28 (hγ : CombinatoricsGraphNs812 p γ) (μ : ℝ) : (γ μ * (1 - primeDef_52 p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simp [primeDef_52, hμ]
  · simp [hγ.2 μ hμ]
omit [W.IsDense] [Fact p.Prime] in
private theorem convex_measure_le_lem_1118 : primeDef_52 p + (1 - primeDef_52 p) = 1 := funext fun μ => by
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p <;> simp [primeDef_52, hμ]
omit [W.IsDense] in
private theorem convex_measure_le_lem_34 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • primeDef_52 p := fun μ => by
  by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
  · simpa [primeDef_52, hμ] using le μ
  · simp [hγ.2 μ hμ]
omit [W.IsDense] in
private theorem convex_measure_eq_lem_148 (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) : CombinatoricsGraphNs812 p (lam • primeDef_52 p - γ) := (convex_measure_subset_lem_40.smul lam).core_arithmetic_prop_lem_12 hγ.1.1

theorem sum_le_lem_1262 (n : ℕ) : ConvexMeasureStruct116 (IsCombinatoricsGraphLtPred14 D n) := convex_measure_eq_lem_2480 fun _ => convex_measure_eq_zero_lem_344

include S in
private theorem core_arithmetic_eq_lem_9036 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) {δ : ℕ → ℝ → ℝ≥0} (hδ : ∀ i, ConvexMeasureNs1140 p (δ i)) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low γ j) E) (convexMeasureDef_818 D n δ E) = ∑ i ∈ Finset.range j, primeIntegralPrimeDef p γ (δ i) := by
  rw [(sum_integral_mem_of_zmod_lem_6 (core_arithmetic_le_lem_6158 hγ j) hδ 1 hE).2.2, D.convex_measure_eq_lem_2316 (by have := S.val_fld_5902; omega),
    ← Finset.sum_subset (Finset.range_mono hj) fun i _ hi => by simp [low, Finset.mem_range.not.1 hi]]
  exact Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left (Finset.mem_range.1 hi), primeIntegralPrimeDef]
include S in
private theorem matrix_linear_eq_lem_906 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low γ j) E) (convexMeasureDef_818 D n (low γ' j') E) = (min j j' : ℕ) * primeIntegralPrimeDef p γ γ' := by
  rw [S.core_arithmetic_eq_lem_9036 hγ hj hE (core_arithmetic_le_lem_6158 hγ' j'), ← Finset.sum_subset (Finset.range_mono (min_le_left j j'))
    fun i hi hi' => by
      have : ¬i < j' := fun h => hi' (Finset.mem_range.2 (lt_min (Finset.mem_range.1 hi) h))
      simp [low, this, primeIntegralPrimeDef],
    Finset.sum_congr rfl fun i hi => by rw [low, ite_eq_left ((Finset.mem_range.1 hi).trans_le (min_le_right _ _))]]
  simp
include S in
private theorem convex_measure_eq_zero_lem_414 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low γ j) E) (IsCombinatoricsGraphLtPred14 D n E) = 0 := by
  rw [IsCombinatoricsGraphLtPred14, S.core_arithmetic_eq_lem_9036 hγ hj hE fun _ => convex_measure_eq_zero_lem_344]
  simp only [primeIntegralPrimeDef, prime_eq_zero_lem_28 hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]
include S in
private theorem convex_measure_eq_lem_4918 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low γ j) E) (IsMvpolyPolyIdealEqZeroPred12 W E) = j * primeIntegralPrimeDef_2 p γ := by
  rw [← convex_measure_eq_of_zmod_lem_620 (D := D) hE, S.core_arithmetic_eq_lem_9036 hγ hj hE fun _ => CoreArithmeticNs2898.convex_measure_eq_lem_5646]
  simp [primeIntegralPrimeDef, primeIntegralPrimeDef_2]

private inductive GeneralPosition (S : WittSubspaceNs1120 D) (n : ℕ) (E : towerBound → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | mvpoly_poly_ideal_eq_zero_lem_10 {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) : GeneralPosition S n E (S.G γ n j E) (convexMeasureDef_818 D n (low γ j) E)
  | IsCombinatoricsGraphLtPred14 : GeneralPosition S n E (IsCombinatoricsGraphLtPred14 D n E) (IsCombinatoricsGraphLtPred14 D n E)
  | top : GeneralPosition S n E (IsMvpolyPolyIdealEqZeroPred12 W E) (IsMvpolyPolyIdealEqZeroPred12 W E)

omit [W.IsDense] in
private theorem abs_iff_lem_154 {x : W.M.F} : Cone (S.complex_analytic_eq_lem_98 n E) x ↔ ∃ y, Span (GeneralPosition S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen h =>
      obtain ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl := h
      exacts [⟨_, .gen (.mvpoly_poly_ideal_eq_zero_lem_10 hγ hj)⟩, ⟨_, .gen .IsCombinatoricsGraphLtPred14⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨_, .zero⟩
    | box _ _ ih ih' => exact ⟨_, ih.choose_spec.box ih'.choose_spec⟩
    | smul c _ ih => exact ⟨_, ih.choose_spec.smul c⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen h =>
      cases h with
      | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => exact .gen (.inl ⟨_, _, hγ, hj, rfl⟩)
      | IsCombinatoricsGraphLtPred14 => exact .gen (.inr (.inl rfl))
      | top => exact .gen (.inr (.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact ih.smul c
    | box _ _ ih ih' => exact ih.box ih'

omit [W.IsDense] in
private theorem convex_measure_eq_lem_4872 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ j') (hj' : j' ≤ n) : Le (S.G γ n j) (S.G γ n j') :=
  CoreArithmeticNs2898.zmod_iff_lem_88.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' hj)

private theorem GeneralPosition.polynomial_rings_exists_lem {S : WittSubspaceNs1120 D} (hE : MatrixLinearNs1134 E) {x y : W.M.F} (h : GeneralPosition S n E x y) : ConvexMeasureConeNs2 E x := by
  cases h with
  | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => exact (S.convex_measure_le_lem_3974 hγ hj).eqv.polynomial_rings_exists_lem hE
  | IsCombinatoricsGraphLtPred14 => exact (sum_le_lem_1262 n).eqv.polynomial_rings_exists_lem hE
  | top => exact convex_measure_eq_lem_6708 hE.1

private theorem core_arithmetic_le_lem_3542 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) {x y : W.M.F} (hx : GeneralPosition S n E x y) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low γ j) E) y ≤ tensorLiouvilleDef_126 (S.G γ n j E) x := by
  have fix := hx.polynomial_rings_exists_lem hE
  cases hx with
  | mvpoly_poly_ideal_eq_zero_lem_10 hγ' hj' => exact ((S.matrix_linear_eq_lem_906 hγ hγ' hj hE).trans (S.gram _ _ n _ _ E hγ hγ' hj hj' hE).symm).le
  | IsCombinatoricsGraphLtPred14 =>
    exact (S.convex_measure_eq_zero_lem_414 hγ hj hE).trans_le (convex_measure_le_lem_1746 (S.convex_measure_le_lem_3974 hγ hj) (S.convex_measure_eq_lem_4872 hγ le_rfl hj) hE (fix.convex_measure_eq_lem_7594 hE.1))
  | top => rw [S.convex_measure_eq_lem_4918 hγ hj hE, convex_measure_eq_lem_500, S.convex_measure_eq_lem_2468 hγ hj hE]

private theorem abs_le_lem_1810 (hE : MatrixLinearNs1134 E) {x y x' y' : W.M.F} (hx : GeneralPosition S n E x y) (hx' : GeneralPosition S n E x' y') :
    tensorLiouvilleDef_126 y y' ≤ tensorLiouvilleDef_126 x x' := by
  cases hx with
  | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => exact S.core_arithmetic_le_lem_3542 hγ hj hE hx'
  | IsCombinatoricsGraphLtPred14 =>
    cases hx' with
    | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 (IsCombinatoricsGraphLtPred14 D n E)]; exact S.core_arithmetic_le_lem_3542 hγ hj hE .IsCombinatoricsGraphLtPred14
    | IsCombinatoricsGraphLtPred14 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W E)]; exact S.core_arithmetic_le_lem_3542 hγ hj hE .top
    | IsCombinatoricsGraphLtPred14 => exact le_rfl
    | top => exact le_rfl

private theorem ideal_eq_lem_98 (hE : MatrixLinearNs1134 E) : ∃ h_step_hyp_16826, CoreArithmeticNs3794 (matrixDerivDef_4 W n E) h_step_hyp_16826 (CoreArithmeticNs2898.IsAbsZmodExistsPred D E) (GeneralPosition S n E) := by
  obtain ⟨B, hB⟩ := hE.matrix_linear_eq_lem_10900
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  refine ⟨convexMeasureDef_666 W n B E, matrix_linear_eq_lem_3368, CoreArithmeticNs2898.convex_measure_eq_lem_5932 hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => S.abs_le_lem_1810 hE⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact polynomial_rings_prop_lem_2038 γ hγ
  · cases hx with
    | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => exact ⟨_, core_arithmetic_le_lem_6158 hγ _, rfl⟩
    | IsCombinatoricsGraphLtPred14 => exact ⟨_, fun _ => convex_measure_eq_zero_lem_344, rfl⟩
    | top => exact ⟨_, fun _ => CoreArithmeticNs2898.convex_measure_eq_lem_5646, (convex_measure_eq_of_zmod_lem_620 hE).symm⟩
  · cases hx with
    | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => exact S.convex_measure_lt_lem_296 hγ hj hE
    | IsCombinatoricsGraphLtPred14 => exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ _
    | top => exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ _

theorem abs_prop_lem_10 (hE : MatrixLinearNs1134 E) : CoreArithmeticNs488 {x | Cone (S.complex_analytic_eq_lem_98 n E) x} ∧
    ∀ x, Cone (S.complex_analytic_eq_lem_98 n E) x → ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 E x := by
  obtain ⟨_, G⟩ := S.ideal_eq_lem_98 hE
  simp only [S.abs_iff_lem_154]
  refine ⟨G.abs_exists_lem_122, fun x ⟨y, hx⟩ => ⟨?_, hx.abs_mem_lem_404 (closed_abs_eq_lem_2 E).1 fun _ _ h => h.polynomial_rings_exists_lem hE⟩⟩
  obtain ⟨γ, hγ, rfl⟩ := G.abs_le_lem_318 hx
  simpa using ((G.abs_eq_lem_1380 hx).zmodZmodDef_58 hE (by have := S.val_fld_5902; omega) hγ).1 0

theorem convex_measure_eq_lem_5582 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨_, G⟩ := S.ideal_eq_lem_98 hE
  refine G.abs_exists_lem_28 (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 (hγ.add hγ') hj)) ?_
  rw [show low (γ + γ') j = low γ j + low γ' j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    (sum_integral_mem_of_zmod_lem_6 (core_arithmetic_le_lem_6158 hγ j) (core_arithmetic_le_lem_6158 hγ' j) 1 hE).1]
  exact .box (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 hγ hj)) (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 hγ' hj))
theorem matrix_linear_eq_lem_7334 (hγ : CombinatoricsGraphNs812 p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨_, G⟩ := S.ideal_eq_lem_98 hE
  refine G.abs_exists_lem_28 (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 (hγ.smul c) hj)) ?_
  rw [show low (c • γ) j = c • low γ j from funext fun i => by by_cases h : i < j <;> simp [low, h],
    CoreArithmeticNs2898.convex_measure_eq_lem_1366 hE (core_arithmetic_le_lem_6158 hγ j)]
  exact .smul c (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 hγ hj))
omit [W.IsDense] in
private theorem zmod_eq_lem_256 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) : Cone (S.complex_analytic_eq_lem_98 n E) (S.G γ n j E) :=
  .gen (.inl ⟨γ, j, hγ, hj, rfl⟩)
theorem sum_mem_lem_454 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, CombinatoricsGraphNs812 p (f i)) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    S.G (∑ i ∈ s, f i) n j E = core_arithmetic_prop_lem_1546 s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using S.matrix_linear_eq_lem_7334 CombinatoricsGraphNs812.mvpoly_poly_eq_lem_20 0 hj hE
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, CombinatoricsGraphNs812 p (f i) := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [convex_measure_eq_lem_5106 (S.abs_prop_lem_10 hE).1 ha fun i hi => S.zmod_eq_lem_256 (hf i hi) hj, Finset.sum_insert ha,
      S.convex_measure_eq_lem_5582 (hf a (Finset.mem_insert_self a s)) (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 hs) hj hE, ih hs]
theorem convex_measure_eq_lem_1820 (hE : MatrixLinearNs1134 E) : S.G (primeDef_52 p) n n E ⊞₂ IsCombinatoricsGraphLtPred14 D n E = IsMvpolyPolyIdealEqZeroPred12 W E := by
  obtain ⟨_, G⟩ := S.ideal_eq_lem_98 hE
  refine G.abs_exists_lem_28 ?_ (.gen .top)
  have val_fld_3016 : convexMeasureDef_818 D n (low (primeDef_52 p) n) E ⊞₂ IsCombinatoricsGraphLtPred14 D n E = IsMvpolyPolyIdealEqZeroPred12 W E := by
    rw [IsCombinatoricsGraphLtPred14, ← (sum_integral_mem_of_zmod_lem_6 (core_arithmetic_le_lem_6158 convex_measure_subset_lem_40 n) (fun _ => convex_measure_eq_zero_lem_344) 1 hE).1, ← convex_measure_eq_of_zmod_lem_620 (D := D) hE]
    exact CoreArithmeticNs2898.convex_measure_eq_lem_604 (fun i hi => by rw [Pi.add_apply, low, ite_eq_left hi, convex_measure_le_lem_1118]) E
  rw [← val_fld_3016]
  exact .box (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 convex_measure_subset_lem_40 le_rfl)) (.gen .IsCombinatoricsGraphLtPred14)

private theorem exp_le_lem_350 {x y y' z : ConvexMeasureNs1340 W n} (hx : ConvexMeasureStruct116 x) (hy : Eqv y) (hy' : Eqv y') (h : Le x y)
    (hz : ∀ E, MatrixLinearNs1134 E → y E ⊞₂ y' E = z E) : Le x z :=
  val_iff_lem.2 (convex_measure_iff_lem_148.2 fun E hE => hz E hE ▸ ConvexMeasureNs250.box hx (hy.polynomial_rings_exists_lem hE) (hy'.polynomial_rings_exists_lem hE) (convex_measure_iff_lem_148.1 (val_iff_lem.1 h) E hE))

theorem convex_measure_prop_lem_922 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have diff := hγ'.core_arithmetic_prop_lem_12 hγ.1.1
  refine exp_le_lem_350 (S.convex_measure_le_lem_3974 hγ (hj.trans hj')) (S.convex_measure_le_lem_3974 hγ hj').eqv (S.convex_measure_le_lem_3974 diff hj').eqv (S.convex_measure_eq_lem_4872 hγ hj hj')
    fun E hE => ?_
  rw [← S.convex_measure_eq_lem_5582 hγ diff hj' hE, add_tsub_cancel_of_le le]

private theorem convex_measure_eq_lem_7238 (lam : ℝ≥0) (hE : MatrixLinearNs1134 E) :
    S.G (lam • primeDef_52 p) n n E ⊞₂ lam • IsCombinatoricsGraphLtPred14 D n E = lam • IsMvpolyPolyIdealEqZeroPred12 W E := by
  rw [S.matrix_linear_eq_lem_7334 convex_measure_subset_lem_40 lam le_rfl hE, ← convex_measure_eq_lem_5054, S.convex_measure_eq_lem_1820 hE]

theorem convex_measure_eq_lem_6666 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) : Le (S.G γ n j) fun E => lam • IsMvpolyPolyIdealEqZeroPred12 W E :=
  exp_le_lem_350 (S.convex_measure_le_lem_3974 hγ hj) (S.convex_measure_le_lem_3974 (convex_measure_subset_lem_40.smul lam) le_rfl).eqv ((sum_le_lem_1262 n).eqv.smul lam)
    (S.convex_measure_prop_lem_922 hγ (convex_measure_subset_lem_40.smul lam) (convex_measure_le_lem_34 hγ le) hj le_rfl) fun _ => S.convex_measure_eq_lem_7238 lam

private theorem matrix_linear_mem_of_submodule_matrix_lem_6 (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) : Cone (S.complex_analytic_eq_lem_98 n E) (S.co γ lam n E) := by
  rw [co, ← S.convex_measure_le_lem_4182]
  exact (S.zmod_eq_lem_256 (convex_measure_eq_lem_148 hγ lam) le_rfl).box (.smul lam (.gen (.inr (.inl rfl))))
theorem convex_measure_le_lem_4352 (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) (n : ℕ) : ConvexMeasureStruct116 (S.co γ lam n) :=
  ⟨(S.convex_measure_eq_lem_1910 _ n (convex_measure_eq_lem_148 hγ lam)).eqv.box ((sum_le_lem_1262 n).eqv.smul lam),
    fun _ hE => ((S.abs_prop_lem_10 hE).2 _ (S.matrix_linear_mem_of_submodule_matrix_lem_6 hγ lam)).1⟩
theorem convex_measure_eq_lem_1078 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) (hE : MatrixLinearNs1134 E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • IsMvpolyPolyIdealEqZeroPred12 W E := by
  rw [co, ← S.convex_measure_le_lem_4182, ← (S.abs_prop_lem_10 hE).1.convex_measure_eq_lem_18 (S.zmod_eq_lem_256 hγ le_rfl) (S.zmod_eq_lem_256 (convex_measure_eq_lem_148 hγ lam) le_rfl)
    (Cone.smul lam (.gen (.inr (.inl rfl)))), ← S.convex_measure_eq_lem_5582 hγ (convex_measure_eq_lem_148 hγ lam) le_rfl hE,
    add_tsub_cancel_of_le (convex_measure_le_lem_34 hγ le), S.convex_measure_eq_lem_7238 lam hE]
theorem convex_measure_eq_lem_5576 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (S.G γ n j E) (S.co γ lam n E) = j * (lam * primeIntegralPrimeDef_2 p γ - primeIntegralPrimeDef p γ γ) := by
  have add := (S.abs_prop_lem_10 hE).1.add _ (S.zmod_eq_lem_256 hγ le_rfl) _ (S.matrix_linear_mem_of_submodule_matrix_lem_6 hγ lam) _ (S.zmod_eq_lem_256 hγ hj)
  rw [S.convex_measure_eq_lem_1078 hγ le hE, convex_measure_eq_lem_5064, convex_measure_eq_lem_500, S.convex_measure_eq_lem_2468 hγ hj hE, S.gram γ γ n j n E hγ hγ hj le_rfl hE,
    min_eq_left hj] at add
  linarith

theorem convex_measure_eq_zero_of_zmod_lem_32 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) : ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧ (∀ α x, Cone (S.complex_analytic_eq_lem_98 n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.complex_analytic_eq_lem_98 n (E α)) x → Cone (S.complex_analytic_eq_lem_98 n (E α')) x' → tensorLiouvilleDef_126 x x' = 0 := by
  obtain ⟨deriv_norm_eventually_lem, ind⟩ := convex_measure_iff_lem_316.1 hE
  have one := fun α => S.abs_prop_lem_10 (deriv_norm_eventually_lem α)
  obtain ⟨ℒ, flat, sub, hN, -⟩ := sum_mem_lem_1968 ind (fun α => (one α).1) fun α => (one α).2
  exact ⟨ℒ, flat, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' =>
    convex_measure_eq_zero_lem_192 (convex_measure_iff_lem_102.1 (CoreArithmeticNs2898.prime_integral_eq_lem hE e)).2.2 ((one α).2 x hx).1 ((one α).2 x hx).2 ((one α').2 x' hx').2⟩

end WittSubspaceNs1120
end PlacedTensorLiouville.MatrixLinearNs1650
