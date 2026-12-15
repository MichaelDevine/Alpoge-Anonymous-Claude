module
public import Proofs.MatrixLinear.CombinatoricsGraphNs618ModulesCoreArithmeticNs3798
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618WittSubspaceNs1120
public import Proofs.ConvexMeasure.LocSumMem1968
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExistsPart2
import Proofs.ConvexMeasure.MatrixLinearNs370SurjZmodLe
import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
open _root_.PlacedTensorLiouville
open CoreArithmeticNs3666 MatrixLinearNs370
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W}

def IsCombinatoricsGraphLtPred14 (D : ConvexMeasureNs90 W) (n : ℕ) : ConvexMeasureNs1340 W n := convexMeasureDef_818 D n fun _ => 1 - primeDef_52 p

open _root_.PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs in
open PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs in
private theorem convex_measure_eq_of_zmod_lem_256 [W.IsDense] {n j : ℕ} (hj : j ≤ n) {E : towerBound → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E)
    {x : W.M.F} (hx : ConvexMeasureConeNs2 (zmodZmodDef p j ∘ E) x) : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) x = tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef p j ∘ E)) x := by
  have hs : Finset.range j ⊆ Finset.range n := Finset.range_mono hj
  have hu := combinatorics_graph_prop_lem_412 hE hs
  have hi : Indep (IsZmodZmodLtPred10 p (Finset.range n \ Finset.range j) E) (IsZmodZmodLtPred10 p (Finset.range j) E) :=
    combinatorics_graph_prop_of_disjoint_lem_6 hE Finset.sdiff_subset hs Finset.sdiff_disjoint
  have e : IsMvpolyPolyIdealEqZeroPred12 W E =
      IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.range n \ Finset.range j) E) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W (IsZmodZmodLtPred10 p (Finset.range j) E) := by
    rw [convex_measure_eq_lem_5090, ← (convex_measure_eq_zero_lem_1022 hi.symm).1, combinatorics_graph_exists_lem_500 (j := n)]
    refine convex_measure_eq_lem_5488 ((combinatorics_graph_iff_lem_84).2 fun ω ω' e i hi' => ?_) (combinatorics_graph_prop_lem_1318 fun ω ω' e =>
      Prod.ext (funext fun i => e i (hs i.2)) (funext fun i => e i (Finset.sdiff_subset i.2)))
    by_cases h : i < j
    · exact congrFun (congrArg Prod.fst e) ⟨i, Finset.mem_range.2 h⟩
    · exact congrFun (congrArg Prod.snd e) ⟨i, Finset.mem_sdiff.2 ⟨hi', by simpa using h⟩⟩
  have hx' : ConvexMeasureConeNs2 (IsZmodZmodLtPred10 p (Finset.range j) E) x :=
    hx.mono (combinatorics_graph_prop_lem_1318 fun ω ω' e => (combinatorics_graph_iff_of_zmod_lem_6 hj).2 fun l hl => e l (Finset.mem_range.2 hl))
  rw [e, combinatorics_graph_le_lem_2476 hj]
  exact combinatorics_graph_eq_lem_4000 hi (convex_measure_eq_lem_3042 hu.snd.1) (convex_measure_eq_lem_6708 hu.snd.1) (convex_measure_eq_lem_6708 hu.computable_eq_lem_10.1) hx'

namespace WittSubspaceNs1120
variable (S : WittSubspaceNs1120 D)

def complex_analytic_eq_lem_98 (n : ℕ) (E : towerBound → ZMod (p ^ n)) : Set W.M.F :=
  {x | (∃ γ j, CombinatoricsGraphNs812 p γ ∧ j ≤ n ∧ x = S.G γ n j E) ∨ x = IsCombinatoricsGraphLtPred14 D n E ∨ x = IsMvpolyPolyIdealEqZeroPred12 W E}

def co (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (n : ℕ) : ConvexMeasureNs1340 W n := fun E =>
  S.Z (lam • primeDef_52 p - γ) n E ⊞₂ lam • IsCombinatoricsGraphLtPred14 D n E

variable [W.IsDense] {γ γ' : ℝ → ℝ≥0} {n j j' : ℕ} {E : towerBound → ZMod (p ^ n)} {lam : ℝ≥0}

theorem convex_measure_le_lem_4182 (γ : ℝ → ℝ≥0) (n : ℕ) : S.G γ n n = S.Z γ n :=
  funext fun _ => congrArg (S.Z γ n) (funext fun _ => zmod_le_lem_66 _)

theorem convex_measure_eq_zero_lem_166 (h : j ≤ j') (h' : j' ≤ n) : (S.G γ j' j).up n = S.G γ n j :=
  ConvexMeasureNs1282.core_arithmetic_eq_lem_5634 h h' _

theorem convex_measure_eq_zero_lem_32 (hγ : CombinatoricsGraphNs812 p γ) (hE : MatrixLinearNs1134 E) : S.G γ n 0 E = 0 :=
  S.zero γ _ hγ (ConvexMeasureNs1282.convex_measure_le_lem_882 (Nat.zero_le n) hE)

theorem convex_measure_le_lem_3974 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) : ConvexMeasureStruct116 (S.G γ n j) :=
  ConvexMeasureNs1282.convex_measure_le_lem_4338 hj (S.convex_measure_eq_lem_1910 γ j hγ)

theorem zmod_le_lem_40 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : ConvexMeasureConeNs2 (zmodZmodDef p j ∘ E) (S.G γ n j E) :=
  (S.convex_measure_eq_lem_1910 γ j hγ).eqv.polynomial_rings_exists_lem (ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE)

theorem convex_measure_eq_of_zmod_lem_152 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (β : (ZMod (p ^ n))ˣ) (hE : MatrixLinearNs1134 E) :
    S.G γ n j (fun ω => β * E ω) = S.G γ n j E :=
  ConvexMeasureNs1282.convex_measure_eq_of_zmod_lem_180 hj (fun β E hE => S.unit γ j β E hγ hE) β hE

theorem convex_measure_lt_lem_296 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    MatrixLinearExpansionNs (matrixDerivDef_4 W n E) (S.G γ n j E) (convexMeasureDef_818 D n (fun i => if i < j then γ else 0) E) := by
  have hr := ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE
  have h := zmod_eq_lem_698 hj hE (S.zmod_le_lem_40 hγ hj hE) ((convex_measure_eq_lem_2480 (D := D) fun _ => hγ.1).eqv.polynomial_rings_exists_lem hr)
    (S.sum_ne_zero_of_abs_lem γ j _ hγ hr)
  convert h using 1
  exact (convex_measure_lt_of_zmod_lem_18 hj (fun _ => hγ.1) hE).symm

theorem convex_measure_eq_lem_2468 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W E) (S.G γ n j E) = j * primeIntegralPrimeDef_2 p γ := by
  rw [convex_measure_eq_of_zmod_lem_256 hj hE (S.zmod_le_lem_40 hγ hj hE)]
  exact S.mass γ j _ hγ (ConvexMeasureNs1282.convex_measure_le_lem_882 hj hE)

private def low (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0

omit [W.IsDense] in
private theorem core_arithmetic_le_lem_6158 (hγ : CombinatoricsGraphNs812 p γ) (j i : ℕ) : ConvexMeasureNs1140 p (low γ j i) := by
  unfold low
  split_ifs
  exacts [hγ.1, CoreArithmeticNs2898.integrable_eq_zero_lem]

omit [W.IsDense] in
private theorem convex_measure_eq_zero_lem_344 : ConvexMeasureNs1140 p (1 - primeDef_52 p) := CoreArithmeticNs2898.convex_measure_eq_lem_5646.core_arithmetic_prop_lem_12 convex_measure_subset_lem_40.1.1

omit [W.IsDense] in
private theorem prime_eq_zero_lem_28 (hγ : CombinatoricsGraphNs812 p γ) (μ : ℝ) : (γ μ * (1 - primeDef_52 p : ℝ → ℝ≥0) μ : ℝ) = 0 := by
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · simp [primeDef_52, h]
  · simp [hγ.2 μ h]

omit [W.IsDense] [Fact p.Prime] in
private theorem convex_measure_le_lem_1118 : primeDef_52 p + (1 - primeDef_52 p) = 1 := by
  ext μ
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p <;> simp [primeDef_52, h]

omit [W.IsDense] in
private theorem convex_measure_le_lem_34 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) : γ ≤ lam • primeDef_52 p := fun μ => by
  by_cases h : μ ∈ matrix_linear_eq_lem_80 p
  · simpa [primeDef_52, h] using le μ
  · simp [hγ.2 μ h]

omit [W.IsDense] in
private theorem convex_measure_eq_lem_148 (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) : CombinatoricsGraphNs812 p (lam • primeDef_52 p - γ) :=
  (convex_measure_subset_lem_40.smul lam).core_arithmetic_prop_lem_12 hγ.1.1

theorem sum_le_lem_1262 (n : ℕ) : ConvexMeasureStruct116 (IsCombinatoricsGraphLtPred14 D n) := convex_measure_eq_lem_2480 fun _ => convex_measure_eq_zero_lem_344

include S in
private theorem core_arithmetic_eq_lem_9036 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) {δ : ℕ → ℝ → ℝ≥0}
    (hδ : ∀ i, ConvexMeasureNs1140 p (δ i)) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low γ j) E) (convexMeasureDef_818 D n δ E) = ∑ i ∈ Finset.range j, primeIntegralPrimeDef p γ (δ i) := by
  rw [(sum_integral_mem_of_zmod_lem_6 (core_arithmetic_le_lem_6158 hγ j) hδ 1 hE).2.2, D.convex_measure_eq_lem_2316 (by have := S.val_fld_5902; omega)]
  have e : ∀ i, ∫ μ, (low γ j i μ * δ i μ : ℝ) ∂zmodDef_38 p = if i < j then primeIntegralPrimeDef p γ (δ i) else 0 :=
    fun i => by by_cases h : i < j <;> simp [low, h, primeIntegralPrimeDef]
  simp only [e]
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

include S in
private theorem matrix_linear_eq_lem_906 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low γ j) E) (convexMeasureDef_818 D n (low γ' j') E) = (min j j' : ℕ) * primeIntegralPrimeDef p γ γ' := by
  rw [S.core_arithmetic_eq_lem_9036 hγ hj hE (core_arithmetic_le_lem_6158 hγ' j')]
  have e : ∀ i, primeIntegralPrimeDef p γ (low γ' j' i) = if i < j' then primeIntegralPrimeDef p γ γ' else 0 := fun i => by
    by_cases h : i < j' <;> simp [low, h, primeIntegralPrimeDef]
  have r : (Finset.range j).filter (· < j') = Finset.range (min j j') := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  simp only [e, ← Finset.sum_filter, r, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

include S in
private theorem convex_measure_eq_zero_lem_414 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low γ j) E) (IsCombinatoricsGraphLtPred14 D n E) = 0 := by
  rw [IsCombinatoricsGraphLtPred14, S.core_arithmetic_eq_lem_9036 hγ hj hE fun _ => convex_measure_eq_zero_lem_344]
  simp only [primeIntegralPrimeDef, prime_eq_zero_lem_28 hγ, MeasureTheory.integral_zero, Finset.sum_const_zero]

include S in
private theorem convex_measure_eq_lem_4918 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low γ j) E) (IsMvpolyPolyIdealEqZeroPred12 W E) = j * primeIntegralPrimeDef_2 p γ := by
  rw [← convex_measure_eq_of_zmod_lem_620 hE, S.core_arithmetic_eq_lem_9036 hγ hj hE fun _ => CoreArithmeticNs2898.convex_measure_eq_lem_5646]
  simp [primeIntegralPrimeDef, primeIntegralPrimeDef_2]

private inductive GeneralPosition (S : WittSubspaceNs1120 D) (n : ℕ) (E : towerBound → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | mvpoly_poly_ideal_eq_zero_lem_10 {γ : ℝ → ℝ≥0} {j : ℕ} (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) :
      GeneralPosition S n E (S.G γ n j E) (convexMeasureDef_818 D n (low γ j) E)
  | IsCombinatoricsGraphLtPred14 : GeneralPosition S n E (IsCombinatoricsGraphLtPred14 D n E) (IsCombinatoricsGraphLtPred14 D n E)
  | top : GeneralPosition S n E (IsMvpolyPolyIdealEqZeroPred12 W E) (IsMvpolyPolyIdealEqZeroPred12 W E)

omit [W.IsDense] in
private theorem abs_iff_lem_154 {x : W.M.F} : Cone (S.complex_analytic_eq_lem_98 n E) x ↔ ∃ y, Span (GeneralPosition S n E) x y := by
  constructor
  · intro h
    induction h with
    | gen hx =>
      rcases hx with ⟨γ, j, hγ, hj, rfl⟩ | rfl | rfl
      exacts [⟨_, .gen (.mvpoly_poly_ideal_eq_zero_lem_10 hγ hj)⟩, ⟨_, .gen .IsCombinatoricsGraphLtPred14⟩, ⟨_, .gen .top⟩]
    | zero => exact ⟨0, .zero⟩
    | box _ _ ih ih' => exact ih.elim fun _ hy => ih'.elim fun _ hy' => ⟨_, .box hy hy'⟩
    | smul c _ ih => exact ih.elim fun _ hy => ⟨_, .smul c hy⟩
  · rintro ⟨y, h⟩
    induction h with
    | gen hg =>
      cases hg with
      | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => exact .gen (Or.inl ⟨_, _, hγ, hj, rfl⟩)
      | IsCombinatoricsGraphLtPred14 => exact .gen (Or.inr (Or.inl rfl))
      | top => exact .gen (Or.inr (Or.inr rfl))
    | zero => exact .zero
    | smul c _ ih => exact .smul c ih
    | box _ _ ih ih' => exact .box ih ih'

omit [W.IsDense] in
private theorem convex_measure_eq_lem_4872 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ n j') :=
  CoreArithmeticNs2898.zmod_iff_lem_88.1 (by simpa using S.sh γ n j j' 0 hγ (hj.trans hj') hj' (by simpa using hj))

private theorem GeneralPosition.polynomial_rings_exists_lem {S : WittSubspaceNs1120 D} (hE : MatrixLinearNs1134 E) {x y : W.M.F} (h : GeneralPosition S n E x y) : ConvexMeasureConeNs2 E x := by
  cases h with
  | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => exact (S.zmod_le_lem_40 hγ hj hE).mono (CombinatoricsGraphVarNs.convex_measure_exists_lem_434 _ _)
  | IsCombinatoricsGraphLtPred14 => exact (sum_le_lem_1262 n).eqv.polynomial_rings_exists_lem hE
  | top => exact convex_measure_eq_lem_6708 hE.1

private theorem core_arithmetic_le_lem_3542 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) {x y : W.M.F}
    (hx : GeneralPosition S n E x y) : tensorLiouvilleDef_126 (convexMeasureDef_818 D n (low γ j) E) y ≤ tensorLiouvilleDef_126 (S.G γ n j E) x := by
  cases hx with
  | mvpoly_poly_ideal_eq_zero_lem_10 hγ' hj' =>
    rw [S.matrix_linear_eq_lem_906 hγ hγ' hj hE, S.gram γ _ n j _ E hγ hγ' hj hj' hE]
  | IsCombinatoricsGraphLtPred14 =>
    rw [S.convex_measure_eq_zero_lem_414 hγ hj hE]
    exact convex_measure_le_lem_1746 (S.convex_measure_le_lem_3974 hγ hj) (S.convex_measure_eq_lem_4872 hγ le_rfl hj) hE
      (((sum_le_lem_1262 n).eqv.polynomial_rings_exists_lem hE).convex_measure_eq_lem_7594 hE.1)
  | top => rw [S.convex_measure_eq_lem_4918 hγ hj hE, convex_measure_eq_lem_500, S.convex_measure_eq_lem_2468 hγ hj hE]

private theorem abs_le_lem_1810 (hE : MatrixLinearNs1134 E) {x y x' y' : W.M.F} (hx : GeneralPosition S n E x y)
    (hx' : GeneralPosition S n E x' y') : tensorLiouvilleDef_126 y y' ≤ tensorLiouvilleDef_126 x x' := by
  cases hx with
  | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => exact S.core_arithmetic_le_lem_3542 hγ hj hE hx'
  | _ =>
    cases hx' with
    | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj =>
      rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 _ (S.G _ _ _ _)]
      exact S.core_arithmetic_le_lem_3542 hγ hj hE (by constructor)
    | _ => exact le_rfl

private theorem ideal_eq_lem_98 (hE : MatrixLinearNs1134 E) :
    ∃ h_step_hyp_16826, CoreArithmeticNs3794 (matrixDerivDef_4 W n E) h_step_hyp_16826 (CoreArithmeticNs2898.IsAbsZmodExistsPred D E) (GeneralPosition S n E) := by
  obtain ⟨B, hB⟩ := hE.matrix_linear_eq_lem_10900
  obtain ⟨matrix_linear_eq_lem_3368, -, -, polynomial_rings_prop_lem_2038, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  refine ⟨_, matrix_linear_eq_lem_3368, CoreArithmeticNs2898.convex_measure_eq_lem_5932 hE, ?_, ?_, ?_, fun x y x' y' => S.abs_le_lem_1810 hE⟩
  · rintro y ⟨δ, hδ, rfl⟩
    exact polynomial_rings_prop_lem_2038 δ hδ
  · intro x y h
    cases h with
    | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => exact ⟨_, core_arithmetic_le_lem_6158 hγ _, rfl⟩
    | IsCombinatoricsGraphLtPred14 => exact ⟨_, fun _ => convex_measure_eq_zero_lem_344, rfl⟩
    | top => exact ⟨_, fun _ => CoreArithmeticNs2898.convex_measure_eq_lem_5646, (convex_measure_eq_of_zmod_lem_620 hE).symm⟩
  · intro x y h
    cases h with
    | mvpoly_poly_ideal_eq_zero_lem_10 hγ hj => exact S.convex_measure_lt_lem_296 hγ hj hE
    | _ => exact convex_measure_iff_lem_332 (t := 0) rfl

theorem abs_prop_lem_10 (hE : MatrixLinearNs1134 E) : CoreArithmeticNs488 {x | Cone (S.complex_analytic_eq_lem_98 n E) x} ∧
    ∀ x, Cone (S.complex_analytic_eq_lem_98 n E) x → ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 E x := by
  obtain ⟨h_step_hyp_16826, G⟩ := S.ideal_eq_lem_98 hE
  refine ⟨?_, fun x hx => ?_⟩
  · convert G.abs_exists_lem_122 using 1
    exact Set.ext fun _ => S.abs_iff_lem_154
  obtain ⟨y, h⟩ := S.abs_iff_lem_154.1 hx
  obtain ⟨δ, hδ, rfl⟩ := G.abs_le_lem_318 h
  refine ⟨by simpa using (MatrixLinearExpansionNs.zmodZmodDef_58 hE (by have := S.val_fld_5902; omega) hδ (G.abs_eq_lem_1380 h)).1 0, ?_⟩
  exact h.abs_mem_lem_404 (closed_abs_eq_lem_2 E).1 fun _ _ => GeneralPosition.polynomial_rings_exists_lem hE

theorem convex_measure_eq_lem_5582 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    S.G (γ + γ') n j E = S.G γ n j E ⊞₂ S.G γ' n j E := by
  obtain ⟨h_step_hyp_16826, G⟩ := S.ideal_eq_lem_98 hE
  refine G.abs_exists_lem_28 (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 (hγ.add hγ') hj)) ?_
  have e : low (γ + γ') j = low γ j + low γ' j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (sum_integral_mem_of_zmod_lem_6 (core_arithmetic_le_lem_6158 hγ j) (core_arithmetic_le_lem_6158 hγ' j) 1 hE).1]
  exact .box (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 hγ hj)) (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 hγ' hj))

theorem matrix_linear_eq_lem_7334 (hγ : CombinatoricsGraphNs812 p γ) (c : ℝ≥0) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    S.G (c • γ) n j E = c • S.G γ n j E := by
  obtain ⟨h_step_hyp_16826, G⟩ := S.ideal_eq_lem_98 hE
  refine G.abs_exists_lem_28 (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 (hγ.smul c) hj)) ?_
  have e : low (c • γ) j = c • low γ j := by
    ext i μ
    by_cases h : i < j <;> simp [low, h]
  rw [e, (sum_integral_mem_of_zmod_lem_6 (core_arithmetic_le_lem_6158 hγ j) (core_arithmetic_le_lem_6158 hγ j) c hE).2.1]
  exact .smul c (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 hγ hj))

omit [W.IsDense] in
private theorem zmod_eq_lem_256 (hγ : CombinatoricsGraphNs812 p γ) (hj : j ≤ n) : Cone (S.complex_analytic_eq_lem_98 n E) (S.G γ n j E) :=
  .gen (Or.inl ⟨γ, j, hγ, hj, rfl⟩)

theorem sum_mem_lem_454 {ι : Type} {s : Finset ι} {f : ι → ℝ → ℝ≥0} (hf : ∀ i ∈ s, CombinatoricsGraphNs812 p (f i))
    (hj : j ≤ n) (hE : MatrixLinearNs1134 E) : S.G (∑ i ∈ s, f i) n j E = core_arithmetic_prop_lem_1546 s fun i => S.G (f i) n j E := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa [core_arithmetic_prop_lem_1546] using S.matrix_linear_eq_lem_7334 CombinatoricsGraphNs812.mvpoly_poly_eq_lem_20 0 hj hE
  | insert a s ha ih =>
    have h := fun i (hi : i ∈ s) => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, S.convex_measure_eq_lem_5582 (hf a (Finset.mem_insert_self a s)) (CombinatoricsGraphNs812.core_arithmetic_prop_lem_8 h) hj hE, ih h,
      convex_measure_eq_lem_5106 (S.abs_prop_lem_10 hE).1 ha fun i hi => S.zmod_eq_lem_256 (hf i hi) hj]

theorem convex_measure_eq_lem_1820 (hE : MatrixLinearNs1134 E) : S.G (primeDef_52 p) n n E ⊞₂ IsCombinatoricsGraphLtPred14 D n E = IsMvpolyPolyIdealEqZeroPred12 W E := by
  obtain ⟨h_step_hyp_16826, G⟩ := S.ideal_eq_lem_98 hE
  refine G.abs_exists_lem_28 (.box (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 convex_measure_subset_lem_40 le_rfl)) (.gen .IsCombinatoricsGraphLtPred14)) ?_
  rw [IsCombinatoricsGraphLtPred14, ← (sum_integral_mem_of_zmod_lem_6 (core_arithmetic_le_lem_6158 convex_measure_subset_lem_40 n) (fun _ => convex_measure_eq_zero_lem_344) 1 hE).1,
    CoreArithmeticNs2898.convex_measure_eq_lem_604 (γ' := fun _ => 1) (fun i hi => by simp [low, hi, convex_measure_le_lem_1118]) E,
    convex_measure_eq_of_zmod_lem_620 hE]
  exact .gen .top

theorem convex_measure_prop_lem_922 (hγ : CombinatoricsGraphNs812 p γ) (hγ' : CombinatoricsGraphNs812 p γ') (le : γ ≤ γ') (hj : j ≤ j') (hj' : j' ≤ n) :
    Le (S.G γ n j) (S.G γ' n j') := by
  have hd : CombinatoricsGraphNs812 p (γ' - γ) := hγ'.core_arithmetic_prop_lem_12 hγ.1.1
  refine CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_6370 (CombinatoricsGraphVarNs.exp_le_lem_350 (S.convex_measure_le_lem_3974 hγ (hj.trans hj'))
    (S.convex_measure_le_lem_3974 hγ hj').eqv (S.convex_measure_le_lem_3974 hd hj').eqv (S.convex_measure_eq_lem_4872 hγ hj hj')) (fun _ _ => rfl)
    fun E hE => ?_
  rw [← S.convex_measure_eq_lem_5582 hγ hd hj' hE, add_tsub_cancel_of_le le]

private theorem convex_measure_eq_lem_7238 (lam : ℝ≥0) (hE : MatrixLinearNs1134 E) :
    S.G (lam • primeDef_52 p) n n E ⊞₂ lam • IsCombinatoricsGraphLtPred14 D n E = lam • IsMvpolyPolyIdealEqZeroPred12 W E := by
  rw [S.matrix_linear_eq_lem_7334 convex_measure_subset_lem_40 lam le_rfl hE, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, S.convex_measure_eq_lem_1820 hE]

theorem convex_measure_eq_lem_6666 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) :
    Le (S.G γ n j) fun E => lam • IsMvpolyPolyIdealEqZeroPred12 W E :=
  CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_6370 (CombinatoricsGraphVarNs.exp_le_lem_350 (S.convex_measure_le_lem_3974 hγ hj)
    (S.convex_measure_le_lem_3974 (convex_measure_subset_lem_40.smul lam) le_rfl).eqv ((sum_le_lem_1262 n).eqv.smul lam)
    (S.convex_measure_prop_lem_922 hγ (convex_measure_subset_lem_40.smul lam) (WittSubspaceNs1120.convex_measure_le_lem_34 hγ le) hj le_rfl)) (fun _ _ => rfl)
    fun _ hE => S.convex_measure_eq_lem_7238 lam hE

private theorem matrix_linear_mem_of_submodule_matrix_lem_6 (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) : Cone (S.complex_analytic_eq_lem_98 n E) (S.co γ lam n E) := by
  refine .box ?_ (.smul lam (.gen (Or.inr (Or.inl rfl))))
  rw [← S.convex_measure_le_lem_4182]
  exact S.zmod_eq_lem_256 (convex_measure_eq_lem_148 hγ lam) le_rfl

theorem convex_measure_le_lem_4352 (hγ : CombinatoricsGraphNs812 p γ) (lam : ℝ≥0) (n : ℕ) : ConvexMeasureStruct116 (S.co γ lam n) :=
  ⟨(S.convex_measure_eq_lem_1910 _ n (convex_measure_eq_lem_148 hγ lam)).eqv.box ((sum_le_lem_1262 n).eqv.smul lam), fun _ hE =>
    ((S.abs_prop_lem_10 hE).2 _ (S.matrix_linear_mem_of_submodule_matrix_lem_6 hγ lam)).1⟩

theorem convex_measure_eq_lem_1078 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) (hE : MatrixLinearNs1134 E) :
    S.G γ n n E ⊞₂ S.co γ lam n E = lam • IsMvpolyPolyIdealEqZeroPred12 W E := by
  have hK := (S.abs_prop_lem_10 hE).1
  have hd := convex_measure_eq_lem_148 hγ lam
  simp only [co]
  rw [← S.convex_measure_le_lem_4182, ← hK.convex_measure_eq_lem_18 (S.zmod_eq_lem_256 hγ le_rfl) (S.zmod_eq_lem_256 hd le_rfl)
    (hK.smul lam _ (.gen (Or.inr (Or.inl rfl)))), ← S.convex_measure_eq_lem_5582 hγ hd le_rfl hE,
    add_tsub_cancel_of_le (WittSubspaceNs1120.convex_measure_le_lem_34 hγ le), S.convex_measure_eq_lem_7238 lam hE]

theorem convex_measure_eq_lem_5576 (hγ : CombinatoricsGraphNs812 p γ) (le : ∀ μ, γ μ ≤ lam) (hj : j ≤ n) (hE : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (S.G γ n j E) (S.co γ lam n E) = j * (lam * primeIntegralPrimeDef_2 p γ - primeIntegralPrimeDef p γ γ) := by
  have h := (S.abs_prop_lem_10 hE).1.add _ (S.zmod_eq_lem_256 hγ le_rfl) _ (S.matrix_linear_mem_of_submodule_matrix_lem_6 hγ lam) _ (S.zmod_eq_lem_256 hγ hj)
  rw [S.convex_measure_eq_lem_1078 hγ le hE, convex_measure_eq_lem_5064, convex_measure_eq_lem_500, S.convex_measure_eq_lem_2468 hγ hj hE,
    S.gram γ γ n j n E hγ hγ hj le_rfl hE, min_eq_left hj] at h
  linear_combination -h

theorem convex_measure_eq_zero_of_zmod_lem_32 {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 fun ω α => E α ω) :
    ∃ ℒ : Set W.M.F, CoreArithmeticNs488 ℒ ∧ (∀ α x, Cone (S.complex_analytic_eq_lem_98 n (E α)) x → x ∈ ℒ) ∧
      (∀ x ∈ ℒ, ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 (fun ω α => E α ω) x) ∧
      ∀ α α' x x', α ≠ α' → Cone (S.complex_analytic_eq_lem_98 n (E α)) x → Cone (S.complex_analytic_eq_lem_98 n (E α')) x' →
        tensorLiouvilleDef_126 x x' = 0 := by
  obtain ⟨hu, hi⟩ := convex_measure_iff_lem_316.1 hE
  obtain ⟨ℒ, h_step_hyp_57356, sub, hN, -⟩ :=
    sum_mem_lem_1968 hi (fun α => (S.abs_prop_lem_10 (hu α)).1) fun α x hx => (S.abs_prop_lem_10 (hu α)).2 x hx
  refine ⟨ℒ, h_step_hyp_57356, fun α x hx => sub α hx, hN, fun α α' x x' e hx hx' => ?_⟩
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E α) (E α')) := hE.comp (convex_measure_prop_of_surj_lem_8
    ((Pi.evalAddMonoidHom (fun _ => ZMod (p ^ n)) α).prod (Pi.evalAddMonoidHom _ α'))
    fun y => ⟨Pi.single α y.1 + Pi.single α' y.2, by simp [e, e.symm]⟩)
  have h1 := (S.abs_prop_lem_10 (hu α)).2 x hx
  have h := CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_4000 h2.mvpoly_poly_val_le_lem h1.1 h1.2 (closed_abs_eq_lem_2 _).1.zero
    ((S.abs_prop_lem_10 (hu α')).2 x' hx').2
  rwa [convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_578] at h

end WittSubspaceNs1120
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs1650
