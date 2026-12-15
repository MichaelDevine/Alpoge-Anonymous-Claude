module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618DisjointConvexMeasureLt
public import Proofs.CoreArithmetic.MatrixLinearNs370SpanPart2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (CoreArithmeticNs3794 convex_measure_eq_zero_lem_154 Span convex_measure_eq_zero_lem_840 convex_measure_iff_lem_148 val_iff_lem)
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_lem_336)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Span
export _root_.PlacedTensorLiouville.MatrixLinearNs370.Span (core_arithmetic_prop_lem_1546)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.Span
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive GeneralPosition (T : ∀ l : Λ, CoreArithmeticNs106 D n η l) (E : towerBound → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | mvpoly_poly_ideal_eq_zero_lem_10 (l : Λ) {j : ℕ} (hj : j ≤ n) : GeneralPosition T E ((T l).G j E) (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E)
  | IsCombinatoricsGraphLtPred14 : GeneralPosition T E (sumDef_450 D n η Λ E) (sumDef_450 D n η Λ E)
  | top : GeneralPosition T E (IsMvpolyPolyIdealEqZeroPred12 W E) (IsMvpolyPolyIdealEqZeroPred12 W E)
def cone_2 (T : ∀ l : Λ, CoreArithmeticNs106 D n η l) (E : towerBound → ZMod (p ^ n)) : Set W.M.F :=
  {x | ∃ y, Span (GeneralPosition T E) x y}
structure CoreArithmeticNs3062 (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, ConvexMeasureNs1122 p η l
  lin_indep_submodule_disjoint_exists_lem : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l'

variable (T : ∀ l : Λ, CoreArithmeticNs106 D n η l) (E : towerBound → ZMod (p ^ n))
theorem core_arithmetic_prop_of_zmod_lem_86 (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ cone_2 T E := ⟨_, .gen (.mvpoly_poly_ideal_eq_zero_lem_10 l hj)⟩
theorem core_arithmetic_eq_of_zmod_lem : IsMvpolyPolyIdealEqZeroPred12 W E ∈ cone_2 T E := ⟨_, .gen .top⟩
theorem core_arithmetic_eq_lem_3668 (a : Λ × Fin n → ℝ≥0) : Span (GeneralPosition T E) (coreArithmeticDef_2094 T a E)
    (core_arithmetic_prop_lem_1546 Finset.univ fun q => a q • convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η q.1 (q.2 + 1)) E) :=
  Span.core_arithmetic_prop_lem_1546 fun q _ => .smul _ (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 q.1 q.2.isLt))
theorem core_arithmetic_mem_lem_46 (a : Λ × Fin n → ℝ≥0) : coreArithmeticDef_2094 T a E ∈ cone_2 T E := ⟨_, core_arithmetic_eq_lem_3668 T E a⟩
variable [W.IsDense] {E} (hE : MatrixLinearNs1134 E)
include hE
omit T in
theorem zmod_eq_lem_544 : ConvexMeasureConeNs2 E (sumDef_450 D n η Λ E) :=
  (convex_measure_eq_lem_2480 fun _ => convex_measure_eq_lem_736).eqv.polynomial_rings_exists_lem hE
theorem GeneralPosition.polynomial_rings_exists_lem {T : ∀ l : Λ, CoreArithmeticNs106 D n η l} {x y : W.M.F} (h : GeneralPosition T E x y) : ConvexMeasureConeNs2 E x := by
  cases h
  exacts [((T _).convex_measure_le_lem_3974 _ ‹_›).eqv.polynomial_rings_exists_lem hE, zmod_eq_lem_544 hE, convex_measure_eq_lem_6708 hE.1]
theorem convex_measure_le_lem_158 (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : ConvexMeasureConeNs2 E u) :
    0 ≤ tensorLiouvilleDef_126 ((T l).G j E) u :=
  convex_measure_le_lem_1746 ((T l).convex_measure_le_lem_3974 j hj) ((T l).convex_measure_prop_lem_922 j j le_rfl hj) hE (hu.convex_measure_eq_lem_7594 hE.1)
theorem core_arithmetic_le_lem_3586 (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * absDef_16 η ≤ tensorLiouvilleDef_126 ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := convex_measure_le_lem_2224 ((T l).convex_measure_le_lem_3974 j hn) (ϱ := 1) (by simpa using (T l).convex_measure_eq_lem_6666 j hn) hE.1
    (f := id) hE (((T l).convex_measure_le_lem_3974 j' hj').eqv.polynomial_rings_exists_lem hE)
    (convex_measure_iff_lem_148.1 (val_iff_lem.1 ((T l).convex_measure_prop_lem_922 j j' hj hj')) E hE)
  simpa [((T l).convex_measure_eq_lem_2468 j hn E hE).2] using this
variable {T} (h : CoreArithmeticNs3062 p η Λ)
include h
private theorem core_arithmetic_le_lem_3542 (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : GeneralPosition T E x y) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) y ≤ tensorLiouvilleDef_126 ((T l).G j E) x := by
  have fix := GeneralPosition.polynomial_rings_exists_lem hE hx
  have hl := h.par l l.2
  cases hx with
  | @mvpoly_poly_ideal_eq_zero_lem_10 l' j' hj' =>
    by_cases e : l = l'
    · subst e
      rcases le_total j j' with h_step_hyp_38906 | h_step_hyp_38906
      · exact (convex_measure_eq_lem_5868 hE hl h_step_hyp_38906 hj').trans_le (core_arithmetic_le_lem_3586 T hE l h_step_hyp_38906 hj')
      · simpa only [convex_measure_eq_lem_500] using (convex_measure_eq_lem_5868 hE hl h_step_hyp_38906 hj).trans_le (core_arithmetic_le_lem_3586 T hE l h_step_hyp_38906 hj)
    · exact (matrix_linear_eq_lem_906 hE h.lin_indep_submodule_disjoint_exists_lem l.2 l'.2 (e <| Subtype.ext ·) hj j').trans_le
        (convex_measure_le_lem_158 T hE l hj fix)
  | IsCombinatoricsGraphLtPred14 => exact (convex_measure_eq_zero_lem_414 hE l.2 hj).trans_le (convex_measure_le_lem_158 T hE l hj fix)
  | top => rw [convex_measure_eq_lem_4918 hE hl hj, convex_measure_eq_lem_500, ((T l).convex_measure_eq_lem_2468 j hj E hE).1]
private theorem abs_le_lem_1810 {x y x' y' : W.M.F} (hx : GeneralPosition T E x y) (hx' : GeneralPosition T E x' y') :
    tensorLiouvilleDef_126 y y' ≤ tensorLiouvilleDef_126 x x' := by
  cases hx with
  | mvpoly_poly_ideal_eq_zero_lem_10 l hj => exact core_arithmetic_le_lem_3542 hE h l hj hx'
  | IsCombinatoricsGraphLtPred14 => cases hx' with
    | mvpoly_poly_ideal_eq_zero_lem_10 l hj => simpa only [convex_measure_eq_lem_500] using core_arithmetic_le_lem_3542 hE h l hj .IsCombinatoricsGraphLtPred14
    | _ => exact le_rfl
  | top => cases hx' with
    | mvpoly_poly_ideal_eq_zero_lem_10 l hj => simpa only [convex_measure_eq_lem_500] using core_arithmetic_le_lem_3542 hE h l hj .top
    | _ => exact le_rfl
variable (T) in
theorem ideal_eq_lem_98 : ∃ h_step_hyp_16826, CoreArithmeticNs3794 (matrixDerivDef_4 W n E) h_step_hyp_16826 (IsAbsZmodExistsPred D E) (GeneralPosition T E) ∧
    ∀ u : W.M.F, ConvexMeasureConeNs18 u → FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W n E) h_step_hyp_16826 u ∧ tensorLiouvilleDef_126 (matrixDerivDef_4 W n E) u = 0 := by
  obtain ⟨_, _, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  obtain ⟨matrix_linear_eq_lem_3368, ⟨h_step_hyp_48714, polynomial_rings_eq_lem_7034⟩, ⟨h_step_hyp_30786, h_step_hyp_28960⟩, polynomial_rings_prop_lem_2038, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  refine ⟨_, ⟨matrix_linear_eq_lem_3368, convex_measure_eq_lem_5932 hE, fun _ ⟨γ, hγ, e⟩ => e ▸ polynomial_rings_prop_lem_2038 γ hγ, fun x y hx => ?_,
    fun x y hx => ?_, fun _ _ _ _ => abs_le_lem_1810 hE h⟩,
    fun u hu => (convex_measure_eq_zero_lem_154 matrix_linear_eq_lem_3368 ⟨h_step_hyp_48714, polynomial_rings_eq_lem_7034.convex_measure_eq_lem_4508 hE.1⟩ ⟨h_step_hyp_30786, h_step_hyp_28960.convex_measure_eq_lem_4508⟩ hu).imp_right And.left⟩ <;>
    cases hx
  exacts [⟨_, fun i => core_arithmetic_le_lem_6158 _ _ i, rfl⟩, ⟨_, fun _ => convex_measure_eq_lem_736, rfl⟩,
    ⟨_, fun _ => convex_measure_eq_lem_5646, (convex_measure_eq_of_zmod_lem_620 hE).symm⟩, (T _).convex_measure_lt_lem_296 _ ‹_› E hE, .core_arithmetic_eq_lem_114 _ _, .core_arithmetic_eq_lem_114 _ _]
variable (T) in
theorem core_arithmetic_eq_lem_1108 : CoreArithmeticNs488 (cone_2 T E) :=
  let ⟨_, hG, _⟩ := ideal_eq_lem_98 T hE h
  hG.abs_exists_lem_122
theorem core_arithmetic_eq_lem_20042 {x : W.M.F} (hx : x ∈ cone_2 T E) : ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 E x := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨_, hG, hk⟩ := ideal_eq_lem_98 T hE h
  obtain ⟨γ, hγ, rfl⟩ := hG.abs_le_lem_318 hy
  refine ⟨?_, hy.abs_mem_lem_404 (closed_abs_eq_lem_2 E).1 fun _ _ => GeneralPosition.polynomial_rings_exists_lem hE⟩
  simpa using MatrixLinearExpansionNs.coreArithmeticDef_824 hG.matrix_linear_eq_lem_3368 (hG.polynomial_rings_prop_lem_2038 _ (hG.abs_le_lem_318 hy)) (hG.abs_eq_lem_1380 hy)
    ((convex_measure_eq_lem_2480 hγ).coreArithmeticDef_824 E hE) hk 0
variable (T)
theorem convex_measure_eq_lem_6526 (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    tensorLiouvilleDef_126 ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * absDef_16 η else 0 := by
  obtain ⟨_, hG, -⟩ := ideal_eq_lem_98 T hE h
  have hl := h.par l l.2
  rw [hG.core_arithmetic_eq_lem_8956 (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 l hj)) (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with h_step_hyp_38906 | h_step_hyp_38906
    · rw [convex_measure_eq_lem_5868 hE hl h_step_hyp_38906 hj', min_eq_left h_step_hyp_38906]
    · rw [convex_measure_eq_lem_500, convex_measure_eq_lem_5868 hE hl h_step_hyp_38906 hj, min_eq_right h_step_hyp_38906]
  · exact matrix_linear_eq_lem_906 hE h.lin_indep_submodule_disjoint_exists_lem l.2 l'.2 (e <| Subtype.ext ·) hj j'
theorem core_arithmetic_eq_lem_20100 :
    core_arithmetic_prop_lem_1546 Finset.univ (fun l => (T l).G n E) ⊞₂ sumDef_450 D n η Λ E = IsMvpolyPolyIdealEqZeroPred12 W E := by
  obtain ⟨_, hG, -⟩ := ideal_eq_lem_98 T hE h
  have s := (Span.core_arithmetic_prop_lem_1546 (S := GeneralPosition T E) (s := .univ) fun l _ => .gen (.mvpoly_poly_ideal_eq_zero_lem_10 l le_rfl)).box (.gen .IsCombinatoricsGraphLtPred14)
  rw [convex_measure_eq_lem_3764 hE h.lin_indep_submodule_disjoint_exists_lem] at s
  exact hG.abs_exists_lem_28 s (.gen .top)
theorem sum_le_lem_954 (a : Λ × Fin n → ℝ≥0) : MatrixLinearExpansionNs (matrixDerivDef_4 W n E) (coreArithmeticDef_2094 T a E)
    (convexMeasureDef_818 D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • convexMeasureDef_566 η q.1 else 0) E) := by
  obtain ⟨_, hG, -⟩ := ideal_eq_lem_98 T hE h
  convert hG.abs_eq_lem_1380 (core_arithmetic_eq_lem_3668 T E a) using 1
  rw [convex_measure_eq_lem_5068 fun q _ => (convex_measure_eq_lem_1366 hE (core_arithmetic_le_lem_6158 q.1 (q.2 + 1)) (a q)).symm,
    sum_mem_lem_490 (γ := fun q => a q • IsConvexMeasureLtPred12 η q.1 (q.2 + 1)) hE _
      fun q i => (core_arithmetic_le_lem_6158 _ _ i).smul (a q)]
  congr with i : 1
  simp [Finset.sum_apply, IsConvexMeasureLtPred12, Nat.lt_add_one_iff, smul_ite]
private theorem witt_prop_of_coeff_lem (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) :
    a q • (T q.1).G (q.2 + 1) E ∈ cone_2 T E :=
  ⟨_, .smul _ (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 q.1 q.2.isLt))⟩
theorem combinatorics_graph_eq_lem_6112 (a b : Λ × Fin n → ℝ≥0) :
    coreArithmeticDef_2094 T (a + b) E = coreArithmeticDef_2094 T a E ⊞₂ coreArithmeticDef_2094 T b E := by
  simp only [coreArithmeticDef_2094, Pi.add_apply, ← convex_measure_mem_lem_142]
  exact (core_arithmetic_eq_lem_1108 T hE h).convex_measure_eq_lem_5844 (fun q _ => witt_prop_of_coeff_lem T hE h a q) fun q _ => witt_prop_of_coeff_lem T hE h b q
theorem combinatorics_graph_eq_lem_618 {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    coreArithmeticDef_2094 T a E = a q • (T q.1).G (q.2 + 1) E :=
  (core_arithmetic_eq_lem_1108 T hE h).convex_measure_eq_lem_1656 (Finset.mem_univ q) (witt_prop_of_coeff_lem T hE h a q)
    fun q' _ e => by rw [ha q' e, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
theorem sum_eq_lem_1476 {z : W.M.F} (hz : z ∈ cone_2 T E) (a : Λ × Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 z (coreArithmeticDef_2094 T a E) = ∑ l, ∑ j, a (l, j) * tensorLiouvilleDef_126 z ((T l).G (j + 1) E) := by
  simp only [coreArithmeticDef_2094, (core_arithmetic_eq_lem_1108 T hE h).abs_sum_le_lem_160 hz fun q _ => witt_prop_of_coeff_lem T hE h a q, convex_measure_eq_lem_5064]
  exact Fintype.sum_prod_type _
private theorem core_arithmetic_prop_of_sum_lem_58 (l : Λ) (j' : Fin n) (a : Λ × Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 (coreArithmeticDef_2094 T a E) ((T l).G (j' + 1) E) =
      ∑ j : Fin n, (a (l, j) : ℝ) * ((min (j : ℕ) j' + 1 : ℕ) * absDef_16 η) := by
  rw [convex_measure_eq_lem_500, sum_eq_lem_1476 T hE h (core_arithmetic_prop_of_zmod_lem_86 T E l j'.isLt), Finset.sum_eq_single l
    (fun l' _ e => Finset.sum_eq_zero fun j _ => by simp [convex_measure_eq_lem_6526 T hE h l l' _ j.isLt, Ne.symm e])
    (by simp)]
  simp [convex_measure_eq_lem_6526 T hE h l l j'.isLt (Fin.isLt _), min_add_add_right, min_comm]
theorem sum_eq_lem_2166 (a b : Λ × Fin n → ℝ≥0) : tensorLiouvilleDef_126 (coreArithmeticDef_2094 T a E) (coreArithmeticDef_2094 T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η := by
  simp only [sum_eq_lem_1476 T hE h (core_arithmetic_mem_lem_46 T E a), core_arithmetic_prop_of_sum_lem_58 T hE h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_comm.trans <|
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by push_cast; ring
theorem sum_eq_lem_490 (a : Λ × Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 (coreArithmeticDef_2094 T a E) (IsMvpolyPolyIdealEqZeroPred12 W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * absDef_16 η := by
  simp [convex_measure_eq_lem_500 _ (IsMvpolyPolyIdealEqZeroPred12 W E), sum_eq_lem_1476 T hE h (core_arithmetic_eq_of_zmod_lem T E), ((T _).convex_measure_eq_lem_2468 _ (Fin.isLt _) E hE).1,
    mul_assoc]
omit hE in
theorem core_arithmetic_prop_lem_2608 (a : Λ × Fin n → ℝ≥0) : ConvexMeasureStruct116 (coreArithmeticDef_2094 T a) := by
  refine ⟨fun g E' h_exp_le_hyp_114 => ?_, fun E' h_exp_le_hyp_114 => (core_arithmetic_eq_lem_20042 h_exp_le_hyp_114 h (core_arithmetic_mem_lem_46 T E' a)).1⟩
  simp only [coreArithmeticDef_2094, abs_eq_lem_178, smul_comm g, ((T _).convex_measure_le_lem_3974 _ (Fin.isLt _)).eqv g E' h_exp_le_hyp_114]
omit [W.IsDense] hE h
theorem sum_eq_zero_lem_160 (E : towerBound → ZMod (p ^ n)) : coreArithmeticDef_2094 T 0 E = 0 :=
  convex_measure_eq_zero_lem_840 fun _ _ => CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 _
theorem convex_measure_eq_of_zmod_lem_578 (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : towerBound → ZMod (p ^ n)) :
    coreArithmeticDef_2094 T (t • a) E = t • coreArithmeticDef_2094 T a E :=
  (convex_measure_eq_lem_336 _ _ _).trans (convex_measure_eq_lem_5068 fun q _ => (mul_smul t (a q) _).symm) |>.symm
theorem core_arithmetic_eq_of_zmod_lem_128 (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : MatrixLinearNs1134 E) :
    coreArithmeticDef_2094 T a (fun ω => β * E ω) = coreArithmeticDef_2094 T a E :=
  convex_measure_eq_lem_5068 fun q _ => by rw [(T q.1).convex_measure_eq_of_zmod_lem_152 _ q.2.isLt β E hE]
theorem core_arithmetic_eq_of_zmod_lem_92 (a : Λ × Fin n → ℝ≥0) {E E' : towerBound → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    coreArithmeticDef_2094 T a E = coreArithmeticDef_2094 T a E' :=
  convex_measure_eq_lem_5068 fun q _ => by
    by_cases hq : a q = 0
    · simp [hq]
    · rw [(T q.1).zmod_le_fld _ q.2.isLt E E' (e q.1 q.2 hq)]
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
