module

public import Proofs.ConvexMeasure.CoreArithmeticNs2898DisjointConvexMeasureLt
public import Proofs.CoreArithmetic.MatrixLinearNs370Span

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
open CoreArithmeticNs3666
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

inductive GeneralPosition (T : ∀ l : Λ, CoreArithmeticNs106 D n η l) (E : towerBound → ZMod (p ^ n)) : W.M.F → W.M.F → Prop
  | mvpoly_poly_ideal_eq_zero_lem_10 (l : Λ) {j : ℕ} (hj : j ≤ n) : GeneralPosition T E ((T l).G j E) (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E)
  | IsCombinatoricsGraphLtPred14 : GeneralPosition T E (sumDef_450 D n η Λ E) (sumDef_450 D n η Λ E)
  | top : GeneralPosition T E (IsMvpolyPolyIdealEqZeroPred12 W E) (IsMvpolyPolyIdealEqZeroPred12 W E)
def cone_2 (T : ∀ l : Λ, CoreArithmeticNs106 D n η l) (E : towerBound → ZMod (p ^ n)) : Set W.M.F := {x | ∃ y, Span (GeneralPosition T E) x y}
structure CoreArithmeticNs3062 (p : ℕ) (η : ℝ) (Λ : Finset ℝ) : Prop where
  par : ∀ l ∈ Λ, ConvexMeasureNs1122 p η l
  lin_indep_submodule_disjoint_exists_lem : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l'

variable (T : ∀ l : Λ, CoreArithmeticNs106 D n η l) (E : towerBound → ZMod (p ^ n))
theorem core_arithmetic_prop_of_zmod_lem_86 (l : Λ) {j : ℕ} (hj : j ≤ n) : (T l).G j E ∈ cone_2 T E := ⟨_, .gen (.mvpoly_poly_ideal_eq_zero_lem_10 l hj)⟩
theorem core_arithmetic_eq_of_zmod_lem : IsMvpolyPolyIdealEqZeroPred12 W E ∈ cone_2 T E := ⟨_, .gen .top⟩
theorem core_arithmetic_eq_lem_3668 (a : Λ × Fin n → ℝ≥0) : Span (GeneralPosition T E) (coreArithmeticDef_2094 T a E)
    (core_arithmetic_prop_lem_1546 Finset.univ fun q => a q • convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η q.1 (q.2 + 1)) E) :=
  Span.core_arithmetic_prop_lem_1546 fun q _ => .smul _ (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 q.1 q.2.2))
theorem core_arithmetic_mem_lem_46 (a : Λ × Fin n → ℝ≥0) : coreArithmeticDef_2094 T a E ∈ cone_2 T E := ⟨_, core_arithmetic_eq_lem_3668 T E a⟩

variable [W.IsDense] {E} (hE : MatrixLinearNs1134 E)
include hE
omit T in
theorem zmod_eq_lem_544 : ConvexMeasureConeNs2 E (sumDef_450 D n η Λ E) := (convex_measure_eq_lem_2480 fun _ => convex_measure_eq_lem_736).eqv.polynomial_rings_exists_lem hE
theorem GeneralPosition.polynomial_rings_exists_lem {T : ∀ l : Λ, CoreArithmeticNs106 D n η l} {x y : W.M.F} (h : GeneralPosition T E x y) : ConvexMeasureConeNs2 E x := by
  cases h with
  | mvpoly_poly_ideal_eq_zero_lem_10 l hj => exact ((T l).convex_measure_le_lem_3974 _ hj).eqv.polynomial_rings_exists_lem hE
  | IsCombinatoricsGraphLtPred14 => exact zmod_eq_lem_544 hE
  | top => exact convex_measure_eq_lem_6708 hE.1

theorem convex_measure_le_lem_158 (l : Λ) {j : ℕ} (hj : j ≤ n) {u : W.M.F} (hu : ConvexMeasureConeNs2 E u) : 0 ≤ tensorLiouvilleDef_126 ((T l).G j E) u :=
  convex_measure_le_lem_1746 ((T l).convex_measure_le_lem_3974 j hj) ((T l).convex_measure_prop_lem_922 j j le_rfl hj) hE (hu.convex_measure_eq_lem_7594 hE.1)
theorem core_arithmetic_le_lem_3586 (l : Λ) {j j' : ℕ} (hj : j ≤ j') (hj' : j' ≤ n) :
    j * absDef_16 η ≤ tensorLiouvilleDef_126 ((T l).G j E) ((T l).G j' E) := by
  have hn := hj.trans hj'
  have := convex_measure_le_lem_2224 (ϱ := 1) ((T l).convex_measure_le_lem_3974 j hn) (by simpa using (T l).convex_measure_eq_lem_6666 j hn) hE.1 (f := id) hE
    (((T l).convex_measure_le_lem_3974 j' hj').eqv.polynomial_rings_exists_lem hE) (convex_measure_iff_lem_148.1 (val_iff_lem.1 ((T l).convex_measure_prop_lem_922 j j' hj hj')) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, ((T l).convex_measure_eq_lem_2468 j hn E hE).2] at this

variable {T} (h : CoreArithmeticNs3062 p η Λ)
include h
private theorem core_arithmetic_le_lem_3542 (l : Λ) {j : ℕ} (hj : j ≤ n) {x y : W.M.F} (hx : GeneralPosition T E x y) :
    tensorLiouvilleDef_126 (convexMeasureDef_818 D n (IsConvexMeasureLtPred12 η l j) E) y ≤ tensorLiouvilleDef_126 ((T l).G j E) x := by
  have fix := hx.polynomial_rings_exists_lem hE
  cases hx with
  | IsCombinatoricsGraphLtPred14 => exact (convex_measure_eq_zero_lem_414 hE l.2 hj).trans_le (convex_measure_le_lem_158 T hE l hj fix)
  | top => rw [convex_measure_eq_lem_4918 hE (h.par l l.2) hj, convex_measure_eq_lem_500, ((T l).convex_measure_eq_lem_2468 j hj E hE).1]
  | @mvpoly_poly_ideal_eq_zero_lem_10 l' j' hj' =>
    rcases eq_or_ne l l' with rfl | e
    · rcases le_total j j' with h_step_hyp_38906 | h_step_hyp_38906
      · exact (convex_measure_eq_lem_5868 hE (h.par l l.2) h_step_hyp_38906 hj').trans_le (core_arithmetic_le_lem_3586 T hE l h_step_hyp_38906 hj')
      · rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 ((T l).G j E)]
        exact (convex_measure_eq_lem_5868 hE (h.par l l.2) h_step_hyp_38906 hj).trans_le (core_arithmetic_le_lem_3586 T hE l h_step_hyp_38906 hj)
    · exact (matrix_linear_eq_lem_906 hE h.lin_indep_submodule_disjoint_exists_lem l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j').trans_le (convex_measure_le_lem_158 T hE l hj fix)

private theorem abs_le_lem_1810 {x y x' y' : W.M.F} (hx : GeneralPosition T E x y) (hx' : GeneralPosition T E x' y') : tensorLiouvilleDef_126 y y' ≤ tensorLiouvilleDef_126 x x' := by
  cases hx with
  | mvpoly_poly_ideal_eq_zero_lem_10 l hj => exact core_arithmetic_le_lem_3542 hE h l hj hx'
  | IsCombinatoricsGraphLtPred14 =>
    cases hx' with
    | mvpoly_poly_ideal_eq_zero_lem_10 l hj => rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 (sumDef_450 D n η Λ E)]; exact core_arithmetic_le_lem_3542 hE h l hj .IsCombinatoricsGraphLtPred14
    | IsCombinatoricsGraphLtPred14 => exact le_rfl
    | top => exact le_rfl
  | top =>
    cases hx' with
    | mvpoly_poly_ideal_eq_zero_lem_10 l hj => rw [convex_measure_eq_lem_500, convex_measure_eq_lem_500 (IsMvpolyPolyIdealEqZeroPred12 W E)]; exact core_arithmetic_le_lem_3542 hE h l hj .top
    | IsCombinatoricsGraphLtPred14 => exact le_rfl
    | top => exact le_rfl

variable (T) in
theorem ideal_eq_lem_98 : ∃ h_step_hyp_16826, CoreArithmeticNs3794 (matrixDerivDef_4 W n E) h_step_hyp_16826 (IsAbsZmodExistsPred D E) (GeneralPosition T E) ∧
    ∀ u : W.M.F, ConvexMeasureConeNs18 u → FilteredRingGrading.WittSubspacePointsNs4 (matrixDerivDef_4 W n E) h_step_hyp_16826 u ∧ tensorLiouvilleDef_126 (matrixDerivDef_4 W n E) u = 0 := by
  obtain ⟨E', -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.core_arithmetic_ne_zero_lem_424 ind.symm
  obtain ⟨matrix_linear_eq_lem_3368, IsMvpolyPolyMvpolyLePred2, h_step_hyp_12958, polynomial_rings_prop_lem_2038, -⟩ := convex_measure_prop_of_zmod_lem_252 (D := D) hE hB
  refine ⟨convexMeasureDef_666 W n B E, ⟨matrix_linear_eq_lem_3368, convex_measure_eq_lem_5932 hE, ?_, fun x y hx => ?_, fun x y hx => ?_,
    fun _ _ _ _ => abs_le_lem_1810 hE h⟩, fun u hu => ?_⟩
  · rintro _ ⟨γ, hγ, rfl⟩
    exact polynomial_rings_prop_lem_2038 γ hγ
  · cases hx with
    | mvpoly_poly_ideal_eq_zero_lem_10 l hj => exact ⟨_, core_arithmetic_le_lem_6158 l _, rfl⟩
    | IsCombinatoricsGraphLtPred14 => exact ⟨_, fun _ => convex_measure_eq_lem_736, rfl⟩
    | top => exact ⟨_, fun _ => convex_measure_eq_lem_5646, (convex_measure_eq_of_zmod_lem_620 hE).symm⟩
  · cases hx with
    | mvpoly_poly_ideal_eq_zero_lem_10 l hj => exact (T l).convex_measure_lt_lem_296 _ hj E hE
    | IsCombinatoricsGraphLtPred14 => exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ _
    | top => exact MatrixLinearExpansionNs.core_arithmetic_eq_lem_114 _ _
  · have := convex_measure_eq_zero_lem_154 matrix_linear_eq_lem_3368 ⟨IsMvpolyPolyMvpolyLePred2.1, IsMvpolyPolyMvpolyLePred2.2.convex_measure_eq_lem_4508 hE.1⟩ ⟨h_step_hyp_12958.1, h_step_hyp_12958.2.convex_measure_eq_lem_4508⟩ hu
    exact ⟨this.1, this.2.1⟩

variable (T) in
theorem core_arithmetic_eq_lem_1108 : CoreArithmeticNs488 (cone_2 T E) :=
  let ⟨_, G, _⟩ := ideal_eq_lem_98 T hE h
  G.abs_exists_lem_122

theorem core_arithmetic_eq_lem_20042 {x : W.M.F} (hx : x ∈ cone_2 T E) : ConvexMeasureConeNs14 x ∧ ConvexMeasureConeNs2 E x := by
  obtain ⟨y, hx⟩ := hx
  obtain ⟨_, G, inv⟩ := ideal_eq_lem_98 T hE h
  refine ⟨?_, hx.abs_mem_lem_404 (closed_abs_eq_lem_2 E).1 fun _ _ hS => hS.polynomial_rings_exists_lem hE⟩
  obtain ⟨γ, hγ, rfl⟩ := G.abs_le_lem_318 hx
  simpa using (G.abs_eq_lem_1380 hx).coreArithmeticDef_824 G.matrix_linear_eq_lem_3368 (G.polynomial_rings_prop_lem_2038 _ (G.abs_le_lem_318 hx)) ((convex_measure_eq_lem_2480 hγ).coreArithmeticDef_824 E hE) inv 0

variable (T)
theorem convex_measure_eq_lem_6526 (l l' : Λ) {j j' : ℕ} (hj : j ≤ n) (hj' : j' ≤ n) :
    tensorLiouvilleDef_126 ((T l).G j E) ((T l').G j' E) = if l = l' then (min j j' : ℕ) * absDef_16 η else 0 := by
  obtain ⟨_, G, -⟩ := ideal_eq_lem_98 T hE h
  rw [G.core_arithmetic_eq_lem_8956 (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 l hj)) (.gen (.mvpoly_poly_ideal_eq_zero_lem_10 l' hj'))]
  split_ifs with e
  · subst e
    rcases le_total j j' with h_step_hyp_38906 | h_step_hyp_38906
    · rw [convex_measure_eq_lem_5868 hE (h.par l l.2) h_step_hyp_38906 hj', min_eq_left h_step_hyp_38906]
    · rw [convex_measure_eq_lem_500, convex_measure_eq_lem_5868 hE (h.par l l.2) h_step_hyp_38906 hj, min_eq_right h_step_hyp_38906]
  · exact matrix_linear_eq_lem_906 hE h.lin_indep_submodule_disjoint_exists_lem l.2 l'.2 (Subtype.coe_ne_coe.2 e) hj j'
theorem core_arithmetic_eq_lem_20100 : core_arithmetic_prop_lem_1546 Finset.univ (fun l => (T l).G n E) ⊞₂ sumDef_450 D n η Λ E = IsMvpolyPolyIdealEqZeroPred12 W E := by
  obtain ⟨_, G, -⟩ := ideal_eq_lem_98 T hE h
  refine G.abs_exists_lem_28 ?_ (.gen .top)
  rw [← convex_measure_eq_lem_3764 (D := D) hE h.lin_indep_submodule_disjoint_exists_lem]
  exact .box (Span.core_arithmetic_prop_lem_1546 fun l _ => .gen (.mvpoly_poly_ideal_eq_zero_lem_10 l le_rfl)) (.gen .IsCombinatoricsGraphLtPred14)

theorem sum_le_lem_954 (a : Λ × Fin n → ℝ≥0) : MatrixLinearExpansionNs (matrixDerivDef_4 W n E) (coreArithmeticDef_2094 T a E)
    (convexMeasureDef_818 D n (fun i => ∑ q : Λ × Fin n, if i ≤ (q.2 : ℕ) then a q • convexMeasureDef_566 η q.1 else 0) E) := by
  obtain ⟨_, G, -⟩ := ideal_eq_lem_98 T hE h
  have := G.abs_eq_lem_1380 (core_arithmetic_eq_lem_3668 T E a)
  simp only [← convex_measure_eq_lem_1366 hE (core_arithmetic_le_lem_6158 _ _)] at this
  rw [sum_mem_lem_490 hE _ (γ := fun q : Λ × Fin n => a q • IsConvexMeasureLtPred12 η q.1 (q.2 + 1)) fun q i =>
    (core_arithmetic_le_lem_6158 _ _ i).smul (a q)] at this
  convert this using 3 with i
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun q _ => ?_
  simp only [Pi.smul_apply, IsConvexMeasureLtPred12, Nat.lt_succ_iff, smul_ite, _root_.smul_zero]

private theorem witt_prop_of_coeff_lem (a : Λ × Fin n → ℝ≥0) (q : Λ × Fin n) : a q • (T q.1).G (q.2 + 1) E ∈ cone_2 T E :=
  (core_arithmetic_eq_lem_1108 T hE h).smul _ _ (core_arithmetic_prop_of_zmod_lem_86 T E q.1 q.2.2)
theorem combinatorics_graph_eq_lem_6112 (a b : Λ × Fin n → ℝ≥0) : coreArithmeticDef_2094 T (a + b) E = coreArithmeticDef_2094 T a E ⊞₂ coreArithmeticDef_2094 T b E := by
  rw [coreArithmeticDef_2094, coreArithmeticDef_2094, coreArithmeticDef_2094,
    ← (core_arithmetic_eq_lem_1108 T hE h).convex_measure_eq_lem_5844 (fun q _ => witt_prop_of_coeff_lem T hE h a q) fun q _ => witt_prop_of_coeff_lem T hE h b q]
  exact convex_measure_eq_lem_5068 fun q _ => (convex_measure_mem_lem_142 _ _ _).symm
theorem combinatorics_graph_eq_lem_618 {a : Λ × Fin n → ℝ≥0} (q : Λ × Fin n) (ha : ∀ q' ≠ q, a q' = 0) :
    coreArithmeticDef_2094 T a E = a q • (T q.1).G (q.2 + 1) E :=
  (core_arithmetic_eq_lem_1108 T hE h).convex_measure_eq_lem_1656 (Finset.mem_univ q) (witt_prop_of_coeff_lem T hE h a q) fun q' _ e => by
    rw [ha q' e, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
theorem sum_eq_lem_1476 {z : W.M.F} (hz : z ∈ cone_2 T E) (a : Λ × Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 z (coreArithmeticDef_2094 T a E) = ∑ l, ∑ j, a (l, j) * tensorLiouvilleDef_126 z ((T l).G (j + 1) E) := by
  rw [coreArithmeticDef_2094, (core_arithmetic_eq_lem_1108 T hE h).abs_sum_le_lem_160 hz fun q _ => witt_prop_of_coeff_lem T hE h a q, Fintype.sum_prod_type]
  simp only [convex_measure_eq_lem_5064]
theorem sum_eq_lem_2166 (a b : Λ × Fin n → ℝ≥0) : tensorLiouvilleDef_126 (coreArithmeticDef_2094 T a E) (coreArithmeticDef_2094 T b E) =
    ∑ l, ∑ j, ∑ j', (a (l, j) * b (l, j') : ℝ) * (min (j : ℕ) j' + 1) * absDef_16 η := by
  rw [convex_measure_eq_lem_500, sum_eq_lem_1476 T hE h (core_arithmetic_mem_lem_46 T E b)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [convex_measure_eq_lem_500, sum_eq_lem_1476 T hE h (core_arithmetic_prop_of_zmod_lem_86 T E l j.2), Finset.sum_eq_single l (fun l' _ e => Finset.sum_eq_zero
    fun j' _ => by rw [convex_measure_eq_lem_6526 T hE h l l' j.2 j'.2, ite_eq_right e.symm, mul_zero]) (by simp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [convex_measure_eq_lem_6526 T hE h l l j.2 j'.2, ite_eq_left rfl, Nat.succ_min_succ]
  push_cast
  ring
theorem sum_eq_lem_490 (a : Λ × Fin n → ℝ≥0) :
    tensorLiouvilleDef_126 (coreArithmeticDef_2094 T a E) (IsMvpolyPolyIdealEqZeroPred12 W E) = ∑ l, ∑ j, (a (l, j) : ℝ) * (j + 1) * absDef_16 η := by
  rw [convex_measure_eq_lem_500, sum_eq_lem_1476 T hE h (core_arithmetic_eq_of_zmod_lem T E)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => ?_
  rw [((T l).convex_measure_eq_lem_2468 _ j.2 E hE).1]
  push_cast
  ring

omit hE in
theorem core_arithmetic_prop_lem_2608 (a : Λ × Fin n → ℝ≥0) : ConvexMeasureStruct116 (coreArithmeticDef_2094 T a) where
  eqv g E hE := by
    rw [coreArithmeticDef_2094, abs_eq_lem_178]
    exact convex_measure_eq_lem_5068 fun q _ => by rw [smul_comm, ((T q.1).convex_measure_le_lem_3974 _ q.2.2).eqv g E hE]
  coreArithmeticDef_824 E hE := (core_arithmetic_eq_lem_20042 hE h (core_arithmetic_mem_lem_46 T E a)).1

omit [W.IsDense] hE h
theorem sum_eq_zero_lem_160 (E : towerBound → ZMod (p ^ n)) : coreArithmeticDef_2094 T 0 E = 0 := convex_measure_eq_zero_lem_840 fun _ _ => CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 _
theorem convex_measure_eq_of_zmod_lem_578 (t : ℝ≥0) (a : Λ × Fin n → ℝ≥0) (E : towerBound → ZMod (p ^ n)) : coreArithmeticDef_2094 T (t • a) E = t • coreArithmeticDef_2094 T a E := by
  rw [coreArithmeticDef_2094, coreArithmeticDef_2094, convex_measure_eq_lem_336]
  exact convex_measure_eq_lem_5068 fun q _ => mul_smul _ _ _
theorem core_arithmetic_eq_of_zmod_lem_128 (a : Λ × Fin n → ℝ≥0) (β : (ZMod (p ^ n))ˣ) (hE : MatrixLinearNs1134 E) :
    coreArithmeticDef_2094 T a (fun ω => β * E ω) = coreArithmeticDef_2094 T a E :=
  convex_measure_eq_lem_5068 fun q _ => by rw [(T q.1).convex_measure_eq_of_zmod_lem_152 _ q.2.2 β E hE]
theorem core_arithmetic_eq_of_zmod_lem_92 (a : Λ × Fin n → ℝ≥0) {E E' : towerBound → ZMod (p ^ n)}
    (e : ∀ l (j : Fin n), a (l, j) ≠ 0 → ∀ ω, (p : ZMod (p ^ n)) ^ ((j : ℕ) + 1) ∣ E ω - E' ω) :
    coreArithmeticDef_2094 T a E = coreArithmeticDef_2094 T a E' :=
  convex_measure_eq_lem_5068 fun q _ => by
    rcases eq_or_ne (a q) 0 with h0 | h0
    · rw [h0, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    · rw [(T q.1).zmod_le_fld _ q.2.2 E E' (e q.1 q.2 h0)]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs2898
