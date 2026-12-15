module

public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmetic2094
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart26
import Proofs.ConvexMeasure.MatrixLinearNs370SumMem1968

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 CoreArithmeticNs2898
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {D : ConvexMeasureNs90 W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

variable [W.IsDense] (h : ∀ l ∈ Λ, ConvexMeasureNs1122 p η l) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → polynomial_rings_prop_lem_12 η l ≤ lo η l')
  (T : ∀ l : Λ, CoreArithmeticNs106 D n η l)
include h hd

omit h hd in
private def IsAbsExistsPred204 [NeZero p] (h : CoreArithmeticNs3062 p η Λ) (hp : 3 ≤ p) : ConvexMeasureNs280 W n η Λ where
  comb := polynomial_rings_mem_lem_2 T
  combinatorics_graph_eq_lem_6112 _ a b hE := convex_measure_eq_lem_3290 T h hE a b
  convex_measure_eq_of_zmod_lem_578 E t a _ := by
    rw [polynomial_rings_mem_lem_2, polynomial_rings_mem_lem_2, convex_measure_eq_lem_336]
    exact convex_measure_eq_lem_5068 fun α _ => convex_measure_eq_of_zmod_lem_578 T t _ _
  gram _ a b hE := sum_eq_lem_1290 T h hE a b
  sub _ i _ hE ha := convex_measure_eq_lem_3974 T h hE i ha
  zmod_eq_lem_226 E a g hE := by
    rw [polynomial_rings_mem_lem_2, abs_eq_lem_178]
    exact convex_measure_eq_lem_5068 fun α _ => (core_arithmetic_prop_lem_2608 T h _).eqv g _ ((convex_measure_iff_lem_316.1 hE).1 α)
  matrix_linear_prop_of_submodule_lem_4 _ _ _ _ _ e := convex_measure_eq_lem_5068 fun α _ => core_arithmetic_eq_of_zmod_lem_92 T _ (e α)
  wittSubspaceDef_454 _ a _ _ β χ i e hE ha := zmod_eq_lem_790 T h hE a β χ i e ha
  zmod_fld_2 E Z κ a ϱ hE ind ha := by
    rw [convex_measure_eq_of_zmod_lem_162, convex_measure_eq_of_zmod_lem_162]
    exact convex_measure_eq_lem_4232 (core_arithmetic_prop_lem_2608 T h _).eqv (combinatorics_graph_eq_of_sum_lem_34 T h _ ha) hE ind κ
  mass E a hE := by rw [convex_measure_eq_of_zmod_lem_162, sum_eq_lem_490 T hE h]
  zmod_fld_4 E Z a hE ind := by
    have x := core_arithmetic_eq_lem_20042 hE h (core_arithmetic_mem_lem_46 T E fun q => a ((), q))
    have prod := convex_measure_eq_lem_7626 ind x.1 (convex_measure_eq_lem_3042 hE.1) (core_arithmetic_eq_lem_20042 hE h ((core_arithmetic_eq_lem_1108 T hE h).box _ (core_arithmetic_mem_lem_46 T E _) _
      (core_arithmetic_eq_of_zmod_lem T E))).1 x.2 (convex_measure_eq_lem_6708 hE.1) (closed_abs_eq_lem_2 Z).1.zero (convex_measure_eq_lem_6708 ind.2.1)
    rw [convex_measure_eq_of_zmod_lem_162, (convex_measure_eq_zero_lem_1022 ind).1, ← sum_eq_lem_490 T hE h fun q => a ((), q)]
    simpa using prod.2.1
  matrix_linear_mem_lem_128 _ _ _ _ := ConvexMeasureNs210.IsDense.dense (W := W) Unit ▸ Set.mem_univ _
  prod _ _ a b _ _ hE ind hy hy' := convex_measure_eq_lem_4318 T h hE ind a b hy.2 hy'.2
  pos E Z a y hE IsConvexMeasureExistsPred82 hy := by
    rw [convex_measure_eq_of_zmod_lem_162]
    exact convex_measure_le_lem_1746 (core_arithmetic_prop_lem_2608 T h _) (combinatorics_graph_eq_lem_2834 T h _) hE (hy.2.convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82)
  moment _ a k hE := convex_measure_eq_lem_4126 T h hE hp a k
  coprime_prod_exists_lem E E' a ϱ hE h_exp_le_hyp_114 ha := by
    rw [convex_measure_eq_of_zmod_lem_162, convex_measure_eq_of_zmod_lem_162]
    simpa using TensorLiouvilleNs16 (core_arithmetic_prop_lem_2608 T h _).eqv (val_iff_lem.1 (combinatorics_graph_eq_of_sum_lem_34 T h _ ha)) hE h_exp_le_hyp_114
  mean _ a hE := (convex_measure_eq_lem_5024 T h hE a).1.integrable_integral_eq_of_tendsto_lem
  unit _ _ β hE := convex_measure_eq_lem_5068 fun α _ => core_arithmetic_eq_of_zmod_lem_128 T _ (β α) ((convex_measure_iff_lem_316.1 hE).1 α)

omit h hd in
private theorem zmod_eq_lem_268 [NeZero p] (h : CoreArithmeticNs3062 p η Λ) (hp : 3 ≤ p) (l : Λ) (j : Fin n) {E₁ E₂ : towerBound → ZMod (p ^ n)}
    (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (s : OnePoint (ZMod p)) :
    (IsAbsExistsPred204 T h hp).MatrixLinearNs1182 l j E₁ E₂ s = convexMeasureDef_462 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s := by
  classical
  have line := (matrix_linear_prop_of_zmod_lem_22 hE s).1
  obtain ⟨h₁, h₂, -⟩ := convex_measure_iff_lem_102.1 line
  have two : MatrixLinearNs1134 fun ω α => ![absZmodDef_14 E₁ E₂ s, absZmodDef_26 E₁ E₂ s] α ω := by
    convert line.comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv _).symm) using 3 with ω α
    fin_cases α <;> rfl
  have e : (IsAbsExistsPred204 T h hp).MatrixLinearNs1182 l j E₁ E₂ s = polynomial_rings_mem_lem_2 T ![absZmodDef_14 E₁ E₂ s, absZmodDef_26 E₁ E₂ s]
      fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0 := by cases s <;> rfl
  rw [e, convex_measure_eq_lem_1854 T h two zero_ne_one, show (Finset.univ.erase (0 : Fin 2)).erase 1 = ∅ by decide, convex_measure_eq_zero_lem_830,
    convex_measure_eq_lem_2852, convexMeasureDef_462, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
  congr 1
  · rw [combinatorics_graph_eq_lem_618 T h₁ h (l, j) fun q hq => ite_eq_right fun e => hq (Prod.ext e.1 (Fin.ext e.2))]
    simp
  · obtain ⟨_ | m, hm⟩ := j
    · rw [(T l).convex_measure_eq_zero_lem_32, ← sum_eq_zero_lem_160 T]
      simp only [Fin.val_one, Nat.succ_ne_zero, and_false, ite_false]
      rfl
    · rw [combinatorics_graph_eq_lem_618 T h₂ h (l, ⟨m, by omega⟩) fun q hq => ite_eq_right fun e =>
        hq (Prod.ext e.1 (Fin.ext (Nat.succ_injective e.2)))]
      simp

omit h hd in
private theorem convex_measure_eq_lem_4900 [NeZero p] (h : CoreArithmeticNs3062 p η Λ) (hp : 3 ≤ p) : (IsAbsExistsPred204 T h hp).IsCardZmodLePred := by
  intro l j E₁ E₂ N s hE hN
  have par := h.par l l.2
  have matrix_linear_eq_of_inj_lem_20 : 0 ≤ lo η l := mul_nonneg (by linarith [par.sqrtNormIntegralDef]) (by linarith [par.val_fld_1200])
  have card : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
  have h_eq_hyp_5176 := (T l).convex_measure_prop_of_exp_card_lem_6 j j.2 1 le_rfl N E₁ E₂ s hE (by
    rw [NNReal.coe_one]; linarith [par.core_arithmetic_le_lem_3084.2.2, par.val_fld_1200])
  have one : coreArithmeticDef_1216 ((T l).G j) ((T l).G (j + 1)) 1 = (T l).G (j + 1) := funext fun E => by simp [coreArithmeticDef_1216]
  obtain ⟨h₁, h₂, ind⟩ := convex_measure_iff_lem_102.1 (matrix_linear_prop_of_zmod_lem_22 hE s).1
  have top := (T l).convex_measure_le_lem_3974 (j + 1) j.2
  have low := (T l).convex_measure_le_lem_3974 j j.2.le
  have norm : norm_integral_eq_of_measurable_lem (convexMeasureDef_462 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ s) ^ 2 = (2 * j + 1) * absDef_16 η := by
    rw [convexMeasureDef_462, convex_measure_le_lem_3988, convex_measure_eq_zero_lem_192 ind (top.coreArithmeticDef_824 _ h₁) (top.eqv.polynomial_rings_exists_lem h₁) (low.eqv.polynomial_rings_exists_lem h₂),
      ((T l).convex_measure_eq_lem_2468 _ j.2 _ h₁).2, ((T l).convex_measure_eq_lem_2468 _ j.2.le _ h₂).2]
    push_cast
    ring
  simp only [one, convex_measure_eq_lem_6884, mul_pow, norm, Real.coe_toNNReal _ matrix_linear_eq_of_inj_lem_20, NNReal.coe_one, mul_one, smul_smul] at h_eq_hyp_5176
  simp only [zmod_eq_lem_268 T h hp l j hE]
  exact ⟨h_eq_hyp_5176.1.trans (by ring), h_eq_hyp_5176.2.1⟩

set_option linter.unusedVariables false in
open Classical in
theorem convex_measure_eq_lem_2860 [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) : ∃ 𝒥 : ConvexMeasureNs280 W n η Λ, 𝒥.IsCardZmodLePred ∧
    ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  refine ⟨IsAbsExistsPred204 T ⟨h, hd⟩ (by omega), convex_measure_eq_lem_4900 T _ _, fun l j E hE => ?_⟩
  simp only [IsAbsExistsPred204]
  rw [convex_measure_eq_of_zmod_lem_162, combinatorics_graph_eq_lem_618 T hE ⟨h, hd⟩ (l, j) fun q hq => ite_eq_right hq, ite_eq_left rfl, one_smul]

end PlacedTensorLiouville.MatrixLinearNs370
