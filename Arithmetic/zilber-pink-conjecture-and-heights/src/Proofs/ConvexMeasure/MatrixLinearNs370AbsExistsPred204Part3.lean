module

public import Proofs.CoreArithmetic.MatrixLinearNs370CoreArithmetic2094Part2

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart51

import Proofs.ConvexMeasure.MatrixLinearNs370SumMem1968Part2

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
    have prod := convex_measure_eq_lem_7626 ind x.1 (convex_measure_eq_lem_3042 hE.1)
      (core_arithmetic_eq_lem_20042 hE h ((core_arithmetic_eq_lem_1108 T hE h).box _ (core_arithmetic_mem_lem_46 T E _) _ (core_arithmetic_eq_of_zmod_lem T E))).1 x.2
      (convex_measure_eq_lem_6708 hE.1) (closed_abs_eq_lem_2 Z).1.zero (convex_measure_eq_lem_6708 ind.2.1)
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

omit [W.IsDense] h hd in
private theorem zmod_exists_lem_20 {n : ℕ} (x y : ConvexMeasureNs1340 W n) : coreArithmeticDef_1216 x y 1 = y := by
  funext E; simp [coreArithmeticDef_1216]

open Classical in
theorem convex_measure_eq_lem_2860 [NeZero p] (hp : 7 ≤ p) (hη : 0 < η ∧ η < 1 / 4) :
    ∃ 𝒥 : ConvexMeasureNs280 W n η Λ, 𝒥.IsCardZmodLePred ∧
    ∀ (l : Λ) (j : Fin n) E, MatrixLinearNs1134 E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = (T l).G (j + 1) E := by
  have hw : CoreArithmeticNs3062 p η Λ := ⟨h, hd⟩
  have hp3 : 3 ≤ p := by omega
  refine ⟨IsAbsExistsPred204 T hw hp3, fun l j E₁ E₂ N s hE hN => ?_, fun l j E hE => ?_⟩
  · have matrix_linear_eq_lem_12938 : (3 : ℝ) ≤ N.card := by exact_mod_cast hN
    obtain ⟨h1, h2, -⟩ := (T l).convex_measure_prop_of_exp_card_lem_6    j j.2 1 le_rfl N E₁ E₂ s hE (by
      have := (ConvexMeasureNs1122.core_arithmetic_le_lem_3084 (h l l.2)).2.2
      push_cast; linarith [hη.2])
    have key : ∀ v,
        (IsAbsExistsPred204 T hw hp3).MatrixLinearNs1182 l j E₁ E₂ v = convexMeasureDef_462 ((T l).G (j + 1)) ((T l).G j) E₁ E₂ v := by
      intro v
      obtain ⟨u, -⟩ := matrix_linear_prop_of_zmod_lem_22 (p := p) hE v
      have ind : ∀ E, MatrixLinearNs1134 E → ∀ k ≤ n,
          coreArithmeticDef_2094 T (fun q => if q.1 = l ∧ (q.2 : ℕ) + 1 = k then 1 else 0) E = (T l).G k E := by
        rintro E h_exp_le_hyp_114 (_ | k) hk
        · simpa [coreArithmeticDef_2094, (T l).convex_measure_eq_zero_lem_32] using
            convex_measure_eq_zero_lem_840 (s := Finset.univ) (u := fun _ : Λ × Fin n => (0 : W.M.F)) fun _ _ => rfl
        · rw [combinatorics_graph_eq_lem_618 T h_exp_le_hyp_114 hw (l, ⟨k, by omega⟩) fun q e => if_neg fun h' =>
            e (Prod.ext h'.1 (Fin.ext (by simpa using h'.2)))]
          simp
      have core_arithmetic_eq_lem_15176 : MatrixLinearNs1134 fun ω α => ![absZmodDef_14 E₁ E₂ v, absZmodDef_26 E₁ E₂ v] α ω := by
        convert u.comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv (ZMod (p ^ n))).symm) using 2 with ω
        ext α; fin_cases α <;> rfl
      suffices key : polynomial_rings_mem_lem_2 T ![absZmodDef_14 E₁ E₂ v, absZmodDef_26 E₁ E₂ v]
          (fun q => if q.2.1 = l ∧ (q.2.2 : ℕ) + q.1 = j then 1 else 0) = convexMeasureDef_462 _ _ E₁ E₂ v by
        cases v <;> exact key
      rw [convex_measure_eq_lem_1854 T hw core_arithmetic_eq_lem_15176 (show (0 : Fin 2) ≠ 1 by decide)]
      have e2 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
      simp only [convexMeasureDef_462, Matrix.cons_val_zero, Matrix.cons_val_one, e2, convex_measure_eq_zero_lem_830, convex_measure_eq_lem_2852,
        ← ind _ (convex_measure_iff_lem_102.1 u).1 (j + 1) j.2, ← ind _ (convex_measure_iff_lem_102.1 u).2.1 j j.2.le]
      congr 2; funext q; simp
    simp only [key]
    obtain ⟨u, -⟩ := matrix_linear_prop_of_zmod_lem_22 (p := p) hE s
    obtain ⟨hL, hL', h_finrank_le_hyp_46⟩ := convex_measure_iff_lem_102.1 u
    rw [zmod_exists_lem_20] at h1 h2
    have matrix_linear_eq_of_inj_lem_20 : 0 ≤ lo η l := by unfold lo; nlinarith [(h l l.2).sqrtNormIntegralDef, (h l l.2).val_fld_1200]
    simp only [zmodDef_6] at h1 h2
    refine ⟨?_, by rw [mul_smul]; exact h2⟩
    rw [h1, convex_measure_eq_lem_6884, mul_pow, convexMeasureDef_462, convex_measure_le_lem_3988, convex_measure_eq_zero_lem_192 h_finrank_le_hyp_46
      (((T l).convex_measure_le_lem_3974 _ j.2).coreArithmeticDef_824 _ hL) (((T l).convex_measure_le_lem_3974 _ j.2).eqv.polynomial_rings_exists_lem hL)
      (((T l).convex_measure_le_lem_3974 _ j.2.le).eqv.polynomial_rings_exists_lem hL'), ((T l).convex_measure_eq_lem_2468 _ j.2 _ hL).2,
      ((T l).convex_measure_eq_lem_2468 _ j.2.le _ hL').2]
    simp [Real.coe_toNNReal _ matrix_linear_eq_of_inj_lem_20]; ring
  · rw [show (IsAbsExistsPred204 T hw hp3).comb = polynomial_rings_mem_lem_2 T from rfl, convex_measure_eq_of_zmod_lem_162]
    exact (combinatorics_graph_eq_lem_618 T hE hw (l, j) fun q e => if_neg fun h' => e h').trans (by simp)

end PlacedTensorLiouville.MatrixLinearNs370
