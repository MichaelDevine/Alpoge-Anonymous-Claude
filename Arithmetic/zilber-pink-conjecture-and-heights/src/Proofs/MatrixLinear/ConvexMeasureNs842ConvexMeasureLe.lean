module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEqPart55

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs842
open CoreArithmeticNs3666 ConvexMeasureNs262 CoreArithmeticNs170.Sub ConvexMeasureNs826
universe u

variable {K : Type} [Field K] {M M' : ConvexMeasureNs826.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ] {v : Matrix ρ κ ℤ}

theorem convex_measure_le_lem_1220 (w : ρ → K) (Z U : M.Sub Unit) : suppSumDef w (Z ⊓ U) ≤ Z.pow ρ ⊓ suppSumDef w U := by
  have IsConvexMeasureExistsPred82 : suppSumDef w Z ≤ Z.pow ρ := by
    have := CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 (M := M.toCoreArithmeticNs170) (Matrix.of fun i (_ : Unit) => w i) Z
    rwa [CoreArithmeticNs170.Sub.matrix_mem_lem_262] at this
  exact le_inf ((abs_le_lem_1920 w inf_le_left).trans IsConvexMeasureExistsPred82) (abs_le_lem_1920 w inf_le_right)

theorem card_le_lem_614 (z : M.F) : (convexMeasureDef_772 ρ z).integrable_integral_eq_of_tendsto_lem = Fintype.card ρ * z.integrable_integral_eq_of_tendsto_lem := by
  rw [FilteredRingGrading.integral_le_lem_112, FilteredRingGrading.integral_le_lem_112, ← integral_const_mul]
  congr 1 with a
  simp only [convex_measure_eq_lem_3978, convex_measure_eq_lem_1920, card_eq_lem_550, ConvexMeasureNs826.card_lt_lem_30, Fintype.card_unit, Nat.cast_one]
  split_ifs <;> ring

theorem convex_measure_le_lem_1642 [DecidableEq ρ] (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (z : M.F) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (convexMeasureDef_744 core_arithmetic_eq_lem_15176 (fun i => z ⊞₂ y i) β).step b ≤ (convexMeasureDef_772 ρ z ⊞₂ convexMeasureDef_744 core_arithmetic_eq_lem_15176 y β).step b := by
  rw [convex_measure_eq_lem_560]
  refine matrix_linear_le_of_matrix_lem_6 fun i => ?_
  rw [FilteredRingGrading.convex_measure_prop_lem_1492, FilteredRingGrading.convex_measure_prop_lem_1492]
  refine le_iInf₂ fun b' hb' => ?_
  have hc : b' - β i ∈ Set.Iio (b - β i) := sub_lt_sub_right hb' _
  refine (abs_le_lem_1920 _ (iInf₂_le _ hc)).trans ?_
  show CoreArithmeticNs170.Sub.map _ (⨆ a, _) ≤ _
  rw [ConvexMeasureNs826.matrix_linear_eq_of_matrix_lem_12]
  refine iSup_le fun a => le_iSup_of_le a ((convex_measure_le_lem_1220 _ _ _).trans (inf_le_inf le_rfl ?_))
  rw [convex_measure_eq_lem_560]
  convert matrix_linear_le_of_matrix_lem_66 v (fun k => (y k).step (b' - a - β k)) i using 3
  ring

private theorem matrix_linear_le_lem_1088 {ι : Type} [Fintype ι] (C : M.ConvexMeasureClassesNs) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) (T : M.Sub ι) :
    C.convexMeasureDef_832 ι (S ⊔ T) ≤ C.convexMeasureDef_832 ι S ⊔ C.convexMeasureDef_832 ι T := by
  have abs_exists_lem_108 : ∀ j : Fin C.n, (S ⊔ T) ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι ≤
      (S ⊓ (C.c j.castSucc).pow ι ⊔ (C.c j.succ).pow ι) ⊔ (T ⊓ (C.c j.castSucc).pow ι ⊔ (C.c
          j.succ).pow ι) := by
    intro j
    refine sup_le ?_ (le_sup_right.trans le_sup_left)
    rcases h j.castSucc with hj | hj
    · exact le_sup_of_le_left (le_sup_of_le_left (inf_le_right.trans (le_inf hj le_rfl)))
    · rw [sup_inf_assoc_of_le T hj]
      exact sup_le_sup (le_sup_of_le_left (le_inf le_rfl hj)) le_sup_left
  refine CoreArithmeticNs3872.inj_iff_lem.1 ?_
  refine le_of_le_of_eq ?_ (CoreArithmeticNs3872.convex_measure_eq_lem_76 _ _).symm
  refine CoreArithmeticNs170.Sub.convex_measure_iff_lem.2 fun x hx => ?_
  have := fun j => Submodule.mem_sup.1 (CoreArithmeticNs170.Sub.convex_measure_iff_lem.1 (abs_exists_lem_108 j) ((C.convex_measure_iff_lem_180 _ x).1 hx j))
  choose a ha b hb hab using this
  refine Submodule.mem_sup.2 ⟨fun p => a p.2.2 p.1, (C.convex_measure_iff_lem_180 S _).2 ha,
    fun p => b p.2.2 p.1, (C.convex_measure_iff_lem_180 T _).2 hb, funext fun p => ?_⟩
  obtain ⟨i, u, j⟩ := p
  cases u
  exact congrFun (hab j) i

omit [Fintype κ] in
theorem convex_measure_le_lem_3424 (d : ConvexMeasureNs2184 M M') (U : κ → M.Sub Unit) :
    matrixDef_148 v (fun i => d.matrixLinearDef_1292 Unit (U i)) ≤ d.matrixLinearDef_1292 ρ (matrixDef_148 v U) :=
  matrix_linear_le_of_matrix_lem_6 fun i => (d.map_le _ (U i)).trans ((d.matrixLinearDef_1292 ρ).mono (matrix_linear_le_of_matrix_lem_66 v U i))

omit [Fintype κ] in
theorem convex_measure_le_lem_2622 (d : ConvexMeasureNs2184 M M') (U : κ → M.Sub Unit) :
    matrixLinearDef_900 (matrixDef_148 v fun i => d.matrixLinearDef_1292 Unit (U i)) ≤ matrixLinearDef_900 (matrixDef_148 v U) :=
  (core_arithmetic_le_lem_1328 (convex_measure_le_lem_3424 d U)).trans_eq (d.matrix_linear_eq_lem_8036 ρ _)

theorem convex_measure_le_of_matrix_lem {ι : Type} [Fintype ι] (C : M.ConvexMeasureClassesNs) {t : Matrix ρ ι K}
    (combinatorics_graph_eq_lem_462 : ∀ N : ConvexMeasureNs826.{u} K, (⊤ : N.Sub ι).map t = ⊤) {S : M.Sub ι}
    (h : ∀ j, (C.c j).pow ι ≤ S ∨ S ≤ (C.c j).pow ι) : C.convexMeasureDef_832 ρ (S.map t) ≤ (C.convexMeasureDef_832 ι S).map t := by
  have h_step_hyp_21814 : ∀ {μ : Type} [Fintype μ] (A : M.Sub μ), matrixLinearDef_900 (C.convexMeasureDef_832 μ
      A) = matrixLinearDef_900 A := fun A => C.core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 _ A
  have prime_spectrum_fin_place_log_height_ne_zero_lem : ∀ {N : ConvexMeasureNs826.{u} K} {A B : N.Sub ρ}, A ≤ B → matrixLinearDef_900 B ≤ matrixLinearDef_900 A → A = B :=
    fun l e => eq_of_le_of_not_lt l fun hlt => (tendsto_mono_exists_lem_2 hlt).not_ge e
  have ker : ∀ N : ConvexMeasureNs826.{u} K,
      matrixLinearDef_900 ((⊥ : N.Sub ρ).tensorLiouvilleDef_10 t) = Fintype.card ι * N.mass_2 - Fintype.card ρ * N.mass_2 := by
    intro N
    have := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t (⊤ : N.Sub ι)
    rw [combinatorics_graph_eq_lem_462 N, top_inf_eq, card_eq_lem_38, card_eq_lem_38] at this
    linarith
  have hbot : C.convexMeasureDef_832 ρ ⊥ = ⊥ := (prime_spectrum_fin_place_log_height_ne_zero_lem bot_le (by rw [h_step_hyp_21814, convex_measure_eq_zero_lem_754, convex_measure_eq_zero_lem_754])).symm
  have h_sum_hyp_258 : C.matrixLinearDef_1292.mass_2 = M.mass_2 := by rw [ConvexMeasureNs826.mass_2, ← C.core_arithmetic_le_of_poly_lem_2.convex_measure_eq_lem_4392 Unit]; exact h_step_hyp_21814 _
  have hY := CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem t S
  have h_eq_hyp_1424 : ((S.map t).tensorLiouvilleDef_10 t).map t = S.map t := by rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, combinatorics_graph_eq_lem_462 M, top_inf_eq]
  have h_lt_hyp_236 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t ((S.map t).tensorLiouvilleDef_10 t)
  rw [h_eq_hyp_1424, inf_eq_right.2 (le_sup_right.trans hY.ge)] at h_lt_hyp_236
  have h_step_hyp_6388 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 t (C.convexMeasureDef_832 ι ((S.map t).tensorLiouvilleDef_10 t))
  have hi : matrixLinearDef_900 (C.convexMeasureDef_832 ι ((S.map t).tensorLiouvilleDef_10 t) ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 t ⊥) ≤ matrixLinearDef_900 ((⊥ : C.matrixLinearDef_1292.Sub ρ).tensorLiouvilleDef_10 t) :=
    core_arithmetic_le_lem_1328 inf_le_right
  rw [ker, h_sum_hyp_258, ← ker M] at hi
  have hle : (C.convexMeasureDef_832 ι ((S.map t).tensorLiouvilleDef_10 t)).map t ≤ C.convexMeasureDef_832 ρ (S.map t) :=
    (C.convex_measure_le_of_matrix_lem_18 t _).trans_eq (by rw [h_eq_hyp_1424])
  rw [← prime_spectrum_fin_place_log_height_ne_zero_lem hle (by rw [h_step_hyp_21814] at h_step_hyp_6388 ⊢; linarith), hY]
  have hK : C.convexMeasureDef_832 ι ((⊥ : M.Sub ρ).tensorLiouvilleDef_10 t) ≤ (⊥ : C.matrixLinearDef_1292.Sub ρ).tensorLiouvilleDef_10 t := by
    simpa [hbot] using C.convex_measure_le_of_matrix_lem_4 t (⊥ : M.Sub ρ)
  refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 t (matrix_linear_le_lem_1088 C h _)).trans ?_
  rw [CoreArithmeticNs170.Sub.core_arithmetic_prop_of_matrix_lem_2]
  exact sup_le le_rfl ((CoreArithmeticNs170.Sub.matrix_le_lem_6 t hK).trans ((CoreArithmeticNs170.Sub.matrix_le_lem_4 t ⊥).trans bot_le))

theorem convex_measure_eq_lem_4184 [DecidableEq ρ] (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (C : M.ConvexMeasureClassesNs) {U : κ → M.Sub Unit}
    (h : ∀ j, (∀ i, C.c j ≤ U i) ∨ ∀ i, U i ≤ C.c j) :
    matrixLinearDef_900 (matrixDef_148 v fun i => C.convexMeasureDef_832 Unit (U i)) = matrixLinearDef_900 (matrixDef_148 v U) := by
  refine le_antisymm (convex_measure_le_lem_2622 C.core_arithmetic_le_of_poly_lem_2 U) ?_
  have h_mem_hyp_2074 : ∀ {N : ConvexMeasureNs826.{u} K} (W : κ → N.Sub Unit),
      matrixDef_148 v W = (CoreArithmeticNs170.Sub.coreArithmeticDef_34 W).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 : K)) :=
    fun W => matrix_eq_lem_654 (Matrix.of fun k i => (v k i : K)) W
  have combinatorics_graph_eq_lem_462 : ∀ N : ConvexMeasureNs826.{u} K,
      (⊤ : N.Sub (Unit × κ)).map (Matrix.of fun k (p : Unit × κ) => (v k p.2 :
          K)) = ⊤ := fun N => by
    convert matrix_eq_lem_1822 (M := N) core_arithmetic_eq_lem_15176 using 1
    rw [h_mem_hyp_2074]
    exact congrArg _ CoreArithmeticNs170.Sub.matrix_linear_eq_lem_288.symm
  have hcomp : ∀ j, (C.c j).pow (Unit × κ) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 U ∨ CoreArithmeticNs170.Sub.coreArithmeticDef_34 U ≤ (C.c j).pow (Unit ×
      κ) := fun j =>
    (h j).imp (fun hj x hx => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun i => hj i (CoreArithmeticNs170.Sub.submodule_iff_lem_6.1 hx ((), i)))
      (fun hj x hx => CoreArithmeticNs170.Sub.submodule_iff_lem_6.2 fun p => hj p.2 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hx p.2))
  have hpi : C.convexMeasureDef_832 (Unit × κ) (CoreArithmeticNs170.Sub.coreArithmeticDef_34 U) ≤ CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun i => C.convexMeasureDef_832 Unit (U i) := by
    rw [CoreArithmeticNs170.Sub.submodule_eq_lem_2 (fun i => C.convexMeasureDef_832 Unit (U i))]
    refine Finset.le_inf fun i _ => ((C.convexMeasureDef_832 _).mono ?_).trans (C.convex_measure_le_of_matrix_lem_4 _ _)
    exact (CoreArithmeticNs170.Sub.submodule_eq_lem_2 U).le.trans (Finset.inf_le (Finset.mem_univ i))
  rw [h_mem_hyp_2074, h_mem_hyp_2074]
  exact (C.core_arithmetic_le_of_poly_lem_2.matrix_linear_eq_lem_8036 ρ _).symm.le.trans
    ((core_arithmetic_le_lem_1328 (convex_measure_le_of_matrix_lem C combinatorics_graph_eq_lem_462 hcomp)).trans (core_arithmetic_le_lem_1328 (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hpi)))

theorem card_le_lem_414 [DecidableEq ρ] (core_arithmetic_eq_lem_15176 : IsMatrixMatrixExistsPred18 v) (C : M.ConvexMeasureClassesNs) {U : κ → M.Sub Unit}
    {A B : M.Sub Unit} (hB : ∀ i, B ≤ U i) (hA : ∀ i, U i ≤ A) (h : ∀ j, C.c j ≤ B ∨ B ≤ C.c j) :
    matrixLinearDef_900 (matrixDef_148 v U) - matrixLinearDef_900 (matrixDef_148 v fun i => C.convexMeasureDef_832 Unit (U i)) ≤ Fintype.card κ * (matrixLinearDef_900 A - matrixLinearDef_900 B) := by
  have hconst := convex_measure_eq_lem_4184 (v := v) core_arithmetic_eq_lem_15176 C (U := fun _ : κ => B)
    fun j => (h j).imp (fun l _ => l) (fun l _ => l)
  have hsum := Finset.sum_le_card_nsmul Finset.univ (fun i => matrixLinearDef_900 (U i) - matrixLinearDef_900 B) _
    fun i _ => sub_le_sub_right (core_arithmetic_le_lem_1328 (hA i)) _
  rw [Finset.card_univ, nsmul_eq_mul] at hsum
  linarith [sum_le_of_matrix_lem_12 v U (fun _ => B) hB,
    core_arithmetic_le_lem_1328 (matrix_mono_eq_lem_2 v fun i => (C.convexMeasureDef_832 Unit).mono (hB i))]

end PlacedTensorLiouville.ConvexMeasureNs842
