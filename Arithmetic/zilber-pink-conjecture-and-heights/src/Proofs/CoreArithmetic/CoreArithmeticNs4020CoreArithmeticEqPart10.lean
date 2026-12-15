import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.ConvexMeasure.ConvexMeasureNs1282SurjZmodLePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 CoreArithmeticNs3666 ConvexMeasureNs506

namespace CoreArithmeticNs2464

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} {j : ℕ} {l θ R : ℝ≥0} {t π : ℝ}
  {x q y y₄ : ConvexMeasureNs1340 W (j + 1)} {x' y' : ConvexMeasureNs1340 W j}

omit [NeZero p] in
theorem core_arithmetic_eq_of_zmod_lem_108 (θ : ℝ≥0) (y : ConvexMeasureNs1340 W (j + 1)) (y' : ConvexMeasureNs1340 W j) (E₁ E₂ : towerBound → ZMod (p ^ (j + 1))) :
    zmodDef_208 θ y y' (mvpolyPolyDef_42 E₁ E₂ 6) E₂ = IsConvexMeasureLePred26 θ fun v => y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ y'.up (j + 1) E₂ := by
  unfold zmodDef_208
  congr 1
  funext v
  congr 2
  funext ω
  simp only [mvpolyPolyDef_42]
  push_cast
  ring

theorem tensor_liouville_eq_lem_288 {z : ConvexMeasureNs1340 W j} (hz : Eqv z) : Eqv (z.up (j + 1)) := hz.comp (inj_zmod_eq_lem_18 (Nat.le_succ j))

theorem core_arithmetic_prop_of_zmod_lem_66 (hy : Eqv y) (hy' : Eqv y') {E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : ℤ) :
    ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E₁ E₂) (y (mvpolyPolyDef_42 E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) :=
  convex_measure_eq_lem_178 ((hy.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE v)).1).mono (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) v))
    (((tensor_liouville_eq_lem_288 hy').polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 hE).2.1).mono (inj_eq_lem_156 _ _))

variable [W.IsDense]

theorem core_arithmetic_eq_of_zmod_lem_208 (hd : CoreArithmeticStruct476 l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    {A₁ A₂ E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂)) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) (mvpoly_poly_eq_lem_28 E₁ E₂)) (v : ℤ) :
    (l • x (mvpolyPolyDef_42 A₁ A₂ v) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (mvpolyPolyDef_42 E₁ E₂ v) ⊞₂ y'.up (j + 1) E₂) =
      (l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (mvpolyPolyDef_42 A₁ A₂ v) ⊞₂ y (mvpolyPolyDef_42 E₁ E₂ v)) := by
  obtain ⟨h_step_hyp_62058, h_eq_hyp_8626, iL⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA v)
  have hx' := ConvexMeasureNs1282.convex_measure_le_lem_4338 (Nat.le_succ j) hd.convex_measure_eq_lem_1910.2.1
  refine convex_measure_eq_lem_6716 iL (zmod_eq_lem_196 hi v) ((hd.convex_measure_eq_lem_1910.1.coreArithmeticDef_824 _ h_step_hyp_62058).smul _) (convex_measure_eq_lem_7566 (hd.convex_measure_eq_lem_1910.1.eqv.polynomial_rings_exists_lem h_step_hyp_62058) _)
    ((hx'.coreArithmeticDef_824 _ h_eq_hyp_8626).smul _) (convex_measure_eq_lem_7566 (hx'.eqv.polynomial_rings_exists_lem h_eq_hyp_8626) _)
    ((hy.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE v)).1).mono (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) v))
    (((tensor_liouville_eq_lem_288 hy').polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 hE).2.1).mono (inj_eq_lem_156 _ _))

theorem matrix_linear_le_of_zmod_lem (hp : 7 ≤ p) (hd : CoreArithmeticStruct476 l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (ht : 0 ≤ t)
    (hπ : ∀ E E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₂) → norm_integral_eq_of_measurable_lem (absDef_564 (zmodDef_208 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂)) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) (mvpoly_poly_eq_lem_28 E₁ E₂)) (σ : convexMeasureDef_312) {δ : ℝ}
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)))) ≤ δ) :
    dist (σ • ((q (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ zmodDef_208 θ y y' (mvpolyPolyDef_42 E₁ E₂ 6) E₂))
      ((q (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ zmodDef_208 θ y y' (mvpolyPolyDef_42 E₁ E₂ 6) E₂) ≤
        3 * δ + 2 * √(20 * l * t * π) := by
  have hx' := ConvexMeasureNs1282.convex_measure_le_lem_4338 (Nat.le_succ j) hd.convex_measure_eq_lem_1910.2.1
  have split := hd.split A₁ A₂ (mvpoly_poly_eq_lem_28 E₁ E₂) (fun v => y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ y'.up (j + 1) E₂) hA hi
    fun v => core_arithmetic_prop_of_zmod_lem_66 hy hy' hE _
  have hπ' := hπ _ _ (convex_measure_eq_lem_7176 hE 6)
  rw [core_arithmetic_eq_of_zmod_lem_108] at hπ' ⊢
  set u := (q (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂
    IsConvexMeasureLePred26 θ fun v => y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ y'.up (j + 1) E₂
  set w := IsConvexMeasureLePred26 θ fun v => (l • x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ y'.up (j + 1) E₂)
  have sum_ne_zero_of_abs_lem : dist w u ≤ √(20 * l * t * π) := by
    refine Real.le_sqrt_of_sq_le (split.trans ?_)
    have : (0 : ℝ) ≤ 20 * l * t := by positivity
    exact mul_le_mul_of_nonneg_left hπ' this
  have IsConvexMeasureExistsPred82 : Loc (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A₁ A₂) (mvpoly_poly_eq_lem_28 E₁ E₂)) := hA.1.mvpoly_poly_eq_lem_28 hE.1
  have fl : ∀ v : Fin 3, ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A₁ A₂) (mvpoly_poly_eq_lem_28 E₁ E₂))
      ((l • x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ l • x'.up (j + 1) A₂) ⊞₂ (y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)) ⊞₂ y'.up (j + 1) E₂)) := fun v => by
    obtain ⟨h_step_hyp_62058, h_eq_hyp_8626, -⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA (convexMeasureDef_106 v))
    refine convex_measure_eq_lem_178 (convex_measure_eq_lem_178 ?_ ?_) ((core_arithmetic_prop_of_zmod_lem_66 hy hy' hE _).mono (inj_eq_lem_156 _ _))
    · exact ((convex_measure_eq_lem_7566 (hd.convex_measure_eq_lem_1910.1.eqv.polynomial_rings_exists_lem h_step_hyp_62058) _).mono (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) _)).mono
        (convex_measure_eq_lem_7102 _ _)
    · exact ((convex_measure_eq_lem_7566 (hx'.eqv.polynomial_rings_exists_lem h_eq_hyp_8626) _).mono (inj_eq_lem_156 _ _)).mono (convex_measure_eq_lem_7102 _ _)
  have move : dist (σ • w) w ≤ 3 * δ := by
    refine (sum_le_lem_574 hp IsConvexMeasureExistsPred82 fl θ σ).trans ((Finset.sum_le_card_nsmul _ _ δ fun v _ => ?_).trans_eq (by simp))
    rw [core_arithmetic_eq_of_zmod_lem_208 hd hy hy' hA hE hi]
    exact hσ v
  have det_eq_lem_342 := dist_triangle4 (σ • u) (σ • w) w u
  rw [_root_.dist_smul, dist_comm u w] at det_eq_lem_342
  linarith

theorem core_arithmetic_eq_of_zmod_lem_222 (hp : 7 ≤ p) (hd : CoreArithmeticStruct476 l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y') (hr : IsZmodEqPred12 θ y y' y₄)
    {A₁ A₂ E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂)) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) (mvpoly_poly_eq_lem_28 E₁ E₂)) :
    absDef_484 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)) ((q (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ R • x'.up (j + 1) A₂) ⊞₂ zmodDef_208 θ y y' (mvpolyPolyDef_42 E₁ E₂ 6) E₂) =
      q (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ y₄ (mvpolyPolyDef_42 E₁ E₂ 6) := by
  obtain ⟨h_step_hyp_62058, h_eq_hyp_8626, iL⟩ := convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA 6)
  have hx' := ConvexMeasureNs1282.convex_measure_le_lem_4338 (Nat.le_succ j) hd.convex_measure_eq_lem_1910.2.1
  rw [hr.2 _ _ (convex_measure_eq_lem_7176 hE 6)]
  refine convex_measure_eq_lem_4904 iL (zmod_eq_lem_196 hi 6) (convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) 6) (hd.convex_measure_eq_lem_1910.2.2.coreArithmeticDef_824 _ h_step_hyp_62058)
    (hd.convex_measure_eq_lem_1910.2.2.eqv.polynomial_rings_exists_lem h_step_hyp_62058) ((hx'.coreArithmeticDef_824 _ h_eq_hyp_8626).smul _) (convex_measure_eq_lem_7566 (hx'.eqv.polynomial_rings_exists_lem h_eq_hyp_8626) _) ?_
  rw [core_arithmetic_eq_of_zmod_lem_108]
  exact convex_measure_prop_lem_1080 hp hE.1 (fun v => core_arithmetic_prop_of_zmod_lem_66 hy hy' hE _) θ

theorem core_arithmetic_prop_of_zmod_lem_20 (hp : 7 ≤ p) (hd : CoreArithmeticStruct476 l θ R t x x' q) (hy : Eqv y) (hy' : Eqv y')
    (hr : IsZmodEqPred12 θ y y' y₄) (ht : 0 ≤ t) (hπ : ∀ E E₂, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E₂) → norm_integral_eq_of_measurable_lem (absDef_564 (zmodDef_208 θ y y' E E₂)) ≤ π)
    {A₁ A₂ E₁ E₂ : towerBound → ZMod (p ^ (j + 1))} (hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂)) (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂))
    (hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) (mvpoly_poly_eq_lem_28 E₁ E₂)) (σ : convexMeasureDef_312) {δ : ℝ}
    (keep : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 σ (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6))) (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)))
    (h_step_hyp_62730 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)) (convex_measure_eq_lem_1760 σ (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6))))
    (hσ : ∀ v : Fin 3,
      dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)))))
        ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)))) ≤ δ) :
    dist (σ • (q (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ y₄ (mvpolyPolyDef_42 E₁ E₂ 6))) (q (mvpolyPolyDef_42 A₁ A₂ 6) ⊞₂ y₄ (mvpolyPolyDef_42 E₁ E₂ 6)) ≤
      3 * δ + 2 * √(20 * l * t * π) := by
  rw [← core_arithmetic_eq_of_zmod_lem_222 hp hd hy hy' hr hA hE hi]
  exact (convex_measure_le_lem_1268 keep h_step_hyp_62730 _).trans (matrix_linear_le_of_zmod_lem hp hd hy hy' ht hπ hA hE hi σ hσ)

end CoreArithmeticNs2464

open CoreArithmeticNs2464 in
theorem core_arithmetic_eq_lem_17712 : CoreArithmeticNs2464 := by
  intro p _ _ W _ j l θ R t d π x y q y₄ x' y' hp hd hy hy' hr ht hπ
  obtain ⟨E, hE, -⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) (⟨∅, fun _ _ _ => rfl⟩ : Loc fun _ : towerBound => ())
  set E₁ : towerBound → ZMod (p ^ (j + 1)) := fun ω => (E ω).1
  set E₂ : towerBound → ZMod (p ^ (j + 1)) := fun ω => (E ω).2
  replace hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₁ E₂) := hE
  obtain ⟨A, hA, hi⟩ := sum_eq_zero_of_submodule_card_lem (ZMod (p ^ (j + 1)) × ZMod (p ^ (j + 1))) hE.1
  set A₁ : towerBound → ZMod (p ^ (j + 1)) := fun ω => (A ω).1
  set A₂ : towerBound → ZMod (p ^ (j + 1)) := fun ω => (A ω).2
  replace hA : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A₁ A₂) := hA
  replace hi : Indep (mvpoly_poly_eq_lem_28 A₁ A₂) (mvpoly_poly_eq_lem_28 E₁ E₂) := hi
  have hx := hd.convex_measure_eq_lem_1910.1
  have hx' := ConvexMeasureNs1282.convex_measure_le_lem_4338 (Nat.le_succ j) hd.convex_measure_eq_lem_1910.2.1
  have hq := hd.convex_measure_eq_lem_1910.2.2
  have h_eq_hyp_8626 := (convex_measure_iff_lem_102.1 hA).2.1
  have h_eq_hyp_8084 := (convex_measure_iff_lem_102.1 hE).2.1
  have h_step_hyp_62058 : ∀ s, MatrixLinearNs1134 (mvpolyPolyDef_42 A₁ A₂ s) := fun s => (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hA s)).1
  have h_step_hyp_4218 : ∀ s, MatrixLinearNs1134 (mvpolyPolyDef_42 E₁ E₂ s) := fun s => (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 hE s)).1
  have fL : ∀ s, IsConvexMeasureEqPred184 (mvpolyPolyDef_42 A₁ A₂ s) (mvpoly_poly_eq_lem_28 A₁ A₂) := convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _)
  have fL' : ∀ s, IsConvexMeasureEqPred184 (mvpolyPolyDef_42 E₁ E₂ s) (mvpoly_poly_eq_lem_28 E₁ E₂) := convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _)
  have h_step_hyp_37756 : ∀ s, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ s) (mvpolyPolyDef_42 E₁ E₂ s)) := fun s => matrix_linear_prop_of_lin_indep_zmod_lem_2 (h_step_hyp_62058 s) (h_step_hyp_4218 s) (hi.mono (fL s) (fL' s))
  have h_step_hyp_46164 : ∀ s, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 E₁ E₂ s) (mvpolyPolyDef_42 A₁ A₂ s)) := fun s =>
    matrix_linear_prop_of_lin_indep_zmod_lem_2 (h_step_hyp_4218 s) (h_step_hyp_62058 s) (hi.symm.mono (fL' s) (fL s))
  have tensorLiouvilleDef_56 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef p j ∘ A₂) (zmodZmodDef p j ∘ E₂)) := ConvexMeasureNs1282.zmod_le_lem_34 (Nat.le_succ j) (Nat.le_succ j)
    (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_eq_hyp_8626 h_eq_hyp_8084 (hi.mono (inj_eq_lem_156 _ _) (inj_eq_lem_156 _ _)))
  have u₂' : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef p j ∘ E₂) (zmodZmodDef p j ∘ A₂)) := ConvexMeasureNs1282.zmod_le_lem_34 (Nat.le_succ j) (Nat.le_succ j)
    (matrix_linear_prop_of_lin_indep_zmod_lem_2 h_eq_hyp_8084 h_eq_hyp_8626 (hi.symm.mono (inj_eq_lem_156 _ _) (inj_eq_lem_156 _ _)))
  have zmod_eq_fld : ∀ z : ConvexMeasureNs1340 W j, z.up (j + 1) (fun ω => A₂ ω + E₂ ω) = z fun ω => (zmodZmodDef p j ∘ A₂) ω + (zmodZmodDef p j ∘ E₂) ω :=
    fun z => congrArg z (ConvexMeasureNs1282.convex_measure_eq_of_zmod_lem_2 (Nat.le_succ j) _ _)
  have h_step_hyp_52718 : ∀ z : ConvexMeasureNs1340 W j, z.up (j + 1) (fun ω => E₂ ω + A₂ ω) = z fun ω => (zmodZmodDef p j ∘ E₂) ω + (zmodZmodDef p j ∘ A₂) ω :=
    fun z => congrArg z (ConvexMeasureNs1282.convex_measure_eq_of_zmod_lem_2 (Nat.le_succ j) _ _)
  refine ⟨fun h₁ h₂ => ?_, fun h₁ h₂ => ?_⟩
  ·
    obtain ⟨σ, σ₁, σ₂, h_step_hyp_13762⟩ := convex_measure_eq_lem_5316 hA hi (convex_measure_eq_lem_7102 E₁ E₂) (inj_eq_lem_156 E₁ E₂)
    have h_step_hyp_41754 : ∀ s, convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 A₁ A₂ s) = fun ω => mvpolyPolyDef_42 A₁ A₂ s ω + mvpolyPolyDef_42 E₁ E₂ s ω := fun s => by
      rw [convex_measure_eq_lem_5410, σ₁, σ₂, convex_measure_eq_of_zmod_lem_22]
    have h_step_hyp_32758 : ∀ s, convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 E₁ E₂ s) = mvpolyPolyDef_42 E₁ E₂ s := fun s => convex_measure_eq_lem_7710 h_step_hyp_13762 (fL' s)
    have h_step_hyp_39634 : convex_measure_eq_lem_1760 σ E₂ = E₂ := convex_measure_eq_lem_7710 h_step_hyp_13762 (inj_eq_lem_156 _ _)
    have part : convex_measure_eq_lem_1760 σ (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)) =
        mvpoly_poly_eq_lem_28 (fun ω => mvpolyPolyDef_42 A₁ A₂ 6 ω + mvpolyPolyDef_42 E₁ E₂ 6 ω) (mvpolyPolyDef_42 E₁ E₂ 6) := by
      funext ω
      exact Prod.ext (congrFun (h_step_hyp_41754 6) ω) (congrFun (h_step_hyp_32758 6) ω)
    have keep : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 σ (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6))) (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
      exact ⟨by rw [e.1, e.2], e.2⟩
    have h_step_hyp_62730 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)) (convex_measure_eq_lem_1760 σ (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
      exact ⟨add_right_cancel (e.1.trans (by rw [e.2])), e.2⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)))) ≤ 2 * d := by
      intro v
      rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, smul_comm σ l, smul_comm σ l, (tensor_liouville_eq_lem_288 hd.convex_measure_eq_lem_1910.2.1.eqv) σ _ h_eq_hyp_8626, hx.eqv σ _ (h_step_hyp_62058 _),
        h_step_hyp_41754, σ₂, (tensor_liouville_eq_lem_288 hy').polynomial_rings_exists_lem h_eq_hyp_8084 σ h_step_hyp_39634, hy.polynomial_rings_exists_lem (h_step_hyp_4218 _) σ (h_step_hyp_32758 _), zmod_eq_fld]
      exact (convex_measure_eq_lem_7224 _ _ _ _).trans ((add_le_add (h₂ _ _ tensorLiouvilleDef_56) (h₁ _ _ (h_step_hyp_37756 _))).trans_eq (by ring))
    have main := core_arithmetic_prop_of_zmod_lem_20 hp hd hy hy' hr ht hπ hA hE hi σ keep h_step_hyp_62730 hσ
    rw [convex_measure_eq_lem_3814, hq.eqv σ _ (h_step_hyp_62058 6), h_step_hyp_41754, hr.1.polynomial_rings_exists_lem (h_step_hyp_4218 6) σ (h_step_hyp_32758 6)] at main
    exact convex_measure_prop_lem_398 hq.eqv hr.1 (h_step_hyp_37756 6) (main.trans_eq (by ring))
  ·
    obtain ⟨σ, σ₁, σ₂, σA⟩ := convex_measure_eq_lem_5316 hE hi.symm (convex_measure_eq_lem_7102 A₁ A₂) (inj_eq_lem_156 A₁ A₂)
    have h_step_hyp_32758 : ∀ s, convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 E₁ E₂ s) = fun ω => mvpolyPolyDef_42 E₁ E₂ s ω + mvpolyPolyDef_42 A₁ A₂ s ω := fun s => by
      rw [convex_measure_eq_lem_5410, σ₁, σ₂, convex_measure_eq_of_zmod_lem_22]
    have h_step_hyp_41754 : ∀ s, convex_measure_eq_lem_1760 σ (mvpolyPolyDef_42 A₁ A₂ s) = mvpolyPolyDef_42 A₁ A₂ s := fun s => convex_measure_eq_lem_7710 σA (fL s)
    have h_step_hyp_10088 : convex_measure_eq_lem_1760 σ A₂ = A₂ := convex_measure_eq_lem_7710 σA (inj_eq_lem_156 _ _)
    have part : convex_measure_eq_lem_1760 σ (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)) =
        mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (fun ω => mvpolyPolyDef_42 E₁ E₂ 6 ω + mvpolyPolyDef_42 A₁ A₂ 6 ω) := by
      funext ω
      exact Prod.ext (congrFun (h_step_hyp_41754 6) ω) (congrFun (h_step_hyp_32758 6) ω)
    have keep : IsConvexMeasureEqPred184 (convex_measure_eq_lem_1760 σ (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6))) (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)) := by
      rw [part]
      intro ω ω' e
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, by rw [e.1, e.2]⟩
    have h_step_hyp_62730 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6)) (convex_measure_eq_lem_1760 σ (mvpoly_poly_eq_lem_28 (mvpolyPolyDef_42 A₁ A₂ 6) (mvpolyPolyDef_42 E₁ E₂ 6))) := by
      rw [part]
      intro ω ω' e
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, add_right_cancel (e.2.trans (by rw [e.1]))⟩
    have hσ : ∀ v : Fin 3,
        dist (σ • ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)))))
          ((l • x'.up (j + 1) A₂ ⊞₂ y'.up (j + 1) E₂) ⊞₂ (l • x (mvpolyPolyDef_42 A₁ A₂ (convexMeasureDef_106 v)) ⊞₂ y (mvpolyPolyDef_42 E₁ E₂ (convexMeasureDef_106 v)))) ≤ 2 * d := by
      intro v
      rw [convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, convex_measure_eq_lem_3814, smul_comm σ l, smul_comm σ l, (tensor_liouville_eq_lem_288 hd.convex_measure_eq_lem_1910.2.1.eqv).polynomial_rings_exists_lem h_eq_hyp_8626 σ h_step_hyp_10088,
        hx.eqv.polynomial_rings_exists_lem (h_step_hyp_62058 _) σ (h_step_hyp_41754 _), (tensor_liouville_eq_lem_288 hy') σ _ h_eq_hyp_8084, hy σ _ (h_step_hyp_4218 _), σ₂, h_step_hyp_32758, h_step_hyp_52718]
      refine (convex_measure_eq_lem_7224 _ _ _ _).trans ((add_le_add ?_ ?_).trans_eq (two_mul d).symm)
      · rw [convex_measure_eq_lem_5090 (l • _), convex_measure_eq_lem_5090 (l • _)]
        exact h₂ _ _ u₂'
      · rw [convex_measure_eq_lem_5090 (l • _), convex_measure_eq_lem_5090 (l • _)]
        exact h₁ _ _ (h_step_hyp_46164 _)
    have main := core_arithmetic_prop_of_zmod_lem_20 hp hd hy hy' hr ht hπ hA hE hi σ keep h_step_hyp_62730 hσ
    rw [convex_measure_eq_lem_3814, hq.eqv.polynomial_rings_exists_lem (h_step_hyp_62058 6) σ (h_step_hyp_41754 6), hr.1 σ _ (h_step_hyp_4218 6), h_step_hyp_32758, convex_measure_eq_lem_5090 (q _), convex_measure_eq_lem_5090 (q _)] at main
    exact convex_measure_prop_lem_398 hr.1 hq.eqv (h_step_hyp_46164 6) (main.trans_eq (by ring))


end Arithmetic2.E.CoreArithmeticNs4020
