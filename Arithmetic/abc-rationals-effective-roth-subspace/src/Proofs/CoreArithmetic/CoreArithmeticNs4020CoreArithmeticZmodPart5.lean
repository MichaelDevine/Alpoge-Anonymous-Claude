import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsVarConvexMeasureExists

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphVarNs CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

private theorem core_arithmetic_prop_of_zmod_lem_14 {L L' : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L')) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) ∧ MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ L) (zmodZmodDef_138 p j ∘ L')) ∧
      Indep (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ L) (zmodZmodDef_138 p j ∘ L')) :=
  convex_measure_iff_lem_102.1 ((convex_measure_prop_of_bij_lem_18 hL ((zmod_exists_of_bij_lem j).prodMap (zmod_exists_of_bij_lem j))).comp
    (convex_measure_eq_lem_4216 (Equiv.prodProdProdComm _ _ _ _)))

private theorem core_arithmetic_prop_of_zmod_lem_8 [W.IsDense] (c : ℝ≥0) {L L' : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 L L'))
    {x y : W.M.F} (hx : ConvexMeasureConeNs2 (zmodZmodDef_138 p j ∘ L) x) (hy : ConvexMeasureConeNs2 (zmodZmodDef_138 p j ∘ L') y) :
    (c • IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ x) ⊞₂ (c • IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L') ⊞₂ y) =
      c • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) ∧
    c • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) ⊞₂ (x ⊞₂ y) =
      (c • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) ⊞₂ x) ⊞₂ y := by
  obtain ⟨low, -, ind⟩ := core_arithmetic_prop_of_zmod_lem_14 hL
  obtain ⟨e, e', matrix_linear_ne_zero_lem_490⟩ := convex_measure_iff_lem_102.1 low
  have hx := hx.mono (convex_measure_eq_lem_7102 _ (zmodZmodDef_138 p j ∘ L'))
  have hy := hy.mono (inj_eq_lem_156 (zmodZmodDef_138 p j ∘ L) _)
  have matrix_linear_le_lem_2338 : c • IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ L) (zmodZmodDef_58 p 0 ∘ L')) =
      c • IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L) ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ L') := by
    rw [(convex_measure_eq_zero_lem_1022 matrix_linear_ne_zero_lem_490).1, convex_measure_eq_lem_5054]
  refine ⟨?_, (convex_measure_eq_lem_3186 ind ((convex_measure_eq_lem_3042 low.1).smul c) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 low.1) c) hx hy).2⟩
  rw [matrix_linear_le_lem_2338]
  exact (convex_measure_eq_lem_7626 ind ((convex_measure_eq_lem_3042 e.1).smul c) ((convex_measure_eq_lem_3042 e'.1).smul c) (matrix_linear_le_lem_2338 ▸ (convex_measure_eq_lem_3042 low.1).smul c)
    (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 e.1).mono (convex_measure_eq_lem_7102 _ _)) c) (convex_measure_eq_lem_7566 ((convex_measure_eq_lem_6708 e'.1).mono (inj_eq_lem_156 _ _)) c) hx hy).2.2

private theorem zmod_eq_lem_930 (s : ℤ) : ∃ κ : ZMod p × ZMod p → ZMod (p ^ j), ∀ x y : ZMod (p ^ (j + 1)),
    zmodZmodDef_138 p j (x + (s : ZMod (p ^ (j + 1))) * y) = zmodZmodDef_138 p j x + (s : ZMod (p ^ j)) * zmodZmodDef_138 p j y + κ (zmodZmodDef_58 p 0 x, zmodZmodDef_58 p 0 y) := by
  obtain ⟨κ₁, h₁⟩ := zmod_eq_lem_78 (p := p) j
  obtain ⟨κ₂, h₂⟩ := zmod_eq_lem_720 (p := p) j (s : ZMod (p ^ (j + 1)))
  refine ⟨fun a => κ₁ a.1 (zmodZmodDef_58 p 0 (s : ZMod (p ^ (j + 1))) * a.2) + κ₂ a.2, fun x y => ?_⟩
  rw [h₁, h₂, zmod_le_lem_16, zmod_eq_lem_752 (Nat.le_succ j), map_intCast]
  ring

private theorem core_arithmetic_eq_of_zmod_lem_244 (A₁ A₂ : towerBound → ZMod (p ^ (j + 1))) (s : ℤ) :
    IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ mvpolyPolyDef_42 A₁ A₂ s) (zmodZmodDef_58 p 0 ∘ A₂)) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂)) := by
  refine convex_measure_eq_lem_5488 (fun _ _ e => ?_) fun _ _ e => ?_ <;>
    simp only [mvpoly_poly_eq_lem_28, mvpolyPolyDef_42, Prod.mk.injEq, Function.comp, zmod_eq_lem_190, zmod_le_lem_16] at e ⊢
  · exact ⟨by rw [e.1, e.2], e.2⟩
  · exact ⟨by simpa [e.2] using e.1, e.2⟩

theorem core_arithmetic_eq_lem_6786 : IsPrimeEqPred74 := by
  intro p _ _ W _ j c x x' hx hxF hx' A₁ A₂ hA s
  have hL := convex_measure_eq_lem_7176 hA s
  obtain ⟨-, h_step_hyp_44992, -⟩ := core_arithmetic_prop_of_zmod_lem_14 hL
  obtain ⟨h_step_hyp_62058, tensorLiouvilleDef_56, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_44992
  obtain ⟨low, high, ind⟩ := core_arithmetic_prop_of_zmod_lem_14 hA
  obtain ⟨-, h_eq_hyp_8626, -⟩ := convex_measure_iff_lem_102.1 high
  obtain ⟨s₁, s₂⟩ := core_arithmetic_prop_of_zmod_lem_8 c hL (hx.eqv.polynomial_rings_exists_lem h_step_hyp_62058) (hx'.eqv.polynomial_rings_exists_lem tensorLiouvilleDef_56)
  obtain ⟨κ, hκ⟩ := zmod_eq_lem_930 (p := p) (j := j) s
  set PolynomialRingsNs1146 := mvpoly_poly_eq_lem_28 (zmodZmodDef_58 p 0 ∘ A₁) (zmodZmodDef_58 p 0 ∘ A₂)
  set H := mvpolyPolyDef_42 (zmodZmodDef_138 p j ∘ A₁) (zmodZmodDef_138 p j ∘ A₂) s
  have uH : MatrixLinearNs1134 H := (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_7176 high s)).1
  have IsAbsSumIffPred2 : IsConvexMeasureEqPred184 H (mvpoly_poly_eq_lem_28 (zmodZmodDef_138 p j ∘ A₁) (zmodZmodDef_138 p j ∘ A₂)) := convex_measure_eq_lem_2946 (convex_measure_eq_lem_7102 _ _) (inj_eq_lem_156 _ _) s
  have coreArithmeticDef_776 : zmodZmodDef_138 p j ∘ mvpolyPolyDef_42 A₁ A₂ s = fun ω => H ω + κ (PolynomialRingsNs1146 ω) := funext fun ω => hκ (A₁ ω) (A₂ ω)
  have carry : c • IsMvpolyPolyIdealEqZeroPred12 W PolynomialRingsNs1146 ⊞₂ x (fun ω => H ω + κ (PolynomialRingsNs1146 ω)) = c • IsMvpolyPolyIdealEqZeroPred12 W PolynomialRingsNs1146 ⊞₂ x H := by
    rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_4232 hx.eqv hxF uH (ind.symm.mono IsAbsSumIffPred2 fun _ _ e => e) κ, convex_measure_eq_lem_5090]
  show (c • IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ mvpolyPolyDef_42 A₁ A₂ s) ⊞₂ x (zmodZmodDef_138 p j ∘ mvpolyPolyDef_42 A₁ A₂ s)) ⊞₂
      (c • IsMvpolyPolyIdealEqZeroPred12 W (zmodZmodDef_58 p 0 ∘ A₂) ⊞₂ x' (zmodZmodDef_138 p j ∘ A₂)) = _
  rw [s₁, s₂, core_arithmetic_eq_of_zmod_lem_244, coreArithmeticDef_776, carry]
  exact (convex_measure_eq_lem_3186 ind ((convex_measure_eq_lem_3042 low.1).smul c) (convex_measure_eq_lem_7566 (convex_measure_eq_lem_6708 low.1) c) ((hx.eqv.polynomial_rings_exists_lem uH).mono IsAbsSumIffPred2)
    ((hx'.eqv.polynomial_rings_exists_lem h_eq_hyp_8626).mono (inj_eq_lem_156 _ _))).2.symm

end Arithmetic2.E.CoreArithmeticNs4020
