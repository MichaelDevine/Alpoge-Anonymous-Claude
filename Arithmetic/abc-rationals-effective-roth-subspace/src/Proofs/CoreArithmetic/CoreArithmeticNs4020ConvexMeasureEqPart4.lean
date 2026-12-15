import Proofs.CoreArithmetic.CoreArithmeticNs4020CoreArithmeticStruct290
import Proofs.CoreArithmetic.CoreArithmeticNs3634CoreArithmeticEq

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs4020
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs1908 PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticNs3634 CoreArithmeticNs3666

private theorem convex_measure_eq_lem_196 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) {A D : towerBound → Γ} {Z : towerBound → Δ}
    {z : W.M.F} (hz : ConvexMeasureConeNs2 Z z) (t : WittSubspaceNs64 A D Z) :
    y D ⊞₂ (x A ⊞₂ z) = (x A ⊞₂ y D) ⊞₂ z ∧ y D ⊞₂ (x A ⊞₂ z) = (y D ⊞₂ z) ⊞₂ x A := by
  have fx := (hx.polynomial_rings_exists_lem t.val_fld_2576).mono (convex_measure_eq_lem_7102 A Z)
  have abelianHeightsDef_16 := hz.mono (inj_eq_lem_156 A Z)
  have n := hy.coreArithmeticDef_824 D t.val_fld_6418
  have polynomial_rings_eq_lem_7266 := hy.eqv.polynomial_rings_exists_lem t.val_fld_6418
  exact ⟨by rw [(convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 n polynomial_rings_eq_lem_7266 fx abelianHeightsDef_16).2, convex_measure_eq_lem_5090 (y D)],
    by rw [convex_measure_eq_lem_5090 (x A), (convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 n polynomial_rings_eq_lem_7266 abelianHeightsDef_16 fx).2]⟩

private theorem core_arithmetic_le_of_prime_lem_82 {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) {A D : towerBound → Γ} {Z : towerBound → Δ}
    {z : W.M.F} {a : ℝ} (hz : ConvexMeasureConeNs2 Z z) (h : IsConvexMeasureLePred118 a x y) (t : WittSubspaceNs64 A D Z) :
    dist (y D ⊞₂ (x (fun ω => A ω + D ω) ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ a := by
  rw [(convex_measure_eq_lem_196 hx hy hz (t.left Prod.fst)).1, (convex_measure_eq_lem_196 hx hy hz t).1]
  exact (convex_measure_le_lem_2110 _ _ _).trans (h _ _ t.deriv_norm_eventually_lem)

private theorem core_arithmetic_le_of_prime_lem {p : ℕ} [Fact p.Prime] [NeZero p] {W : primeZmodDef_40 p} [W.IsDense] {Γ Δ : Type} [Fintype Γ]
    [AddCommGroup Γ] {x y : (towerBound → Γ) → W.M.F} (hx : Eqv x) (hy : ConvexMeasureStruct116 y) {A D : towerBound → Γ} {Z : towerBound → Δ}
    {f : Δ → Γ} {z : W.M.F} {b : ℝ} (hz : ConvexMeasureConeNs2 Z z) (h : ConvexMeasureNs250 b y Z f z) (t : WittSubspaceNs64 A D Z) :
    dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x A ⊞₂ z)) (y D ⊞₂ (x A ⊞₂ z)) ≤ b := by
  rw [(convex_measure_eq_lem_196 hx hy hz (t.right f)).2, (convex_measure_eq_lem_196 hx hy hz t).2]
  exact (convex_measure_le_lem_2110 _ _ _).trans (h _ t.val_fld_6418 t.matrix_linear_eq_zero_of_sum_prod_lem)

theorem core_arithmetic_eq_lem_17344 : IsPrimeEqPred96 := by
  intro p _ _ W _ Γ Δ _ _ x y Z f z a b hx hy hz h h' E hE hi
  obtain ⟨D, t⟩ := mvpoly_poly_eq_zero_lem_158 hE hi
  have IsMvpolyPolyEqPred34 : (fun ω => E ω + f (Z ω) + D ω) = fun ω => E ω + (D ω + f (Z ω)) := funext fun _ => by abel
  have f₁ : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 E Z) (x fun ω => E ω + f (Z ω)) :=
    (hx.polynomial_rings_exists_lem (shift hE hi f).1).mono (convex_measure_exists_lem_434 (fun q : Γ × Δ => q.1 + f q.2) (mvpoly_poly_eq_lem_28 E Z))
  have abelianHeightsDef_16 := hz.mono (inj_eq_lem_156 E Z)
  rw [← (convex_measure_eq_lem_3186 t.core_arithmetic_eq_lem_16774 (hy.coreArithmeticDef_824 D t.val_fld_6418) (hy.eqv.polynomial_rings_exists_lem t.val_fld_6418) ((closed_abs_eq_lem_2 _).1.box _ f₁ _ abelianHeightsDef_16)
    ((closed_abs_eq_lem_2 _).1.box _ ((hx.polynomial_rings_exists_lem hE).mono (convex_measure_eq_lem_7102 E Z)) _ abelianHeightsDef_16)).1]
  have s₁ : dist (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) ≤ a :=
    core_arithmetic_le_of_prime_lem_82 hx hy hz h (t.left fun q => f q.2)
  have s₂ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z))
      (y D ⊞₂ (x (fun ω => E ω + f (Z ω) + D ω) ⊞₂ z)) ≤ b :=
    core_arithmetic_le_of_prime_lem hx hy hz h' ((t.left fun q => f q.2).left Prod.fst)
  have s₃ : dist (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
      (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)) ≤ a :=
    core_arithmetic_le_of_prime_lem_82 hx hy hz h (t.right f)
  have s₄ := core_arithmetic_le_of_prime_lem hx hy hz h' t (x := x) (A := E)
  rw [IsMvpolyPolyEqPred34] at s₁ s₂
  rw [dist_comm] at s₁ s₂
  linarith [dist_triangle4 (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z))
    (y D ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x (fun ω => E ω + (D ω + f (Z ω))) ⊞₂ z))
    (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z)),
    dist_triangle (y D ⊞₂ (x (fun ω => E ω + f (Z ω)) ⊞₂ z)) (y (fun ω => D ω + f (Z ω)) ⊞₂ (x E ⊞₂ z))
      (y D ⊞₂ (x E ⊞₂ z))]

end Arithmetic2.E.CoreArithmeticNs4020
