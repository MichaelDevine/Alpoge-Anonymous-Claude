module
public import Proofs.CoreArithmetic.ArtinGaloisNs38Matrix646
public import Proofs.ConvexMeasure.OrderFlatCoreArithmeticMem

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146.ConvexMeasureNs176

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def zmodZmodDef_134 {N : ℕ} (x : (σ → ZMod N) × (σ → ZMod N)) : σ × Fin 2 → ZMod N :=
  fun q => if q.2 = 0 then x.1 q.1 else x.2 q.1

def zmodDef_42 (N : ℕ) : ((σ → ZMod N) × (σ → ZMod N)) ≃ (σ × Fin 2 → ZMod N) where
  toFun := zmodZmodDef_134
  invFun f := (fun a => f (a, 0), fun a => f (a, 1))
  left_inv x := by
    obtain ⟨x, y⟩ := x
    simp [zmodZmodDef_134]
  right_inv f := by
    funext q
    obtain ⟨a, i⟩ := q
    fin_cases i <;> simp [zmodZmodDef_134]

theorem convex_measure_eq_of_zmod_lem_386 {N : ℕ} [NeZero N] {F₁ F₂ : towerBound → σ → ZMod N} (h : MatrixLinearNs1134 fun o => (F₁ o, F₂ o)) :
    MatrixLinearNs1134 fun o => zmodZmodDef_134 (F₁ o, F₂ o) :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h (zmodDef_42 N)

theorem convex_measure_eq_of_zmod_lem_114 (S : WittSubspaceNs1120 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α))
    {F₁ F₂ : towerBound → σ → ZMod (p ^ n)} (h : MatrixLinearNs1134 fun o => (F₁ o, F₂ o)) :
    Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : σ × Fin 2 => A x.1) (fun o => zmodZmodDef_134 (F₁ o, F₂ o)) =
      Cone.ideal_mem_of_mvpoly_poly_lem S n A F₁ ⊞₂ Cone.ideal_mem_of_mvpoly_poly_lem S n A F₂ := by
  have hG := convex_measure_eq_of_zmod_lem_386 h
  obtain ⟨ℒ, h_step_hyp_57356, hmem, -, -⟩ := S.convex_measure_eq_zero_of_zmod_lem_32 (E := fun x o => zmodZmodDef_134 (F₁ o, F₂ o) x) hG
  have hu : ∀ x : σ × Fin 2, primeZmodDef_20 S n (A x.1) (fun o => zmodZmodDef_134 (F₁ o, F₂ o) x) ∈ ℒ :=
    fun x => hmem x _ (AnalyticZeroFree.Cone.abs_mem_lem_258 S (hA x.1))
  rw [Cone.ideal_mem_of_mvpoly_poly_lem, h_step_hyp_57356.core_arithmetic_eq_lem_576 hu, AnalyticZeroFree.Cone.Order.convex_measure_eq_lem_6304 h_step_hyp_57356 _ _ fun a _ i _ => hu (a, i), ConvexMeasureNs878.convex_measure_eq_lem_4176]
  simp [Cone.ideal_mem_of_mvpoly_poly_lem, zmodZmodDef_134]

def matrixDef_264 (R : Type) [CommRing R] : (Matrix (Fin 2) (Fin 2) R)ˣ where
  val := !![1, 0; 1, 1]
  inv := !![1, 0; -1, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem convex_measure_eq_of_zmod_lem_378 (S : WittSubspaceNs1120 D) {n : ℕ} {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, ConvexMeasureNs1910 n (A α))
    {F₁ F₂ : towerBound → σ → ZMod (p ^ n)} (h : MatrixLinearNs1134 fun o => (F₁ o, F₂ o)) :
    Cone.ideal_mem_of_mvpoly_poly_lem S n A F₁ ⊞₂ Cone.ideal_mem_of_mvpoly_poly_lem S n A F₂ = Cone.ideal_mem_of_mvpoly_poly_lem S n A F₁ ⊞₂ Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun o => F₁ o + F₂ o) := by
  have h' : MatrixLinearNs1134 fun o => (F₁ o, F₁ o + F₂ o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h
      { toFun := fun x => (x.1, x.1 + x.2)
        invFun := fun x => (x.1, x.2 - x.1)
        left_inv := fun x => by simp
        right_inv := fun x => by simp }
  rw [← convex_measure_eq_of_zmod_lem_114 S hA h, ← convex_measure_eq_of_zmod_lem_114 S hA h',
    ← ArtinGaloisNs38.matrix_sum_zmod_eq_lem S hA (matrixDef_264 (ZMod (p ^ n))) (convex_measure_eq_of_zmod_lem_386 h)]
  congr 1
  funext o x
  obtain ⟨a, i⟩ := x
  fin_cases i <;> simp [matrixDef_264, zmodZmodDef_134, Fin.sum_univ_two]

end ArtinDedekindLSeries.CutOutInWeight.ConvexMeasureNs2226.ConvexMeasureNs146.ConvexMeasureNs176
