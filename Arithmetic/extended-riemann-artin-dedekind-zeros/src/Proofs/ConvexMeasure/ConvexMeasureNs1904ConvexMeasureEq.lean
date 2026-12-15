module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.CoreArithmetic.FilterPolynomialRingsExists

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter.ConvexMeasureNs1904

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

private theorem convex_measure_eq_lem_2400 {Γ β : Type} [Fintype Γ] {X : towerBound → Γ} (hX : MatrixLinearNs1134 X) (f : Γ → β) :
    H (fun o => f (X o)) = PlacedTensorLiouville.ComplexAnalyticNs196.H f := by
  classical
  unfold PlacedTensorLiouville.MatrixLinearNs370.H PlacedTensorLiouville.ComplexAnalyticNs196.H
  have hp : ∀ c, (PlacedTensorLiouville.MatrixLinearNs370.card_abs_prod_le_lem fun o => f (X o) = c) = PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem fun g => f g = c :=
    fun c => CombinatoricsGraphNs104.convex_measure_eq_lem_1192 hX (fun g => f g = c)
  simp_rw [hp]
  apply finsum_eq_sum_of_support_subset
  intro c hc
  rw [Function.mem_support] at hc
  rw [Finset.mem_coe, Finset.mem_image]
  by_contra h
  apply hc
  have h0 : PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem (fun g : Γ => f g = c) = 0 := by
    unfold PlacedTensorLiouville.ComplexAnalyticNs196.card_abs_prod_le_lem
    rw [Finset.filter_false_of_mem]
    · simp
    · intro g _ hg
      exact h ⟨g, Finset.mem_univ g, hg⟩
  rw [h0, Real.negMulLog_zero]

private def zmodDef_222 {κ m N : ℕ} (E : Finset (Fin κ → Fin (m + 1) → ℤ)) :
    E × (Fin κ → Fin (m + 1) → ZMod N) ≃ MatrixLinearNs2330 (convexMeasureDef_156 E) N :=
  Equiv.prodCongr
    ((Equiv.curry (Fin κ) (Fin (m + 1)) ℤ).symm.subtypeEquiv (fun a => by simp [convexMeasureDef_156]))
    (Equiv.curry (Fin κ) (Fin (m + 1)) (ZMod N)).symm

private theorem matrix_zmod_eq_lem_18 {m : ℕ} (v : Fin 3) (Z : Fin (m + 1) → ℤ) : IsAbsLePred (polynomial_rings_dvd_of_mvpoly_poly_lem v) Z = wittSubspaceDef_30 v Z := by
  fin_cases v
  · rfl
  · rfl
  · funext j
    simp [IsAbsLePred, wittSubspaceDef_30, matrixAbsDef_2, polynomial_rings_dvd_of_mvpoly_poly_lem, Matrix.mulVec, dotProduct]

theorem zmod_eq_lem_612 {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : towerBound → MatrixLinearNs2330 (convexMeasureDef_156 E) N) (hX : MatrixLinearNs1134 X) :
    H X = PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) => ω) := by
  rw [show H X = H (fun o => id (X o)) from rfl, convex_measure_eq_lem_2400 hX,
    ← PlacedTensorLiouville.ComplexAnalyticNs196.convex_measure_eq_lem_2154 (zmodDef_222 (N := N) E) id]
  exact PlacedTensorLiouville.ComplexAnalyticNs196.convex_measure_eq_lem_5230 (fun ω ω' => by simp)

theorem zmod_eq_lem_746 {κ m N : ℕ} [NeZero N] (E : Finset (Fin κ → Fin (m + 1) → ℤ))
    (X : towerBound → MatrixLinearNs2330 (convexMeasureDef_156 E) N) (hX : MatrixLinearNs1134 X) (v : Fin 3) (i : Fin m) :
    H (fun o => IsConvexMeasureLePred98 (polynomial_rings_dvd_of_mvpoly_poly_lem v) (i : ℕ) (convexMeasureDef_790 (convexMeasureDef_156 E) N (X o))) =
      PlacedTensorLiouville.ComplexAnalyticNs196.H (fun ω : E × (Fin κ → Fin (m + 1) → ZMod N) =>
        fun (k : Fin κ) (l : Fin ((i : ℕ) + 1)) =>
          wittSubspaceDef_30 v (zmodDef_386 (N := N) ω.1.1 ω.2 k) (Fin.castLE (Nat.succ_le_succ i.2.le) l)) := by
  have key : ∀ (ω : E × (Fin κ → Fin (m + 1) → ZMod N)) (p : Fin κ × {l : Fin (m + 1) // (l : ℕ) ≤ (i : ℕ)}),
      IsConvexMeasureLePred98 (polynomial_rings_dvd_of_mvpoly_poly_lem v) (i : ℕ) (convexMeasureDef_790 (convexMeasureDef_156 E) N (zmodDef_222 E ω)) p = wittSubspaceDef_30 v (zmodDef_386 (N := N) ω.1.1 ω.2 p.1) p.2.1 := by
    intro ω p
    simp only [IsConvexMeasureLePred98, ← matrix_zmod_eq_lem_18]
    rfl
  rw [convex_measure_eq_lem_2400 hX (fun g => IsConvexMeasureLePred98 (polynomial_rings_dvd_of_mvpoly_poly_lem v) (i : ℕ) (convexMeasureDef_790 (convexMeasureDef_156 E) N g)),
    ← PlacedTensorLiouville.ComplexAnalyticNs196.convex_measure_eq_lem_2154 (zmodDef_222 (N := N) E)]
  apply PlacedTensorLiouville.ComplexAnalyticNs196.convex_measure_eq_lem_5230
  intro ω ω'
  constructor
  · intro h
    funext p
    simp only [Function.comp_apply, key]
    have hp : (p.2.1 : ℕ) < (i : ℕ) + 1 := Nat.lt_succ_of_le p.2.2
    have := congrFun (congrFun h p.1) ⟨p.2.1, hp⟩
    simpa using this
  · intro h
    funext k l
    have hl : ((Fin.castLE (Nat.succ_le_succ i.2.le) l : Fin (m + 1)) : ℕ) ≤ (i : ℕ) := by
      simp only [Fin.val_castLE]
      exact Nat.lt_succ_iff.mp l.2
    have := congrFun h (k, ⟨Fin.castLE (Nat.succ_le_succ i.2.le) l, hl⟩)
    simp only [Function.comp_apply, key] at this
    exact this

end ArtinDedekindLSeries.Filter.ConvexMeasureNs1904
