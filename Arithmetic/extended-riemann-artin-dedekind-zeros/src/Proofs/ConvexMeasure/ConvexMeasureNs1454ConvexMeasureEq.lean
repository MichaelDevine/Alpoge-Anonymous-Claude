module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs1454

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

private theorem convex_measure_eq_of_bij_lem_10 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : towerBound → Γ}
    {X : towerBound → Δ} (h : MatrixLinearNs1134 fun o => (A o, X o)) : MatrixLinearNs1134 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact MatrixLinearNs1134.comp h (convex_measure_eq_lem_4216 (Equiv.ofBijective _ hg))

private theorem convex_measure_eq_lem_2704 {A : towerBound → Γ} {X : towerBound → Δ} (h : MatrixLinearNs1134 fun o => (A o, X o)) (ξ val_fld_48 : ConvexMeasureNs1988 w Γ)
    (y y' : ConvexMeasureNs1988 w Δ) :
    (ξ.Y A ⊞₂ val_fld_48.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ (val_fld_48.Y A ⊞₂ y'.Y X) := by
  obtain ⟨hA, hX, hi⟩ := convex_measure_iff_lem_102.1 h
  have hm : (ξ.Y A ⊞₂ val_fld_48.Y A).integrable_integral_eq_of_tendsto_lem = 0 := by rw [FilteredRingGrading.convex_measure_eq_lem_1062, ξ.mean A hA, val_fld_48.mean A hA, add_zero]
  exact ((convex_measure_eq_lem_7626 (W := w.A.toConvexMeasureNs210) hi (convex_measure_eq_lem_3976 (ξ.mean A hA)) (convex_measure_eq_lem_3976 (val_fld_48.mean A hA))
    (convex_measure_eq_lem_3976 hm) (ξ.fix A hA) (val_fld_48.fix A hA) (y.fix X hX) (y'.fix X hX)).2.2).symm

private theorem convex_measure_eq_lem_4788 {A : towerBound → Γ} {X : towerBound → Δ} (h : MatrixLinearNs1134 fun o => (A o, X o)) (ξ : ConvexMeasureNs1988 w Γ)
    (y p : ConvexMeasureNs1988 w Δ) : ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X) = (ξ.Y A ⊞₂ y.Y X) ⊞₂ p.Y X := by
  obtain ⟨hA, hX, hi⟩ := convex_measure_iff_lem_102.1 h
  exact (convex_measure_eq_lem_3186 (W := w.A.toConvexMeasureNs210) hi (convex_measure_eq_lem_3976 (ξ.mean A hA)) (ξ.fix A hA) (y.fix X hX)
    (p.fix X hX)).2

theorem core_arithmetic_le_lem_86 {act : Γ → Δ → Γ} {ξ val_fld_48 : ConvexMeasureNs1988 w Γ} {y y' : ConvexMeasureNs1988 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act val_fld_48 y' δ') : Le act (add ξ val_fld_48) (add y y') (δ + δ') := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  have h_step_hyp_42868 := convex_measure_eq_of_bij_lem_10 h.1 h_log_hyp_334
  show dist ((ξ.Y A ⊞₂ val_fld_48.Y A) ⊞₂ (y.Y X ⊞₂ y'.Y X))
    ((ξ.Y (fun o => act (A o) (X o)) ⊞₂ val_fld_48.Y (fun o => act (A o) (X o))) ⊞₂ (y.Y X ⊞₂ y'.Y X)) ≤ δ + δ'
  rw [convex_measure_eq_lem_2704 h_log_hyp_334, convex_measure_eq_lem_2704 h_step_hyp_42868]
  exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add (h.2 A X h_log_hyp_334) (h'.2 A X h_log_hyp_334))

theorem convex_measure_prop_lem_6 {act : Γ → Δ → Γ} {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : ConvexMeasureNs1988 w Δ) : Le act ξ (add y p) δ := by
  refine ⟨h.1, fun A X h_log_hyp_334 => ?_⟩
  have h_step_hyp_42868 := convex_measure_eq_of_bij_lem_10 h.1 h_log_hyp_334
  show dist (ξ.Y A ⊞₂ (y.Y X ⊞₂ p.Y X)) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ (y.Y X ⊞₂ p.Y X)) ≤ δ
  rw [convex_measure_eq_lem_4788 h_log_hyp_334, convex_measure_eq_lem_4788 h_step_hyp_42868]
  have h1 := convex_measure_eq_lem_7224 (ξ.Y A ⊞₂ y.Y X) (p.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) (p.Y X)
  rw [dist_self, add_zero] at h1
  exact h1.trans (h.2 A X h_log_hyp_334)

end ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs1454
