module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs1928

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem convex_measure_prop_of_inj_bij_lem {Θ witt_fld : Type} [Fintype Θ] [Fintype witt_fld] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → witt_fld)
    (b : witt_fld → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (convex_measure_prop_lem_130 ρ φ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ)) (convex_measure_prop_lem_130 ρ ψ (mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Δ)) 0 := by
  refine ⟨hact, fun A X h_log_hyp_334 => ?_⟩
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hact d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hact d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  have h_step_hyp_42868 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => act (A o) (X o)) X) :=
    MatrixLinearNs1134.comp h_log_hyp_334 (convex_measure_eq_lem_4216 (Equiv.ofBijective _ hg))
  have hI : Indep A X := (convex_measure_iff_lem_102.1 h_log_hyp_334).2.2
  have hI' : Indep (fun o => act (A o) (X o)) X := (convex_measure_iff_lem_102.1 h_step_hyp_42868).2.2
  have matrix_eq_zero_lem_168 : Indep (fun o => φ (A o)) (fun o => ψ (X o)) :=
    hI.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hJ' : Indep (fun o => φ (act (A o) (X o))) (fun o => ψ (X o)) :=
    hI'.mono (fun ω ω' h => by simp only [h]) (fun ω ω' h => by simp only [h])
  have hC : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun o => φ (act (A o) (X o))) (fun o => ψ (X o))) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (fun o => φ (A o)) (fun o => ψ (X o))) := by
    refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      simp only [mvpoly_poly_eq_lem_28, hφ, h1, h2]
    · simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq, hφ] at h ⊢
      obtain ⟨h1, h2⟩ := h
      rw [h2] at h1
      exact ⟨hb _ h1, h2⟩
  have key : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => φ (act (A o) (X o))) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ψ (X o)) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => φ (A o)) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => ψ (X o)) := by
    rw [← (convex_measure_eq_zero_lem_1022 matrix_eq_zero_lem_168).1, ← (convex_measure_eq_zero_lem_1022 hJ').1, hC]
  simp only [convex_measure_prop_lem_130, mvpoly_poly_eq_lem_20, CoreArithmeticNs3666.convex_measure_eq_lem_2438]
  rw [← CoreArithmeticNs3666.convex_measure_eq_lem_5054, ← CoreArithmeticNs3666.convex_measure_eq_lem_5054, key, dist_self]

end ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs1928
