module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesBasicConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs2160ConvexMeasure836

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

namespace PolynomialRingsNs52

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ}

namespace ConvexMeasureNs1946

theorem convex_measure_eq_of_bij_lem_18 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) :
    CoreArithmeticNs118 fun p : Γ × Δ => act p.1 p.2 := by
  classical
  intro c
  have e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hb d).2 c).choose, d), ((hb d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        have : ((hb d).2 c).choose = a := (hb d).1 (((hb d).2 c).choose_spec.trans h.symm)
        simp [this]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

theorem convex_measure_eq_of_bij_lem_10 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : towerBound → Γ}
    {X : towerBound → Δ} (h_log_hyp_334 : MatrixLinearNs1134 fun o => (A o, X o)) : MatrixLinearNs1134 fun o => (act (A o) (X o), X o) := by
  have hbij : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine ⟨fun p p' hpp => ?_, fun q => ?_⟩
    · simp only [Prod.mk.injEq] at hpp
      obtain ⟨h1, h2⟩ := hpp
      obtain ⟨a, d⟩ := p
      obtain ⟨a', d'⟩ := p'
      simp only at h1 h2
      subst h2
      rw [(hb d).1 h1]
    · obtain ⟨a, ha⟩ := (hb q.2).2 q.1
      exact ⟨(a, q.2), by simp [ha]⟩
  exact convex_measure_eq_lem_5558 (convex_measure_eq_lem_4216 (Equiv.ofBijective _ hbij)) _ h_log_hyp_334

end ConvexMeasureNs1946

theorem convex_measure_prop_of_inj_lem_18 {act : Γ → Δ → Γ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (matrix_linear_exists_lem_288 : IsInjNeZeroPred ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} {ξ : Fin k → ConvexMeasureNs1988 w Γ} {y : Fin k → ConvexMeasureNs1988 w Δ}
    {δ o : ℝ} (h : ∀ v, Le act (ξ v) (y v) δ) (hξ : ∀ v, WittSubspaceNs982 (ξ v) (R / t) o) (hy : ∀ v, WittSubspaceNs982 (y v) (R' / t) o) :
    Le act (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R ξ) (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R' y) (δ + 20 * o + 100 / t) := by
  classical
  refine ⟨(h ⟨0, hk⟩).1, ?_⟩
  intro A X h_log_hyp_334
  have hb := (h ⟨0, hk⟩).1
  have matrix_eq_lem_2288 := ConvexMeasureNs1946.convex_measure_eq_of_bij_lem_18 hb
  have h_step_hyp_50452 := ConvexMeasureNs1946.convex_measure_eq_of_bij_lem_10 hb h_log_hyp_334
  have hA : MatrixLinearNs1134 A := convex_measure_eq_lem_5558 matrix_linear_eq_lem_9628 _ h_log_hyp_334
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := hξ ⟨0, hk⟩ A hA
    exact dist_nonneg.trans hu
  set IsSchemesCurvesNeZeroPred10 : Fin k → ConvexMeasureNs1988 w (Γ × Δ) := fun v =>
    add (tensorLiouvilleDef_10 Prod.fst matrix_linear_eq_lem_9628 (ξ v)) (tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380 (y v)) with hzs
  set zs' : Fin k → ConvexMeasureNs1988 w (Γ × Δ) := fun v =>
    add (tensorLiouvilleDef_10 (fun p : Γ × Δ => act p.1 p.2) matrix_eq_lem_2288 (ξ v)) (tensorLiouvilleDef_10 Prod.snd matrix_linear_eq_lem_9380 (y v)) with h_step_hyp_2148
  have hN : ∀ v, MatrixLinearExpansionNs (IsSchemesCurvesNeZeroPred10 v) (zs' v) δ := fun v W hW => (h v).2 _ _ hW
  have hC := MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem hν matrix_linear_exists_lem_288 hk ht (R + R') hN (mvpoly_poly_eq_lem_28 A X) h_log_hyp_334
  have heq : (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t (R + R') zs').Y (mvpoly_poly_eq_lem_28 A X) =
      (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t (R + R') IsSchemesCurvesNeZeroPred10).Y (mvpoly_poly_eq_lem_28 (fun o => act (A o) (X o)) X) := rfl
  have h1 := ConvexMeasureNs2160.convex_measure_prop_of_inj_lem_4 hν matrix_linear_exists_lem_288 hk ht hξ hy (B := A) (X := X) h_log_hyp_334
  have h2 := ConvexMeasureNs2160.convex_measure_prop_of_inj_lem_4 hν matrix_linear_exists_lem_288 hk ht hξ hy (B := fun o => act (A o) (X o)) (X := X) h_step_hyp_50452
  rw [heq] at hC
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
  calc _ ≤ dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R ξ).Y A ⊞₂ (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R' y).Y X)
          ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t (R + R') IsSchemesCurvesNeZeroPred10).Y (mvpoly_poly_eq_lem_28 A X)) +
        dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t (R + R') IsSchemesCurvesNeZeroPred10).Y (mvpoly_poly_eq_lem_28 A X))
          ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t (R + R') IsSchemesCurvesNeZeroPred10).Y (mvpoly_poly_eq_lem_28 (fun o => act (A o) (X o)) X)) +
        dist ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t (R + R') IsSchemesCurvesNeZeroPred10).Y (mvpoly_poly_eq_lem_28 (fun o => act (A o) (X o)) X))
          ((polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R ξ).Y (fun o => act (A o) (X o)) ⊞₂ (polynomial_rings_mem_of_has_deriv_deriv_lem hν pt t R' y).Y X) :=
        dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 44 / t) + (δ + 2 / t) + (4 * o + 44 / t) := by
        rw [dist_comm] at h2
        gcongr
    _ ≤ δ + 20 * o + 100 / t := by
        have e1 : (44 : ℝ) / t = 44 * (1 / t) := by ring
        have e2 : (2 : ℝ) / t = 2 * (1 / t) := by ring
        have matrix_linear_eq_lem_9940 : (100 : ℝ) / t = 100 * (1 / t) := by ring
        rw [e1, e2, matrix_linear_eq_lem_9940]
        nlinarith

end PolynomialRingsNs52

end ArtinDedekindLSeries
