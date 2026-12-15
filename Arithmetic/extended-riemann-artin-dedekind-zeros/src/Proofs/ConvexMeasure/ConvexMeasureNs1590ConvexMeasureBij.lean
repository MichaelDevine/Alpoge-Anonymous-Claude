module
public import Proofs.MatrixLinear.ArtinDedekindLSeriesRelationsMatrix26

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs1590

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]


theorem convex_measure_prop_of_bij_lem_12 {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {E : towerBound → Γ'} (h : MatrixLinearNs1134 E) {f : Γ' → Δ'}
    (hf : Function.Bijective f) : MatrixLinearNs1134 (f ∘ E) :=
  h.comp (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_lem_4216 (Equiv.ofBijective f hf))

theorem convex_measure_prop_lem_464 (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : towerBound → Γ} {X : towerBound → Δ}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) : ∃ U : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 A U) X) := by
  obtain ⟨U, hU, hi⟩ := sum_eq_zero_of_submodule_card_lem Φ h.1
  have h3 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 A X)) := convex_measure_iff_lem_102.2 ⟨hU, h, hi⟩
  exact ⟨U, convex_measure_prop_of_bij_lem_12 h3 (f := fun x => ((x.2.1, x.1), x.2.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.1.2, x.1.1, x.2), fun _ => rfl, fun _ => rfl⟩)⟩

theorem convex_measure_prop_lem_1550 (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : towerBound → Γ} {X : towerBound → Δ}
    (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) : ∃ U : towerBound → Φ, MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A (mvpoly_poly_eq_lem_28 X U)) := by
  obtain ⟨U, hU, hi⟩ := sum_eq_zero_of_submodule_card_lem Φ h.1
  have h3 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 U (mvpoly_poly_eq_lem_28 A X)) := convex_measure_iff_lem_102.2 ⟨hU, h, hi⟩
  exact ⟨U, convex_measure_prop_of_bij_lem_12 h3 (f := fun x => (x.2.1, x.2.2, x.1))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩)⟩

theorem convex_measure_eq_of_bij_lem_4 {Γ' : Type} [Fintype Γ'] {act : Γ' → Δ → Γ'}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : towerBound → Γ'} {X : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 A X)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o => act (A o) (X o)) X) := by
  refine convex_measure_prop_of_bij_lem_12 h (f := fun p : Γ' × Δ => (act p.1 p.2, p.2)) ⟨?_, ?_⟩
  · rintro ⟨a, d⟩ ⟨a', d'⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    rw [(hb d).1 h1]
  · rintro ⟨c, d⟩
    obtain ⟨a, ha⟩ := (hb d).2 c
    exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩

omit [Fintype Γ] [Fintype Δ] in
theorem convex_measure_le_lem_968 {Γ' : Type} (Z : towerBound → Γ') (u u' : w.A.M.F) : dist (absDef_484 Z u) (absDef_484 Z u') ≤ dist u u' := by
  simpa [absDef_484] using (CoreArithmeticNs176.convex_measure_exists_lem_332 ((closed_abs_eq_lem_2 Z).1.convex_measure_eq_of_closed_lem (closed_abs_eq_lem_2 Z).2)).dist_le_mul u u'

omit [Fintype Γ] [Fintype Δ] in
theorem convex_measure_eq_of_bij_lem_20 {h_step_hyp_41042 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => h_step_hyp_41042 a d)
    (A : towerBound → Γ) (X : towerBound → Δ) (u : w.A.M.F) :
    absDef_484 (mvpoly_poly_eq_lem_28 X fun o => h_step_hyp_41042 (A o) (X o)) u = absDef_484 (mvpoly_poly_eq_lem_28 X A) u := by
  refine convex_measure_eq_lem_4194 (fun o o' e => ?_) (fun o o' e => ?_) u
  · simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by rw [e.1, e.2]⟩
  · simp only [Prod.mk.injEq] at e ⊢
    refine ⟨e.1, (h₀ (X o)).1 ?_⟩
    simp only
    rw [e.2, e.1]

theorem convex_measure_prop_of_bij_lem_10 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {h_step_hyp_41042 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => h_step_hyp_41042 a d) (hfst : ∀ p d, (act p d).1 = h_step_hyp_41042 p.1 d)
    {ξ : ConvexMeasureNs1988 w (Γ × Φ)} {y : ConvexMeasureNs1988 w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le h_step_hyp_41042 (push ξ) y δ := by
  refine ⟨h₀, fun A X h_log_hyp_334 => ?_⟩
  obtain ⟨U, hU⟩ := convex_measure_prop_lem_464 Φ h_log_hyp_334
  obtain ⟨hAU, hX, hi⟩ := convex_measure_iff_lem_102.1 hU
  have h_step_hyp_18170 : (fun o => act (mvpoly_poly_eq_lem_28 A U o) (X o)) =
      mvpoly_poly_eq_lem_28 (fun o => h_step_hyp_41042 (A o) (X o)) (fun o => (act (A o, U o) (X o)).2) :=
    funext fun o => Prod.ext (hfst _ _) rfl
  have hU' := convex_measure_eq_of_bij_lem_4 h.1 hU
  rw [h_step_hyp_18170] at hU'
  obtain ⟨h_step_hyp_38912, -, hi'⟩ := convex_measure_iff_lem_102.1 hU'
  have hd := h.2 (mvpoly_poly_eq_lem_28 A U) X hU
  rw [h_step_hyp_18170] at hd
  have prop_fld_2348 : ConvexMeasureConeNs14 (y.Y X) := convex_measure_mem_lem_406 w.A.prod (y.mean X hX)
  have p1 := convex_measure_eq_lem_5218 hi.symm (fun _ _ e => congrArg Prod.fst e) prop_fld_2348 (y.fix X hX) (ξ.fix _ hAU)
  have p2 := convex_measure_eq_lem_5218 hi'.symm (fun _ _ e => congrArg Prod.fst e) prop_fld_2348 (y.fix X hX) (ξ.fix _ h_step_hyp_38912)
  rw [convex_measure_eq_of_bij_lem_20 h₀] at p2
  rw [matrix_linear_eq_lem_12342 ξ A U hAU, matrix_linear_eq_lem_12342 ξ _ _ h_step_hyp_38912, convex_measure_eq_lem_5090 _ (y.Y X), convex_measure_eq_lem_5090 _ (y.Y X), ← p1, ← p2]
  refine (convex_measure_le_lem_968 _ _ _).trans ?_
  rw [convex_measure_eq_lem_5090 (y.Y X), convex_measure_eq_lem_5090 (y.Y X)]
  exact hd

theorem convex_measure_prop_lem_1648 {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {h_step_hyp_41042 : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = h_step_hyp_41042 a p.1) {ξ : ConvexMeasureNs1988 w Γ} {y : ConvexMeasureNs1988 w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le h_step_hyp_41042 ξ (push y) δ := by
  have h₀ : ∀ d, Function.Bijective fun a => h_step_hyp_41042 a d := fun d => by
    obtain ⟨φ⟩ := ‹Nonempty Φ›
    simpa only [hsnd] using h.1 (d, φ)
  refine ⟨h₀, fun A X h_log_hyp_334 => ?_⟩
  obtain ⟨U, hU⟩ := convex_measure_prop_lem_1550 Φ h_log_hyp_334
  obtain ⟨hA, h_le_hyp_10292, hi⟩ := convex_measure_iff_lem_102.1 hU
  have hact : (fun o => act (A o) (mvpoly_poly_eq_lem_28 X U o)) = fun o => h_step_hyp_41042 (A o) (X o) :=
    funext fun o => hsnd _ _
  have hU' := convex_measure_eq_of_bij_lem_4 h.1 hU
  rw [hact] at hU'
  obtain ⟨hA', -, hi'⟩ := convex_measure_iff_lem_102.1 hU'
  have hd := h.2 A (mvpoly_poly_eq_lem_28 X U) hU
  rw [hact] at hd
  have p1 := convex_measure_eq_lem_5218 hi (fun _ _ e => congrArg Prod.fst e) (convex_measure_mem_lem_406 w.A.prod (ξ.mean A hA)) (ξ.fix A hA)
    (y.fix _ h_le_hyp_10292)
  have p2 := convex_measure_eq_lem_5218 hi' (fun _ _ e => congrArg Prod.fst e) (convex_measure_mem_lem_406 w.A.prod (ξ.mean _ hA'))
    (ξ.fix _ hA') (y.fix _ h_le_hyp_10292)
  have e : ∀ u : w.A.M.F, absDef_484 (mvpoly_poly_eq_lem_28 (fun o => h_step_hyp_41042 (A o) (X o)) X) u = absDef_484 (mvpoly_poly_eq_lem_28 A X) u := by
    intro u
    rw [convex_measure_eq_lem_4194 (Z' := mvpoly_poly_eq_lem_28 X fun o => h_step_hyp_41042 (A o) (X o)) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩), convex_measure_eq_of_bij_lem_20 h₀,
      convex_measure_eq_lem_4194 (Z := mvpoly_poly_eq_lem_28 X A) (Z' := mvpoly_poly_eq_lem_28 A X) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩)]
  rw [e] at p2
  rw [matrix_linear_eq_lem_12342 y X U h_le_hyp_10292, ← p1, ← p2]
  exact (convex_measure_le_lem_968 _ _ _).trans hd

theorem convex_measure_prop_of_bij_lem_14 {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {h_step_hyp_41042 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => h_step_hyp_41042 a d)
    (hfst : ∀ p r, (act p r).1 = h_step_hyp_41042 p.1 r.1) {ξ : ConvexMeasureNs1988 w (Γ × Φ)} {y : ConvexMeasureNs1988 w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le h_step_hyp_41042 (push ξ) (push y) δ :=
  convex_measure_prop_lem_1648 (act := fun a r => h_step_hyp_41042 a r.1) (fun _ _ => rfl)
    (convex_measure_prop_of_bij_lem_10 (h_step_hyp_41042 := fun a r => h_step_hyp_41042 a r.1) (fun r => h₀ r.1) hfst h)

end ArtinDedekindLSeries.PolynomialRingsNs52.ConvexMeasureNs1590
