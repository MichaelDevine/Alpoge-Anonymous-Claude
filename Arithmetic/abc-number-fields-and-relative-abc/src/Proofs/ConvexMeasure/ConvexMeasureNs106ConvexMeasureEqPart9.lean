import Proofs.ConvexMeasure.EConvexMeasureStruct124Part2
import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEq

open MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
namespace Arithmetic2.E.ConvexMeasureNs106
open PlacedTensorLiouville PlacedTensorLiouville.Heights PlacedTensorLiouville.Heights.ConvexMeasureIndexNs

theorem convex_measure_eq_lem_5208 {ρ : Type} {Z : ρ → convexMeasureDef_52} {I : Finset CombinatoricsGraphNs16}
    (h : ∀ α, DependsOn (Z α) (I : Set CombinatoricsGraphNs16)) :
    DependsOn (fun ω α => Z α ω) (I : Set CombinatoricsGraphNs16) := by
  intro x y hxy
  exact funext fun α => h α hxy

theorem convex_measure_eq_of_measurable_disjoint_lem {Γ Δ : Type} [MeasurableSpace Γ] [MeasurableSpace Δ]
    [DiscreteMeasurableSpace Γ]
    [DiscreteMeasurableSpace Δ] [Countable Γ] [Countable Δ] {f : towerBound → Γ} {g : towerBound → Δ}
    {I I' : Finset CombinatoricsGraphNs16}
    (hf : DependsOn f (I : Set CombinatoricsGraphNs16)) (hg : DependsOn g (I' : Set CombinatoricsGraphNs16)) (hd : Disjoint I I') :
    CoreArithmeticInjNs2.map (fun ω => (f ω, g ω)) = (CoreArithmeticInjNs2.map f).prod (CoreArithmeticInjNs2.map g) :=
  (convex_measure_prop_of_measurable_lem_78 (PlacedTensorLiouville.MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 hf hg hd)).map_prod_eq_prod_map_map
    (measurable_eq_lem_70 ⟨I, hf⟩).aemeasurable (measurable_eq_lem_70 ⟨I', hg⟩).aemeasurable

theorem convex_measure_eq_lem_5542 {σ τ : Type} [Fintype σ] [Fintype τ] (IsArtinGaloisMemPred14 : towerBound → σ → ℤ)
    (IsMatrixLinearExistsPred544 IsFinrankSumSubmoduleIffPred : towerBound → τ → ℤ) (w N : τ → ℝ)
    (h_step_hyp_60890 : Loc IsArtinGaloisMemPred14) (val_fld_2586 : Loc IsMatrixLinearExistsPred544) (h_step_hyp_14250 : Loc IsFinrankSumSubmoduleIffPred) (hN : ∀ β, 0 ≤ N β)
    (hind : CoreArithmeticInjNs2.map (fun ω => (IsFinrankSumSubmoduleIffPred ω, (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))) =
      (Measure.pi fun β => expDef_50 (w β)).prod (CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))) :
    absMeasurableDef (CoreArithmeticInjNs2.map fun ω => (IsFinrankSumSubmoduleIffPred ω + IsMatrixLinearExistsPred544 ω, (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)))
             ((Measure.pi fun β => expDef_50 (w β)).prod (CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))) ≤
      (∑ β, 2 * N β / Real.exp (w β)) + CoreArithmeticInjNs2.real {ω | ∃ β, N β < |(IsMatrixLinearExistsPred544 ω β : ℝ)|} := by
  have abelianHeightsDef_64 : Loc fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω) := h_step_hyp_60890.mvpoly_poly_eq_lem_28 val_fld_2586
  have h_step_hyp_11014 : Loc fun ω => (IsFinrankSumSubmoduleIffPred ω, (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)) := h_step_hyp_14250.mvpoly_poly_eq_lem_28 abelianHeightsDef_64
  have hm : (CoreArithmeticInjNs2.map fun ω => (IsFinrankSumSubmoduleIffPred ω + IsMatrixLinearExistsPred544 ω, (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))) =
      ((Measure.pi fun β => expDef_50 (w β)).prod (CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))).map
        (fun c => (c.1 + c.2.2, c.2)) := by
    rw [← hind, Measure.map_map Measurable.of_discrete (measurable_eq_lem_70 h_step_hyp_11014)]
    rfl
  have h_step_hyp_23802 : (CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)).real {v | ∃ β, N β < |(v.2 β : ℝ)|} =
      CoreArithmeticInjNs2.real {ω | ∃ β, N β < |(IsMatrixLinearExistsPred544 ω β : ℝ)|} := by
    rw [map_measureReal_apply (measurable_eq_lem_70 abelianHeightsDef_64) MeasurableSet.of_discrete]
    rfl
  rw [hm, ← h_step_hyp_23802]
  refine convex_measure_le_lem_4314 (Measure.pi fun β => expDef_50 (w β)) (Measure.pi fun β => expDef_50 (w β))
    (CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)) (fun v x => x + v.2) {v | ∃ β, N β < |(v.2 β : ℝ)|}
    (Finset.sum_nonneg fun β _ => by have := hN β; positivity) fun v core_arithmetic_eq_lem_15176 => ?_
  have hv' : ∀ β, |(v.2 β : ℝ)| ≤ N β := fun β => not_lt.1 fun h => core_arithmetic_eq_lem_15176 ⟨β, h⟩
  have e : (Measure.pi fun β => expDef_50 (w β)).map (fun x => x + v.2) =
      Measure.pi fun β => (expDef_50 (w β)).map (· + v.2 β) := by
    rw [← Measure.pi_map_pi (f := fun β (x : ℤ) => x + v.2 β) fun _ =>
        Measurable.of_discrete.aemeasurable]
    rfl
  rw [e]
  refine (sum_le_lem_1118 _ _).trans (Finset.sum_le_sum fun β _ => (exp_abs_le_lem_48 (w β) (v.2 β)).trans ?_)
  gcongr
  exact hv' β

theorem convex_measure_prop_of_abs_lem_10 {σ τ : Type} [Fintype σ] [Fintype τ] (IsArtinGaloisMemPred14 : towerBound → σ → ℤ)
    (IsMatrixLinearExistsPred544 IsFinrankSumSubmoduleIffPred : towerBound → τ → ℤ) (z : σ → ℝ)
    (w N : τ → ℝ) (π π' : ℝ) (h_step_hyp_60890 : Loc IsArtinGaloisMemPred14) (val_fld_2586 : Loc IsMatrixLinearExistsPred544) (h_step_hyp_14250 : Loc IsFinrankSumSubmoduleIffPred) (hN : ∀ β, 0 ≤ N β)
    (hind : CoreArithmeticInjNs2.map (fun ω => (IsFinrankSumSubmoduleIffPred ω, (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))) =
      (Measure.pi fun β => expDef_50 (w β)).prod (CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)))
    (hc : absMeasurableDef (CoreArithmeticInjNs2.map IsArtinGaloisMemPred14) (Measure.pi fun α => expDef_50 (z α)) ≤ π)
    (h_step_hyp_23802 : CoreArithmeticInjNs2.real {ω | ∃ β, N β < |(IsMatrixLinearExistsPred544 ω β : ℝ)|} ≤ π') :
    absMeasurableDef (CoreArithmeticInjNs2.map fun ω i => Sum.elim (IsArtinGaloisMemPred14 ω) (IsFinrankSumSubmoduleIffPred ω + IsMatrixLinearExistsPred544 ω) i)
             (Measure.pi fun i => expDef_50 (Sum.elim z w i)) ≤
      π + π' + ∑ β, 2 * N β / Real.exp (w β) := by
  have abelianHeightsDef_64 : Loc fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω) := h_step_hyp_60890.mvpoly_poly_eq_lem_28 val_fld_2586
  have inj_eq_lem_382 : Loc fun ω => (IsFinrankSumSubmoduleIffPred ω + IsMatrixLinearExistsPred544 ω, (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)) :=
      (h_step_hyp_14250.mvpoly_poly_eq_lem_28 abelianHeightsDef_64).comp fun c => (c.1 + c.2.2, c.2)
  set P := Measure.pi fun β => expDef_50 (w β) with hP
  set g : (τ → ℤ) × ((σ → ℤ) × (τ → ℤ)) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.2.1 c.1 with hg
  set h : (σ → ℤ) × (τ → ℤ) → (σ ⊕ τ → ℤ) := fun c => Sum.elim c.1 c.2 with hh
  have h1 := convex_measure_eq_lem_5542 IsArtinGaloisMemPred14 IsMatrixLinearExistsPred544 IsFinrankSumSubmoduleIffPred w N h_step_hyp_60890 val_fld_2586 h_step_hyp_14250 hN hind
  have h2 := discr_measurable_le_lem (CoreArithmeticInjNs2.map fun ω => (IsFinrankSumSubmoduleIffPred ω + IsMatrixLinearExistsPred544 ω, (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)))
      (P.prod (CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))) g
  have e1 : (CoreArithmeticInjNs2.map fun ω => (IsFinrankSumSubmoduleIffPred ω + IsMatrixLinearExistsPred544 ω, (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))).map g =
      CoreArithmeticInjNs2.map fun ω i => Sum.elim (IsArtinGaloisMemPred14 ω) (IsFinrankSumSubmoduleIffPred ω + IsMatrixLinearExistsPred544 ω) i := by
    rw [Measure.map_map Measurable.of_discrete (measurable_eq_lem_70 inj_eq_lem_382)]
    rfl
  have e2 : (P.prod (CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))).map g = ((CoreArithmeticInjNs2.map IsArtinGaloisMemPred14).prod P).map h := by
    calc (P.prod (CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))).map g
        = ((P.prod (CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω))).map Prod.swap).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.map_map Measurable.of_discrete measurable_swap]
          rfl
      _ = ((CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)).prod P).map
            (fun c : ((σ → ℤ) × (τ → ℤ)) × (τ → ℤ) => Sum.elim c.1.1 c.2) := by
          rw [Measure.prod_swap]
      _ = (((CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)).prod P).map (Prod.map Prod.fst id)).map h := by
          rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
          rfl
      _ = (((CoreArithmeticInjNs2.map fun ω => (IsArtinGaloisMemPred14 ω, IsMatrixLinearExistsPred544 ω)).map Prod.fst).prod (P.map id)).map h := by
          rw [Measure.map_prod_map _ _ Measurable.of_discrete measurable_id]
      _ = ((CoreArithmeticInjNs2.map IsArtinGaloisMemPred14).prod P).map h := by
          rw [Measure.map_id, Measure.map_map measurable_fst (measurable_eq_lem_70 abelianHeightsDef_64)]
          rfl
  have matrix_linear_eq_lem_9940 : Measure.pi (fun i => expDef_50 (Sum.elim z w i)) =
      ((Measure.pi fun α => expDef_50 (z α)).prod P).map h := by
    rw [hh, hP, ConvexMeasurePiNs.convex_measure_eq_lem_4532]
    congr 1
    funext i
    cases i <;> rfl
  have h3 := discr_measurable_le_lem ((CoreArithmeticInjNs2.map IsArtinGaloisMemPred14).prod P) ((Measure.pi fun α => expDef_50 (z α)).prod P) h
  have h4 := convex_measure_le_lem_218 (CoreArithmeticInjNs2.map IsArtinGaloisMemPred14) (Measure.pi fun α => expDef_50 (z α)) P P
  rw [abs_eq_zero_lem_432, add_zero] at h4
  rw [e1, e2] at h2
  rw [matrix_linear_eq_lem_9940]
  have h5 := convex_measure_le_lem_2026 (CoreArithmeticInjNs2.map fun ω i => Sum.elim (IsArtinGaloisMemPred14 ω) (IsFinrankSumSubmoduleIffPred ω + IsMatrixLinearExistsPred544 ω) i)
      (((CoreArithmeticInjNs2.map IsArtinGaloisMemPred14).prod P).map h)
    (((Measure.pi fun α => expDef_50 (z α)).prod P).map h)
  linarith

theorem convex_measure_eq_lem_834 : ExpDisjointAbsStruct4 := by
  intro σ τ _ _ Z z π π' V Y w N I I' hV hd hY IsConvexMeasureExistsPred82 hc hN h_step_hyp_23802
  have derivDef_74 := convex_measure_eq_lem_5208 IsConvexMeasureExistsPred82
  have detDef_12 := convex_measure_eq_lem_5208 hY
  have IsMvpolyPolyDerivEqPred2 := convex_measure_eq_lem_5208 hV.1
  have dA : DependsOn (fun ω => ((fun α => Z α ω), fun β => Y β ω)) (I : Set CombinatoricsGraphNs16) := by
    intro x y hxy
    exact Prod.ext (derivDef_74 hxy) (detDef_12 hxy)
  have hind := convex_measure_eq_of_measurable_disjoint_lem IsMvpolyPolyDerivEqPred2 dA hd.symm
  have hVl : (CoreArithmeticInjNs2.map fun ω β => V β ω) = Measure.pi fun β => expDef_50 (w β) := hV.2
  rw [hVl] at hind
  refine ⟨?_, ?_⟩
  · rintro (α | β)
    · exact hc.1 α
    · exact (MatrixLinearNs370.Loc.mvpoly_poly_eq_lem_28 ⟨I', hV.1 β⟩ ⟨I, hY β⟩).comp fun c => c.1 + c.2
  · have e : schemes_curves_eq_lem_2 (Sum.elim Z fun β ω => V β ω + Y β ω) =
        CoreArithmeticInjNs2.map fun ω i => Sum.elim (fun α => Z α ω) ((fun β => V β ω) + fun β => Y β ω) i := by
      unfold schemes_curves_eq_lem_2
      congr 1
      funext ω i
      cases i <;> rfl
    rw [e]
    exact convex_measure_prop_of_abs_lem_10 (fun ω α => Z α ω) (fun ω β => Y β ω) (fun ω β => V β ω) z w N π π'
        ⟨I, derivDef_74⟩ ⟨I, detDef_12⟩
      ⟨I', IsMvpolyPolyDerivEqPred2⟩ hN hind hc.2 h_step_hyp_23802

end Arithmetic2.E.ConvexMeasureNs106
