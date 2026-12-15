import Proofs.ConvexMeasure.EConvexMeasureStruct124Part2
import Proofs.ConvexMeasure.ConvexMeasureNs106ConvexMeasureMeasurable
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.ConvexMeasureNs106
open PlacedTensorLiouville PlacedTensorLiouville.Heights Arithmetic2.E

namespace ConvexMeasureNs1456
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def convexMeasureDef_158 (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
def convexMeasureDef_46 (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
def convexMeasureDef_214 (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ :=
  fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
def convexMeasureDef_306 (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (convexMeasureDef_214 α (0, c.2)), c.2)

theorem convex_measure_eq_lem_7168 (α : σ) (x : σ → ℤ) : convexMeasureDef_214 α (convexMeasureDef_46 α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [convexMeasureDef_214, convexMeasureDef_46]
  · simp [convexMeasureDef_214, convexMeasureDef_46, hβ]

theorem convex_measure_eq_lem_2938 (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    convexMeasureDef_46 α (convexMeasureDef_158 α f x) = convexMeasureDef_306 α f (convexMeasureDef_46 α x) := by
  refine Prod.ext ?_ ?_
  · show convexMeasureDef_158 α f x α = x α + f (convexMeasureDef_214 α (0, fun b => x b))
    rw [convexMeasureDef_158, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [convexMeasureDef_214, hi']
  · funext b
    show convexMeasureDef_158 α f x b = x b
    rw [convexMeasureDef_158, Function.update_of_ne b.2]

theorem convex_measure_le_lem_404 (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    absMeasurableDef μ ν ≤ absMeasurableDef (μ.map (convexMeasureDef_46 α)) (ν.map (convexMeasureDef_46 α)) := by
  haveI : IsProbabilityMeasure (μ.map (convexMeasureDef_46 α)) :=
      convex_measure_prop_of_measurable_lem_118 Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (convexMeasureDef_46 α)) :=
      convex_measure_prop_of_measurable_lem_118 Measurable.of_discrete
  have h := discr_measurable_le_lem (μ.map (convexMeasureDef_46 α)) (ν.map (convexMeasureDef_46 α)) (convexMeasureDef_214 α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : convexMeasureDef_214 α ∘ convexMeasureDef_46 α = id := funext fun x => convex_measure_eq_lem_7168 α x
  rwa [e, Measure.map_id, Measure.map_id] at h

theorem convex_measure_ne_lem_44 (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => expDef_50 (z β)).map (convexMeasureDef_46 α) =
      (expDef_50 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => expDef_50 (z b)) := by
  have h := ConvexMeasurePiNs.convex_measure_eq_lem_6690 (fun β => expDef_50 (z β)) α
      (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => expDef_50 (z β)).map (fun x => x α) = expDef_50 (z α) :=
    (measurePreserving_eval (fun β => expDef_50 (z β)) α).map_eq
  have h2 : (Measure.pi fun β => expDef_50 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => expDef_50 (z b) :=
    ConvexMeasurePiNs.convex_measure_eq_lem_1242 (fun β => expDef_50 (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h

theorem exp_abs_exists_lem {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => expDef_50 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => expDef_50 (w b)) (ConvexMeasurePiNs.exp_abs_eq_zero_lem_6 (w b))]
  simp

end ConvexMeasureNs1456
open ConvexMeasureNs1456

theorem convex_measure_eq_lem_5036 : ExpAbsStruct2 := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := measurable_abs_sum_ne_lem h.1
  have val_fld_4070 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (MatrixLinearNs370.Loc.coreArithmeticDef_34 h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have h_step_hyp_28838 : schemes_curves_eq_lem_2 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (schemes_curves_eq_lem_2 Z).map (convexMeasureDef_158 α f) := by
    unfold schemes_curves_eq_lem_2
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [convexMeasureDef_158]
    · simp [convexMeasureDef_158, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (schemes_curves_eq_lem_2 Z) := convex_measure_prop_of_measurable_lem_118 hl
  haveI : IsProbabilityMeasure ((schemes_curves_eq_lem_2 Z).map (convexMeasureDef_158 α f)) :=
    convex_measure_prop_of_measurable_lem_118 Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => expDef_50 (z β)).map (convexMeasureDef_158 α f)) :=
    convex_measure_prop_of_measurable_lem_118 Measurable.of_discrete
  rw [h_step_hyp_28838]
  have h1 : absMeasurableDef ((schemes_curves_eq_lem_2 Z).map (convexMeasureDef_158 α f)) ((Measure.pi fun β => expDef_50 (z β)).map (convexMeasureDef_158 α f)) ≤ π :=
    (discr_measurable_le_lem _ _ _).trans h.2
  have h2 : absMeasurableDef ((Measure.pi fun β => expDef_50 (z β)).map (convexMeasureDef_158 α f))
      (Measure.pi fun β => expDef_50 (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (convex_measure_le_lem_404 α _ _).trans ?_
    have e : ((Measure.pi fun β => expDef_50 (z β)).map (convexMeasureDef_158 α f)).map (convexMeasureDef_46 α) =
        ((Measure.pi fun β => expDef_50 (z β)).map (convexMeasureDef_46 α)).map (convexMeasureDef_306 α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (convex_measure_eq_lem_2938 α f hf)
    rw [e, convex_measure_ne_lem_44]
    have hb : (Measure.pi fun b : {b // b ≠ α} => expDef_50 (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 :=
            exp_abs_exists_lem _
    have hs := convex_measure_le_lem_4314 (expDef_50 (z α)) (expDef_50 (z α))
        (Measure.pi fun b : {b // b ≠ α} => expDef_50 (z b))
      (fun w x => x + f (convexMeasureDef_214 α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) :=
            fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (convexMeasureDef_214 α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [convexMeasureDef_214, (Real.exp_pos _).le]
          · simpa [convexMeasureDef_214, hβ] using hw' ⟨β, hβ⟩
        refine (exp_abs_le_lem_48 (z α) (f (convexMeasureDef_214 α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (convex_measure_le_lem_2026 _ _ _).trans (add_le_add h1 h2)

end Arithmetic2.E.ConvexMeasureNs106
