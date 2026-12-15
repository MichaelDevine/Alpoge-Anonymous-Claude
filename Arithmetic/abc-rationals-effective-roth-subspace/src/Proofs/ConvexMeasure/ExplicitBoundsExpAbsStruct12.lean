import Proofs.ConvexMeasure.ExplicitBoundsConvexMeasure228
import Proofs.ConvexMeasure.MatrixLinearNs370CoreArithmeticIff
import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130
import Proofs.ConvexMeasure.HeightsBoxConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasurePiNsPiConvexMeasureEq
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.UniformSpace.Uniformizable

open MeasureTheory
noncomputable section
namespace ExplicitBounds
open PlacedTensorLiouville PlacedTensorLiouville.Heights

def ExpAbsStruct12 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_228)
  (z : σ → ℝ) (π : ℝ), IsConvexMeasureLePred44 Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    IsConvexMeasureLePred44 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z
      (π + 2 * N / Real.exp (z α))

def MeasurableExpAbsStruct2 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → convexMeasureDef_228)
  (z : σ → ℝ) (π : ℝ), IsConvexMeasureLePred44 Z z π → ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ,
  IsConvexMeasureLePred44 (convexMeasureDef_582 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

private theorem convex_measure_le_of_measurable_lem_18 {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : A ≃ B) :
    absMeasurableDef μ ν ≤ absMeasurableDef (μ.map e) (ν.map e) := by
  simpa [Measure.map_map Measurable.of_discrete Measurable.of_discrete] using
    discr_measurable_le_lem (μ.map e) (ν.map e) e.symm

private theorem convex_measure_ne_lem_62 {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → ℝ)
    (α : σ) : (Measure.pi fun β => expDef_50 (z β)).map (Equiv.funSplitAt α ℤ) =
      (expDef_50 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => expDef_50 (z b)) := by
  have h := ConvexMeasurePiNs.convex_measure_eq_lem_6690 (fun β => expDef_50 (z β)) α (Subtype.val : {b // b ≠ α} → σ)
    fun b => b.2
  have h' : (Measure.pi fun β => expDef_50 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => expDef_50 (z b) :=
    ConvexMeasurePiNs.convex_measure_eq_lem_1242 _ (Function.Embedding.subtype _)
  rw [(measurePreserving_eval (fun β => expDef_50 (z β)) α).map_eq, h'] at h
  exact h

private theorem exp_abs_exists_lem_2 {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => expDef_50 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => expDef_50 (w b)) (ConvexMeasurePiNs.exp_abs_eq_zero_lem_6 (w b))]
  simp

theorem convex_measure_le_lem_1776 : ExpAbsStruct12 := by
  intro σ _ _ Z z π h α f hf N hN
  have val_fld_4070 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  set P := Measure.pi fun β => expDef_50 (z β)
  set s := Equiv.funSplitAt α ℤ
  set g : (σ → ℤ) → σ → ℤ := fun v => Function.update v α (v α + f v)
  refine ⟨fun β => ?_, ?_⟩
  · rcases eq_or_ne β α with rfl | hβ
    · rw [Function.update_self]
      exact (MatrixLinearNs370.Loc.coreArithmeticDef_34 h.1).comp fun v : σ → ℤ => v β + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hl := measurable_abs_sum_ne_lem h.1
  have h_step_hyp_28838 : convexMeasureDef_236 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (convexMeasureDef_236 Z).map g := by
    rw [convexMeasureDef_236, convexMeasureDef_236, Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    rcases eq_or_ne β α with rfl | hβ <;> simp [g, *]
  have hshift : absMeasurableDef (P.map g) P ≤ 2 * N / Real.exp (z α) := by
    have hsg : (P.map g).map s = (P.map s).map fun c => (c.1 + f (s.symm (0, c.2)), c.2) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext v
      refine Prod.ext ?_ (funext fun b => ?_)
      · simp only [Function.comp_apply, g, s, Equiv.funSplitAt_apply, Function.update_self]
        congr 1
        refine hf fun β hβ => ?_
        simp [Set.mem_compl_singleton_iff.mp hβ]
      · simp [g, s, Function.update_of_ne b.2]
    refine (convex_measure_le_of_measurable_lem_18 _ _ s).trans ?_
    rw [hsg, convex_measure_ne_lem_62]
    have hs := convex_measure_le_lem_4314 (expDef_50 (z α)) (expDef_50 (z α))
      (Measure.pi fun b : {b // b ≠ α} => expDef_50 (z b)) (fun w x => x + f (s.symm (0, w)))
      {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) fun w hw => by
        refine (exp_abs_le_lem_48 (z α) _).trans ?_
        gcongr
        refine hN _ fun β => ?_
        rcases eq_or_ne β α with rfl | hβ
        · simp [s, (Real.exp_pos _).le]
        · simpa [s, hβ] using not_lt.1 fun hb => hw ⟨⟨β, hβ⟩, hb⟩
    rwa [exp_abs_exists_lem_2, add_zero] at hs
  have : IsProbabilityMeasure (convexMeasureDef_236 Z) := by unfold convexMeasureDef_236; infer_instance
  rw [h_step_hyp_28838]
  exact (convex_measure_le_lem_2026 _ _ _).trans (add_le_add ((discr_measurable_le_lem _ _ _).trans h.2) hshift)

theorem convex_measure_eq_lem_6908 : MeasurableExpAbsStruct2 := by
  intro σ _ _ Z z π h α γ coeff_ne_zero_of_val_lem χ
  have key := convex_measure_le_lem_1776 Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr coeff_ne_zero_of_val_lem.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) fun v core_arithmetic_eq_lem_15176 => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_15176 γ) (abs_nonneg _)
  rw [Real.exp_sub, ← mul_div_assoc, mul_assoc]
  simpa [convexMeasureDef_582] using key

end ExplicitBounds
