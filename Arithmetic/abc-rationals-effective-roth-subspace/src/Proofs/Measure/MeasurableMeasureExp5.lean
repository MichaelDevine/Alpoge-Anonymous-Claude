import Proofs.Measure.MeasureZmodNnreal
import Proofs.Measure.MeasureZmodPrime48
import Proofs.Measure.MeasurableMeasureEnnreal
import Proofs.Measure.MeasurableMeasureIntegralLe8
import Proofs.Measure.MeasurableMeasureFilterEq6
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.AlexandrovDiscrete
import Mathlib.Topology.UniformSpace.Uniformizable

open MeasureTheory
noncomputable section
namespace aux_sym_4781
open aux_sym_4249 aux_sym_4249.AuxNs1028

def expDef_72 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_3536)
  (z : σ → ℝ) (π : ℝ), measureDef_6 Z z π →
  ∀ (α : σ) (f : (σ → ℤ) → ℤ), DependsOn f ({α}ᶜ : Set σ) → ∀ N : ℝ,
    (∀ v : σ → ℤ, (∀ β, |(v β : ℝ)| ≤ Real.exp (z β)) → |(f v : ℝ)| ≤ N) →
    measureDef_6 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) z
      (π + 2 * N / Real.exp (z α))

def expDef_71 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → auxDef_3536)
  (z : σ → ℝ) (π : ℝ), measureDef_6 Z z π → ∀ (α γ : σ), α ≠ γ → ∀ χ : ℤ,
  measureDef_6 (auxDef_9074 Z α γ 1 χ) z (π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α))

private theorem le_of_measurable_measure_lem_5 {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
    [DiscreteMeasurableSpace A] [DiscreteMeasurableSpace B] (μ ν : Measure A)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (e : A ≃ B) :
    aux_sym_5955 μ ν ≤ aux_sym_5955 (μ.map e) (ν.map e) := by
  simpa [Measure.map_map Measurable.of_discrete Measurable.of_discrete] using
    aux_le_lem_1140 (μ.map e) (ν.map e) e.symm

private theorem measure_prod_ne_lem_2 {σ : Type} [Fintype σ] [DecidableEq σ] (z : σ → ℝ)
    (α : σ) : (Measure.pi fun β => aux_decl_805 (z β)).map (Equiv.funSplitAt α ℤ) =
      (aux_decl_805 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => aux_decl_805 (z b)) := by
  have h := AuxNs4295.measure_prod_lem (fun β => aux_decl_805 (z β)) α (Subtype.val : {b // b ≠ α} → σ)
    fun b => b.2
  have h' : (Measure.pi fun β => aux_decl_805 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => aux_decl_805 (z b) :=
    AuxNs4295.measure_eq_lem_5 _ (Function.Embedding.subtype _)
  rw [(measurePreserving_eval (fun β => aux_decl_805 (z β)) α).map_eq, h'] at h
  exact h

private theorem measure_exp_eq_zero_lem_2 {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => aux_decl_805 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => aux_decl_805 (w b)) (AuxNs4295.exp_eq_zero_lem_12 (w b))]
  simp

theorem aux_lem_13914 : expDef_72 := by
  intro σ _ _ Z z π h α f hf N hN
  have aux_sym_6804 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  set P := Measure.pi fun β => aux_decl_805 (z β)
  set s := Equiv.funSplitAt α ℤ
  set g : (σ → ℤ) → σ → ℤ := fun v => Function.update v α (v α + f v)
  refine ⟨fun β => ?_, ?_⟩
  · rcases eq_or_ne β α with rfl | hβ
    · rw [Function.update_self]
      exact (aux_sym_1256.Loc.aux_decl_151 h.1).comp fun v : σ → ℤ => v β + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have hl := measurable_lem_114 h.1
  have h_step_25479 : measureDef_5 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (measureDef_5 Z).map g := by
    rw [measureDef_5, measureDef_5, Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    rcases eq_or_ne β α with rfl | hβ <;> simp [g, *]
  have hshift : aux_sym_5955 (P.map g) P ≤ 2 * N / Real.exp (z α) := by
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
    refine (le_of_measurable_measure_lem_5 _ _ s).trans ?_
    rw [hsg, measure_prod_ne_lem_2]
    have hs := prod_le_of_measure_lem_5 (aux_decl_805 (z α)) (aux_decl_805 (z α))
      (Measure.pi fun b : {b // b ≠ α} => aux_decl_805 (z b)) (fun w x => x + f (s.symm (0, w)))
      {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) fun w hw => by
        refine (exp_le_lem_349 (z α) _).trans ?_
        gcongr
        refine hN _ fun β => ?_
        rcases eq_or_ne β α with rfl | hβ
        · simp [s, (Real.exp_pos _).le]
        · simpa [s, hβ] using not_lt.1 fun hb => hw ⟨⟨β, hβ⟩, hb⟩
    rwa [measure_exp_eq_zero_lem_2, add_zero] at hs
  have : IsProbabilityMeasure (measureDef_5 Z) := by unfold measureDef_5; infer_instance
  rw [h_step_25479]
  exact (aux_le_lem_5041 _ _ _).trans (add_le_add ((aux_le_lem_1140 _ _ _).trans h.2) hshift)

theorem aux_lem_29931 : expDef_71 := by
  intro σ _ _ Z z π h α γ aux_sym_8036 χ
  have key := aux_lem_13914 Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr aux_sym_8036.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) fun v aux_sym_6589 => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (aux_sym_6589 γ) (abs_nonneg _)
  rw [Real.exp_sub, ← mul_div_assoc, mul_assoc]
  simpa [auxDef_9074] using key

end aux_sym_4781
