import Proofs.Measure.MeasureZmodExp4
import Proofs.Measure.MeasurableMeasureNnreal
import Proofs.Measure.MeasurableMeasureEnnreal

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.aux_sym_384
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E

namespace AuxNs4626
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def auxDef_2304 (α : σ) (f : (σ → ℤ) → ℤ) (v : σ → ℤ) : σ → ℤ := Function.update v α (v α + f v)
def auxDef_228 (α : σ) (x : σ → ℤ) : ℤ × ({b // b ≠ α} → ℤ) := (x α, fun b => x b)
def auxDef_3354 (α : σ) (c : ℤ × ({b // b ≠ α} → ℤ)) : σ → ℤ :=
  fun β => if hβ : β = α then c.1 else c.2 ⟨β, hβ⟩
def aux_sym_3825 (α : σ) (f : (σ → ℤ) → ℤ) (c : ℤ × ({b // b ≠ α} → ℤ)) : ℤ × ({b // b ≠ α} → ℤ) :=
  (c.1 + f (auxDef_3354 α (0, c.2)), c.2)

theorem aux_eq_lem_15473 (α : σ) (x : σ → ℤ) : auxDef_3354 α (auxDef_228 α x) = x := by
  funext β
  by_cases hβ : β = α
  · subst hβ
    simp [auxDef_3354, auxDef_228]
  · simp [auxDef_3354, auxDef_228, hβ]

theorem aux_eq_lem_6431 (α : σ) (f : (σ → ℤ) → ℤ) (hf : DependsOn f ({α}ᶜ : Set σ)) (x : σ → ℤ) :
    auxDef_228 α (auxDef_2304 α f x) = aux_sym_3825 α f (auxDef_228 α x) := by
  refine Prod.ext ?_ ?_
  · show auxDef_2304 α f x α = x α + f (auxDef_3354 α (0, fun b => x b))
    rw [auxDef_2304, Function.update_self]
    congr 1
    refine hf fun i hi => ?_
    have hi' : i ≠ α := by simpa using hi
    simp [auxDef_3354, hi']
  · funext b
    show auxDef_2304 α f x b = x b
    rw [auxDef_2304, Function.update_of_ne b.2]

theorem le_of_measure_lem (α : σ) (μ ν : Measure (σ → ℤ)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    aux_sym_5955 μ ν ≤ aux_sym_5955 (μ.map (auxDef_228 α)) (ν.map (auxDef_228 α)) := by
  haveI : IsProbabilityMeasure (μ.map (auxDef_228 α)) :=
      of_measurable_measure_lem_8 Measurable.of_discrete
  haveI : IsProbabilityMeasure (ν.map (auxDef_228 α)) :=
      of_measurable_measure_lem_8 Measurable.of_discrete
  have h := aux_le_lem_1140 (μ.map (auxDef_228 α)) (ν.map (auxDef_228 α)) (auxDef_3354 α)
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  have e : auxDef_3354 α ∘ auxDef_228 α = id := funext fun x => aux_eq_lem_15473 α x
  rwa [e, Measure.map_id, Measure.map_id] at h

theorem measure_prod_ne_lem (z : σ → ℝ) (α : σ) :
    (Measure.pi fun β => aux_decl_805 (z β)).map (auxDef_228 α) =
      (aux_decl_805 (z α)).prod (Measure.pi fun b : {b // b ≠ α} => aux_decl_805 (z b)) := by
  have h := AuxNs4295.measure_prod_lem (fun β => aux_decl_805 (z β)) α
      (Subtype.val : {b // b ≠ α} → σ) fun b => b.2
  have h1 : (Measure.pi fun β => aux_decl_805 (z β)).map (fun x => x α) = aux_decl_805 (z α) :=
    (measurePreserving_eval (fun β => aux_decl_805 (z β)) α).map_eq
  have h2 : (Measure.pi fun β => aux_decl_805 (z β)).map (fun x (b : {b // b ≠ α}) => x b) =
      Measure.pi fun b : {b // b ≠ α} => aux_decl_805 (z b) :=
    AuxNs4295.measure_eq_lem_5 (fun β => aux_decl_805 (z β)) (Function.Embedding.subtype _)
  rw [h1, h2] at h
  exact h

theorem measure_exp_eq_zero_lem {τ : Type} [Fintype τ] (w : τ → ℝ) :
    (Measure.pi fun b => aux_decl_805 (w b)).real {v | ∃ b, Real.exp (w b) < |(v b : ℝ)|} = 0 := by
  have e : {v : τ → ℤ | ∃ b, Real.exp (w b) < |(v b : ℝ)|} =
      ⋃ b, Function.eval b ⁻¹' {x : ℤ | Real.exp (w b) < |(x : ℝ)|} := by
    ext v
    simp
  rw [measureReal_def, e, measure_iUnion_null fun b =>
    Measure.pi_eval_preimage_null (μ := fun b => aux_decl_805 (w b)) (AuxNs4295.exp_eq_zero_lem_12 (w b))]
  simp

end AuxNs4626
open AuxNs4626

theorem aux_lem_22295 : expDef_17 := by
  intro σ _ _ Z z π h α f hf N hN
  have hl := measurable_lem_114 h.1
  have aux_sym_6804 : 0 ≤ N := (abs_nonneg _).trans (hN 0 fun β => by simp [(Real.exp_pos _).le])
  refine ⟨fun β => ?_, ?_⟩
  · by_cases hβ : β = α
    · rw [hβ, Function.update_self]
      exact (aux_sym_1256.Loc.aux_decl_151 h.1).comp fun v : σ → ℤ => v α + f v
    · rw [Function.update_of_ne hβ]
      exact h.1 β
  have h_step_25479 : aux_decl_3 (Function.update Z α fun ω => Z α ω + f fun β => Z β ω) =
      (aux_decl_3 Z).map (auxDef_2304 α f) := by
    unfold aux_decl_3
    rw [Measure.map_map Measurable.of_discrete hl]
    congr 1
    funext ω β
    by_cases hβ : β = α
    · subst hβ
      simp [auxDef_2304]
    · simp [auxDef_2304, Function.update_of_ne hβ]
  haveI : IsProbabilityMeasure (aux_decl_3 Z) := of_measurable_measure_lem_8 hl
  haveI : IsProbabilityMeasure ((aux_decl_3 Z).map (auxDef_2304 α f)) :=
    of_measurable_measure_lem_8 Measurable.of_discrete
  haveI : IsProbabilityMeasure ((Measure.pi fun β => aux_decl_805 (z β)).map (auxDef_2304 α f)) :=
    of_measurable_measure_lem_8 Measurable.of_discrete
  rw [h_step_25479]
  have h1 : aux_sym_5955 ((aux_decl_3 Z).map (auxDef_2304 α f)) ((Measure.pi fun β => aux_decl_805 (z β)).map (auxDef_2304 α f)) ≤ π :=
    (aux_le_lem_1140 _ _ _).trans h.2
  have h2 : aux_sym_5955 ((Measure.pi fun β => aux_decl_805 (z β)).map (auxDef_2304 α f))
      (Measure.pi fun β => aux_decl_805 (z β)) ≤
      2 * N / Real.exp (z α) := by
    refine (le_of_measure_lem α _ _).trans ?_
    have e : ((Measure.pi fun β => aux_decl_805 (z β)).map (auxDef_2304 α f)).map (auxDef_228 α) =
        ((Measure.pi fun β => aux_decl_805 (z β)).map (auxDef_228 α)).map (aux_sym_3825 α f) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      exact funext (aux_eq_lem_6431 α f hf)
    rw [e, measure_prod_ne_lem]
    have hb : (Measure.pi fun b : {b // b ≠ α} => aux_decl_805 (z b)).real
        {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|} = 0 :=
            measure_exp_eq_zero_lem _
    have hs := prod_le_of_measure_lem_5 (aux_decl_805 (z α)) (aux_decl_805 (z α))
        (Measure.pi fun b : {b // b ≠ α} => aux_decl_805 (z b))
      (fun w x => x + f (auxDef_3354 α (0, w))) {w | ∃ b : {b // b ≠ α}, Real.exp (z b) < |(w b : ℝ)|}
      (ε := 2 * N / Real.exp (z α)) (div_nonneg (by linarith) (Real.exp_pos _).le) (by
        intro w hw
        have hw' : ∀ b : {b // b ≠ α}, |(w b : ℝ)| ≤ Real.exp (z b) :=
            fun b => not_lt.1 fun hb => hw ⟨b, hb⟩
        have hfw := hN (auxDef_3354 α (0, w)) fun β => by
          by_cases hβ : β = α
          · subst hβ
            simp [auxDef_3354, (Real.exp_pos _).le]
          · simpa [auxDef_3354, hβ] using hw' ⟨β, hβ⟩
        refine (exp_le_lem_349 (z α) (f (auxDef_3354 α (0, w)))).trans ?_
        gcongr)
    rw [hb, add_zero] at hs
    exact hs
  exact (aux_le_lem_5041 _ _ _).trans (add_le_add h1 h2)

end aux_sym_5167.E.aux_sym_384
