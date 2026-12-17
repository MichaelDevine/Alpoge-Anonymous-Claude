import Proofs.Convex.ConvexMeasureMvpolyEq
import Proofs.Measure.MeasureMvpolyEventuallyDefs
import Proofs.Measure.MeasureMvpolyComplex6

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs1760

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X (n + 1)} {a : AuxStruct22 (n + 1)}

theorem aux_ne_zero_lem_248 (aux_sym_9445 : AuxNs4989) (hU : U.mvpolyEvalDef_9) : ∀ᵐ a : AuxStruct22 (n + 1), (U.slice a).Δ ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := eval_ne_zero_lem_2 hU.1
  have hd : Differentiable ℂ fun a : AuxStruct22 (n + 1) => MvPolynomial.eval (aux_sym_38 a (Fin.tail ξ)) U.Δ :=
    (complex_deriv_of_mvpoly_lem_6 U.Δ).comp (complex_deriv_lem_71 _)
  have h0 := (aux_sym_9445 (n + 1) univ _ isOpen_univ isPreconnected_univ hd.differentiableOn
    ⟨Pi.single 0 (ξ 0), mem_univ _, by rwa [aux_eq_lem_10412]⟩).2.1
  refine measure_mono_null (fun a ha => ?_) h0
  have ha' : (U.slice a).Δ = 0 := not_not.1 ha
  refine ⟨mem_univ _, ?_⟩
  rw [← eval_eq_lem_47, ha', map_zero]

theorem aux_lem_4543 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).mvpolyEvalDef_9 := by
  obtain ⟨hp, -, -, hloc, -⟩ := sh _ X U hU
  have hsub : (U.slice a).Ω ⊆ U.Ω := fun x hx => hx.1
  have hg : Continuous (aux_sym_38 a) := (complex_deriv_lem_17 a).continuous
  refine of_mvpoly_eventually_lem ha (fun x hx => ?_) ?_ fun z hz => ?_
  · rw [eval_eq_lem_47, ((aux_iff_lem_1057 U a x).1 hx).2]
    exact hU.2.1 x hx.1
  · exact continuousOn_pi.2 fun i => (continuousOn_pi.1 hp i.succ).mono hsub
  · rw [eval_eq_lem_47] at hz
    obtain ⟨r, hr, σ, -, hσ, hb⟩ := mvpoly_dist_ne_zero_lem_2 sh hU hz
    refine ⟨Fin U.aux_sym_377, inferInstance, aux_sym_38 a ⁻¹' ball (aux_sym_38 a z) r, fun i => σ i ∘ aux_sym_38 a,
      isOpen_ball.preimage hg, mem_ball_self hr, fun i => aux_lem_14977 U a (hσ i), fun i ζ hζ => ?_,
      fun ζ hζ => ?_⟩
    · filter_upwards [nhdsWithin_mono _ hsub (hloc _ _ (hσ i) _ hζ), self_mem_nhdsWithin] with x hx hx'
      rw [Function.comp_apply, ((aux_iff_lem_1057 U a x).1 hx').2, hx]
    · rw [aux_eq_lem_2096]
      exact hb _ hζ

theorem aux_eq_lem_2165 (sh : mvpolyComplexDerivDef_4) (hU : U.mvpolyEvalDef_9) (ha : (U.slice a).Δ ≠ 0) : (U.slice a).aux_sym_377 = U.aux_sym_377 := by
  obtain ⟨z, hz⟩ := eval_ne_zero_lem_2 ha
  rw [← (sh _ X _ (aux_lem_4543 sh hU ha)).2.1 z hz, aux_eq_lem_2096]
  exact (sh _ X U hU).2.1 _ (by rwa [eval_eq_lem_47] at hz)

end AuxNs1760

end aux_sym_5167.aux_sym_7962.AuxNs362
