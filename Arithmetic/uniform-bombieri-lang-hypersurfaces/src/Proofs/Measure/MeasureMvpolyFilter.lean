import Proofs.Convex.ConvexMeasureMvpolyEq4
import Proofs.Measure.MeasureComplexEventuallyEq

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs1581

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n}

theorem aux_lem_13055 (hU : U.mvpolyEvalDef_9) {x : X} (hx : x ∈ U.Ω) :
    aux_sym_2191.auxDef_10289 ⟨connectedComponentIn U.Ω x, U.p, U.Δ⟩ := by
  have hK := connectedComponentIn_subset U.Ω x
  refine ⟨of_mvpoly_eventually_lem hU.1 (fun y hy => hU.2.1 y (hK hy)) ((continuous_lem_2 hU).mono hK) fun ξ hξ => ?_,
    isConnected_connectedComponentIn_iff.2 hx⟩
  obtain ⟨r, hr, σ, -, hσ, hb⟩ := mvpoly_dist_ne_zero_lem hU hξ
  have key : ∀ i, ∀ ζ ∈ ball ξ r, ∀ ζ' ∈ ball ξ r, σ i ζ ∈ connectedComponentIn U.Ω x →
      σ i ζ' ∈ connectedComponentIn U.Ω x := fun i ζ hζ ζ' hζ' h => by
    rw [connectedComponentIn_eq h]
    refine ((convex_ball ξ r).isPreconnected.image _ (hσ i).1.2.1).subset_connectedComponentIn
      (mem_image_of_mem _ hζ) ?_ (mem_image_of_mem _ hζ')
    rintro _ ⟨z, hz, rfl⟩
    exact ((hσ i).1.2.2 z hz).1
  have := (hU.2.2.2 ξ).to_subtype
  refine ⟨{i : U.aux_sym_124 ξ // σ i ξ ∈ connectedComponentIn U.Ω x}, inferInstance, ball ξ r, fun i => σ i, isOpen_ball,
    mem_ball_self hr, fun i => ⟨isOpen_ball, (hσ i).1.2.1, fun ζ hζ =>
      ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩⟩,
    fun i ζ hζ => (eventually_nhds_eq_lem_6 hU (hσ i).1 hζ).filter_mono (nhdsWithin_mono _ hK),
    fun ζ hζ => ⟨fun i _ => ⟨key i ξ (mem_ball_self hr) ζ hζ i.2, ((hσ i).1.2.2 ζ hζ).2⟩,
      fun i _ j _ h => Subtype.ext ((hb ζ hζ).injOn (mem_univ _) (mem_univ _) h), fun y hy => ?_⟩⟩
  obtain ⟨i, -, rfl⟩ := (hb ζ hζ).surjOn (show y ∈ U.aux_sym_124 ζ from ⟨hK hy.1, hy.2⟩)
  exact ⟨⟨i, key i ζ hζ ξ (mem_ball_self hr) hy.1⟩, mem_univ _, rfl⟩

end AuxNs1581

theorem aux_lem_27211 : auxDef_4587 := by
  intro aux_sym_9445 n X _ U hU
  have hc : IsPreconnected {ξ : AuxStruct22 n | MvPolynomial.eval ξ U.Δ ≠ 0} := by
    obtain ⟨ξ, hξ⟩ := eval_ne_zero_lem_2 hU.1
    simpa using (aux_sym_9445 n univ _ isOpen_univ isPreconnected_univ (complex_deriv_of_mvpoly_lem_6 U.Δ).differentiableOn
      ⟨ξ, mem_univ _, hξ⟩).2.2
  have hd := fun ξ => AuxNs1581.eq_of_mvpoly_eval_lem_8 hU hc (ξ := ξ)
  refine ⟨AuxNs1581.continuous_lem_2 hU, hd, fun O => AuxNs1581.mem_of_convex_mvpoly_lem hU hd,
    fun O σ h ξ => AuxNs1581.eventually_nhds_eq_lem_6 hU h, AuxNs1581.complex_deriv_iff_lem_4 hU,
    fun f => AuxNs1581.continuous_of_complex_lem_45 hU, fun h_step_54887 f hf aux_sym_8036 => ?_,
    fun x => AuxNs1581.aux_lem_13055 hU⟩
  have h := AuxNs1581.ne_zero_of_complex_lem_2 aux_sym_9445 hU h_step_54887 hf aux_sym_8036
  exact ⟨h, AuxNs1581.measure_eq_zero_of_complex_lem_3 aux_sym_9445 hU hf h⟩

end aux_sym_5167.aux_sym_7962.AuxNs362
