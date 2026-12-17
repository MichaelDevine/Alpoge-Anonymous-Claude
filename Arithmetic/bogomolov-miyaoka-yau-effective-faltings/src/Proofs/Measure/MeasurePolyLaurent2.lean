import Proofs.Measure.MeasureIntegralMvpolyEq3

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661
open AuxNs5459 (AuxStruct22)

open AuxNs5222 in
theorem aux_lem_15185 : auxDef_6161 := by
  intro L E A γ ψ a ψ' a' D D' ω hA hc hψ hψ' hr hr'
  obtain ⟨k, φ, b, U, x, hφ, hb, H⟩ := alg_hom_complex_lt_lem_3 E hA hc
  have hU := H.aux_sym_645
  obtain ⟨σ, hσ⟩ : ∃ σ, auxDef_13950 U σ := by
    choose! r hr σ hσ using fun z hz => AuxNs362.dist_eq_lem_52 (x := z) L.aux_sym_8886 hU.1 hz
    exact ⟨σ, fun z hz => ⟨_, (hσ z hz).1, Metric.mem_ball_self (hr z hz), (hσ z hz).2⟩⟩
  obtain ⟨P, hP, aux_sym_2202⟩ := alg_hom_complex_ne_zero_of_poly_lem hb hφ hψ hψ' hr hr'
  rw [H.norm_eval_of_poly_lem_2 L hσ hψ a hr.1, H.norm_eval_of_poly_lem_2 L hσ hψ' a' hr'.1]
  refine AuxNs362.eq_of_measure_lem_14 (((H.aux_sym_8168 _ (H.aux_sym_11016 P) (H.exists_ne_zero P hP)).image _).measure_zero _)
    fun z hz => ?_
  obtain ⟨O, hO, h_step_27609, h_step_17063⟩ := hσ z hz.1
  have hpz : (fun _ => U.p z 0) = U.p z := funext fun i => by rw [Subsingleton.elim i 0]
  have h_step_13798 : DifferentiableAt ℂ (fun (s : ℂ) (_ : Fin 1) => s) (U.p z 0) :=
    differentiableAt_pi.2 fun _ => differentiableAt_id
  have hn : O ∈ 𝓝 fun _ => U.p z 0 := hO.1.mem_nhds (hpz ▸ h_step_27609)
  have hd : ∀ y : A, DifferentiableAt ℂ (fun s => x (σ z fun _ => s) y) (U.p z 0) := fun y =>
    DifferentiableAt.comp (g := fun ξ => x (σ z ξ) y) (U.p z 0) (((H.aux_sym_11016 y).1 O _ hO).differentiableAt hn) h_step_13798
  have key := aux_sym_2202 (fun s => x (σ z fun _ => s)) (U.p z 0) _ _ ?_ (hd ψ).hasDerivAt (hd ψ').hasDerivAt ?_
  · rw [hpz, h_step_17063] at key
    exact congrArg (‖·‖ₑ ^ 2) key
  · filter_upwards [h_step_13798.continuousAt hn] with s hs
    exact (H.proj _ (hO.2.2 _ hs).1).trans (congrFun (hO.2.2 _ hs).2 0)
  · rw [hpz, h_step_17063]
    exact fun h => hz.2 ⟨hz.1, h⟩

end aux_sym_5167.aux_sym_7962.aux_sym_3661
