import Proofs.Measure.MeasureMvpolyComplexNeZero2

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362
open AuxNs5459 (AuxStruct22 aux_sym_1914)

theorem aux_lem_32709 : auxDef_7857 := by
  intro aux_sym_3546 sh aux_sym_10411 n X _ U f hU hf
  classical
  choose r hr σ hσ h_step_28580 using fun x (hx : x ∈ U.Ω) => dist_eq_lem_52 sh hU hx
  let D : Fin n → X → ℂ := fun j x =>
    if hx : x ∈ U.Ω then fderiv ℂ (f ∘ σ x hx) (U.p x) (Pi.single j 1) else 0
  have key : ∀ O τ, U.auxDef_2664 O τ → ∀ ξ ∈ O, ∀ j, fderiv ℂ (f ∘ τ) ξ (Pi.single j 1) = D j (τ ξ) := by
    intro O τ hτ ξ hξ j
    obtain ⟨hm, hp⟩ := hτ.2.2 ξ hξ
    have he : τ =ᶠ[𝓝 ξ] σ _ hm := nhds_lem_4 sh hU hτ (hσ _ hm) hξ
      (by rw [hp]; exact mem_ball_self (hr _ hm)) (by have := h_step_28580 _ hm; rw [hp] at this; exact this.symm)
    simp only [D, dite_eq_left hm, hp]
    rw [(he.fun_comp f).fderiv_eq]
  refine ⟨D, fun j => ?_, key⟩
  obtain ⟨a, c, hc, C, hC, hL⟩ := dist_norm_le_of_complex_lem_4 sh aux_sym_10411 hU (F := fun _ : Unit => f) fun _ => hf
  refine of_complex_norm_lem_16 (a := a) (C := C) (fun O τ hτ => ?_) fun x hx => ?_
  · have han := (((aux_sym_3546.aux_sym_4241 n O hτ.1).1 _ (hf.1 O τ hτ)).1.fderiv).differentiableOn
    exact (han.clm_apply (differentiableOn_const (Pi.single j 1))).congr fun ξ hξ => (key O τ hτ ξ hξ j).symm
  · have hρ : 0 < aux_sym_177 U.Δ (U.p x) := (mvpoly_eval_iff_lem_2 _ _).2 (hU.2.1 x hx)
    have h_step_30364 := pow_pos hρ a
    have hs : 0 < min (r x hx) (c * aux_sym_177 U.Δ (U.p x)) := lt_min (hr x hx) (mul_pos hc hρ)
    have hL' := hL _ _ _ (aux_lem_15370 (hσ x hx) isOpen_ball (ball_subset_ball (min_le_left _ _)))
      (min_le_right _ _) ()
    have hb : ‖fderiv ℂ (f ∘ σ x hx) (U.p x)‖ ≤ C / aux_sym_177 U.Δ (U.p x) ^ a := by
      refine norm_fderiv_le_of_lip' ℂ (by positivity) ?_
      filter_upwards [ball_mem_nhds _ hs] with ζ hζ
      rw [div_mul_eq_mul_div, le_div_iff₀' h_step_30364]
      exact hL' ζ hζ
    have h1 : ‖D j x‖ ≤ C / aux_sym_177 U.Δ (U.p x) ^ a := by
      simp only [D, dite_eq_left hx]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rwa [Pi.norm_single, norm_one, mul_one]
    rwa [le_div_iff₀' h_step_30364] at h1

end aux_sym_5167.aux_sym_7962.AuxNs362
