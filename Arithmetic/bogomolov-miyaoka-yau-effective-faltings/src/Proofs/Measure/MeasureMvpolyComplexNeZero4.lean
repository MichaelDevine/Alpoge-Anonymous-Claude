import Proofs.Measure.MeasureMatrixDet10
import Proofs.Measure.MeasureMvpolyPoly13
import Proofs.Measure.MeasureDetComplexDefs
import Proofs.Measure.MeasureMvpolyComplex16

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6048
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {f : Fin n → X → ℂ} {g h : X → ℂ}

private theorem aux_ne_zero_lem_405 (sh : mvpolyComplexDerivDef_4) (hU : U.auxDef_10289) (hg : U.AuxNs3221 g) (hh : U.AuxNs3221 h)
    (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (h₀ : ∃ x ∈ U.Ω, h x ≠ 0) : ∃ x ∈ U.Ω, g x * h x ≠ 0 :=
  (aux_ne_zero_lem_272 sh hU hg.1 hh.1 g₀ h₀).imp fun _ hx => ⟨hx.1, mul_ne_zero hx.2.1 hx.2.2⟩

theorem aux_ne_zero_lem_572 (hl : AuxNs5459.AuxNs2591) (sh : mvpolyComplexDerivDef_4) (aux_sym_1403 : mvpolyPolyComplexDef_9) (al : aux_sym_335)
    (pa : complexDerivDef_21) (hU : U.auxDef_10289) (hg : U.AuxNs3221 g) (g₀ : ∃ x ∈ U.Ω, g x ≠ 0) (hf : ∀ i, U.AuxNs3221 (f i))
    (hh : U.AuxNs3221 h) (hi : U.Indep f h) :
    ∃ V J, U.auxDef_8378 V J ∧ (V.p = fun x i => f i x / h x) ∧ ∀ x ∈ V.Ω, g x ≠ 0 ∧ h x ≠ 0 := by
  obtain ⟨K, hK, aux_sym_6395⟩ := complex_deriv_lem_59 pa hU.1 hf hh
  obtain ⟨h_step_47882, σ₀, h_step_36334, h_step_30717, h_step_17685, hh₀, hd₀⟩ := det_ne_zero_lem_26 sh al hU hf hh hi
  have K₀ : ∃ x ∈ U.Ω, K x ≠ 0 :=
    ⟨σ₀ h_step_30717, (h_step_36334.2.2 _ h_step_17685).1, fun e => hd₀ (by rw [aux_sym_6395 h_step_47882 σ₀ h_step_36334 h_step_30717 h_step_17685 hh₀, e, zero_mul])⟩
  have hH : U.AuxNs3221 fun x => h x * (g x * K x) := aux_lem_8303 hh (aux_lem_8303 hg hK)
  have H₀ : ∃ x ∈ U.Ω, h x * (g x * K x) ≠ 0 := aux_ne_zero_lem_405 sh hU hh (aux_lem_8303 hg hK)
    ⟨σ₀ h_step_30717, (h_step_36334.2.2 _ h_step_17685).1, hh₀⟩ (aux_ne_zero_lem_405 sh hU hg hK g₀ K₀)
  obtain ⟨D, C, M, hD, hc⟩ := mvpoly_complex_ne_zero_lem_28 al hU hf hh hi hH H₀
  obtain ⟨N, G, hG, h_step_23409⟩ := mvpoly_eval_of_complex_lem_17 hf hh D
  have G₀ : ∃ x ∈ U.Ω, G x ≠ 0 := by
    obtain ⟨x, hx, h₁, h₂⟩ := hi D hD
    exact ⟨x, hx, by rw [h_step_23409 x hx h₁]; exact mul_ne_zero (pow_ne_zero _ h₁) h₂⟩
  let V : aux_sym_2191 X n := ⟨{x ∈ U.Ω | h x * (g x * K x) * G x ≠ 0}, fun x i => f i x / h x, D⟩
  have h_step_54887 : V.Ω = {x ∈ U.Ω | h x * (g x * K x) ≠ 0 ∧ MvPolynomial.eval (V.p x) V.Δ ≠ 0} := by
    refine Set.ext fun x => and_congr_right fun hx => mul_ne_zero_iff.trans (and_congr_right fun h₁ => ?_)
    rw [h_step_23409 x hx (left_ne_zero_of_mul h₁), mul_ne_zero_iff, and_iff_right (pow_ne_zero _ (left_ne_zero_of_mul h₁))]
  have h_step_47210 : ∀ x ∈ V.Ω, h x * (g x * K x) ≠ 0 := fun x hx => left_ne_zero_of_mul hx.2
  have hh' : ∀ x ∈ V.Ω, h x ≠ 0 := fun x hx => left_ne_zero_of_mul (h_step_47210 x hx)
  have hK' : ∀ x ∈ V.Ω, K x ≠ 0 := fun x hx => right_ne_zero_of_mul (right_ne_zero_of_mul (h_step_47210 x hx))
  have aux_sym_5952 : ∀ x ∈ V.Ω, K x * (h x)⁻¹ ^ (2 * n) ≠ 0 := fun x hx =>
    mul_ne_zero (hK' x hx) (pow_ne_zero _ (inv_ne_zero (hh' x hx)))
  have hs : V.Ω ⊆ U.Ω := fun x hx => hx.1
  have hE : AuxNs6535 U V :=
    { subset := hs
      mem_nhdsWithin := fun x hx => nhds_ne_zero_lem sh hU.1 (aux_lem_8303 hH hG).1 hx.1 hx.2
      fld_940 := fun i => aux_lem_27348 (aux_sym_8660 (aux_lem_27718 hs (hf i).1) (aux_lem_14905 (aux_lem_27718 hs hh.1) hh'))
        fun x _ => (div_eq_mul_inv _ _).symm
      det_ne_zero := fun O σ hσ ξ hξ hx => (aux_sym_6395 O σ hσ ξ hξ (hh' _ hx)).trans_ne (aux_sym_5952 _ hx) }
  have hC : ∀ x ∈ V.Ω, auxDef_11617 U (fun x => h x * (g x * K x)) V.Δ C M (V.p x) x := fun x hx =>
    hc x hx.1 (hh' x hx) (h_step_47210 x hx)
  have hcont : ∀ u, U.AuxNs3221 u → ContinuousOn u U.Ω := fun u hu => (sh n X U hU.1).2.2.2.2.2.1 u hu.1
  have hV : V.mvpolyEvalDef_9 := of_mvpoly_complex_lem_4 sh hU.1 hH.1 hD h_step_54887
    (fun x hx h₁ => continuousWithinAt_pi.2 fun i =>
      (hcont _ (hf i) x hx).div (hcont _ hh x hx) (left_ne_zero_of_mul h₁))
    (hE.aux_lem_355 hl sh hU.1) hC
  have aux_sym_3024 : ∀ u, U.AuxNs3221 u → V.AuxNs3221 u := fun u hu => of_mvpoly_eval_lem_6 hs
    (fun x hx => hU.1.2.1 x hx.1)
    (fun j => of_mvpoly_norm_lem (a := 1) (hE.aux_lem_27270 sh hU.1 j) fun x hx => by
      rw [pow_one]; exact (hC x hx).1 j)
    (of_mvpoly_norm_lem (a := 1) (hE.aux_sym_5811 sh hU.1 (mvpoly_eval_lem_25 hU.1.2.1).1) fun x hx => by
      rw [pow_one]; exact (hC x hx).2.1) hu (hE.aux_sym_5811 sh hU.1 hu.1)
  refine ⟨V, fun x => K x * (h x)⁻¹ ^ (2 * n), ⟨hV, aux_ne_zero_lem_405 sh hU hH hG H₀ G₀,
    ⟨_, aux_lem_8303 hH hG, rfl, fun i => ⟨fun x => f i x * (g x * K x * G x),
      aux_lem_8303 (hf i) (aux_lem_8303 (aux_lem_8303 hg hK) hG), fun x hx => ?_⟩⟩, aux_sym_3024,
    aux_lem_8303 (aux_sym_3024 K hK) (aux_lem_28605 ((aux_sym_1403 n X V hV).2.2.2.2.1 h (aux_sym_3024 h hh) hh') _), aux_sym_5952,
    fun O σ hσ ξ hξ hx => aux_sym_6395 O σ hσ ξ hξ (hh' _ hx)⟩, rfl,
    fun x hx => ⟨left_ne_zero_of_mul (right_ne_zero_of_mul (h_step_47210 x hx)), hh' x hx⟩⟩
  change f i x / h x * (h x * (g x * K x) * G x) = f i x * (g x * K x * G x)
  rw [mul_assoc (h x), ← mul_assoc, div_mul_cancel₀ _ (hh' x hx)]

end aux_sym_5167.aux_sym_7962.AuxNs362.AuxNs6048
