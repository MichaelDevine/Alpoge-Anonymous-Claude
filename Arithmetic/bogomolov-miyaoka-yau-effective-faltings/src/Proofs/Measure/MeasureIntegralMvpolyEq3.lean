import Proofs.MvPolynomial.MvpolyPolyLaurentDefs3
import Proofs.Measure.MeasureComplexDeriv7
import Proofs.Measure.MeasurableMeasureIntegralEq26

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs5222
open AuxNs5282
open AuxNs5459 (AuxStruct22)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type}

private theorem norm_eval_eq_of_poly_lem_2 {V : aux_sym_2191 Y 1} {x : Y → A →ₐ[ℂ] ℂ} {ψ : A}
    (hp : ∀ z ∈ V.Ω, V.p z 0 = x z ψ) (hi : InjOn x V.Ω) (hc : (x '' V.Ω)ᶜ.Finite) (a : A) (D : ℂ[X]) :
    aux_sym_1195 ψ a D = V.aux_sym_127 fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2 := by
  have e : aux_sym_1195 ψ a D = ∫⁻ ξ : AuxStruct22 1, ∑' w : aux_sym_8060 ψ (ξ 0), ‖w.1 a / D.eval (ξ 0)‖ₑ ^ 2 :=
    ((volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      fun T => ∑' w : aux_sym_8060 ψ T, ‖w.1 a / D.eval T‖ₑ ^ 2).symm
  rw [e]
  refine lintegral_congr_ae ?_
  have hN : volume ((fun w _ => w ψ : (A →ₐ[ℂ] ℂ) → AuxStruct22 1) '' (x '' V.Ω)ᶜ) = 0 := (hc.image _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ξ hξ
  have hb : BijOn x (V.aux_sym_124 ξ) (aux_sym_8060 ψ (ξ 0)) := by
    refine ⟨fun z hz => (hp z hz.1).symm.trans (congrFun hz.2 0), hi.mono inter_subset_left, fun w hw => ?_⟩
    have hw' : (fun _ => w ψ) = ξ := funext fun i => by rw [Subsingleton.elim i 0]; exact hw
    obtain ⟨z, hz, rfl⟩ : w ∈ x '' V.Ω := by_contra fun h => hξ ⟨w, h, hw'⟩
    exact ⟨z, ⟨hz, funext fun i => by rw [Subsingleton.elim i 0, hp z hz]; exact hw⟩, rfl⟩
  rw [← (hb.equiv x).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [show x z ψ = ξ 0 from hb.mapsTo z.2]
  rfl

private theorem det_complex_eq_lem {F : AuxStruct22 1 → ℂ} {t : ℂ} (hF : DifferentiableAt ℂ F fun _ => t) :
    (fderiv ℂ (fun ξ (_ : Fin 1) => F ξ) fun _ => t).det = deriv (fun s => F fun _ => s) t := by
  have h₁ : HasFDerivAt (fun ξ (_ : Fin 1) => F ξ) (ContinuousLinearMap.pi fun _ => fderiv ℂ F fun _ => t) fun _ => t :=
    hasFDerivAt_pi.2 fun _ => hF.hasFDerivAt
  have h₂ : HasDerivAt (fun s => F fun _ => s) (fderiv ℂ F (fun _ => t) fun _ => 1) t :=
    hF.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun _ => hasDerivAt_id t)
  rw [h₁.fderiv, h₂.deriv, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_unique,
    LinearMap.toMatrix'_apply]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.pi_apply]
  congr 1
  ext i
  simp [Subsingleton.elim i default]

variable [TopologicalSpace Y] {U : aux_sym_2191 Y 1} {x : Y → A →ₐ[ℂ] ℂ} {φ : A}

private theorem aux_lem_19057 : U.AuxNs151 id 1 :=
  ⟨fun _ _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, trivial, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩, fun z _ => encard_singleton z⟩

private theorem AuxNs1397.aux_lem_150 (H : AuxNs1397 φ U x) {ψ : A} (hψ : ψ.1.order < 0) :
    U.Indep (fun (_ : Fin 1) z => x z ψ) fun _ => 1 := by
  intro Q hQ
  have ev : ∀ t : ℂ, (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]).eval t = MvPolynomial.eval (fun _ => t) Q := fun t => by
    rw [← coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hq : (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]) ≠ 0 := fun h => hQ <| MvPolynomial.funext fun ξ => by
    rw [show ξ = fun _ => ξ 0 from funext fun i => by rw [Subsingleton.elim i 0], ← ev, h, eval_zero, map_zero]
  obtain ⟨z, hz, h⟩ := H.exists_ne_zero _ (aeval_ne_zero_of_poly_laurent_lem hψ hq)
  exact ⟨z, hz, one_ne_zero, by simpa only [div_one, ← ev, ← aeval_eval_eq_of_poly_lem_20] using h⟩

def auxDef_13950 (U : aux_sym_2191 Y 1) (σ : Y → AuxStruct22 1 → Y) : Prop :=
  ∀ z ∈ U.Ω, ∃ O, U.auxDef_2664 O (σ z) ∧ U.p z ∈ O ∧ σ z (U.p z) = z

theorem AuxNs1397.norm_eval_of_poly_lem_2 (L : AuxNs263) (H : AuxNs1397 φ U x) {σ : Y → AuxStruct22 1 → Y} (hσ : auxDef_13950 U σ)
    {ψ : A} (hψ : ψ.1.order < 0) (a : A) {D : ℂ[X]} (hD : D ≠ 0) : aux_sym_1195 ψ a D =
      U.aux_sym_127 fun z => ‖deriv (fun s => x (σ z fun _ => s) ψ) (U.p z 0) * (x z a / D.eval (x z ψ))‖ₑ ^ 2 := by
  have hU := H.aux_sym_645
  obtain ⟨V, J, hV, hp⟩ := (L.fld_1417 1 Y U _ hU (H.aux_sym_11016 (aeval ψ D))
    (H.exists_ne_zero _ (aeval_ne_zero_of_poly_laurent_lem hψ hD))).2 _ _ (fun _ => H.aux_sym_11016 ψ) (AuxNs362.of_complex_lem_250 1)
      (H.aux_lem_150 hψ)
  simp only [div_one, aeval_eval_eq_of_poly_lem_20] at hp
  have hVU : V.Ω ⊆ U.Ω := AuxNs362.aux_subset_lem_88 hV
  have hc : ∀ y : A, ContinuousOn (fun z => x z y) V.Ω := fun y =>
    ((L.aux_sym_8886 1 Y U hU.1).2.2.2.2.2.1 _ (H.aux_sym_11016 y).1).mono hVU
  have hfin : (x '' V.Ω)ᶜ.Finite := by
    obtain ⟨-, ⟨z₀, hz₀⟩, ⟨h, hh, h_step_54887, -⟩, -⟩ := hV
    refine (H.cofinite.union ((H.aux_sym_8168 h hh ⟨z₀, h_step_54887.subset hz₀⟩).image x)).subset fun w hw => ?_
    by_cases hw' : w ∈ x '' U.Ω
    · obtain ⟨z, hz, rfl⟩ := hw'
      exact Or.inr ⟨z, ⟨hz, by_contra fun h0 => hw ⟨z, h_step_54887.superset ⟨hz, h0⟩, rfl⟩⟩, rfl⟩
    · exact Or.inl hw'
  have hg : ContinuousOn (fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2) V.Ω := (ENNReal.continuous_pow 2).comp_continuousOn
    ((hc a).div (D.continuous.comp_continuousOn (hc ψ)) fun z hz => (hp z hz).1).enorm
  rw [norm_eval_eq_of_poly_lem_2 (fun z hz => (hp z hz).2.2 0) (H.injOn.mono hVU) hfin]
  refine (((L.change 1 Y U V J hU hV).2.2.2 Y id 1 aux_lem_19057).2.2.2.1 _ hg).trans ?_
  refine AuxNs362.eq_of_measure_lem_14 (U := U) (AuxNs362.measure_eq_zero_lem L.aux_sym_8886 hU hV) fun z hz => ?_
  have hzV : z ∈ V.Ω := by_contra fun h => hz.2 ⟨hz.1, h⟩
  obtain ⟨O, hO, h_step_27609, h_step_17063⟩ := hσ z hz.1
  have aux_sym_5952 := hV.2.2.2.2.2.2 O (σ z) hO _ h_step_27609 (h_step_17063.symm ▸ hzV)
  have aux_sym_398 : V.p ∘ σ z =ᶠ[𝓝 (U.p z)] fun ξ _ => x (σ z ξ) ψ := by
    have := AuxNs362.tendsto_nhds_lem_72 hO h_step_27609
    rw [h_step_17063] at this
    filter_upwards [this (AuxNs362.nhds_mem_lem L.aux_sym_8886 hU.1 hV hzV)] with ξ hξ
    exact funext (hp _ hξ).2.2
  have hd := ((H.aux_sym_11016 ψ).1 O _ hO).differentiableAt (hO.1.mem_nhds h_step_27609)
  have hpz : U.p z = fun _ => U.p z 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [aux_sym_398.fderiv_eq, h_step_17063] at aux_sym_5952
  rw [hpz] at aux_sym_5952 hd
  simp only [id, ← aux_sym_5952, enorm_mul, mul_pow]
  rw [det_complex_eq_lem (F := fun ξ => x (σ z ξ) ψ) hd]

end aux_sym_5167.aux_sym_7962.aux_sym_3661.AuxNs5222
