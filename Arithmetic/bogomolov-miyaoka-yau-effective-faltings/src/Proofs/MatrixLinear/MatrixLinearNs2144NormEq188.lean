import Proofs.PolynomialRings.MatrixLinearNs2144MatrixLinearNs520
import Proofs.ConvexMeasure.MatrixLinearNs116ConvexMeasureEventually
import Proofs.ConvexMeasure.MatrixLinearNs116CoreArithmeticEq

noncomputable section

open MeasureTheory Set Filter Topology Polynomial
open scoped LaurentSeries ENNReal

namespace Arithmetic2.MilnorWood.WittSubspaceLawsNs2.MatrixLinearNs2144
open LinearRecurrenceNs130
open Hyperbolic (Space2)

variable {A : Subalgebra ℂ ℂ⸨X⸩} {Y : Type}

private theorem norm_eq_lem_188 {V : MatrixLinearNs626 Y 1} {x : Y → A →ₐ[ℂ] ℂ} {ψ : A}
    (hp : ∀ z ∈ V.Ω, V.p z 0 = x z ψ) (hi : InjOn x V.Ω) (hc : (x '' V.Ω)ᶜ.Finite) (a : A) (D : ℂ[X]) :
    derivIntegralDef ψ a D = V.mass_2 fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2 := by
  have e : derivIntegralDef ψ a D = ∫⁻ ξ : Space2 1, ∑' w : matrix_linear_nonempty_lem_12 ψ (ξ 0), ‖w.1 a / D.eval (ξ 0)‖ₑ ^ 2 :=
    ((volume_preserving_funUnique (Fin 1) ℂ).lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)
      fun T => ∑' w : matrix_linear_nonempty_lem_12 ψ T, ‖w.1 a / D.eval T‖ₑ ^ 2).symm
  rw [e]
  refine lintegral_congr_ae ?_
  have hN : volume ((fun w _ => w ψ : (A →ₐ[ℂ] ℂ) → Space2 1) '' (x '' V.Ω)ᶜ) = 0 := (hc.image _).measure_zero _
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN] with ξ hξ
  have hb : BijOn x (V.abs_le_lem_6 ξ) (matrix_linear_nonempty_lem_12 ψ (ξ 0)) := by
    refine ⟨fun z hz => (hp z hz.1).symm.trans (congrFun hz.2 0), hi.mono inter_subset_left, fun w hw => ?_⟩
    have hw' : (fun _ => w ψ) = ξ := funext fun i => by rw [Subsingleton.elim i 0]; exact hw
    obtain ⟨z, hz, rfl⟩ : w ∈ x '' V.Ω := by_contra fun h => hξ ⟨w, h, hw'⟩
    exact ⟨z, ⟨hz, funext fun i => by rw [Subsingleton.elim i 0, hp z hz]; exact hw⟩, rfl⟩
  rw [← (hb.equiv x).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [show x z ψ = ξ 0 from hb.mapsTo z.2]
  rfl

private theorem det_deriv_eq_of_diff_lem {F : Space2 1 → ℂ} {t : ℂ} (hF : DifferentiableAt ℂ F fun _ => t) :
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

variable [TopologicalSpace Y] {U : MatrixLinearNs626 Y 1} {x : Y → A →ₐ[ℂ] ℂ} {φ : A}

private theorem matrix_linear_eq_lem_8074 : U.AbelianHeightsNs8 id 1 :=
  ⟨fun _ _ => IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, trivial, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩, fun z _ => encard_singleton z⟩

private theorem MatrixLinearNs520.mvpoly_poly_val_le_lem (H : MatrixLinearNs520 φ U x) {ψ : A} (hψ : ψ.1.order < 0) :
    U.Indep (fun (_ : Fin 1) z => x z ψ) fun _ => 1 := by
  intro Q hQ
  have ev : ∀ t : ℂ, (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]).eval t = MvPolynomial.eval (fun _ => t) Q := fun t => by
    rw [← coe_aeval_eq_eval, ← MvPolynomial.coe_aeval_eq_eval, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp
  have hq : (MvPolynomial.aeval (fun _ => X) Q : ℂ[X]) ≠ 0 := fun h => hQ <| MvPolynomial.funext fun ξ => by
    rw [show ξ = fun _ => ξ 0 from funext fun i => by rw [Subsingleton.elim i 0], ← ev, h, eval_zero, map_zero]
  obtain ⟨z, hz, h⟩ := H.exists_ne_zero _ (matrix_linear_ne_zero_lem_842 hψ hq)
  exact ⟨z, hz, one_ne_zero, by simpa only [div_one, ← ev, ← core_arithmetic_eq_lem_20908] using h⟩

def IsDerivNormExistsPred8 (U : MatrixLinearNs626 Y 1) (σ : Y → Space2 1 → Y) : Prop :=
  ∀ z ∈ U.Ω, ∃ O, U.IsDiffOnDiffMemPred O (σ z) ∧ U.p z ∈ O ∧ σ z (U.p z) = z

theorem MatrixLinearNs520.deriv_norm_eq_lem_10 (L : CoreArithmeticNs134) (H : MatrixLinearNs520 φ U x) {σ : Y → Space2 1 → Y} (hσ : IsDerivNormExistsPred8 U σ)
    {ψ : A} (hψ : ψ.1.order < 0) (a : A) {D : ℂ[X]} (hD : D ≠ 0) : derivIntegralDef ψ a D =
      U.mass_2 fun z => ‖deriv (fun s => x (σ z fun _ => s) ψ) (U.p z 0) * (x z a / D.eval (x z ψ))‖ₑ ^ 2 := by
  have hU := H.core_arithmetic_prop_lem_162
  obtain ⟨V, J, hV, hp⟩ := (L.val_fld_3178 1 Y U _ hU (H.matrix_linear_prop_of_norm_lem_16 (aeval ψ D))
    (H.exists_ne_zero _ (matrix_linear_ne_zero_lem_842 hψ hD))).2 _ _ (fun _ => H.matrix_linear_prop_of_norm_lem_16 ψ) (MatrixLinearNs116.polynomial_rings_eq_lem_2060 1)
      (H.mvpoly_poly_val_le_lem hψ)
  simp only [div_one, core_arithmetic_eq_lem_20908] at hp
  have hVU : V.Ω ⊆ U.Ω := MatrixLinearNs116.convex_measure_subset_lem_22 hV
  have hc : ∀ y : A, ContinuousOn (fun z => x z y) V.Ω := fun y =>
    ((L.deriv_sum_eq_of_analytic_lem 1 Y U hU.1).2.2.2.2.2.1 _ (H.matrix_linear_prop_of_norm_lem_16 y).1).mono hVU
  have hfin : (x '' V.Ω)ᶜ.Finite := by
    obtain ⟨-, ⟨z₀, hz₀⟩, ⟨h, hh, h_step_hyp_61992, -⟩, -⟩ := hV
    refine (H.cofinite.union ((H.deriv_abs_eq_zero_lem h hh ⟨z₀, h_step_hyp_61992.subset hz₀⟩).image x)).subset fun w hw => ?_
    by_cases hw' : w ∈ x '' U.Ω
    · obtain ⟨z, hz, rfl⟩ := hw'
      exact Or.inr ⟨z, ⟨hz, by_contra fun h0 => hw ⟨z, h_step_hyp_61992.superset ⟨hz, h0⟩, rfl⟩⟩, rfl⟩
    · exact Or.inl hw'
  have hg : ContinuousOn (fun z => ‖x z a / D.eval (x z ψ)‖ₑ ^ 2) V.Ω := (ENNReal.continuous_pow 2).comp_continuousOn
    ((hc a).div (D.continuous.comp_continuousOn (hc ψ)) fun z hz => (hp z hz).1).enorm
  rw [norm_eq_lem_188 (fun z hz => (hp z hz).2.2 0) (H.injOn.mono hVU) hfin]
  refine (((L.change 1 Y U V J hU hV).2.2.2 Y id 1 matrix_linear_eq_lem_8074).2.2.2.1 _ hg).trans ?_
  refine MatrixLinearNs116.convex_measure_eq_lem_6958 (U := U) (MatrixLinearNs116.convex_measure_eq_zero_lem_674 L.deriv_sum_eq_of_analytic_lem hU hV) fun z hz => ?_
  have hzV : z ∈ V.Ω := by_contra fun h => hz.2 ⟨hz.1, h⟩
  obtain ⟨O, hO, h_mem_hyp_2126, h_step_hyp_19298⟩ := hσ z hz.1
  have matrix_eq_zero_lem_168 := hV.2.2.2.2.2.2 O (σ z) hO _ h_mem_hyp_2126 (h_step_hyp_19298.symm ▸ hzV)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : V.p ∘ σ z =ᶠ[𝓝 (U.p z)] fun ξ _ => x (σ z ξ) ψ := by
    have := MatrixLinearNs116.tendsto_prop_lem_10 hO h_mem_hyp_2126
    rw [h_step_hyp_19298] at this
    filter_upwards [this (MatrixLinearNs116.convex_measure_mem_lem_224 L.deriv_sum_eq_of_analytic_lem hU.1 hV hzV)] with ξ hξ
    exact funext (hp _ hξ).2.2
  have hd := ((H.matrix_linear_prop_of_norm_lem_16 ψ).1 O _ hO).differentiableAt (hO.1.mem_nhds h_mem_hyp_2126)
  have hpz : U.p z = fun _ => U.p z 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12.fderiv_eq, h_step_hyp_19298] at matrix_eq_zero_lem_168
  rw [hpz] at matrix_eq_zero_lem_168 hd
  simp only [id, ← matrix_eq_zero_lem_168, enorm_mul, mul_pow]
  rw [det_deriv_eq_of_diff_lem (F := fun ξ => x (σ z ξ) ψ) hd]

end Arithmetic2.MilnorWood.WittSubspaceLawsNs2.MatrixLinearNs2144
