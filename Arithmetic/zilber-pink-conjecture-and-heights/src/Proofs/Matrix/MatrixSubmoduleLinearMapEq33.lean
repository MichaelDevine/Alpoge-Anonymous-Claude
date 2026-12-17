import Proofs.MvPolynomial.MvpolyPolyMatrix230
import Proofs.Matrix.MatrixTraceSubmoduleEq15
import Proofs.Matrix.MatrixComplexAnalytic15
import Proofs.Matrix.MatrixDetTrace45
import Proofs.MvPolynomial.MvpolyMatrixLinearMap24
import Proofs.MvPolynomial.MvpolyPolyMatrixEq72
import Proofs.Matrix.MatrixDetSubalgebra2

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace aux_sym_6671.aux_sym_2639.AuxNs3977
open Matrix Complex Filter Topology aux_sym_6671.L
variable {D : AuxStruct54} {x y : aux_sym_3583 D.n ℝ} {g : aux_sym_5046 D.n ℝ}

theorem aux_eq_lem_4368 (h : aux_sym_10576 D.L g) (y : aux_sym_3583 D.n ℝ) : D.pm (g *ᵥ y) * g.map ofReal = g.map ofReal * D.pm y := by
  refine N.MatrixDetNs5.aux_eq_lem_13651 ?_
  rw [N.MatrixDetNs5.aux_eq_lem_5369, N.MatrixDetNs5.aux_eq_lem_5369]
  exact (Matrix.map_mul (f := ofRealHom)).symm.trans ((congrArg (·.map ofReal) (h y).symm).trans (Matrix.map_mul (f := ofRealHom)))
theorem aux_eq_lem_11382 (ch : N.aux_sym_8136) (h : aux_sym_10665.aux_sym_4497 D g) (hx : x ∈ D.X) (e : g *ᵥ x = x) (hy : y ∈ D.X) :
    D.co x (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have a := aux_eq_lem_4368 h.1.2 x
  have b := aux_eq_lem_4368 h.1.2 y
  have c := eq_of_matrix_lem_759 g x
  rw [e] at a c
  have d := (((ch D).1 x hx).2 y hy).2.2.1.isUnit
  have d' := (((ch D).1 x hx).2 _ (h.2 y hy)).2.2.1.isUnit
  have k : (D.pm (g *ᵥ y) * D.pm x + (1 - D.pm (g *ᵥ y)) * (1 - D.pm x)) * g.map ofReal =
      g.map ofReal * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) := by
    linear_combination (norm := noncomm_ring) 2 * D.pm (g *ᵥ y) * a + 2 * b * D.pm x - a - b
  rw [AuxStruct54.co, AuxStruct54.co, mulVec_smul]
  conv_lhs => rw [c, mulVec_mulVec _ (D.pm _), b, ← mul_nonsing_inv_cancel_right _ (g.map ofReal) d, ← k]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ d']
theorem aux_sym_10587 {e : ℕ} {κ : Type} [Fintype κ] {F : (Fin e → ℂ) → κ → ℂ} (a : AnalyticAt ℂ F 0)
    (i : Function.Injective (fderiv ℂ F 0)) (L : (Fin e → ℂ) →L[ℂ] Fin e → ℂ) (l : ∀ w, L w = w → w = 0) :
    ∃ I : Fin e → κ, 𝓝 0 ≤ (𝓝 0).map fun w j => F w (I j) - F (L w) (I j) := by
  classical
  have d := a.hasStrictFDerivAt.sub (HasStrictFDerivAt.comp (g' := fderiv ℂ F 0) (f := L) 0
    (by rw [map_zero]; exact a.hasStrictFDerivAt) L.hasStrictFDerivAt)
  obtain ⟨I, h⟩ := aux_sym_2832.aux_sym_5475.complex_eq_zero_lem_53 (fun k => ((ContinuousLinearMap.proj k).comp
    (fderiv ℂ F 0 - (fderiv ℂ F 0).comp L) : (Fin e → ℂ) →L[ℂ] ℂ).toLinearMap) fun z t =>
      l z (i (sub_eq_zero.1 (funext t))).symm
  have := (hasStrictFDerivAt_pi.2 fun j => hasStrictFDerivAt_pi'.1 d (I j)).map_nhds_eq_of_surj (LinearMap.range_eq_top.2
    (LinearMap.surjective_of_injective ((injective_iff_map_eq_zero _).2 fun z t => h z (congrFun t))))
  simp only [Pi.sub_apply, Function.comp_apply, map_zero, sub_self] at this
  exact ⟨I, this.ge⟩

theorem aux_sym_9957 (ch : N.aux_sym_8136) (aux_sym_1524 : N.auxDef_11238) (aux_sym_6407 : N.auxDef_13518) (aux_sym_10256 : F.aux_sym_3740) (c2 : aux_sym_2962.auxDef_8715) (aux_sym_5355 : aux_sym_298.auxDef_229) : auxDef_8135 := by
  intro D M κ _ θ 𝒯 _ _ B V x δ i₀ o iso fx mp hd n
  have hx := o.1
  have aux_sym_5026 := aux_sym_2962.AuxNs5446.aux_iff_lem_1971.1 iso
  obtain ⟨K⟩ := c2 D
  obtain ⟨J⟩ := c2 (aux_sym_10665.P.aux_sym_8370 hx)
  obtain ⟨-, -, -, -, -, aux_sym_3055, aux_sym_2416, -⟩ := aux_sym_10256 D V x o
  have aux_sym_7167 : ∀ v ∈ J.Ω, J.pt v ∈ D.X ∧ D.co x (J.pt v) = J.B *ᵥ v := fun v m => ⟨aux_sym_10665.P.aux_eq_lem_1843 hx ▸ (J.bij.1 v m).1, J.toAuxStruct68.co m⟩
  have aux_sym_4350 : ∀ y ∈ D.X, J.A *ᵥ D.co x y ∈ J.Ω ∧ J.pt (J.A *ᵥ D.co x y) = y := fun y m => by
    obtain ⟨a, b, c⟩ := J.bij.2 y ((aux_sym_10665.P.aux_eq_lem_1843 hx).symm ▸ m)
    rw [show D.co x y = _ from c.symm, mulVec_mulVec, J.aux_sym_1303.1, one_mulVec]
    exact ⟨a, b⟩
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := aux_sym_4350 x hx
  rw [show D.co x x = 0 by rw [AuxStruct54.co, show D.pm x *ᵥ aux_sym_135 x = 0 from N.MatrixDetNs5.aux_eq_zero_lem_293 (aux_sym_6513 _), mulVec_zero, smul_zero],
    mulVec_zero] at aux_sym_7014 aux_sym_619
  have sl : ∀ ξ ∈ D.slice V x, D.pm x *ᵥ ξ = ξ := by
    rintro _ ⟨-, ξ, rfl⟩
    rw [mulVecLin_apply, mulVec_mulVec, aux_eq_lem_10668 (aux_sym_10142 hx)]
  have aux_sym_4184 : ∀ (α : aux_sym_5046 D.n ℚ) (φ : ℂ →ₗ[ℚ] ℚ) ξ, φ ∘ ((aux_sym_4062 α).map ofReal *ᵥ ξ) = α *ᵥ (φ ∘ ξ) := fun α φ ξ =>
    funext fun i => by simp [aux_sym_4062, mulVec, dotProduct, ← Rat.smul_def]
  have st : ∀ ξ ∈ D.slice V x, ((aux_sym_4062 δ).map ofReal).mulVecLin ξ ∈ D.slice V x := fun ξ m =>
    ⟨aux_lem_3956.2 fun φ => (aux_sym_4184 δ φ ξ).symm ▸ mp.le ⟨_, aux_lem_3956.1 m.1 φ, rfl⟩, ((aux_sym_4062 δ).map ofReal).mulVecLin ξ, by
      have := aux_eq_lem_4368 aux_sym_5026.1.2 x
      rw [show aux_sym_4062 δ *ᵥ x = x from fx] at this
      rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, this, ← mulVec_mulVec, sl ξ m]⟩
  let b := (Module.finBasisOfFinrankEq ℂ _ aux_sym_2416).equivFun
  obtain ⟨T, hT⟩ : ∃ T : (Fin (D.aux_sym_5355 V x) → ℂ) →L[ℂ] aux_sym_3583 D.n ℂ, ∀ w, T w = b.symm w :=
    ⟨LinearMap.toContinuousLinearMap ((D.slice V x).subtype ∘ₗ b.symm.toLinearMap), fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : (Fin (D.aux_sym_5355 V x) → ℂ) →L[ℂ] Fin (D.aux_sym_5355 V x) → ℂ, ∀ w, T (L w) = (aux_sym_4062 δ).map ofReal *ᵥ T w :=
    ⟨LinearMap.toContinuousLinearMap (b.toLinearMap ∘ₗ LinearMap.restrict _ st ∘ₗ b.symm.toLinearMap), fun w => by
      rw [hT, hT]; exact congrArg Subtype.val (b.symm_apply_apply _)⟩
  have t1 : ∀ w, T w ∈ D.slice V x := fun w => hT w ▸ (b.symm w).2
  have t2 : Function.Injective T := fun w w' e => b.symm.injective (Subtype.ext (by rwa [hT, hT] at e))
  let A := (LinearMap.toContinuousLinearMap J.A.mulVecLin).comp T
  have a0 : ∀ᶠ w in 𝓝 0, J.pt (A w) ∈ D.X ∧ D.co x (J.pt (A w)) = T w := (A.continuous.continuousAt.eventually
    (J.op.1.mem_nhds ((map_zero A).symm ▸ aux_sym_7014))).mono fun w m => (aux_sym_7167 _ m).imp_right fun e => e.trans
      ((mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ T w) J.aux_sym_1303.2).trans (sl _ (t1 w))))
  obtain ⟨aux_sym_5336, aux_sym_5555, aux_sym_3657⟩ := K.bij.2 x hx
  obtain ⟨τ, a1, a2, a3⟩ : ∃ τ : (Fin (D.aux_sym_5355 V x) → ℂ) → Fin K.N → ℂ, AnalyticAt ℂ τ 0 ∧ τ 0 = K.cd x ∧
      ∀ᶠ w in 𝓝 0, K.pt (τ w) = J.pt (A w) := by
    have e : ∀ y ∈ D.X, K.A *ᵥ D.co D.y₀ y = K.cd y := fun y m => by
      rw [← (K.bij.2 y m).2.2, mulVec_mulVec, K.aux_sym_1303.1, one_mulVec]
    exact ⟨fun w => K.A *ᵥ D.co D.y₀ (J.pt (A w)), ((LinearMap.toContinuousLinearMap K.A.mulVecLin).analyticAt _).comp
      ((aux_sym_779.aux_lem_11905 ch aux_sym_1524 aux_sym_6407 J.toAuxStruct68 ((aux_sym_10665.P.aux_eq_lem_1843 hx).symm ▸ aux_sym_10665.P.aux_sym_4150) aux_sym_7014).comp_of_eq (A.analyticAt 0) (map_zero A)),
      by simp only [map_zero, aux_sym_619, e x hx], a0.mono fun w m => by simp only [e _ m.1, (K.bij.2 _ m.1).2.1]⟩
  have cp : ∀ {ι : Type} [Fintype ι] (R : (Fin K.N → ℂ) → ι → ℂ), AnalyticAt ℂ R (K.cd x) →
      fderiv ℂ (R ∘ τ) 0 = (fderiv ℂ R (K.cd x)).comp (fderiv ℂ τ 0) := fun R a =>
    a2 ▸ fderiv_comp 0 (a2.symm ▸ a.differentiableAt) a1.differentiableAt
  have aux_sym_7635 : Function.Injective (fderiv ℂ τ 0) := fun u v e => t2 (by
    rw [← T.fderiv (x := 0), ← EventuallyEq.fderiv_eq (f₁ := (fun v => D.co x (K.pt v)) ∘ τ) ((a0.and a3).mono fun w m =>
      (congrArg _ m.2).trans m.1.2), cp _ (aux_sym_779.aux_lem_11905 ch aux_sym_1524 aux_sym_6407 K.toAuxStruct68 hx aux_sym_5336)]
    exact congrArg (fderiv ℂ _ (K.cd x)) e)
  obtain ⟨-, -, -, -, aux_sym_5811⟩ := aux_sym_5355 D K.toAuxStruct68
  have aux_sym_5420 := fun k => (aux_sym_5811 _).1 (B.aux_sym_5811 k).1
  have ar : ∀ k, AnalyticAt ℂ (fun v => aux_sym_9078.F.aux_sym_138 θ i₀ (K.pt v) k) (K.cd x) := fun k =>
    (aux_sym_5420 k _ aux_sym_5336).div (aux_sym_5420 i₀ _ aux_sym_5336) (aux_sym_5555.symm ▸ n)
  obtain ⟨f, aux_sym_4725⟩ := aux_sym_298.aux_sym_7565 B aux_sym_5420 aux_sym_5336 (aux_sym_5555.symm ▸ n)
  have h_step_21207 := analyticAt_pi_iff.2 fun p => ar (f p)
  obtain ⟨I, h⟩ := aux_sym_10587 (h_step_21207.comp_of_eq a1 a2) (by rw [cp _ h_step_21207]; exact aux_sym_4725.comp aux_sym_7635) L fun w e => t2 (by
    have s : T w ∈ aux_sym_13 (V ⊓ LinearMap.ker (δ - 1).mulVecLin) := aux_lem_3956.2 fun φ => ⟨aux_lem_3956.1 (t1 w).1 φ, by
      rw [SetLike.mem_coe, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, ← aux_sym_4184, ← hL, e, one_mulVec, sub_self]⟩
    rw [map_zero, ← sl _ (t1 w)]
    refine N.MatrixDetNs5.aux_eq_zero_lem_293 ((Submodule.span_le (p := LinearMap.ker (D.aux_sym_905 x).mulVecLin)).2 (Set.image_subset_iff.2 fun a m => ?_) s)
    exact (aux_eq_lem_7300 x _).trans ((congrArg aux_sym_135 (hd a m.1 (sub_eq_zero.1 (by
      simpa only [mulVecLin_apply, sub_mulVec, one_mulVec] using LinearMap.mem_ker.1 m.2)))).trans (funext fun _ => rfl)))
  have aux_sym_8248 : Tendsto (fun w => J.pt (A w)) (𝓝 0) (𝓝[D.aux_sym_179 V x] x) := tendsto_nhdsWithin_iff.2 ⟨by
    simpa only [map_zero, aux_sym_619, Function.comp_def] using (((J.aux_sym_5420.1 _ aux_sym_7014).continuousAt.comp_of_eq A.continuous.continuousAt
      (map_zero A))).tendsto, a0.mono fun w m => (aux_sym_3055 _ m.1).2 (m.2.symm ▸ t1 w)⟩
  refine ⟨f ∘ I, h.trans ((map_congr ?_).trans_le (map_mono aux_sym_8248))⟩
  filter_upwards [a0, a3, (L.continuous.tendsto' 0 0 (map_zero L)).eventually a3] with w m e e'
  have := (aux_sym_4350 _ (aux_sym_5026.2 _ m.1)).2
  rw [aux_eq_lem_11382 ch aux_sym_5026 hx fx m.1, m.2, ← hL] at this
  simp only [Function.comp_def, e, e'.trans this]
  rfl

end aux_sym_6671.aux_sym_2639.AuxNs3977
