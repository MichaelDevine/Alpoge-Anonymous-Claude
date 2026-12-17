import Proofs.Polynomial.PolyMatrixComplexDefs3
import Proofs.Matrix.MatrixComplexFilter16
import Proofs.Matrix.MatrixDetSubmodule45

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_6671.aux_sym_2639.aux_sym_4937
open Matrix Complex Metric Filter Topology aux_sym_6671.L aux_sym_6671.Z.aux_sym_4567
open aux_sym_6671.aux_sym_10665 (aux_sym_4497)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
variable {D : AuxStruct54}

theorem aux_sym_1445 {M κ : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] [Fintype κ] (S : Submodule ℂ M) {e : ℕ}
    (h : Module.finrank ℂ S = e) (Λ : M →ₗ[ℂ] κ → ℂ) (inj : ∀ ξ ∈ S, Λ ξ = 0 → ξ = 0) :
    ∃ I : Fin e → κ, ∀ τ, ∃ ξ ∈ S, Λ ξ ∘ I = τ ∧ ‖Λ ξ‖ ≤ e * ‖τ‖ := by
  let b := (Module.finBasisOfFinrankEq ℂ S h).equivFun.symm
  have k : ∀ v, LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap) *ᵥ v = Λ (b v) := fun v => LinearMap.toMatrix'_mulVec _ v
  obtain ⟨I, hI⟩ := aux_sym_6674 (LinearMap.toMatrix' (Λ ∘ₗ S.subtype ∘ₗ b.toLinearMap)) fun v z =>
    b.map_eq_zero_iff.1 (Subtype.ext (inj _ (b v).2 ((k v).symm.trans z)))
  refine ⟨I, fun τ => ?_⟩
  obtain ⟨v, a⟩ := hI τ
  rw [k] at a
  exact ⟨_, (b v).2, a⟩

theorem aux_lem_14176 (c : AuxStruct68 D) : ∃ (Φ : (Fin D.n → Fin D.n → ℂ) → Fin c.N → ℂ) (T : aux_sym_3583 D.n ℂ →ₗ[ℂ] Fin c.N → ℂ) (ε K : ℝ), 0 < ε ∧ 0 < K ∧
    DifferentiableOn ℂ Φ (ball (aux_sym_262 1) ε) ∧ (∀ h ∈ ball (aux_sym_262 1) ε, ‖Φ h - c.cd D.y₀‖ ≤ K * ‖h - aux_sym_262 1‖) ∧
    (∀ Z, fderiv ℂ Φ (aux_sym_262 1) (aux_sym_262 (ad D.L ℂ Z)) = T Z ∧ c.B *ᵥ T Z = D.pm D.y₀ *ᵥ Z) ∧
    ∀ h, aux_sym_4497 D h → aux_sym_262 (h.map ofReal) ∈ ball (aux_sym_262 1) ε → c.pt (Φ (aux_sym_262 (h.map ofReal))) = h *ᵥ D.y₀ := by
  have m0 := aux_sym_10665.P.aux_sym_4150 (D := D)
  obtain ⟨F, aux_sym_5369, aux_sym_4354⟩ := aux_sym_298.aux_sym_3719.left c
  obtain ⟨Φ, aux_sym_1240, aux_sym_10781, k⟩ := aux_sym_6407 D _ m0 _ m0
  replace aux_sym_1240 : AnalyticAt ℂ Φ (aux_sym_262 1) := aux_sym_1240
  have aux_sym_5336 : ∀ᶠ g in 𝓝 (aux_sym_262 (1 : aux_sym_5046 D.n ℂ)), N.AuxNs120 D g → ∃ y ∈ Set.univ, N.complexDef_122 D g D.y₀ y ∧ D.co D.y₀ y = Φ g := k _ univ_mem
  have aux_sym_5555 : ∀ᶠ g in 𝓝 (aux_sym_262 (1 : aux_sym_5046 D.n ℂ)), ∀ h, aux_sym_4497 D h → aux_sym_262 (h.map ofReal) = g → F (Φ g) = c.cd (h *ᵥ D.y₀) := aux_sym_5336.mono fun g a h r e => by
    subst e
    obtain ⟨y, -, aux_sym_8407, aux_sym_6691⟩ := a (aux_lem_24750 r.1)
    rw [← aux_sym_6691, aux_sym_10665.Y.aux_eq_lem_5899 aux_sym_8407]
    exact aux_sym_4354 _ (r.2 _ m0)
  have a2 : AnalyticAt ℂ (fun g => F (Φ g)) (aux_sym_262 1) := (aux_sym_298.MvpolyMatrixNs34.aux_sym_378 F _).comp aux_sym_1240
  have e1 : F (Φ (aux_sym_262 1)) = c.cd D.y₀ := (aux_sym_5555.self_of_nhds 1 ⟨N.MatrixDetNs5.aux_lem_2885, fun y hy => by rwa [one_mulVec]⟩
    (congrArg aux_sym_262 (Matrix.map_one _ ofReal_zero ofReal_one))).trans (by rw [one_mulVec])
  obtain ⟨K, K0, hK⟩ := Asymptotics.isBigO_iff'.1 a2.differentiableAt.isBigO_sub
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 (a2.eventually_analyticAt.and (hK.and aux_sym_5555))
  refine ⟨fun g => F (Φ g), F ∘ₗ (D.pm D.y₀).mulVecLin, ε, K, ε0, K0, fun g hg => (hε g hg).1.differentiableAt.differentiableWithinAt,
    fun g hg => e1 ▸ (hε g hg).2.1, fun Z => ⟨?_, ?_⟩, fun h r hg => ?_⟩
  · have := ((LinearMap.toContinuousLinearMap F).hasFDerivAt.comp (aux_sym_262 1) aux_sym_1240.differentiableAt.hasFDerivAt).fderiv
    exact (congrArg (· (aux_sym_262 (ad D.L ℂ Z))) this).trans (congrArg F (aux_sym_10781 Z rfl))
  · obtain ⟨w, hw⟩ := aux_sym_298.MatrixDetNs28.aux_decl_369 c aux_lem_25823 aux_lem_31058 Z
    show c.B *ᵥ F (D.pm D.y₀ *ᵥ Z) = _
    rw [← hw, aux_sym_5369]
  · exact (congrArg c.pt ((hε _ hg).2.2 h r rfl)).trans (c.bij.2 _ (r.2 _ m0)).2.1

theorem aux_sym_158 {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup G]
    [NormedSpace ℂ G] {n : ℕ} {δ K L ε r W : ℝ} {H A : E → aux_sym_5046 n ℂ} (h : AuxStruct302 δ K H 1 A) (δ0 : 0 < δ) {Φ : (Fin n → Fin n → ℂ) → F} {v : F}
    (ε0 : 0 < ε) (h_step_43083 : 0 < L) (d : DifferentiableOn ℂ Φ (ball (aux_sym_262 1) ε)) (l : ∀ g ∈ ball (aux_sym_262 1) ε, ‖Φ g - v‖ ≤ L * ‖g - aux_sym_262 1‖)
    {U : F → G} (aux_sym_6612 : 0 < r) (u : DifferentiableOn ℂ U (ball v r)) (aux_sym_5737 : 0 < W) (aux_sym_3055 : δ⁻¹ ≤ W) (aux_sym_2416 : 2 * K / δ * ε⁻¹ ≤ W)
    (aux_sym_9490 : L * (2 * K / δ) * r⁻¹ ≤ W) : (∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ aux_sym_262 (H z) ∈ ball (aux_sym_262 1) ε ∧ Φ (aux_sym_262 (H z)) ∈ ball v r) ∧
      DifferentiableOn ℂ (fun z => U (Φ (aux_sym_262 (H z)))) (ball 0 W⁻¹) ∧
        ∀ w, fderiv ℂ (fun z => U (Φ (aux_sym_262 (H z)))) 0 w = fderiv ℂ U v (fderiv ℂ Φ (aux_sym_262 1) (aux_sym_262 (A w))) := by
  obtain ⟨f1, f2, aux_sym_2616⟩ := h.aux_decl_204 δ0
  have s : ∀ {z : E} {k e : ℝ}, z ∈ ball (0 : E) W⁻¹ → 0 < e → k * e⁻¹ ≤ W → k * ‖z‖ < e := fun {z k e} hz e0 a => by
    rw [mul_inv_le_iff₀ e0] at a
    rw [mem_ball_zero_iff, ← mul_one W⁻¹, lt_inv_mul_iff₀ aux_sym_5737] at hz
    exact (mul_le_mul_of_nonneg_right a (norm_nonneg z)).trans_lt (by rw [mul_right_comm]; exact mul_lt_of_lt_one_left e0 hz)
  have m : ∀ z ∈ ball (0 : E) W⁻¹, ‖z‖ < δ ∧ aux_sym_262 (H z) ∈ ball (aux_sym_262 1) ε ∧ Φ (aux_sym_262 (H z)) ∈ ball v r := fun z hz => by
    have a1 : ‖z‖ < δ := (one_mul _).symm.trans_lt (s hz δ0 (by rwa [one_mul]))
    have a2 := f2 z (mem_ball_zero_iff.2 a1)
    have a3 := mem_ball_iff_norm.2 (a2.trans_lt (s hz ε0 aux_sym_2416))
    exact ⟨a1, a3, mem_ball_iff_norm.2 (((l _ a3).trans (mul_le_mul_of_nonneg_left a2 h_step_43083.le)).trans_lt
      ((mul_assoc _ _ _).symm.trans_lt (s hz aux_sym_6612 aux_sym_9490)))⟩
  refine ⟨m, u.comp (d.comp (f1.mono fun z hz => mem_ball_zero_iff.2 (m z hz).1) fun z hz => (m z hz).2.1) fun z hz => (m z hz).2.2,
    fun w => ?_⟩
  have e1 : aux_sym_262 1 = aux_sym_262 (H 0) := by rw [h.zero]
  have e2 : v = Φ (aux_sym_262 (H 0)) := by
    have := l _ (mem_ball_self ε0)
    rw [sub_self, norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at this
    rw [← e1, this]
  have d1 := (f1.differentiableAt (ball_mem_nhds _ δ0)).hasFDerivAt
  have d2 := (d.differentiableAt (ball_mem_nhds _ ε0)).hasFDerivAt
  have d3 := (u.differentiableAt (ball_mem_nhds _ aux_sym_6612)).hasFDerivAt
  rw [← aux_sym_2616]
  generalize fderiv ℂ U v = U' at d3 ⊢
  generalize fderiv ℂ Φ (aux_sym_262 1) = Φ' at d2 ⊢
  rw [e1] at d2
  rw [e2] at d3
  exact congrArg (· w) (HasFDerivAt.comp (f := fun z => Φ (aux_sym_262 (H z))) 0 d3 (HasFDerivAt.comp (f := fun z => aux_sym_262 (H z)) 0 d2 d1)).fderiv

theorem complex_deriv_le_of_det_lem {N : ℕ} {U : (Fin N → ℂ) → Fin N → ℂ} {v : Fin N → ℂ} {E : ℝ} (aux_sym_10280 : 1 ≤ E) (u : DifferentiableOn ℂ U (ball v E⁻¹))
    (b : ∀ z ∈ ball v E⁻¹, ‖U z‖ ≤ 3) (d : E⁻¹ ≤ ‖(fderiv ℂ U v).det‖) (w : Fin N → ℂ) :
    ‖w‖ ≤ E * (N * (N.factorial * (6 * E) ^ N) * ‖fderiv ℂ U v w‖) := by
  have aux_sym_5432 : 0 < E := one_pos.trans_le aux_sym_10280
  have s := aux_lem_4004 (inv_pos.2 aux_sym_5432) u b
  have k := of_matrix_lem_149 (M := LinearMap.toMatrix' (fderiv ℂ U v).toLinearMap) (x := 6 * E) (by linarith) (fun i j =>
    (norm_le_pi_norm (fderiv ℂ U v (Pi.single j 1)) i).trans (((fderiv ℂ U v).le_opNorm _).trans (by
      rw [Pi.norm_single, norm_one, mul_one]; exact s.trans_eq (by rw [div_inv_eq_mul]; norm_num)))) w
  rw [LinearMap.det_toMatrix', LinearMap.toMatrix'_mulVec, Fintype.card_fin] at k
  rw [← inv_mul_le_iff₀ aux_sym_5432]
  exact (mul_le_mul_of_nonneg_right d (norm_nonneg w)).trans k

end aux_sym_6671.aux_sym_2639.aux_sym_4937
