import Proofs.Matrix.MatrixDetRingHom34
import Proofs.MvPolynomial.MvpolyMatrixLinearMap24
import Proofs.Matrix.MatrixDetLinearMapLe6
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.Z.AuxNs34
open Matrix Filter Topology Metric aux_sym_6671.AuxStruct54 aux_sym_6671.H aux_sym_6671.L aux_sym_6671.aux_sym_2902
open aux_sym_9078 (aux_sym_5591)
open aux_sym_9078.F (aux_sym_138)
open aux_sym_6671.aux_sym_298 (AuxStruct68)
variable {M : ℕ} {D : AuxStruct54} {γ : aux_sym_5527 D.n} {y : aux_sym_3583 D.n ℝ} {κ I : Type} [Fintype κ] {θ : aux_sym_3583 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)}
  {z : I → aux_sym_3583 D.n ℝ} {c₀ : κ} {u : κ → ℂ}

theorem aux_lem_28525 {x : aux_sym_3583 D.n ℝ} (h : aux_sym_5591 (θ x) (θ y)) : aux_sym_138 θ c₀ y = aux_sym_138 θ c₀ x := funext (aux_lem_26092 h c₀)
theorem tendsto_nhds_of_filter_lem_5 {l : Filter I} (g : γ ∈ D.aux_sym_5807 M) (t : Tendsto z l (𝓝[D.X] y)) :
    Tendsto (fun i => aux_sym_47 γ (z i)) l (𝓝[D.X] aux_sym_47 γ y) :=
  (((continuous_const.matrix_mulVec continuous_id : Continuous (aux_sym_47 γ)).continuousWithinAt).tendsto_nhdsWithin
    fun _ => aux_sym_3705 g).comp t
theorem aux_iff_lem_611 {N : ℕ} {β : aux_sym_5527 D.n} (g : γ ∈ D.aux_sym_5807 N) (b : β ∈ D.aux_sym_5807 N) : γ * β⁻¹ ∈ D.aux_sym_5807 M ↔ aux_sym_2711 M γ.1 β.1 := by
  refine ⟨fun h => ?_, fun h => aux_lem_26490 (mul_mem g (inv_mem b)) ?_⟩
  · have := aux_sym_6724 (aux_sym_8451 h) (aux_sym_6933 (A := β.1))
    rwa [one_mul, ← Units.val_mul, inv_mul_cancel_right] at this
  · have := aux_sym_6724 h (aux_sym_6933 (A := β⁻¹.1))
    rwa [β.mul_inv] at this
theorem aux_sym_205 (M0 : 0 < M) (𝒰 : Ultrafilter I) {g : I → aux_sym_5527 D.n} (h : ∀ᶠ i in (𝒰 : Filter I), g i ∈ D.aux_sym_5807 3) :
    ∃ γ ∈ D.aux_sym_5807 3, ∀ᶠ i in (𝒰 : Filter I), γ * (g i)⁻¹ ∈ D.aux_sym_5807 M := by
  haveI : NeZero M := ⟨M0.ne'⟩
  obtain ⟨t, e⟩ := (𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M))).eq_pure_of_finite
  have k : ∀ᶠ i in (𝒰 : Filter I), (g i).1.map (Int.castRingHom (ZMod M)) = t :=
    show {t} ∈ 𝒰.map fun i => (g i).1.map (Int.castRingHom (ZMod M)) by rw [e]; exact Ultrafilter.mem_pure.2 rfl
  obtain ⟨j, a, b⟩ := (h.and k).exists
  exact ⟨g j, a, (h.and k).mono fun i c => (aux_iff_lem_611 a c.1).2 (aux_lem_1067.2 (b.trans c.2.symm))⟩
variable (c : AuxStruct68 D) (h : D.Base M θ 𝒯)
include c h
theorem aux_decl_22 : ContinuousOn θ D.X := continuousOn_pi.2 fun k =>
  (((aux_sym_10665.P.aux_sym_8271 c).1 (h.aux_sym_5811 k).1).continuousOn.comp c.aux_sym_5420.2 fun y m => (c.bij.2 y m).1).congr fun y m =>
    (congrArg (θ · k) (c.bij.2 y m).2.1).symm
theorem ne_zero_of_tendsto_eventually_lem {l : Filter I} [l.NeBot] {x : I → aux_sym_3583 D.n ℝ} (m : y ∈ D.X) (t : Tendsto z l (𝓝[D.X] y))
    (n : ∀ᶠ i in l, θ (x i) c₀ ≠ 0 ∧ aux_sym_5591 (θ (x i)) (θ (z i))) (r : Tendsto (fun i => aux_sym_138 θ c₀ (x i)) l (𝓝 u)) :
    θ y c₀ ≠ 0 ∧ aux_sym_138 θ c₀ y = u := by
  have t1 := (aux_decl_22 c h y m).tendsto.comp t
  have e : θ y = θ y c₀ • u := tendsto_nhds_unique_of_eventuallyEq t1 ((tendsto_pi_nhds.1 t1 c₀).smul r)
    (n.mono fun i a => funext fun b => (mul_div_cancel₀ _ ((aux_lem_28682 a.2 c₀).2 a.1)).symm.trans (congrArg _ (aux_lem_26092 a.2 c₀ b)))
  have n0 : θ y c₀ ≠ 0 := fun w => h.model.ne y m (by rw [e, w, zero_smul])
  exact ⟨n0, funext fun b => (div_eq_iff n0).2 ((congrFun e b).trans (mul_comm _ _))⟩
theorem tendsto_eventually_ne_zero_of_finset_lem (M0 : 0 < M) (𝒰 : Ultrafilter I) (n : ∀ᶠ i in (𝒰 : Filter I), z i ∈ D.X ∧ θ (z i) c₀ ≠ 0)
    (r : Tendsto (fun i => aux_sym_138 θ c₀ (z i)) 𝒰 (𝓝 u)) {T : Finset κ} (hT : T ∈ 𝒯) (u0 : ∏ k ∈ T, u k ≠ 0) :
    ∃ (g : I → aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ), y ∈ D.X ∧ (∀ᶠ i in (𝒰 : Filter I), g i ∈ D.aux_sym_5807 M) ∧
      Tendsto (fun i => aux_sym_47 (g i) (z i)) 𝒰 (𝓝[D.X] y) ∧ θ y c₀ ≠ 0 ∧ aux_sym_138 θ c₀ y = u := by
  obtain ⟨C, hC⟩ := ((eventually_all_finset T).2 fun k a => (tendsto_id.atTop_mul_const
    (norm_pos_iff.2 (Finset.prod_ne_zero_iff.1 u0 k a))).eventually_gt_atTop ‖u‖).exists
  obtain ⟨𝒞, fin, aux_sym_5928, low⟩ := h.low
  choose! b hb using fun a ha => (low a ha).elim fun Θ x => aux_sym_298.norm_le_lem_292 (θ := θ) c M0 hT subset_rfl C x.1 x.2
  obtain ⟨b₀, aux_sym_8407⟩ := (fin.image b).bddAbove
  have k : ∀ᶠ i in (𝒰 : Filter I), ∃ γ, γ ∈ D.aux_sym_5807 M ∧ aux_sym_47 γ (z i) ∈ closedBall 0 b₀ ∩ D.X := by
    filter_upwards [n, (eventually_all_finset T).2 fun k a => r.norm.eventually_lt
      ((tendsto_pi_nhds.1 r k).norm.const_mul C) (hC k a)] with i a e
    obtain ⟨γ, g, s, s1, s2⟩ := aux_sym_5928 _ a.1
    have p : aux_sym_5591 (aux_sym_138 θ c₀ (z i)) (θ (z i)) := ⟨_, a.2, funext fun b => (mul_div_cancel₀ _ a.2).symm⟩
    exact ⟨γ, g, mem_closedBall_zero_iff.2 ((hb s s1 _ s2 fun k w => (aux_sym_298.norm_iff_of_complex_lem (aux_lem_1605 h g a.1)).2
      ((aux_sym_298.norm_iff_of_complex_lem p).2 (e k w).le)).trans (aux_sym_8407 ⟨s, s1, rfl⟩)), aux_sym_3705 g a.1⟩
  obtain ⟨g, hg⟩ := k.choice
  obtain ⟨y, m, t⟩ := ((isCompact_closedBall 0 b₀).inter_right (aux_lem_25823 _ _ _ D.mem).2.2.2.1).ultrafilter_le_nhds
    (𝒰.map fun i => aux_sym_47 (g i) (z i)) (le_principal_iff.2 (hg.mono fun _ a => a.2))
  have t' : Tendsto (fun i => aux_sym_47 (g i) (z i)) 𝒰 (𝓝[D.X] y) := tendsto_nhdsWithin_iff.2 ⟨t, hg.mono fun _ a => a.2.2⟩
  exact ⟨g, y, m.2, hg.mono fun _ a => a.1, t', ne_zero_of_tendsto_eventually_lem c h m.2 t'
    ((n.and hg).mono fun i a => ⟨a.1.2, aux_lem_1605 h a.2.1 a.1.1⟩) r⟩
omit c h

theorem aux_sym_7063 (aux_sym_5355 : aux_sym_298.auxDef_229) (ci : aux_sym_9078.aux_sym_5475.complexAnalyticDerivDef_5) : AuxNs3713 := by
  intro D M κ _ θ 𝒯 M0 _ h c c₀ v aux_sym_6589 h0
  obtain ⟨-, -, -, -, aux_sym_5811⟩ := aux_sym_5355 D c
  have hA : ∀ k, AnalyticOnNhd ℂ (fun v => θ (c.pt v) k) c.Ω := fun k => (aux_sym_5811 _).1 (h.aux_sym_5811 k).1
  obtain ⟨f, hf⟩ := aux_sym_298.aux_sym_7565 h hA aux_sym_6589 h0
  obtain ⟨ψ, a1, a2, -⟩ := ci _ (fun y p => aux_sym_138 θ c₀ (c.pt y) (f p)) v
    (analyticAt_pi_iff.2 fun p => (hA _ v aux_sym_6589).div (hA _ v aux_sym_6589) h0) hf
  refine ⟨fun u => ψ (u ∘ f), AnalyticAt.comp (g := ψ) (f := fun u : κ → ℂ => u ∘ f) a1 (analyticAt_pi_iff.2 fun p =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) (f p)).analyticAt _), a2, mem_iff_ultrafilter.2 fun 𝒰 le => ?_⟩
  by_cases e : ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), ∃ x, x ∈ D.X ∧ θ x c₀ ≠ 0 ∧ aux_sym_138 θ c₀ x = u
  swap
  · exact (Ultrafilter.eventually_not.2 e).mono fun u a b => absurd b a
  obtain ⟨z, hz⟩ := e.choice
  obtain ⟨m, aux_sym_3389⟩ := c.bij.1 v aux_sym_6589
  obtain ⟨T, hT, t0⟩ := h.model.aux_sym_4076 _ m
  obtain ⟨g, y, aux_sym_2778, y2, h_step_28263, aux_sym_9215, h_step_20990⟩ := tendsto_eventually_ne_zero_of_finset_lem c h M0 𝒰 (hz.mono fun _ a => ⟨a.1, a.2.1⟩)
    ((tendsto_id'.2 le).congr' (hz.mono fun u a => a.2.2.symm)) hT
    (Finset.prod_ne_zero_iff.2 fun k a => div_ne_zero (Finset.prod_ne_zero_iff.1 t0 k a) h0)
  obtain ⟨β, aux_sym_8407, aux_sym_6691⟩ := (h.sep _ aux_sym_2778 _ m).1 (aux_sym_4935 aux_sym_9215 h0 fun b => (congrFun h_step_20990 b).symm)
  have t := tendsto_nhds_of_filter_lem_5 aux_sym_8407 h_step_28263
  rw [← aux_sym_6691] at t
  have t' := (c.aux_sym_5420.2 _ m).tendsto.comp t
  rw [aux_sym_3389] at t'
  change ∀ᶠ u in (𝒰 : Filter (κ → ℂ)), _ → aux_sym_138 θ c₀ (c.pt (ψ (u ∘ f))) = u
  filter_upwards [hz, y2, t'.eventually a2] with u a b d _
  have w := aux_sym_3705 b a.1
  have k := (aux_lem_28525 (aux_lem_1605 h aux_sym_8407 w)).trans ((aux_lem_28525 (aux_lem_1605 h b a.1)).trans a.2.2)
  have p := (c.bij.2 _ (aux_sym_3705 aux_sym_8407 w)).2.1
  change ψ (aux_sym_138 θ c₀ (c.pt (c.cd (aux_sym_47 β (aux_sym_47 (g u) (z u))))) ∘ f) = c.cd (aux_sym_47 β (aux_sym_47 (g u) (z u))) at d
  rw [p, k] at d
  exact (congrArg (fun s => aux_sym_138 θ c₀ (c.pt s)) d).trans ((congrArg _ p).trans k)

end aux_sym_6671.Z.AuxNs34
