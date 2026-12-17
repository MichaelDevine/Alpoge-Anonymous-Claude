import Proofs.Matrix.MatrixComplexAnalytic15

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2962.Ab
open Matrix Complex Filter Topology aux_sym_6671.aux_sym_10665.P
open aux_sym_10665 (aux_sym_364)
open aux_sym_298.aux_sym_9507 (aux_lem_7335)
variable {D : AuxStruct54} (K : AuxStruct76 D) (cn : aux_sym_10665.auxDef_10560) (aux_sym_1524 : N.auxDef_11238) (aux_sym_822 : aux_sym_7375) (aux_sym_7353 : mvpolyTraceRingHomDef) {k : ℕ} {f g f' : aux_sym_6710 D} {y : aux_sym_3583 D.n ℝ}
  {β γ : aux_sym_5527 D.n}

theorem eventually_nhds_eq_of_complex_lem_11 {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    [FiniteDimensional ℂ F] {Φ : E → F} {a : E} (h : AnalyticAt ℂ Φ a) (i : Function.Injective (fderiv ℂ Φ a)) :
    ∃ Ψ : F → E, ∀ᶠ x in 𝓝 a, Ψ (Φ x) = x := by
  obtain ⟨L, hL⟩ := (fderiv ℂ Φ a).toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 i)
  have : HasStrictFDerivAt (L ∘ Φ) (ContinuousLinearEquiv.refl ℂ E : E →L[ℂ] E) a :=
    ((LinearMap.toContinuousLinearMap L).hasStrictFDerivAt.comp a h.hasStrictFDerivAt).congr_fderiv
      (ContinuousLinearMap.ext fun v => LinearMap.congr_fun hL v)
  exact ⟨fun z => this.localInverse _ _ _ (L z), this.eventually_left_inverse⟩
theorem aux_eq_lem_16653 {c d : aux_sym_8668 D} (h1 : c.σ = d.σ) (h2 : c.y = d.y) (h3 : c.y' = d.y') (h4 : c.h = d.h) (z : K.lam d ≠ 0)
    (h5 : K.lam c = K.lam d) : c = d := by
  obtain ⟨σ, y, y', h, s, o⟩ := c
  obtain ⟨σ₁, y₁, h_step_11537, h₁, s₁, o₁⟩ := d
  dsimp only at h1 h2 h3 h4
  subst h1 h2 h3 h4
  obtain rfl : s = s₁ := mul_right_cancel₀ (right_ne_zero_of_mul z) h5
  rfl
theorem aux_sym_3653 (γ : aux_sym_5527 D.n) (y : aux_sym_3583 D.n ℝ) : aux_sym_47 γ⁻¹ (aux_sym_47 γ y) = y := by rw [← aux_sym_10662, inv_mul_cancel, aux_sym_324]

section
include cn
theorem aux_sym_7718 (h : γ ∈ D.aux_sym_5807 3) (hy : y ∈ D.X) : aux_sym_10665.aux_sym_120 D γ k (aux_sym_10665.aux_sym_120 D β k f) y = aux_sym_10665.aux_sym_120 D (β * γ) k f y := by
  rw [aux_sym_10665.aux_sym_120, aux_sym_10665.aux_sym_120, aux_sym_10665.aux_sym_120, aux_sym_10662, aux_sym_1428, (aux_sym_8275 cn (aux_lem_7335 h) hy).2.1, mul_pow, div_div]
theorem aux_eq_lem_14531 (h : γ ∈ D.aux_sym_5807 3) (hy : y ∈ D.X) : aux_sym_10665.aux_sym_120 D γ⁻¹ k (aux_sym_10665.aux_sym_120 D γ k f) y = f y := by
  rw [aux_sym_7718 cn (inv_mem h) hy, mul_inv_cancel, aux_sym_10665.aux_sym_120, aux_sym_324, show aux_sym_364 D 1 = 1 from aux_sym_2281.B.aux_eq_lem_9070, aux_eq_lem_13875 cn hy, one_pow, div_one]
theorem aux_eq_lem_11283 (m : D.AuxStruct153 3 k f) (h : γ ∈ D.aux_sym_5807 3) (hy : y ∈ D.X) : aux_sym_10665.aux_sym_120 D γ k f y = f y :=
  (congrArg (· / _) (m.2 γ h y hy)).trans (mul_div_cancel_left₀ _ (pow_ne_zero k (aux_sym_8275 cn (aux_lem_7335 h) hy).1))
end
include K aux_sym_822 in
theorem aux_eq_lem_2265 (h : γ ∈ D.aux_sym_5807 3) (hy : y ∈ D.X) : aux_sym_192 D (aux_sym_364 D γ) y = aux_sym_47 γ y :=
  (aux_sym_822 D K _ (aux_eq_lem_10405 (aux_lem_7335 h)).1 y hy _ ((aux_eq_lem_10405 (aux_lem_7335 h)).2.2 y hy)).1

include aux_sym_7353
theorem nhds_iff_lem {c : aux_sym_8668 D} (h : K.J c k f f') : K.J c k g f' ↔ f =ᶠ[𝓝[D.X] c.y] g := by
  obtain ⟨d, -, -, e, -, -, i⟩ := (aux_sym_7353 D K c).2.2.2.2.2.2.1
  rw [i, ← e]
  exact ((aux_sym_7353 D K d).2.2.2.1 _ _ _ ((i _ _ _).1 h)).2.2.2.1 g
include cn aux_sym_822
theorem aux_sym_8248 (d : aux_sym_8668 D) (h : γ ∈ D.aux_sym_5807 3) : ∃ d' : aux_sym_8668 D, d'.σ = d.σ ∧ d'.y' = d.y' ∧
    ∀ k f g, K.J d k (aux_sym_10665.aux_sym_120 D γ k f) g → K.J d' k f g := by
  have m := aux_sym_9938 (aux_lem_7335 h) d.ok.1
  have a := aux_eq_lem_10405 (aux_lem_7335 (inv_mem h))
  obtain ⟨t, t1, t2, aux_sym_9222, aux_sym_8421, aux_sym_9739⟩ := (aux_sym_7353 D K d).2.2.2.2.2.2.2.2.2 _ a.1 _ m _ (a.2.2 _ m)
  rw [aux_sym_3653] at aux_sym_9222
  obtain ⟨-, -, -, -, -, -, -, cm, aux_sym_8801, -⟩ := aux_sym_7353 D K t
  obtain ⟨u, u1, -, aux_sym_10939, -, -, -, h_step_49931⟩ := cm d aux_sym_9222.symm
  refine ⟨u, by rw [u1, t1]; rfl, aux_sym_10939, fun k f g j => h_step_49931 _ _ _ _ (((aux_sym_8801 t1).2 _ _ _).2 ⟨aux_sym_9222 ▸ ((aux_sym_7353 D K d).2.2.2.1 _ _ _ j).1,
    eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) j⟩
  rw [aux_sym_9739, one_pow, one_smul, aux_sym_8421, aux_decl_659, aux_eq_lem_2265 K aux_sym_822 (inv_mem h) hx]
  exact (aux_eq_lem_14531 cn h hx).symm

include aux_sym_1524
theorem aux_lem_16404 (aux_sym_2 : complexEventuallyNhdsDef_17) (aux_sym_4369 : auxDef_8522) {r : ℕ} {θ θ' : aux_sym_3583 D.n ℝ → Fin r → ℂ} (B : AuxStruct50 3 k θ) {e : aux_sym_5046 D.n ℝ} (aux_sym_1889 : submoduleDef_111 D e) {c d : aux_sym_8668 D}
    (aux_sym_7980 : K.aux_sym_733 c k θ θ') (hσ : d.σ = c.σ) (hy : d.y' = c.y') (aux_sym_1282 : K.aux_sym_733 d k θ θ') : (∃ β ∈ D.aux_sym_5807 3, d.y = aux_sym_47 β c.y) ∧
    ∀ β ∈ D.aux_sym_5807 3, d.y = aux_sym_47 β c.y → K.lam d ^ k = K.lam c ^ k ∧
      c.h * (e.map ofReal).map c.σ = d.h * aux_sym_364 D β * (e.map ofReal).map c.σ ∧
        ∀ j f f', K.J d (k * j) f f' → K.J c (k * j) (aux_sym_10665.aux_sym_120 D β (k * j) f) f' := by
  obtain ⟨I, inj, -⟩ := aux_sym_4369 D K k r θ B d.y d.ok.1
  obtain ⟨⟨𝒯, b, -⟩, -, aux_sym_4243, -⟩ := B
  obtain ⟨i, aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145, aux_sym_8537, aux_sym_9517⟩ := (aux_sym_7353 D K d).2.2.2.2.2.2.1
  obtain ⟨t, t1, t2, aux_sym_9222, aux_sym_8421, -, aux_sym_7625, aux_sym_1493⟩ := (aux_sym_7353 D K c).2.2.2.2.2.2.2.1 i (aux_sym_4725.trans hy)
  have h_step_41476 : t.σ = .refl ℂ := by rw [t1, aux_sym_7635, hσ]; exact c.σ.self_trans_symm
  obtain ⟨-, -, -, -, -, -, -, cm, aux_sym_8801, -⟩ := aux_sym_7353 D K t
  obtain ⟨tr, aux_sym_2646⟩ := aux_sym_8801 h_step_41476
  rw [t2, aux_sym_9222, aux_sym_5959] at tr aux_sym_2646
  have ta := t.ok.2.2.1
  have hθ : ∀ᶠ x in 𝓝[D.X] c.y, θ x = (K.lam t ^ k / D.aux_sym_9256 t.h x ^ k) • θ (aux_sym_192 D t.h x) :=
    (eventually_all.2 fun a => ((aux_sym_2646 _ _ _).1 (aux_sym_1493 _ _ _ _ (aux_sym_7980 a) ((aux_sym_9517 _ _ _).1 (aux_sym_1282 a)))).2).mono fun x h => funext fun a =>
      (h a).trans (by simp only [aux_decl_659, Pi.smul_apply, smul_eq_mul]; ring)
  obtain ⟨m0, m1, aux_sym_1112, -⟩ := aux_sym_822 D K t.h ta c.y c.ok.1 d.y tr
  have pr : Tendsto (fun x => (t.h, x)) (𝓝[D.X] c.y) (𝓝 t.h ×ˢ 𝓝[D.X] c.y) := tendsto_const_nhds.prodMk tendsto_id
  have mt : Tendsto (aux_sym_192 D t.h) (𝓝[D.X] c.y) (𝓝[D.X] d.y) := fun O hO => (pr.eventually (m1 O hO)).mono fun x h => (h ta).2
  have h0 := hθ.self_of_nhdsWithin c.ok.1
  rw [m0] at h0
  have s0 := left_ne_zero_of_smul (h0.symm.trans_ne (b.model.ne _ c.ok.1))
  refine ⟨(b.sep _ c.ok.1 _ d.ok.1).1 ⟨_, inv_ne_zero s0, by rw [h0, inv_smul_smul₀ s0]⟩, fun β hβ eβ => ?_⟩
  have a := aux_lem_7335 hβ
  have law : ∀ x ∈ D.X, θ (aux_sym_47 β x) = D.aux_sym_9256 (aux_sym_364 D β) x ^ k • θ x := fun x hx => funext fun l => (aux_sym_4243 l).2 β hβ x hx
  have μ1 : D.aux_sym_9256 (aux_sym_364 D β) c.y ^ k * (K.lam t ^ k / D.aux_sym_9256 t.h c.y ^ k) = 1 := smul_left_injective ℂ (b.model.ne _ d.ok.1) (by
    beta_reduce
    rw [one_smul, mul_smul, ← h0, ← law _ c.ok.1, eβ])
  obtain ⟨Ψ, hΨ⟩ := eventually_nhds_eq_of_complex_lem_11 (AnalyticAt.pi fun l => (analyticAt_fst.pow 1).mul (((aux_sym_9192 K.toAuxStruct68 d.ok.1).1
    ((aux_sym_7353 D K d).2.2.2.1 _ _ _ (aux_sym_1282 (I l))).1).comp_of_eq analyticAt_snd rfl)) inj
  have cd := (K.aux_sym_5420.2 _ d.ok.1).tendsto
  have T1 := (tendsto_const_nhds (x := (1 : ℂ))).prodMk_nhds (cd.comp (show Tendsto (aux_sym_47 β) (𝓝[D.X] c.y) (𝓝[D.X] d.y) from eβ ▸
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin fun x => aux_sym_9938 a))
  have aux_sym_1183 := (((continuous_lem_21 K.toAuxStruct68 (mem_of_complex_lem_2 cn (aux_sym_364 D β)).1 _ c.ok.1).tendsto.pow k).mul ((tendsto_const_nhds (x := K.lam t ^ k)).div
    ((aux_sym_1112.comp pr).pow k) (pow_ne_zero k ((cn D).1 _ ta _ c.ok.1 _ tr).1))).prodMk_nhds (cd.comp mt)
  rw [μ1] at aux_sym_1183
  have a' := aux_eq_lem_10405 (aux_lem_7335 (inv_mem hβ))
  have fx := ((aux_sym_2 D e aux_sym_1889).2.2.2 _ c.ok.1).2 (aux_sym_364 D β⁻¹ * t.h) ⟨by rw [det_mul]; exact a'.1.1.mul ta.1, L.aux_sym_10576.mul a'.1.2 ta.2⟩ (by
    filter_upwards [T1.eventually hΨ, aux_sym_1183.eventually hΨ, hθ, pr.eventually (m1 _ univ_mem), self_mem_nhdsWithin]
      with x e1 e2 aux_sym_7858 aux_sym_755 hx
    have aux_sym_755 : N.complexDef_122 D t.h x (aux_sym_192 D t.h x) := (aux_sym_755 ta).1
    have p1 := (K.bij.2 _ (aux_sym_9938 a hx)).2.1
    have p2 := (K.bij.2 _ aux_sym_755.1).2.1
    have aux_sym_6595 : K.cd (aux_sym_192 D t.h x) = K.cd (aux_sym_47 β x) := congrArg Prod.snd (e2.symm.trans ((congrArg Ψ (funext fun l => by
      change _ ^ 1 * θ (K.pt (K.cd (aux_sym_192 D t.h x))) (I l) = 1 ^ 1 * θ (K.pt (K.cd (aux_sym_47 β x))) (I l)
      rw [p1, p2, law x hx, aux_sym_7858, pow_one, pow_one, one_mul]
      exact mul_assoc _ _ _)).trans e1))
    rw [p2.symm.trans ((congrArg K.pt aux_sym_6595).trans p1)] at aux_sym_755
    have := ((((aux_sym_1524 D).2.2 x hx).2.2.2 _ _ ta aux_sym_755).2.1 _ _ a'.1).1 (a'.2.2 _ aux_sym_755.1)
    rwa [aux_sym_3653] at this)
  have he : t.h * e.map ofReal = aux_sym_364 D β * e.map ofReal := by
    conv_rhs => rw [← fx, ← mul_assoc, ← mul_assoc, show aux_sym_364 D β * aux_sym_364 D β⁻¹ = 1 from (aux_sym_2281.B.aux_eq_lem_10532 β).1, one_mul]
  have hm := fun x hx => ((aux_sym_2 D e aux_sym_1889).2.2.2 x hx).1 _ _ he
  rw [(hm _ c.ok.1).2, mul_div_cancel₀ _ (pow_ne_zero k (aux_sym_8275 cn a c.ok.1).1)] at μ1
  have Λ : d.σ (K.lam t) * K.lam d = K.lam c := by rw [aux_sym_7625, map_mul, aux_sym_7635, RingEquiv.apply_symm_apply, mul_assoc, aux_sym_8537, mul_one]
  have aux_sym_6869 : ∀ A : aux_sym_5046 D.n ℂ, (A.map d.σ.symm).map d.σ = A := fun A => Matrix.ext fun _ _ => d.σ.apply_symm_apply _
  have H : d.h * t.h.map d.σ = c.h := by rw [aux_sym_8421, aux_sym_6145, aux_sym_7635, Matrix.map_mul, aux_sym_6869, aux_sym_6869, mul_nonsing_inv_cancel_left _ _ d.ok.2.2.1.1]
  refine ⟨by rw [← Λ, mul_pow, ← map_pow, μ1, map_one, one_mul], ?_, fun j f f' h => ?_⟩
  · rw [← H, ← hσ, mul_assoc, ← Matrix.map_mul, he, Matrix.map_mul, mul_assoc,
      show (aux_sym_364 D β).map d.σ = aux_sym_364 D β from Matrix.ext fun _ _ => map_intCast d.σ _]
  · obtain ⟨u, u1, aux_sym_8753, aux_sym_10939, u4, -, h_step_16111, h_step_49931⟩ := cm d (aux_sym_9222.trans aux_sym_5959).symm
    rw [← aux_eq_lem_16653 K (c := u) (d := c) (by rw [u1, h_step_41476, hσ]; rfl) (aux_sym_8753.trans t2) (aux_sym_10939.trans hy) (u4.trans H) (aux_sym_7353 D K c).1 (h_step_16111.trans Λ)]
    refine h_step_49931 _ _ _ _ ((aux_sym_2646 _ _ _).2 ⟨((aux_sym_7353 D K d).2.2.2.1 _ _ _ h).1, eventually_mem_nhdsWithin.mono fun x hx => ?_⟩) h
    rw [pow_mul, μ1, one_pow, one_smul, aux_decl_659, (hm x hx).1, (hm x hx).2, aux_eq_lem_2265 K aux_sym_822 hβ hx, aux_sym_10665.aux_sym_120]

theorem aux_lem_16277 (aux_sym_2 : complexEventuallyNhdsDef_17) (aux_sym_4369 : auxDef_8522) : auxDef_10752 := fun D K k r θ B e c d θ' aux_sym_1889 aux_sym_7980 hσ hy aux_sym_1282 => by
  obtain ⟨⟨β, h, b⟩, a⟩ := aux_lem_16404 K cn aux_sym_1524 aux_sym_822 aux_sym_7353 aux_sym_2 aux_sym_4369 B aux_sym_1889 aux_sym_7980 hσ hy aux_sym_1282
  obtain ⟨a1, a2, a3⟩ := a β h b
  exact ⟨a1, β, h, b, a2, fun j f f' => ⟨a3 j f f', fun i => (nhds_iff_lem K aux_sym_7353 (((aux_lem_16404 K cn aux_sym_1524 aux_sym_822 aux_sym_7353 aux_sym_2 aux_sym_4369 B aux_sym_1889 aux_sym_1282 hσ.symm hy.symm aux_sym_7980).2
    β⁻¹ (inv_mem h) (by rw [b, aux_sym_3653])).2.2 j _ _ i)).2 (eventually_mem_nhdsWithin.mono fun x hx => aux_eq_lem_14531 cn h hx)⟩⟩

end aux_sym_6671.aux_sym_2962.Ab
