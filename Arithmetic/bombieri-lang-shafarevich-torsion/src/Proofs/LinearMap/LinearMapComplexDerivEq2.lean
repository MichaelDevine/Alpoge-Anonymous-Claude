import Proofs.Measure.MeasurableMeasureIntegral20

noncomputable section

open Filter Topology Complex
open scoped ContDiff

namespace aux_sym_7646.aux_sym_8701
namespace aux_sym_2948
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (G : AuxNs3443 n V) {y : E n}

theorem eq_of_nhds_lem_3 {f f' : E n → V} (h : f =ᶠ[𝓝 y] f') : G.aux_sym_6275 f y = G.aux_sym_6275 f' y := by
  simp only [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, aux_sym_874, aux_decl_11, h.fderiv_eq]

theorem aux_eq_lem_11028 {f₁ f₂ f₃ : E n → V} (h₁ : ContDiffAt ℝ ∞ f₁ y) (h₂ : ContDiffAt ℝ ∞ f₂ y) (h₃ : ContDiffAt ℝ ∞ f₃ y) :
    G.aux_sym_6275 (fun z => f₁ z - f₂ z + f₃ z) y = G.aux_sym_6275 f₁ y - G.aux_sym_6275 f₂ y + G.aux_sym_6275 f₃ y := by
  have h : fderiv ℝ (fun z => f₁ z - f₂ z + f₃ z) y = fderiv ℝ f₁ y - fderiv ℝ f₂ y + fderiv ℝ f₃ y :=
    (((h₁.differentiableAt (by simp)).hasFDerivAt.sub (h₂.differentiableAt (by simp)).hasFDerivAt).add
      (h₃.differentiableAt (by simp)).hasFDerivAt).fderiv
  have a : ∀ j, aux_sym_874 j (fun z => f₁ z - f₂ z + f₃ z) y = aux_sym_874 j f₁ y - aux_sym_874 j f₂ y + aux_sym_874 j f₃ y := fun j => by
    simp only [aux_sym_874, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  have b : ∀ j, aux_decl_11 j (fun z => f₁ z - f₂ z + f₃ z) y = aux_decl_11 j f₁ y - aux_decl_11 j f₂ y + aux_decl_11 j f₃ y := fun j => by
    simp only [aux_decl_11, h, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    module
  simp only [AuxNs3443.aux_sym_6275, AuxNs3443.sumDef_89, AuxNs3443.auxDef_4781, a, b, map_add, map_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  abel

theorem of_complex_lem_924 {ξ : E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ ξ y) : ContDiffAt ℝ ∞ (fun z => G.e (ξ z)) y :=
  (G.e.contDiff.restrict_scalars ℝ).contDiffAt.comp y h

theorem of_complex_lem_666 {ξ : E n → E n →L[ℝ] ℂ} {f : E n → V} (h : ContDiffAt ℝ ∞ ξ y) (hf : ContDiffAt ℝ ∞ f y) :
    ContDiffAt ℝ ∞ (fun z => G.e (ξ z) (f z)) y :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := V)).contDiff.restrict_scalars ℝ).contDiffAt.comp y ((of_complex_lem_924 G h).prodMk hf)

theorem sum_lem_118 {θ : E n → Fin n → ℂ} {ζ : Fin n → E n → E n →L[ℝ] ℂ} (h : ContDiffAt ℝ ∞ θ y) (h' : ∀ j, ContDiffAt ℝ ∞ (ζ j) y) :
    ContDiffAt ℝ ∞ (fun z => ∑ j, θ z j • ζ j z) y := ContDiffAt.sum fun j _ => (contDiffAt_pi.1 h j).smul (h' j)

theorem deriv_of_norm_lem_2 {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : E n → F} (h : ContDiffAt ℝ ∞ τ y) : ContDiffAt ℝ ∞ (fderiv ℝ τ) y :=
  h.fderiv_right (by simp)

theorem aux_sym_121 (A : E n →L[ℝ] E n) (θ : Fin n → ℂ) (v : V) : G.e (∑ j, θ j • (aux_sym_9322 j ∘L A)) (G.Γ A v) = G.Γ A (G.e (∑ j, θ j • aux_sym_9322 j) v) := by
  rw [show ∑ j, θ j • (aux_sym_9322 j ∘L A) = (∑ j, θ j • aux_sym_9322 j) ∘L A by ext; simp]
  exact (congrArg (· v) (G.fld_249 A _)).symm

theorem aux_sym_216 [FiniteDimensional ℂ V] (e1 : complexDerivSumDef) (e2 : derivDef_7) (aux_sym_8291 : complexDerivEventuallyDef_5) {τ : E n → E n} {f f' : E n → V} {g g₀ : E n → aux_sym_5046 n}
    {θ aux_sym_10320 : E n → Fin n → ℂ} {ψ : E n → ℂ} {ξ : E n → E n →L[ℝ] ℂ} (hτ : ContDiffAt ℝ ∞ τ y) (hf' : ContDiffAt ℝ ∞ f' (τ y))
    (hf : ∀ᶠ z in 𝓝 y, f z = G.Γ (fderiv ℝ τ z) (f' (τ z))) (p : complexEventuallyNhdsDef_26 g θ (τ y)) (p₀ : complexEventuallyNhdsDef_26 g₀ aux_sym_10320 y) (hψ : ContDiffAt ℝ ∞ ψ y)
    (hξ : ∀ᶠ z in 𝓝 y, ξ z = ∑ j, θ (τ z) j • (aux_sym_9322 j ∘L fderiv ℝ τ z) - ∑ j, aux_sym_10320 z j • aux_sym_9322 j + fderiv ℝ ψ z) :
    G.aux_sym_6275 (fun z => G.e (ξ z) (f z)) y + G.e (ξ y) (G.aux_sym_6275 f y) =
      I • (G.Γ (fderiv ℝ τ y) (G.L (g (τ y)) (f' (τ y))) - G.L (g₀ y) (f y)) := by
  obtain ⟨s1, d1⟩ := e2 n V G f' τ y hτ hf'
  have sf : ContDiffAt ℝ ∞ f y := s1.congr_of_eventuallyEq hf
  obtain ⟨s2, d2⟩ := e2 n V G _ τ y hτ (of_complex_lem_666 G (sum_lem_118 p.self_of_nhds.1 fun j => contDiffAt_const (c := aux_sym_9322 j)) hf')
  have a := ((((aux_sym_8291 n V G).1 g θ _ p).self_of_nhds).2 f' hf').1
  have a₀ := ((((aux_sym_8291 n V G).1 g₀ aux_sym_10320 _ p₀).self_of_nhds).2 f sf).1
  have b := ((e1 n V G f y sf).2.2.2.2.2.2.2.2.2.1 ψ hψ).2
  have l := aux_eq_lem_11028 G s2 (of_complex_lem_666 G (sum_lem_118 p₀.self_of_nhds.1 fun j => contDiffAt_const (c := aux_sym_9322 j)) sf) (of_complex_lem_666 G (deriv_of_norm_lem_2 hψ) sf)
  have c : G.e (∑ j, θ (τ y) j • (aux_sym_9322 j ∘L fderiv ℝ τ y)) (G.aux_sym_6275 f y) = _ := (congrArg _ ((eq_of_nhds_lem_3 G hf).trans d1)).trans (aux_sym_121 G _ _ _)
  rw [eq_of_nhds_lem_3 G ((hf.and hξ).mono fun z h => ?_), l, d2, b, hξ.self_of_nhds, smul_sub, ← map_smul, ← a, ← a₀, map_add, map_add, map_sub,
    ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, c]
  · abel
  · beta_reduce
    rw [h.2, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, ← aux_sym_121, ← h.1]

end aux_sym_2948
open aux_sym_2948

theorem aux_lem_11147 : AuxStruct12 → auxDef_3063 → auxDef_6649 := by
  intro C iso n V _ _ _ G Z K Z₀ K₀ Φ hΦ e e' he aux_sym_7719 ⟨η, hη⟩
  have aux_sym_638 := (iso n V G Z K Z₀ K₀ Φ hΦ e e' he aux_sym_7719).1.right
  have tau : ∀ {c₀ : AuxStruct121 n Z₀.M} {c : AuxStruct121 n Z.M} {x}, complexDerivDef_28 c₀ → complexDerivDef_28 c → x ∈ c₀.source → Φ x ∈ c.source →
      ContDiffAt ℝ ∞ (aux_decl_16 Φ c ∘ c₀.symm) (c₀ x) ∧ (aux_decl_16 Φ c ∘ c₀.symm) (c₀ x) = c (Φ x) := fun {c₀ c x} h₀ h m₀ m =>
    ⟨((C.D1 n Z₀).2.2.2.1 c₀ _ ((C.D1 n Z₀).1 c₀ h₀).1 (((C.aux_sym_918 n Z₀ Z Φ).1 hΦ).2 c ((C.D1 n Z).1 c h).1) x ⟨m₀, trivial, m⟩).1,
      congrArg (fun z => c (Φ z)) (c₀.left_inv m₀)⟩
  have aux_sym_2767 : eventuallyNhdsNormDef (G.complexDef_488 fun x => G.e (η x)) := (C.aux_sym_753 n V G Z₀).1 _ fun x => by
    obtain ⟨c₀, c, aux_sym_10320, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    refine ⟨c₀, s₀, m₀, (of_complex_lem_924 G (((sum_lem_118 (ContDiffAt.comp (c₀ x) (t2 ▸ p.self_of_nhds.1) t1) fun j => (contDiffAt_const (c := aux_sym_9322 j)).clm_comp (deriv_of_norm_lem_2 t1)).sub
      (sum_lem_118 p₀.self_of_nhds.1 fun j => contDiffAt_const (c := aux_sym_9322 j))).add (deriv_of_norm_lem_2 q.self_of_nhds.1))).congr_of_eventuallyEq ?_⟩
    filter_upwards [q, c₀.open_target.mem_nhds (c₀.map_source m₀)] with z a b
    rw [((C.aux_sym_753 n V G Z₀).2.1 c₀ s₀ z b).2.2.2, a.2]
    rfl
  have act : ∀ {Z : AuxNs6851 n} (K : AuxNs400 G Z) a, eventuallyNhdsNormDef (G.complexDef_488 a) → ∀ s c, detDef_3 c → ∀ z ∈ c.target,
      G.rep (K.ι (K.aux_decl_385 a s)) c z = G.complexDef_488 a c z (G.rep (K.ι s) c z) := fun {Z} K a l s c h z m => by
    rw [show K.ι (K.aux_decl_385 a s) = _ from funext ((C.AuxNs4719 n V G Z K).1 a l s)]
    exact (((C.aux_sym_753 n V G Z).2.1 c h z m).1 a).2.1 _
  have h_step_6945 : ∀ {Z : AuxNs6851 n} (K : AuxNs400 G Z) s c, complexDerivDef_28 c → ∀ z ∈ c.target,
      G.rep (K.ι (K.P.L s)) c z = G.L (auxDef_9352 Z.g c z) (G.rep (K.ι s) c z) := fun {Z} K s c h z m => by
    rw [← ((C.aux_sym_753 n V G Z).2.2.1 c h z m).2.2.2.1]
    exact act K _ ((C.aux_sym_753 n V G Z).2.2.2.1 _ (by simp)) s c ((C.D1 n Z).1 c h).1 z m
  have aux_sym_10448 : ∀ {Z : AuxNs6851 n} (K : AuxNs400 G Z) s c, detDef_3 c → ∀ z ∈ c.target, ContDiffAt ℝ ∞ (G.rep (K.ι s) c) z ∧
      G.rep (K.ι (K.d s)) c z = G.aux_sym_6275 (G.rep (K.ι s) c) z := fun {Z} K s c h z m => by
    rw [K.d_eq]
    exact ((C.D2 n V G Z).2.2.1 _ ((K.range _).1 ⟨s, rfl⟩)).2 c h z m
  obtain ⟨W, hW⟩ : ∃ W, W = K₀.aux_decl_385 fun x => G.e (η x) := ⟨_, rfl⟩
  have key : ∀ s, K₀.d (W s) + W (K₀.d s) = I • (e (K.P.L (e' s)) - K₀.P.L s) := fun s => K₀.inj (funext fun x => by
    obtain ⟨c₀, c, aux_sym_10320, θ, ψ, h₀, h, m₀, m, p₀, p, q⟩ := hη x
    obtain ⟨t1, t2⟩ := tau h₀ h m₀ m
    have s₀ := ((C.D1 n Z₀).1 c₀ h₀).1
    have s₁ := ((C.D1 n Z).1 c h).1
    have y₀ := c₀.map_source m₀
    have y₁ : (aux_decl_16 Φ c ∘ c₀.symm) (c₀ x) ∈ c.target := t2 ▸ c.map_source m
    have pl : ∀ t, ∀ᶠ z in 𝓝 (c₀ x), G.rep (K₀.ι (e t)) c₀ z =
        G.Γ (fderiv ℝ (aux_decl_16 Φ c ∘ c₀.symm) z) (G.rep (K.ι t) c ((aux_decl_16 Φ c ∘ c₀.symm) z)) := fun t => by
      have o : (aux_decl_16 Φ c).source ∈ 𝓝 (c₀.symm (c₀ x)) := by
        rw [c₀.left_inv m₀]
        exact (aux_decl_16 Φ c).open_source.mem_nhds ⟨trivial, m⟩
      filter_upwards [c₀.open_target.mem_nhds y₀, (c₀.continuousAt_symm y₀).preimage_mem_nhds o] with z a b
      have := (((C.D2 n V G Z₀).1 (K₀.ι (e t)) (c₀.symm z)).2 c₀ s₀ (c₀.map_target a)).2 _ (((C.aux_sym_918 n Z₀ Z Φ).1 hΦ).2 c s₁) b
      rw [c₀.right_inv a] at this
      exact this.trans (congrArg _ (he c s₁ t _ (c.map_source b.2)))
    have w : ∀ t, ∀ z ∈ c₀.target, G.rep (K₀.ι (W t)) c₀ z = G.e (complexDef_633 η c₀ z) (G.rep (K₀.ι t) c₀ z) := fun t z a => by
      rw [hW, act K₀ _ aux_sym_2767 t c₀ s₀ z a, ((C.aux_sym_753 n V G Z₀).2.1 c₀ s₀ z a).2.2.2]
    have w' : G.rep (K₀.ι (W s)) c₀ =ᶠ[𝓝 (c₀ x)] fun z => G.e (complexDef_633 η c₀ z) (G.rep (K₀.ι s) c₀ z) := by
      filter_upwards [c₀.open_target.mem_nhds y₀] using w s
    have p' : complexEventuallyNhdsDef_26 (auxDef_9352 Z.g c) θ ((aux_decl_16 Φ c ∘ c₀.symm) (c₀ x)) := by rw [t2]; exact p
    have k := aux_sym_216 G C.aux_sym_10280 C.E2 C.E8 (ξ := complexDef_633 η c₀) (f := G.rep (K₀.ι (e (e' s))) c₀) t1 (aux_sym_10448 K (e' s) c s₁ _ y₁).1 (pl (e' s)) p' p₀
      q.self_of_nhds.1 (q.mono fun z a => a.2)
    rw [← h_step_6945 K _ c h _ y₁, ← (pl _).self_of_nhds, aux_sym_638, ← h_step_6945 K₀ s c₀ h₀ _ y₀, ← (aux_sym_10448 K₀ s c₀ s₀ _ y₀).2, ← w _ _ y₀,
      ← eq_of_nhds_lem_3 G w', ← (aux_sym_10448 K₀ _ c₀ s₀ _ y₀).2] at k
    have r := fun u => (((C.D2 n V G Z₀).1 (K₀.ι u) x).2 c₀ s₀ m₀).1
    refine (r _).trans ((congrArg _ ?_).trans (r _).symm)
    simpa only [AuxNs3443.rep, map_add, map_smul, map_sub, Pi.add_apply, Pi.smul_apply, Pi.sub_apply] using k)
  refine ⟨-I • W, LinearMap.ext fun s => ?_⟩
  change e (K.P.L (e' s)) - K₀.P.L s = K₀.d (-I • W s) + -I • W (K₀.d s)
  rw [map_smul, ← smul_add, key, smul_smul, neg_mul, I_mul_I, neg_neg, one_smul]

end aux_sym_7646.aux_sym_8701
