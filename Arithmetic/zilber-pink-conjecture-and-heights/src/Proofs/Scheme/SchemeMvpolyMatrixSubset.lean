import Proofs.MvPolynomial.MvpolyMatrixSubgroup29
import Proofs.MvPolynomial.MvpolyMatrixSubgroupSubset

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial AuxNs893.aux_sym_220
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem subset_of_scheme_subgroup_lem (H : AuxNs165) (aux_sym_2324 : matrixSubgroupComplexDef_3) (aux_sym_8362 : finrankComplexIInfDef) (aux_sym_1305 : AuxNs6594) (aux_sym_4723 : auxDef_8349) (tr : auxDef_13267) (aux_sym_8407 : aux_sym_10729) (hb : aux_sym_7922) (aux_sym_10135 : auxDef_9635) (aux_sym_10622 : complexDef_390)
    (aux_sym_9922 : auxDef_7539) (f2 : subgroupDef_44 H) {g n M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (G : aux_sym_8606 g M c 𝒯) (aux_sym_3759 : 0 < N)
    (aux_sym_3308 : N ∣ M) (D : AuxNs462 g (n + 1) M (aux_sym_1326 n))
    (sp : F.Spec (aux_sym_10858 g (n + 1)) D.θ D.aux_sym_1043 D.aux_sym_251 D.AuxStruct232 (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (aux_sym_5458 g)}
    (hN : ∀ γ : aux_sym_5458 g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) : complexDef_509 (aux_decl g n) (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 D.aux_sym_1043
      (subgroupComplexFinsetDef Γ n) (submoduleSubgroupComplexDef Γ) (subgroupDef_53 Γ) {Y | Y ⊆ aux_decl g n ∧ D.aux_sym_1043 (up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 Y)} := by
  have aux_sym_9404 := hb g (n + 1) M c 𝒯 G
  obtain ⟨u1, 𝔥, T, v1, v2, v3, -⟩ := aux_sym_9922 g n M c 𝒯 G D
  have aux_sym_10448 := fun p (h : p ∈ aux_decl g n) => (aux_sym_3387 H aux_sym_2324 h).1
  have aux_sym_3644 := fun p (a : p ∈ aux_decl g n) q (b : q ∈ aux_decl g n) =>
    aux_eq_lem_14246 (Γ := Γ) H aux_sym_2324 aux_sym_8362 aux_sym_9404 D aux_sym_8407 (fun γ₀ h => hN γ₀ (aux_sym_918.aux_sym_7137 (aux_sym_3308.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ aux_decl g n, ∀ Y' ⊆ aux_decl g n, up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 Y = up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 Y' →
      aux_decl_443 (subgroupDef_53 Γ) Y ⊆ aux_decl_443 (subgroupDef_53 Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (aux_iff_lem_1753 H aux_sym_2324 (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨aux_sym_10448 p (a hp), p, hp, aux_sym_10057 _⟩
    obtain ⟨δ, y, rfl⟩ := aux_sym_3644 p' (b hp') p (a hp) k
    exact ⟨p', hp', (aux_iff_lem_1753 H aux_sym_2324 (b hp')).2 ⟨_, mul_mem x y, (aux_eq_lem_7150 H aux_sym_2324 y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, aux_sym_10990 𝔥 B v₀ L w₀ ⊆ aux_decl g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine aux_sym_2314 aux_sym_1305.fld_1254 aux_sym_1305.fld_560 tr (R := subgroupDef_53 Γ) (a := aux_sym_692) (Γ := aux_sym_5986 H Γ n) (σ := aux_sym_178) (θ := D.θ)
    (aux_sym_1305.fld_1818 _ _ _ _ _ D.model).1 (aux_sym_1305.fld_2746 _ _ _ _ _ _ _ _ _ D.model sp).1 D.model.ne
    aux_sym_10448 ⟨𝔥, T, v1, v2, v3⟩
    (fun p a => ⟨by rw [aux_sym_692, aux_sym_918.aux_sym_324 H.aux_sym_1247, (aux_sym_3387 H aux_sym_2324 a).2], fun γ b => ⟨(aux_sym_8085 H aux_sym_2324 b a).1,
      fun δ d => aux_eq_lem_7150 H aux_sym_2324 b d a⟩⟩) (fun p a q => aux_iff_lem_1753 H aux_sym_2324 a) (fun γ a W cl => ?_) ?_ aux_sym_3644
    (fun f hf => ⟨eq_zero_of_subgroup_complex_lem_3 H aux_sym_1305.fld_245 aux_sym_8362 aux_sym_8407 aux_sym_10622 aux_sym_10135 aux_sym_2324 G aux_sym_9404 D aux_sym_3759 hN aux_sym_3308 hf, fun γ a p b => eq_zero_of_complex_lem_97 H aux_sym_2324 hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ aux_decl g n ∧ D.aux_sym_1043 (up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have k : F.aux_sym_223 (aux_sym_10858 g (n + 1)) D.aux_sym_4243 {T ∈ aux_sym_10858 g (n + 1) | aux_sym_47 γ.1 T ∈ W} :=
      aux_lem_6636 (fun _ h => h.1) fun T t aux_sym_4826 => by
        obtain ⟨f', x, y, w⟩ := ne_zero_of_complex_lem_74 cl (H.aux_sym_7798 a.1.1 t) fun c => aux_sym_4826 ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((aux_sym_10135 g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert aux_decl_44 aux_sym_10448 k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := aux_sym_8085 H aux_sym_2324 a hp
    have m := H.aux_sym_7798 a.1.1 (aux_sym_10448 p hp)
    exact (aux_lem_14402 cl m (aux_sym_10448 _ x) ((aux_iff_lem_1136 H aux_sym_8362 D m (aux_sym_10448 _ x)).2 ⟨1, one_mem _, t, by
      rw [aux_sym_918.aux_sym_324 H.aux_sym_1247, e, eq_of_complex_lem_1010 H a.1.1 (aux_sym_10448 p hp)]⟩)).trans (and_iff_right (aux_sym_10448 p hp)).symm
  · obtain ⟨S, nm⟩ := aux_sym_9404.fin
    obtain ⟨S', x, y⟩ := mem_of_subgroup_lem_27 (Γ := aux_sym_5986 H Γ n) (Γ₁ := aux_sym_5353 g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := aux_sym_8085 H aux_sym_2324 (mul_mem (inv_mem h.2.1) a) hp
    exact (aux_iff_lem_1136 H aux_sym_8362 D (aux_sym_10448 p hp) (aux_sym_10448 _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (aux_sym_8085 H aux_sym_2324 x (hY hp)).1, ?_⟩⟩
    have aux_sym_9366 := ((H.aux_sym_1112 g _).2.2.1 γ x.1.1).1
    obtain ⟨h_step_22272, j⟩ := aux_sym_6390.exists_of_det_lem_2 (aux_sym_6390.det_lem_19 aux_sym_9366) 𝔨
    obtain ⟨-, aux_sym_5336, -, aux_sym_5555⟩ := aux_sym_4723 g _ _ aux_sym_9366
    obtain ⟨-, aux_sym_3657, aux_sym_9236, -⟩ := (aux_sym_5555 𝔨 h_step_22272 j).2.2 T' a.1
    refine ⟨h_step_22272, _, aux_sym_3657 a, (aux_sym_6390.iff_of_det_lem_3 (aux_sym_6390.det_lem_19 aux_sym_9366) (aux_sym_5336 _) j).1 b, ?_⟩
    rw [aux_eq_lem_9401 H aux_sym_2324 aux_sym_8362 aux_sym_9404 D x hY, e, ← aux_eq_lem_16542 H aux_sym_9404 x.1.1 fun _ h => h.1, ← aux_sym_9236,
      show aux_sym_47 γ.1 = complexDef_601 (aux_sym_345 γ.1) from funext (aux_sym_4863 _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨aux_sym_10990 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (aux_sym_10858 g (n + 1)) D.θ aux_sym_178 Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := aux_eq_lem_127 aux_sym_10448 (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end aux_sym_2832.aux_sym_220
