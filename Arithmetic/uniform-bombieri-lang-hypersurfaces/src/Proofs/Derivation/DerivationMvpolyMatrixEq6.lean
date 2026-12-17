module
public import Proofs.IntermediateField.IntermediateFieldMvpolyMatrix33

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51

private theorem aux_eq_lem_2 (c : ℂ) (F : aux_sym_765 g) (x : aux_sym_1936 g) : (c • F).1 x = c * F.1 x := rfl

private theorem card_eq_lem_121 (F : optionDef_95 g → aux_sym_765 g) (x : aux_sym_1936 g) :
    (cardDef_99 F).1 x = ((2 * Real.pi * I) ^ Fintype.card (auxDef_8359 g))⁻¹ *
      (x.1 none ^ (2 * g + 3) * (AuxNs6910.aux_sym_343 F).1 x) := rfl

private theorem AuxStruct158.aux_eq_lem_6811 {M : ℕ} (Γ : AuxStruct158 g M) (F : aux_sym_765 g) (x : aux_sym_1936 g) :
    (Γ.aux_decl_258 F).1 x = F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ := rfl

private theorem aux_eq_lem_5229 (x : aux_sym_1936 g) (F : aux_sym_765 g) : AuxNs6910.aux_sym_42 x F = F.1 x := rfl

private theorem aeval_eq_lem_55 {σ : Type} (v : σ → aux_sym_765 g) (P : MvPolynomial σ ℚ) (x : aux_sym_1936 g) :
    AuxNs6910.aux_sym_42 x (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => (v i).1 x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have h := MvPolynomial.eval₂_comp_left (AuxNs6910.aux_sym_42 x).toRingHom (algebraMap ℚ (aux_sym_765 g)) v P
  rw [RingHom.ext_rat ((AuxNs6910.aux_sym_42 x).toRingHom.comp (algebraMap ℚ (aux_sym_765 g))) (algebraMap ℚ ℂ)] at h
  exact h

private theorem aeval_lem_22 {σ A : Type} [CommRing A] [Algebra ℚ A]
    {P : MvPolynomial σ ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    MvPolynomial.aeval (fun i => a * v i) P = a ^ d * MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hP.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  ring

private theorem norm_eq_lem_74 (M : ℕ) : ‖auxDef_11426 M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [auxDef_11426, h, norm_exp_ofReal_mul_I]

private theorem prod_eq_of_complex_lem_5 (c : optionDef_95 g → ℂ) (F : optionDef_95 g → aux_sym_765 g) :
    cardDef_99 (fun s => c s • F s) = (∏ s, c s) • cardDef_99 F := by
  have h : AuxNs6910.aux_sym_343 (fun s => c s • F s) =
      algebraMap ℂ (aux_sym_765 g) (∏ s, c s) * AuxNs6910.aux_sym_343 F := by
    unfold AuxNs6910.aux_sym_343
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold cardDef_99
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem AuxStruct158.aux_lem_18164 {M : ℕ} (Γ : AuxStruct158 g M) (F : optionDef_95 g → aux_sym_765 g) :
    cardDef_99 (fun s => Γ.aux_decl_258 (F s)) =
      auxDef_11426 M ^ Γ.fld_377 • Γ.aux_decl_258 (cardDef_99 F) := by
  apply Subtype.ext
  funext x
  have hj : (AuxNs6910.aux_sym_343 fun s => Γ.aux_decl_258 (F s)).1 x =
      (AuxNs6910.aux_sym_343 F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ *
        LinearMap.det (fderiv ℂ Γ.map x.1 : (optionDef_95 g → ℂ) →ₗ[ℂ] optionDef_95 g → ℂ) :=
    AuxNs6910.det_linear_map_lem Γ.map Γ.contDiffOn Γ.mapsTo F x
  change (cardDef_99 fun s => Γ.aux_decl_258 (F s)).1 x =
    auxDef_11426 M ^ Γ.fld_377 * (cardDef_99 F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [card_eq_lem_121, card_eq_lem_121, hj, Γ.det_linear_map_fld x]
  change _ = _ * (_ * (Γ.map x.1 none ^ (2 * g + 3) * _))
  rw [Γ.map_none x]
  ring

theorem AuxStruct158.aux_eq_lem_5671 {M : ℕ} (Γ : AuxStruct158 g M) (a : aux_sym_10374 g M) :
    aux_sym_3115 M a = auxDef_11426 M ^ Γ.exponent a • Γ.aux_decl_258 (aux_sym_3115 M (Γ.perm a)) := by
  apply Subtype.ext
  funext x
  have hx : AuxNs1421 (matrixDef_67 x.1) := x.2
  change (aux_sym_3115 M a).1 x = auxDef_11426 M ^ Γ.exponent a * (aux_sym_3115 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [aux_eq_lem_710, aux_eq_lem_710]
  change _ = _ * (Γ.map x.1 none * matrixComplexDef_138 M (matrixDef_67 (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.fld_2967 x, Γ.aux_sym_3965 _ hx a]
  ring

theorem AuxStruct158.sum_lem_82 {M : ℕ} (Γ : AuxStruct158 g M) (E : Fin g → aux_sym_10374 g M) :
    matrixDetDef_33 M E =
      auxDef_11426 M ^ (Γ.fld_849 + ∑ i, Γ.exponent (E i)) • Γ.aux_decl_258 (matrixDetDef_33 M (Γ.perm ∘ E)) := by
  apply Subtype.ext
  funext x
  have hx : AuxNs1421 (matrixDef_67 x.1) := x.2
  change (matrixDetDef_33 M E).1 x = auxDef_11426 M ^ (Γ.fld_849 + ∑ i, Γ.exponent (E i)) *
    (matrixDetDef_33 M (Γ.perm ∘ E)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [aux_eq_lem_9482, aux_eq_lem_9482]
  change _ = _ * (Γ.map x.1 none ^ (g + 2) * matrixDetComplexDef_47 M (matrixDef_67 (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.fld_2967 x, Γ.aux_sym_10466 _ hx E]
  ring

theorem AuxStruct158.aux_eq_lem_4962 {M : ℕ} (Γ : AuxStruct158 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : AuxNs1421 τ) (f : Frame g M) :
    auxDef_8630 M τ f = auxDef_11426 M ^ (Γ.fld_377 + ∑ s, Γ.exponent (f s)) *
      Γ.factor τ ^ auxDef_4242 g * auxDef_8630 M (Γ.act τ) (Γ.perm ∘ f) := by
  obtain ⟨x, h_step_54702, hx1⟩ := eq_of_matrix_complex_lem_290 hτ 1
  have key : auxDef_10476 M f = auxDef_11426 M ^ (Γ.fld_377 + ∑ s, Γ.exponent (f s)) •
      Γ.aux_decl_258 (auxDef_10476 M (Γ.perm ∘ f)) := by
    have hθ : (fun s => aux_sym_3115 M (f s)) =
        fun s => auxDef_11426 M ^ Γ.exponent (f s) • Γ.aux_decl_258 (aux_sym_3115 M (Γ.perm (f s))) :=
      funext fun s => Γ.aux_eq_lem_5671 (f s)
    rw [auxDef_10476, hθ, prod_eq_of_complex_lem_5, Γ.aux_lem_18164, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have h := congrArg (fun F : aux_sym_765 g => F.1 x) key
  change (auxDef_10476 M f).1 x = auxDef_11426 M ^ (Γ.fld_377 + ∑ s, Γ.exponent (f s)) *
    (auxDef_10476 M (Γ.perm ∘ f)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
  rw [aux_eq_lem_10688, aux_eq_lem_10688] at h
  change _ = _ * (Γ.map x.1 none ^ auxDef_4242 g * auxDef_8630 M (matrixDef_67 (Γ.map x.1)) _) at h
  rw [Γ.map_none x, Γ.fld_2967 x, h_step_54702, hx1, one_pow, one_mul, one_mul] at h
  rw [h]
  ring

theorem aux_lem_8579 (h : auxDef_358) : matrixComplexNormDef_8 := by
  intro g
  obtain ⟨c, hc, h_step_23599⟩ := h g
  refine ⟨c, hc, fun M hM h4 τ hτ => ?_⟩
  obtain ⟨Γ, hΓ⟩ := h_step_23599 M hM h4 τ hτ
  refine ⟨Γ.act τ, ‖Γ.factor τ‖, Γ.perm, Γ.fld_424, hΓ, norm_pos_iff.2 (Γ.aux_sym_4023 τ hτ),
    Γ.fld_809, fun a => ?_, fun f => ?_⟩
  · rw [Γ.aux_sym_3965 τ hτ a, norm_mul, norm_mul, norm_pow, norm_eq_lem_74, one_pow, one_mul]
  · rw [Γ.aux_eq_lem_4962 hτ f, norm_mul, norm_mul, norm_pow, norm_pow, norm_eq_lem_74, one_pow, one_mul]

theorem aux_sym_4061 (M : ℕ) (c : aux_sym_10374 g M) : aux_sym_3115 M c ∈ aux_sym_7552 g M := by
  rw [aux_sym_7552, Algebra.mem_sInf]
  exact fun S hS => hS.2.1 c

theorem aux_mem_lem_2077 (M : ℕ) (E : Fin g → aux_sym_10374 g M) :
    matrixDetDef_33 M E ∈ aux_sym_7552 g M := by
  rw [aux_sym_7552, Algebra.mem_sInf]
  exact fun S hS => hS.2.2.1 E

theorem alg_hom_complex_mem_lem_3 (M : ℕ) : algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M) ∈ aux_sym_7552 g M := by
  rw [aux_sym_7552, Algebra.mem_sInf]
  exact fun S hS => hS.1

theorem aux_mem_lem_673 {M : ℕ} {F : aux_sym_765 g} (hF : F ∈ aux_sym_7552 g M) (f : Frame g M)
    (i : optionDef_95 g) : cardDef_99 (Function.update (fun s => aux_sym_3115 M (f s)) i F) ∈ aux_sym_7552 g M := by
  rw [aux_sym_7552, Algebra.mem_sInf] at hF ⊢
  exact fun S hS => hS.2.2.2 F (hF S hS) f i

theorem aux_mem_lem_1733 (M : ℕ) (f : Frame g M) : auxDef_10476 M f ∈ aux_sym_7552 g M := by
  have h := aux_mem_lem_673 (aux_sym_4061 M (f none)) f none
  rwa [Function.update_eq_self] at h

private theorem mvpoly_aeval_mem_lem_7 (M : ℕ) (P : MvPolynomial (aux_sym_10374 g M) ℚ) :
    MvPolynomial.aeval (aux_sym_3115 (g := g) M) P ∈ aux_sym_7552 g M := by
  have h : MvPolynomial.aeval (aux_sym_3115 (g := g) M) P ∈ Algebra.adjoin ℚ (Set.range (aux_sym_3115 (g := g) M)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨c, rfl⟩
  exact aux_sym_4061 M c

private theorem aeval_of_mvpoly_lem_12 (M : ℕ) {P : MvPolynomial (aux_sym_10374 g M) ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (x : aux_sym_1936 g) :
    (MvPolynomial.aeval (aux_sym_3115 M) P).1 x =
      x.1 none ^ d * MvPolynomial.aeval (matrixComplexDef_138 M (matrixDef_67 x.1)) P := by
  rw [← aux_eq_lem_5229, aeval_eq_lem_55]
  simp only [aux_eq_lem_710]
  exact aeval_lem_22 hP (x.1 none) (matrixComplexDef_138 M (matrixDef_67 x.1))

private theorem aux_eq_lem_3645 (M : ℕ) (x : aux_sym_1936 g) :
    (fun f => (auxDef_10476 M f).1 x) = (x.1 none ^ auxDef_4242 g) • auxDef_8630 M (matrixDef_67 x.1) := by
  funext f
  rw [aux_eq_lem_10688, Pi.smul_apply, smul_eq_mul]

theorem aux_lem_7787 (h : auxDef_8410) : auxDef_5906 := by
  intro g
  obtain ⟨M₀, h_step_7816⟩ := h g
  refine ⟨M₀, fun M hM h_step_4008 h4 => ?_⟩
  have hB := (h_step_7816 M hM h_step_4008 h4).2.2.2.1
  intro T P hP hbound
  obtain ⟨C, hC⟩ := hbound
  have hk : 0 < auxDef_4242 g := by
    unfold auxDef_4242
    positivity
  have aux_sym_4336 : ∀ f : Frame g M,
      auxDef_10476 M f ∈ aux_sym_7552 g M ∧ AuxNs6355 (auxDef_4242 g) (auxDef_10476 M f) :=
    fun f => ⟨aux_mem_lem_1733 M f, fun τ => auxDef_8630 M τ f, aux_eq_lem_10688 M f⟩
  have h_step_48680 : AuxNs6355 (auxDef_4242 g * T) (MvPolynomial.aeval (aux_sym_3115 M) P) :=
    ⟨fun τ => MvPolynomial.aeval (matrixComplexDef_138 M τ) P, aeval_of_mvpoly_lem_12 M hP⟩
  have h_step_26279 : ∀ x : aux_sym_1936 g, ‖(MvPolynomial.aeval (aux_sym_3115 M) P).1 x‖ ≤
      C * ‖fun f => (auxDef_10476 M f).1 x‖ ^ T := by
    intro x
    have hx : AuxNs1421 (matrixDef_67 x.1) := x.2
    have h0 : 0 ≤ ‖x.1 none‖ ^ (auxDef_4242 g * T) := by positivity
    calc ‖(MvPolynomial.aeval (aux_sym_3115 M) P).1 x‖
        = ‖x.1 none‖ ^ (auxDef_4242 g * T) * ‖MvPolynomial.aeval (matrixComplexDef_138 M (matrixDef_67 x.1)) P‖ := by
          rw [aeval_of_mvpoly_lem_12 M hP x, norm_mul, norm_pow]
      _ ≤ ‖x.1 none‖ ^ (auxDef_4242 g * T) * (C * ‖auxDef_8630 M (matrixDef_67 x.1)‖ ^ T) :=
          mul_le_mul_of_nonneg_left (hC _ hx) h0
      _ = C * ‖fun f => (auxDef_10476 M f).1 x‖ ^ T := by
          rw [aux_eq_lem_3645, norm_smul, norm_pow, mul_pow, ← pow_mul]
          ring
  obtain ⟨m, Q, hQ, heq⟩ := hB (Frame g M) (auxDef_4242 g) T (auxDef_10476 M) (MvPolynomial.aeval (aux_sym_3115 M) P)
    aux_sym_4336 hk (mvpoly_aeval_mem_lem_7 M P) h_step_48680 ⟨C, h_step_26279⟩
  refine ⟨m, Q, hQ, fun τ hτ => ?_⟩
  obtain ⟨x, h_step_54702, hx1⟩ := eq_of_matrix_complex_lem_290 hτ 1
  have hθ : ∀ c, (aux_sym_3115 M c).1 x = matrixComplexDef_138 M τ c := fun c => by
    rw [aux_eq_lem_710, hx1, h_step_54702, one_mul]
  have aux_sym_5952 : ∀ f, (auxDef_10476 M f).1 x = auxDef_8630 M τ f := fun f => by
    rw [aux_eq_lem_10688, hx1, h_step_54702, one_pow, one_mul]
  have h0 := congrArg (AuxNs6910.aux_sym_42 x) heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, aeval_eq_lem_55, hθ, aux_sym_5952] at h0
  exact h0

end aux_sym_5167.aux_sym_6953
