module
public import Proofs.MatrixLinear.AbelianHeightsSubmoduleExistsPred54

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open Matrix Complex

variable {g : ℕ}

open Arithmetic2.PolynomialRingsNs260

private theorem card_eq_lem (c : ℂ) (F : combinatoricsGraphDef_64 g) (x : absDef_104 g) : (c • F).1 x = c * F.1 x := rfl

private theorem card_eq_lem_418 (F : matrixDef_596 g → combinatoricsGraphDef_64 g) (x : absDef_104 g) :
    (cardDef_72 F).1 x = ((2 * Real.pi * I) ^ Fintype.card (matrixDef_580 g))⁻¹ *
      (x.1 none ^ (2 * g + 3) * (MatrixLinearNs2920.matrixDetDerivDef F).1 x) := rfl

private theorem MatrixLinearNs1210.matrix_linear_eq_lem_5774 {M : ℕ} (Γ : MatrixLinearNs1210 g M) (F : combinatoricsGraphDef_64 g) (x : absDef_104 g) :
    (Γ.matrixLinearDef_40 F).1 x = F.1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ := rfl

private theorem mvpoly_poly_eq_lem_820 (x : absDef_104 g) (F : combinatoricsGraphDef_64 g) : MatrixLinearNs2920.value_2 x F = F.1 x := rfl

private theorem mvpoly_poly_supp_exists_lem_4 {σ : Type} (v : σ → combinatoricsGraphDef_64 g) (P : MvPolynomial σ ℚ) (x : absDef_104 g) :
    MatrixLinearNs2920.value_2 x (MvPolynomial.aeval v P) = MvPolynomial.aeval (fun i => (v i).1 x) P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have h := MvPolynomial.eval₂_comp_left (MatrixLinearNs2920.value_2 x).toRingHom (algebraMap ℚ (combinatoricsGraphDef_64 g)) v P
  rw [RingHom.ext_rat ((MatrixLinearNs2920.value_2 x).toRingHom.comp (algebraMap ℚ (combinatoricsGraphDef_64 g))) (algebraMap ℚ ℂ)] at h
  exact h

private theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {σ A : Type} [CommRing A] [Algebra ℚ A]
    {P : MvPolynomial σ ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (a : A) (v : σ → A) :
    MvPolynomial.aeval (fun i => a * v i) P = a ^ d * MvPolynomial.aeval v P := by
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq, MvPolynomial.eval₂_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [hP.degree_eq_sum_deg_support hs, ← Finset.prod_pow_eq_pow_sum]
  simp_rw [mul_pow, Finset.prod_mul_distrib]
  ring

private theorem norm_eq_lem_208 (M : ℕ) : ‖matrixLinearDef_1310 M‖ = 1 := by
  have h : 2 * Real.pi * I / (8 * (M : ℂ) ^ 2) = ((2 * Real.pi / (8 * (M : ℝ) ^ 2) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [matrixLinearDef_1310, h, norm_exp_ofReal_mul_I]

private theorem prod_eq_lem_72 (c : matrixDef_596 g → ℂ) (F : matrixDef_596 g → combinatoricsGraphDef_64 g) :
    cardDef_72 (fun s => c s • F s) = (∏ s, c s) • cardDef_72 F := by
  have h : MatrixLinearNs2920.matrixDetDerivDef (fun s => c s • F s) =
      algebraMap ℂ (combinatoricsGraphDef_64 g) (∏ s, c s) * MatrixLinearNs2920.matrixDetDerivDef F := by
    unfold MatrixLinearNs2920.matrixDetDerivDef
    rw [map_prod, ← Matrix.det_mul_column]
    congr 1
    refine Matrix.ext fun s t => ?_
    simp only [Matrix.of_apply]
    rw [Derivation.map_smul, Algebra.smul_def]
  unfold cardDef_72
  rw [h]
  simp only [Algebra.smul_def]
  ring

theorem MatrixLinearNs1210.matrix_linear_eq_lem_7714 {M : ℕ} (Γ : MatrixLinearNs1210 g M) (F : matrixDef_596 g → combinatoricsGraphDef_64 g) :
    cardDef_72 (fun s => Γ.matrixLinearDef_40 (F s)) =
      matrixLinearDef_1310 M ^ Γ.val_fld_808 • Γ.matrixLinearDef_40 (cardDef_72 F) := by
  apply Subtype.ext
  funext x
  have hj : (MatrixLinearNs2920.matrixDetDerivDef fun s => Γ.matrixLinearDef_40 (F s)).1 x =
      (MatrixLinearNs2920.matrixDetDerivDef F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ *
        LinearMap.det (fderiv ℂ Γ.map x.1 : (matrixDef_596 g → ℂ) →ₗ[ℂ] matrixDef_596 g → ℂ) :=
    MatrixLinearNs2920.det_deriv_eq_lem Γ.map Γ.contDiffOn Γ.mapsTo F x
  change (cardDef_72 fun s => Γ.matrixLinearDef_40 (F s)).1 x =
    matrixLinearDef_1310 M ^ Γ.val_fld_808 * (cardDef_72 F).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [card_eq_lem_418, card_eq_lem_418, hj, Γ.det_deriv_eq_fld x]
  change _ = _ * (_ * (Γ.map x.1 none ^ (2 * g + 3) * _))
  rw [Γ.map_none x]
  ring

theorem MatrixLinearNs1210.matrix_linear_eq_lem_4808 {M : ℕ} (Γ : MatrixLinearNs1210 g M) (a : CoreArithmeticNs3768 g M) :
    matrixSumMatrixDef_10 M a = matrixLinearDef_1310 M ^ Γ.exponent a • Γ.matrixLinearDef_40 (matrixSumMatrixDef_10 M (Γ.perm a)) := by
  apply Subtype.ext
  funext x
  have hx : Siegel (matrixDef_182 x.1) := x.2
  change (matrixSumMatrixDef_10 M a).1 x = matrixLinearDef_1310 M ^ Γ.exponent a * (matrixSumMatrixDef_10 M (Γ.perm a)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [combinatorics_graph_eq_lem_210, combinatorics_graph_eq_lem_210]
  change _ = _ * (Γ.map x.1 none * matrixDef_668 M (matrixDef_182 (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.prop_fld_2376 x, Γ.sum_eq_of_matrix_lem_112 _ hx a]
  ring

theorem MatrixLinearNs1210.sum_eq_lem_784 {M : ℕ} (Γ : MatrixLinearNs1210 g M) (E : Fin g → CoreArithmeticNs3768 g M) :
    matrixDetDef_70 M E =
      matrixLinearDef_1310 M ^ (Γ.val_fld_1910 + ∑ i, Γ.exponent (E i)) • Γ.matrixLinearDef_40 (matrixDetDef_70 M (Γ.perm ∘ E)) := by
  apply Subtype.ext
  funext x
  have hx : Siegel (matrixDef_182 x.1) := x.2
  change (matrixDetDef_70 M E).1 x = matrixLinearDef_1310 M ^ (Γ.val_fld_1910 + ∑ i, Γ.exponent (E i)) *
    (matrixDetDef_70 M (Γ.perm ∘ E)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩
  rw [combinatorics_graph_eq_lem_3500, combinatorics_graph_eq_lem_3500]
  change _ = _ * (Γ.map x.1 none ^ (g + 2) * matrixDetMatrixDef_14 M (matrixDef_182 (Γ.map x.1)) _)
  rw [Γ.map_none x, Γ.prop_fld_2376 x, Γ.matrix_det_eq_lem_366 _ hx E]
  ring

theorem MatrixLinearNs1210.prod_eq_lem_154 {M : ℕ} (Γ : MatrixLinearNs1210 g M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (f : Frame g M) :
    matrixDetMatrixDef_8 M τ f = matrixLinearDef_1310 M ^ (Γ.val_fld_808 + ∑ s, Γ.exponent (f s)) *
      Γ.factor τ ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M (Γ.act τ) (Γ.perm ∘ f) := by
  obtain ⟨x, h_step_hyp_61810, hx1⟩ := combinatorics_graph_eq_of_matrix_lem_146 hτ 1
  have key : combinatoricsGraphDef_520 M f = matrixLinearDef_1310 M ^ (Γ.val_fld_808 + ∑ s, Γ.exponent (f s)) •
      Γ.matrixLinearDef_40 (combinatoricsGraphDef_520 M (Γ.perm ∘ f)) := by
    have hθ : (fun s => matrixSumMatrixDef_10 M (f s)) =
        fun s => matrixLinearDef_1310 M ^ Γ.exponent (f s) • Γ.matrixLinearDef_40 (matrixSumMatrixDef_10 M (Γ.perm (f s))) :=
      funext fun s => Γ.matrix_linear_eq_lem_4808 (f s)
    rw [combinatoricsGraphDef_520, hθ, prod_eq_lem_72, Γ.matrix_linear_eq_lem_7714, smul_smul,
      Finset.prod_pow_eq_pow_sum, ← pow_add, add_comm]
    rfl
  have h := congrArg (fun F : combinatoricsGraphDef_64 g => F.1 x) key
  change (combinatoricsGraphDef_520 M f).1 x = matrixLinearDef_1310 M ^ (Γ.val_fld_808 + ∑ s, Γ.exponent (f s)) *
    (combinatoricsGraphDef_520 M (Γ.perm ∘ f)).1 ⟨Γ.map x.1, Γ.mapsTo x.2⟩ at h
  rw [combinatorics_graph_eq_lem_4014, combinatorics_graph_eq_lem_4014] at h
  change _ = _ * (Γ.map x.1 none ^ abelianHeightsDef_282 g * matrixDetMatrixDef_8 M (matrixDef_182 (Γ.map x.1)) _) at h
  rw [Γ.map_none x, Γ.prop_fld_2376 x, h_step_hyp_61810, hx1, one_pow, one_mul, one_mul] at h
  rw [h]
  ring

theorem matrix_linear_eq_lem_3612 (h : IsMatrixLinearExistsPred10) : IsMatrixNormExistsPred2 := by
  intro g
  obtain ⟨c, hc, h_step_hyp_26672⟩ := h g
  refine ⟨c, hc, fun M hM h4 τ hτ => ?_⟩
  obtain ⟨Γ, hΓ⟩ := h_step_hyp_26672 M hM h4 τ hτ
  refine ⟨Γ.act τ, ‖Γ.factor τ‖, Γ.perm, Γ.val_fld_912, hΓ, norm_pos_iff.2 (Γ.polynomial_rings_ne_zero_lem_186 τ hτ),
    Γ.prop_fld_594, fun a => ?_, fun f => ?_⟩
  · rw [Γ.sum_eq_of_matrix_lem_112 τ hτ a, norm_mul, norm_mul, norm_pow, norm_eq_lem_208, one_pow, one_mul]
  · rw [Γ.prod_eq_lem_154 hτ f, norm_mul, norm_mul, norm_pow, norm_pow, norm_eq_lem_208, one_pow, one_mul]

theorem matrix_linear_mem_lem_1004 (M : ℕ) (c : CoreArithmeticNs3768 g M) : matrixSumMatrixDef_10 M c ∈ IsAbsMemPred30 g M := by
  rw [IsAbsMemPred30, Algebra.mem_sInf]
  exact fun S hS => hS.2.1 c

theorem matrix_linear_mem_lem_2110 (M : ℕ) (E : Fin g → CoreArithmeticNs3768 g M) :
    matrixDetDef_70 M E ∈ IsAbsMemPred30 g M := by
  rw [IsAbsMemPred30, Algebra.mem_sInf]
  exact fun S hS => hS.2.2.1 E

theorem matrix_linear_mem_lem_1524 (M : ℕ) : algebraMap ℂ (combinatoricsGraphDef_64 g) (matrixLinearDef_1310 M) ∈ IsAbsMemPred30 g M := by
  rw [IsAbsMemPred30, Algebra.mem_sInf]
  exact fun S hS => hS.1

theorem matrix_linear_mem_lem_682 {M : ℕ} {F : combinatoricsGraphDef_64 g} (hF : F ∈ IsAbsMemPred30 g M) (f : Frame g M)
    (i : matrixDef_596 g) : cardDef_72 (Function.update (fun s => matrixSumMatrixDef_10 M (f s)) i F) ∈ IsAbsMemPred30 g M := by
  rw [IsAbsMemPred30, Algebra.mem_sInf] at hF ⊢
  exact fun S hS => hS.2.2.2 F (hF S hS) f i

theorem matrix_linear_mem_lem_1772 (M : ℕ) (f : Frame g M) : combinatoricsGraphDef_520 M f ∈ IsAbsMemPred30 g M := by
  have h := matrix_linear_mem_lem_682 (matrix_linear_mem_lem_1004 M (f none)) f none
  rwa [Function.update_eq_self] at h

private theorem mvpoly_poly_prop_lem_264 (M : ℕ) (P : MvPolynomial (CoreArithmeticNs3768 g M) ℚ) :
    MvPolynomial.aeval (matrixSumMatrixDef_10 (g := g) M) P ∈ IsAbsMemPred30 g M := by
  have h : MvPolynomial.aeval (matrixSumMatrixDef_10 (g := g) M) P ∈ Algebra.adjoin ℚ (Set.range (matrixSumMatrixDef_10 (g := g) M)) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  refine Algebra.adjoin_le ?_ h
  rintro _ ⟨c, rfl⟩
  exact matrix_linear_mem_lem_1004 M c

private theorem matrix_linear_eq_of_mvpoly_poly_lem_82 (M : ℕ) {P : MvPolynomial (CoreArithmeticNs3768 g M) ℚ} {d : ℕ}
    (hP : P.IsHomogeneous d) (x : absDef_104 g) :
    (MvPolynomial.aeval (matrixSumMatrixDef_10 M) P).1 x =
      x.1 none ^ d * MvPolynomial.aeval (matrixDef_668 M (matrixDef_182 x.1)) P := by
  rw [← mvpoly_poly_eq_lem_820, mvpoly_poly_supp_exists_lem_4]
  simp only [combinatorics_graph_eq_lem_210]
  exact matrix_linear_eq_of_mvpoly_poly_lem_186 hP (x.1 none) (matrixDef_668 M (matrixDef_182 x.1))

private theorem matrix_linear_eq_lem_2960 (M : ℕ) (x : absDef_104 g) :
    (fun f => (combinatoricsGraphDef_520 M f).1 x) = (x.1 none ^ abelianHeightsDef_282 g) • matrixDetMatrixDef_8 M (matrixDef_182 x.1) := by
  funext f
  rw [combinatorics_graph_eq_lem_4014, Pi.smul_apply, smul_eq_mul]

theorem matrix_linear_eq_lem_3252 (h : IsMatrixLinearExistsPred362) : IsPolynomialRingsExistsPred196 := by
  intro g
  obtain ⟨M₀, h_step_hyp_8892⟩ := h g
  refine ⟨M₀, fun M hM h_dvd_hyp_10 h4 => ?_⟩
  have hB := (h_step_hyp_8892 M hM h_dvd_hyp_10 h4).2.2.2.1
  intro T P hP hbound
  obtain ⟨C, hC⟩ := hbound
  have hk : 0 < abelianHeightsDef_282 g := by
    unfold abelianHeightsDef_282
    positivity
  have sumDef_264 : ∀ f : Frame g M,
      combinatoricsGraphDef_520 M f ∈ IsAbsMemPred30 g M ∧ WittSubspaceNs1122 (abelianHeightsDef_282 g) (combinatoricsGraphDef_520 M f) :=
    fun f => ⟨matrix_linear_mem_lem_1772 M f, fun τ => matrixDetMatrixDef_8 M τ f, combinatorics_graph_eq_lem_4014 M f⟩
  have h_step_hyp_54990 : WittSubspaceNs1122 (abelianHeightsDef_282 g * T) (MvPolynomial.aeval (matrixSumMatrixDef_10 M) P) :=
    ⟨fun τ => MvPolynomial.aeval (matrixDef_668 M τ) P, matrix_linear_eq_of_mvpoly_poly_lem_82 M hP⟩
  have h_step_hyp_29734 : ∀ x : absDef_104 g, ‖(MvPolynomial.aeval (matrixSumMatrixDef_10 M) P).1 x‖ ≤
      C * ‖fun f => (combinatoricsGraphDef_520 M f).1 x‖ ^ T := by
    intro x
    have hx : Siegel (matrixDef_182 x.1) := x.2
    have h0 : 0 ≤ ‖x.1 none‖ ^ (abelianHeightsDef_282 g * T) := by positivity
    calc ‖(MvPolynomial.aeval (matrixSumMatrixDef_10 M) P).1 x‖
        = ‖x.1 none‖ ^ (abelianHeightsDef_282 g * T) * ‖MvPolynomial.aeval (matrixDef_668 M (matrixDef_182 x.1)) P‖ := by
          rw [matrix_linear_eq_of_mvpoly_poly_lem_82 M hP x, norm_mul, norm_pow]
      _ ≤ ‖x.1 none‖ ^ (abelianHeightsDef_282 g * T) * (C * ‖matrixDetMatrixDef_8 M (matrixDef_182 x.1)‖ ^ T) :=
          mul_le_mul_of_nonneg_left (hC _ hx) h0
      _ = C * ‖fun f => (combinatoricsGraphDef_520 M f).1 x‖ ^ T := by
          rw [matrix_linear_eq_lem_2960, norm_smul, norm_pow, mul_pow, ← pow_mul]
          ring
  obtain ⟨m, Q, hQ, heq⟩ := hB (Frame g M) (abelianHeightsDef_282 g) T (combinatoricsGraphDef_520 M) (MvPolynomial.aeval (matrixSumMatrixDef_10 M) P)
    sumDef_264 hk (mvpoly_poly_prop_lem_264 M P) h_step_hyp_54990 ⟨C, h_step_hyp_29734⟩
  refine ⟨m, Q, hQ, fun τ hτ => ?_⟩
  obtain ⟨x, h_step_hyp_61810, hx1⟩ := combinatorics_graph_eq_of_matrix_lem_146 hτ 1
  have hθ : ∀ c, (matrixSumMatrixDef_10 M c).1 x = matrixDef_668 M τ c := fun c => by
    rw [combinatorics_graph_eq_lem_210, hx1, h_step_hyp_61810, one_mul]
  have matrix_eq_zero_lem_168 : ∀ f, (combinatoricsGraphDef_520 M f).1 x = matrixDetMatrixDef_8 M τ f := fun f => by
    rw [combinatorics_graph_eq_lem_4014, hx1, h_step_hyp_61810, one_pow, one_mul]
  have h0 := congrArg (MatrixLinearNs2920.value_2 x) heq
  simp only [map_add, map_sum, map_mul, map_pow, map_zero, mvpoly_poly_supp_exists_lem_4, hθ, matrix_eq_zero_lem_168] at h0
  exact h0

end Arithmetic2.AbelianHeights
