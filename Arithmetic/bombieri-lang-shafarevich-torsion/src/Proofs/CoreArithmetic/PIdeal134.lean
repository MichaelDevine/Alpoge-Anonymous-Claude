import Proofs.SchemesCurves.CanonicalHeightsSchemesCurvesStruct258
import Proofs.MatrixLinear.MatrixLinearNs2192MatrixExists118
import Proofs.MatrixLinear.CoreArithmeticNs1148SubmoduleEq8
import Proofs.WittSubspace.TPow
import Proofs.WittSubspace.TWittSubspace234
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights.P
open SchemesCurvesNs286.T CoreArithmeticNs1168.K CoreArithmeticNs1168.K.PolynomialRingsNs1402 PolynomialRingsNs410 CoreArithmeticNs3620 Matrix

theorem CoreArithmeticNs1148.idealDef_134 {E I J : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [Fintype I] [Fintype J] {Λ : AddSubgroup E} {X : E → I → ℂ}
    (t : WittSubspaceNs580 (RingHom.id ℂ) Λ X) (L : (I → ℂ) ≃L[ℂ] J → ℂ) : WittSubspaceNs580 (RingHom.id ℂ) Λ (L ∘ X) := by
  refine ⟨L.differentiable.comp t.diff, fun z q => t.ne z (L.injective (q.trans (map_zero L).symm)),
    fun z w => (exists_congr fun c => ?_).trans (t.inj z w), fun z v c q => ?_, t.matrix_linear_exists_lem_198, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · rw [Function.comp_apply, Function.comp_apply, ← map_smul, L.injective.eq_iff]
  · rw [L.comp_fderiv] at q
    exact t.core_arithmetic_eq_lem_19028 z v c (L.injective (q.trans (map_smul L _ _).symm))

theorem CoreArithmeticNs1148.submodule_abs_le_of_matrix_lem {h : ℕ} {W : Matrix (Fin h) (Fin h) ℂ} (s : MatrixLinearNs1282 W) {r : (Fin h → ℂ) → ℂ} (r1 : Differentiable ℂ r) {R : V (Fin h) → ℂ}
    (hR : ∀ v, R v = ex ((4 : ℕ) ^ 2 * (artinGaloisDef_132 v.1 ⬝ᵥ convex_measure_exists_lem_240 W v)) * r (convex_measure_exists_lem_240 W v))
    (ArtinGaloisNs2232 : ∀ l v, R (v + polynomial_rings_ne_zero_of_matrix_abs_lem l) = ex ((4 : ℕ) ^ 2 * sym v (polynomial_rings_ne_zero_of_matrix_abs_lem l)) * R v) : ∃ γ : MatrixLinearNs1568 (Fin h) 4 → ℂ, ∀ v, R v = γ ⬝ᵥ suppCoeffDef 4 W v := by
  obtain ⟨π, hπ⟩ := s.polynomial_rings_prop_lem_1754
  have core_arithmetic_exists_lem_1208 : ((4 : ℕ) : ℝ) ≠ 0 := by norm_num
  obtain ⟨γ, hγ⟩ := s.submodule_abs_le_of_matrix_lem (m := 4) (F := fun a => R (((4 : ℕ) : ℝ)⁻¹ • a)) (by decide) (by decide)
    ⟨fun z => r ((4 : ℂ)⁻¹ • z), r1.comp (differentiable_id.const_smul (4 : ℂ)⁻¹), fun a => by
      have e1 : convex_measure_exists_lem_240 W (((4 : ℕ) : ℝ)⁻¹ • a) = (4 : ℂ)⁻¹ • convex_measure_exists_lem_240 W a := by
        rw [← hπ, map_smul]
        funext i
        simp
      have e2 : artinGaloisDef_132 (((4 : ℕ) : ℝ)⁻¹ • a).1 = (4 : ℂ)⁻¹ • artinGaloisDef_132 a.1 := funext fun i => by simp [artinGaloisDef_132]
      beta_reduce
      rw [hR, e1, e2, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      congr 2
      push_cast
      ring⟩ fun l => funext fun a => by
      show ex _ * R _ = R _
      rw [smul_add, inv_smul_smul₀ core_arithmetic_exists_lem_1208, ArtinGaloisNs2232, ← mul_assoc, ← artin_galois_eq_lem_10166, matrix_linear_eq_lem_5380, matrix_linear_eq_lem_5380, matrix_linear_eq_zero_lem_214 a]
      refine (fun (A B : ℂ) (z : A = 0) => show ex A * B = B by rw [z, torus_fourier_ne_zero_lem, one_mul]) _ _ ?_
      push_cast
      ring
  refine ⟨γ, fun v => ?_⟩
  have := congrFun hγ (((4 : ℕ) : ℝ) • v)
  rw [inv_smul_smul₀ core_arithmetic_exists_lem_1208, Finset.sum_apply] at this
  exact this

theorem core_arithmetic_eq_lem_2512 : CanonicalHeights.IsSchemesCurvesExistsPred46 := by
  intro h e W c₀ ε θ finrankDef_12 T _ x τ ρ matrix_linear_nonempty_lem_12
  have s := finrankDef_12.sg
  obtain ⟨H, hH, k⟩ := MatrixLinearNs2192.core_arithmetic_ne_zero_lem_536 s.1 s.2
  replace k (a b) : (coreArithmeticDef_20 H (convex_measure_exists_lem_240 W a) (convex_measure_exists_lem_240 W b)).im = 16 * sym a b := k a.1 a.2 b.1 b.2
  obtain ⟨f, d, coreArithmeticDef_570⟩ := WittSubspaceNs1196.artin_galois_prop_lem_1672 s hH k
  obtain ⟨Λ, hΛ, t⟩ := witt_subspace_iff_lem_84 s
  obtain ⟨P, hP⟩ := s.polynomial_rings_prop_lem_1754
  have mvpoly_poly_ideal_mem_lem_34 : ∀ z, ∃ a, convex_measure_exists_lem_240 W a = z := fun z => hP ▸ P.surjective z
  have v (a) : Complex.exp (Real.pi / 2 * f (convex_measure_exists_lem_240 W a)) • abelianHeightsDef_556 4 W (convex_measure_exists_lem_240 W a) =
      Complex.exp (Real.pi / 2 * coreArithmeticDef_20 H (convex_measure_exists_lem_240 W a) (convex_measure_exists_lem_240 W a)) • suppCoeffDef 4 W a := by
    rw [coreArithmeticDef_570, MatrixLinearNs2192.abelian_heights_eq_lem_14, s.complex_analytic_eq_lem_190, smul_smul, ex]
  obtain ⟨u, hu⟩ : ∃ u : AddSubgroup ((Fin h → ℂ) × T), ∀ a b, (convex_measure_exists_lem_240 W a, b) ∈ u ↔ ρ b = a :=
    ⟨(ρ.comp (AddMonoidHom.snd _ _)).eqLocus ((QuotientAddGroup.mk' (CoreArithmeticNs1946 h)).comp
      (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _))), fun a b => by
        show ρ b = ((P.symm (convex_measure_exists_lem_240 W a) : V (Fin h)) : V (Fin h) ⧸ CoreArithmeticNs1946 h) ↔ _
        rw [← hP, P.symm_apply_apply]⟩
  have p0 : convex_measure_exists_lem_240 W 0 = 0 := (congrFun hP 0).symm.trans (map_zero P)
  refine ⟨Λ, u, H, fun z => Complex.exp (Real.pi / 2 * f z) • abelianHeightsDef_556 4 W z, ⟨⟨CoreArithmeticNs1148.submodule_eq_lem_8 P Λ fun a => ?_,
    ⟨Fintype.card (MatrixLinearNs1568 (Fin h) 4), Λ, _, le_rfl, CoreArithmeticNs1148.idealDef_134 t (ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]))⟩, fun a => ?_,
    ⟨fun z => ?_, fun a m => ?_⟩, fun z n n0 m => ?_⟩, ⟨hH, (d.const_mul _).cexp.smul t.diff, fun l m => ⟨1, norm_one, fun z => ?_⟩⟩,
    fun z => smul_ne_zero (Complex.exp_ne_zero _) (t.ne z), fun z a m => ?_, fun z w c q => (t.inj z w).1 ?_, fun z c η q => ?_⟩,
    ⟨s, hΛ, hu, k⟩, fun F polynomial_rings_eq_lem_3844 hF => ?_⟩
  · rw [hP]
    exact (hΛ a).trans SchemesCurvesNs448.schemes_curves_iff_lem_202
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (ρ a)
    exact ⟨_, (hu b a).2 hb.symm⟩
  · obtain ⟨a, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 z
    rw [hu, hΛ, map_zero, eq_comm, QuotientAddGroup.eq_zero_iff]
  · rw [← p0, hu] at m
    exact matrix_linear_nonempty_lem_12.inj (m.trans (map_zero ρ).symm)
  · obtain ⟨a, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 z
    rw [← hP, ← map_nsmul, hP, hΛ] at m
    obtain ⟨l, hl⟩ := WittSubspaceNs1196.schemes_curves_iff_lem_202 m
    obtain ⟨q, rfl⟩ := CoreArithmeticNs1148.linear_recurrence_le_lem n0 hl
    exact ⟨τ q, (hu _ _).2 (matrix_linear_nonempty_lem_12.tor q)⟩
  · obtain ⟨b, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 l
    obtain ⟨l', rfl⟩ := WittSubspaceNs1196.schemes_curves_iff_lem_202 ((hΛ b).1 m)
    obtain ⟨a, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 z
    beta_reduce
    rw [v a, ← matrix_linear_eq_lem_7036, v, s.complex_analytic_eq_lem_546 (by decide), matrix_linear_eq_lem_7036, WittSubspaceNs1196.matrix_mem_lem_150, WittSubspaceNs1196.diff_exists_lem_4 hH (convex_measure_exists_lem_240 W a) (convex_measure_exists_lem_240 W (polynomial_rings_ne_zero_of_matrix_abs_lem l')),
      smul_smul, smul_smul, ex, MatrixLinearNs2192.e2 _ _ _ (k _ _)]
  · obtain ⟨b, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 z
    obtain ⟨c, hc⟩ := matrix_linear_nonempty_lem_12.val a b ((hu b a).1 m)
    exact ⟨_, (v b).trans ((congrArg _ hc).trans (smul_smul _ _ _))⟩
  · exact ⟨_, ((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 (q.trans (smul_smul _ _ _))).trans (smul_smul _ _ _)⟩
  · obtain ⟨b, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 z
    exact (matrix_linear_nonempty_lem_12.all b _ η (((eq_inv_smul_iff₀ (Complex.exp_ne_zero _)).2 ((v b).symm.trans q)).trans (smul_smul _ _ _))).imp
      fun a => (hu b a).2
  · obtain ⟨γ, hγ⟩ := CoreArithmeticNs1148.submodule_abs_le_of_matrix_lem s (r := fun z => (Complex.exp (Real.pi / 2 * f z))⁻¹ * F z)
      (((d.const_mul _).cexp.inv fun _ => Complex.exp_ne_zero _).mul polynomial_rings_eq_lem_3844)
      (R := fun a => (Complex.exp (Real.pi / 2 * coreArithmeticDef_20 H (convex_measure_exists_lem_240 W a) (convex_measure_exists_lem_240 W a)))⁻¹ * F (convex_measure_exists_lem_240 W a))
      (fun a => by
        beta_reduce
        rw [coreArithmeticDef_570, MatrixLinearNs2192.abelian_heights_eq_lem_14]
        exact (CoreArithmeticNs1148.matrix_linear_eq_lem_9748 _ (Complex.exp_ne_zero _)).symm) fun l a => by
        beta_reduce
        rw [matrix_linear_eq_lem_7036, hF _ ((hΛ _).2 (SchemesCurvesNs448.schemes_curves_iff_lem_202.2 ⟨l, rfl⟩)), WittSubspaceNs1196.matrix_mem_lem_150, WittSubspaceNs1196.diff_exists_lem_4 hH (convex_measure_exists_lem_240 W a) (convex_measure_exists_lem_240 W (polynomial_rings_ne_zero_of_matrix_abs_lem l))]
        exact CoreArithmeticNs1148.mvpoly_poly_exists_of_ideal_prime_lem _ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (MatrixLinearNs2192.e2 _ _ _ (k _ _))
    refine ⟨γ, fun z => ?_⟩
    obtain ⟨a, rfl⟩ := mvpoly_poly_ideal_mem_lem_34 z
    beta_reduce
    rw [v a, dotProduct_smul, ← hγ, smul_eq_mul, mul_inv_cancel_left₀ (Complex.exp_ne_zero _)]

end CanonicalHeights.P
