import Proofs.MatrixLinear.CoreArithmeticNs3620PolynomialRingsNs64

set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial.CoreArithmeticNs3620
open Matrix Complex PureShimura.L PureShimura.MatrixLinearNs1270 W Ab PadicInt IntermediateField
open ArtinGaloisNs880.M hiding matrix_sum_eq_lem_132 sum_eq_lem_322
open ArtinGaloisNs880 (LinearRecurrenceNs94 MatrixLinearNs2044 matrix_linear_prop_lem_28)
open E (AlgClosureLoc10)

theorem gen (l1 : MatrixLinearNs2372.coefficientNorm) (sqrtNormIntegralDef : MatrixLinearNs2372.ArtinGaloisNs94) (base : MatrixLinearNs2372.IsConvexMeasureEqPred2) (a1 : MatrixLinearNs2372.IsArtinGaloisExistsPred268) (cont_sum_eq_lem_2 : MatrixLinearNs2372.MatrixLinearNs1854.IsArtinGaloisMemPred32) (c2 : MatrixLinearNs790.MatrixStruct112) (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992)
    (val_fld_3346 : F.PolynomialRingsNs1912) (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (hk : MatrixLinearNs806.IsMatrixLinearExistsPred430) (mvpolyPolyIdealDef_138 : MatrixLinearNs806.MatrixLinearNs1270) (sk : MatrixLinearNs806.IsPolynomialRingsExistsPred170) (fin : TensorLiouvilleNs180.IsMvpolyPolyMatrixEventuallyPred) (S : WittSubspaceNs1120) : IsCoreArithmeticEqPred112 S := by
  intro _ _ fx matrixLinearDef_900 pl mvpoly_poly_ideal_mem_lem_34 re sp _ s0 ht rk IsIntegralExistsPred matrixLinearDef_184 D y k l hl P i U 𝔢 d
  have linear_recurrence_eq_lem_96 : ∀ c : ℂ, (∀ σ : LinearRecurrenceNs94, σ c = c) → ∃ q : ℚ, (q : ℂ) = c := fun c h => by
    obtain ⟨k', _, -, r, m⟩ := f1 ⊥ Unit (fun _ => c) {fun _ => c} fun σ _ => Finset.mem_singleton.2 (funext fun _ => h σ)
    rw [IntermediateField.finrank_bot, Finset.card_singleton] at r
    exact IntermediateField.mem_bot.1 ((IntermediateField.finrank_eq_one_iff.1 (r.antisymm Module.finrank_pos)).le (m ()))
  obtain ⟨-, m, -, kl⟩ := (mvpoly_poly_ideal_mem_lem_34 D).choose_spec y i.1
  obtain ⟨g₀, -, ρ₀, τ₀, i₀, r, u₀, c₀⟩ := (re D).choose_spec y U 𝔢 d
  obtain ⟨c, IsIntegralExistsPred⟩ := IsIntegralExistsPred D g₀
  obtain ⟨g, -, ρ, τ, j, k₁, h, le, f₁, -, int, IsIntegralExistsPred⟩ := IsIntegralExistsPred y k U _ ρ₀ τ₀ i₀ r i u₀ c₀ (core_arithmetic_le_lem_6338 D U y d.2.1.1).1.choose_spec
  refine core_arithmetic_exists_of_log_surj_lem fx linear_recurrence_eq_lem_96 d m (kl _ _ d).1 (kl _ _ d).2.1 h (matrixLinearDef_184 D y k l P i).2.1 (matrixLinearDef_184 D y k l P i).1.1 (fun x p =>
    Set.mem_of_eq_of_mem (matrix_linear_mem_lem_2814 P.j x).symm (finrankSubmoduleDef_2 P matrixLinearDef_900 (rk D y k 𝔢 i d.1 l x p))) (matrix_linear_exists_lem_1318 P matrixLinearDef_900 pl fin ht i)
    (fun N B n1 polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 polynomial_rings_le_lem_1756 => ?_) _ rfl
  have mk : ∀ σ ∈ IsPolynomialRingsEqPred380 k₁, ∃ (a : CoreArithmeticNs1920 D.n ℤ_[l]), ∃ u v, MatrixLinearNs2044 (S.C D) σ y y a ∧ (S.C D).SchemesCurvesNs244 σ y y u ∧ MatrixLinearNs2372.SchemesCurvesNs244 σ τ τ v ∧
      MatrixLinearNs2372.TensorLiouvilleNs68 3 (v 3) 1 ∧ WittSubspaceMainNs U ρ u v := fun σ s => by
    obtain ⟨a, u, p⟩ := witt_subspace_eq_lem_3200 (p := l) (F := k.toSubfield) ⟨i.1, i.2.2⟩ fun z m => s z (le m)
    obtain ⟨v, q⟩ := IsIntegralExistsPred σ u s p.1
    exact ⟨a, u, v, ⟨u, p⟩, p.1, q⟩
  obtain ⟨D', ρ', π, s⟩ := s0 g
  have := adjoin.finiteDimensional ((S.C D').base 3 three_pos dvd_rfl).2.isIntegral
  have matrix_linear_mem_lem_616 : (S.C D').ζ 3 ∈ k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯ := le_sup_right (a := k₁) (mem_adjoin_simple_self _ _)
  obtain ⟨k₃, f₃, h_step_hyp_32924, -, r₃⟩ := f1 (k₁ ⊔ ℚ⟮(S.C D').ζ 3⟯) (_ × _) (fun p => (S.C D').θ 3 (π τ) p.1 / (S.C D').θ 3 (π τ) p.2) {_}
    fun σ p => Finset.mem_singleton.2 (funext fun q => by
      obtain ⟨-, -, v, -, -, v1, v2, -⟩ := mk σ fun a m => p a (le_sup_left (a := k₁) m)
      obtain ⟨-, ⟨w, m, -⟩, -⟩ := matrix_linear_eq_lem_11730 P s (C := S.C D') hk mvpolyPolyIdealDef_138 sk (p _ matrix_linear_mem_lem_616) v1 v2 (poly_supp_coeff_exists_lem v1).choose_spec
      exact (map_div₀ σ _ _).trans (MatrixLinearNs806.ArtinGaloisNs1886.core_arithmetic_eq_lem_20128 (((S.C D').ex 3 σ three_pos dvd_rfl (p _ matrix_linear_mem_lem_616)).2 _ _ w m
        ((S.C D').wf _ _ _ _ m).2.2.1).2.2 q.1 q.2).symm)
  have i' : (S.C D').ArtinGaloisNs846 k₃ (π τ) := ⟨s.2.2.2.2.1.1 h.re.2.1, f₃, h_step_hyp_32924 matrix_linear_mem_lem_616, fun a b => r₃ (a, b)⟩
  obtain ⟨E, artinGaloisDef_1418, dp⟩ := deep l fin i
  obtain ⟨E', h_step_hyp_48936, h_diff_on_diff_hyp_42⟩ := deep l fin i'
  obtain ⟨k₄, f₄, op⟩ := artin_galois_exists_lem_250 l1 sqrtNormIntegralDef base a1 cont_sum_eq_lem_2 c2 f1 (k := k₁) (τ := τ) ⟨f₁, fun σ p => let ⟨_, _, v, q⟩ := mk σ p; ⟨v, q.2.2.1⟩⟩
    (idealSumDef (p := l) (j := 2))
  have convexMeasureDef_662 : ∀ {k k' : AlgClosureLoc10}, k ≤ k' → IsPolynomialRingsEqPred380 k' ≤ IsPolynomialRingsEqPred380 k := fun e _ p a m => p a (e m)
  obtain ⟨t, -, st⟩ := (sp g).choose_spec (k₃ ⊔ k₄ ⊔ (E ⊔ E')) τ (IsSubmoduleAbsExistsPred2 h.re) ⟨inferInstance, fun σ p =>
    (op σ (convexMeasureDef_662 (le_sup_right.trans le_sup_left) p)).imp fun _ => And.left⟩ (artin_galois_eq_lem_8784 l1 h.re) (abs_le_lem_1508 core_arithmetic_le_lem_6338 h ((val_fld_3346 D U y).2 d.2.1).2.1
      ((le_sup_right.trans d.2.2.1.le).trans (le_sup_right.trans m.ge)))
  have k := artin_galois_le_of_submodule_sum_lem P l1 sqrtNormIntegralDef (U := U) (ρ := ρ) st (W := B.toSubmodule.restrictScalars P.O) fun σ p _ _ => by
    have p₃ := convexMeasureDef_662 (le_sup_left.trans le_sup_left) p
    have p₁ := convexMeasureDef_662 (le_sup_left.trans h_step_hyp_32924) p₃
    obtain ⟨v, v1, v2, v3⟩ := op σ (convexMeasureDef_662 (le_sup_right.trans le_sup_left) p)
    obtain ⟨b, hb⟩ := poly_supp_coeff_exists_lem (l := l) v1
    obtain ⟨e, he⟩ := ideal_matrix_zmod_exists_lem ((hb 2).trans ((MatrixLinearNs2372.MatrixLinearNs1854.matrix_zmod_iff_lem_8.1 v3).trans ((map_one _).trans (map_one _).symm)))
    obtain ⟨Λ, lb⟩ := (matrixLinearDef_900 l _ P.j).1 (b.map Coe.ringHom) fun a a' => by
      rw [← map_one (Coe.ringHom (p := l)).mapMatrix, ← RingHom.mapMatrix_apply, ← map_sub, he]
      change ‖(l : ℤ_[l]) ^ 2 * e a a'‖ ≤ _
      rw [norm_mul, norm_pow, PadicInt.norm_p, inv_pow]
      exact mul_le_of_le_one_right (by positivity) (norm_le_one _)
    obtain ⟨mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := (matrixLinearDef_900 l _ P.j).2.1 _ _ lb
    obtain ⟨a, u, w, matrix_eq_lem_2602, mu, abelianHeightsDef_260, complexAnalyticDef_38, complex_analytic_eq_lem_432⟩ := mk σ p₁
    obtain ⟨x, x1, -, core_arithmetic_le_lem_5742⟩ := matrix_linear_le_lem_500 P matrixLinearDef_900 matrix_eq_lem_2602 (convexMeasureDef_662 le p₁) (dp σ (convexMeasureDef_662 (le_sup_left.trans le_sup_right) p) a matrix_eq_lem_2602)
    obtain ⟨a', ma', absDef_436⟩ := matrix_linear_eq_lem_11730 P s (C := S.C D') hk mvpolyPolyIdealDef_138 sk (p₃ _ i'.2.2.1) v1 v2 hb
    obtain ⟨x', core_arithmetic_le_lem_1694, -, y2⟩ := matrix_linear_le_lem_500 P matrixLinearDef_900 ma' p₃ (h_diff_on_diff_hyp_42 σ (convexMeasureDef_662 (le_sup_right.trans le_sup_right) p) a' ma')
    refine ⟨b, ⟨v, v1, v2, hb⟩, artin_galois_mem_lem_616 (B := B) (s := {Λ}) P.j (fun _ e => e ▸ polynomial_rings_le_lem_1756 _ (matrix_linear_mem_of_submodule_lem_162 s linear_recurrence_eq_lem_96 v1.src n1 polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 ((matrixLinearDef_184 D' _ k₃ l P i').1.1 y2)
      (artin_galois_exists_of_det_lem_2 P core_arithmetic_le_lem_1694 polynomial_rings_eq_lem_4406 fun z _ => ⟨convex_measure_iff_lem_52.2 fun _ => trivial, absDef_436 z⟩)) _ core_arithmetic_le_lem_5742 (artin_galois_exists_of_det_lem_2 P x1 polynomial_rings_eq_lem_4406 fun z q => ⟨core_arithmetic_prop_of_tendsto_lem_2 P core_arithmetic_eq_lem_19620 d.2.1 matrix_eq_lem_2602 q,
        matrix_linear_eq_lem_6714 P core_arithmetic_eq_lem_19620 d.2.1 c.factorial_ne_zero int matrix_eq_lem_2602 mu (witt_subspace_exists_lem_34 l1 sqrtNormIntegralDef ⟨v, v1, v2, hb⟩ abelianHeightsDef_260 complexAnalyticDef_38) complex_analytic_eq_lem_432 z q⟩))
      (mvpoly_poly_eq_lem_1986 ▸ Algebra.self_mem_adjoin_singleton _ _)⟩
  refine (submodule_iff_lem_14 (W := B.toSubmodule.comap (coreArithmeticDef_1672 ρ ℂ))).2 fun a p => ?_
  obtain ⟨A, e⟩ := int a p
  have q := submodule_iff_lem_14.1 le_rfl a p
  have := k _ (Submodule.smul_mem _ (c.factorial : ℂ) q) fun u v => by
    rw [map_smul, ← submodule_iff_lem_12, matrix_eq_lem_1794, matrix_eq_lem_1150]
    exact Set.mem_of_eq_of_mem (by simpa [MatrixLinearNs2372.combinatoricsGraphDef_32] using (congrArg (fun M => (M u v : ℂ)) e).symm) (intCast_mem P.O (A u v))
  rw [map_smul, smul_smul] at this
  exact (B.toSubmodule.smul_mem_iff (mul_ne_zero (Nat.cast_ne_zero.2 st.1.1.ne') (Nat.cast_ne_zero.2 c.factorial_ne_zero))).1 this

end PureShimura.BinaryPolynomial.CoreArithmeticNs3620
