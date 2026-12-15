import Proofs.MatrixLinear.PureShimuraPolynomialRingsEqPart2
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.ComplexAnalytic.AbelianHeightsNs16CoreArithmeticNs1810

set_option autoImplicit false
noncomputable section
namespace PureShimura
open Matrix Complex MvPolynomial
open MatrixLinearNs2372 (ConvexMeasureNs1122 ConvexMeasureNs412 IsMvpolyPolyMatrixExistsPred142 artinGaloisDef_934 ex)
namespace WittSubspaceNs26
open MatrixLinearNs2372.F

theorem diff_on_diff_deriv_exists_lem {m : ℕ} {κ : Type} [Fintype κ] {g : (Fin m → ℂ) → κ → ℂ} {r : ℝ} (abelianHeightsDef_526 : 0 < r) {c₀ : κ}
    (d : DifferentiableOn ℂ g (Metric.ball 0 r)) (h0 : g 0 c₀ ≠ 0)
    (i : Function.Injective (fderiv ℂ (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) 0)) :
    ∃ r' ≤ r, 0 < r' ∧ (∀ w ∈ Metric.ball 0 r', g w c₀ ≠ 0) ∧
      DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 r') ∧
      Function.Injective (fderiv ℂ (fun w c => g w c / g w c₀) 0) := by
  have d0 := d.differentiableAt (Metric.ball_mem_nhds 0 abelianHeightsDef_526)
  have supp_coeff_eq_lem_16 := differentiableAt_pi.1 d0 c₀
  obtain ⟨ε, e0, he⟩ := Metric.eventually_nhds_iff_ball.1 (supp_coeff_eq_lem_16.continuousAt.eventually_ne h0)
  have nz : ∀ w ∈ Metric.ball (0 : Fin m → ℂ) (min r ε), g w c₀ ≠ 0 := fun w h =>
    he w (Metric.ball_subset_ball (min_le_right _ _) h)
  have d1 := differentiableOn_pi.1 (d.mono (Metric.ball_subset_ball (min_le_left r ε)))
  have d2 : DifferentiableOn ℂ (fun w c => g w c / g w c₀) (Metric.ball 0 (min r ε)) :=
    differentiableOn_pi.2 fun c => ((d1 c).mul ((d1 c₀).inv nz)).congr fun _ _ => div_eq_mul_inv _ _
  have nb := Metric.ball_mem_nhds (0 : Fin m → ℂ) (lt_min abelianHeightsDef_526 e0)
  refine ⟨_, min_le_left _ _, lt_min abelianHeightsDef_526 e0, nz, d2, (injective_iff_map_eq_zero _).2 fun v core_arithmetic_eq_lem_15176 => ?_⟩
  have e1 := ((supp_coeff_eq_lem_16.hasFDerivAt.smul (d2.differentiableAt nb).hasFDerivAt).congr_of_eventuallyEq (f₁ := g)
    (Filter.mem_of_superset nb fun w h => funext fun c => (mul_div_cancel₀ _ (nz w h)).symm)).fderiv
  let τ : (Fin (m + 1) → ℂ) →L[ℂ] Fin m → ℂ := ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj j.succ
  have e2 : HasFDerivAt (fun w : Fin (m + 1) → ℂ => (1 + w 0) • g (Fin.tail w)) _ 0 :=
    ((hasFDerivAt_apply (𝕜 := ℂ) (0 : Fin (m + 1)) (0 : Fin (m + 1) → ℂ)).const_add (1 : ℂ)).smul
      (HasFDerivAt.comp (g := g) 0 d0.hasFDerivAt τ.hasFDerivAt)
  rw [e2.fderiv] at i
  have z := (injective_iff_map_eq_zero _).1 i (Fin.cons (-(fderiv ℂ (fun w => g w c₀) 0 v / g 0 c₀)) v) (by
    have t : ∀ a : ℂ, τ (Fin.cons a v) = v := fun a => rfl
    funext c
    rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, t, e1]
    simp [core_arithmetic_eq_lem_15176, show Fin.tail (0 : Fin (m + 1) → ℂ) = 0 from rfl]
    field_simp
    ring)
  exact funext fun j => congrFun z j.succ

theorem mvpoly_poly_exists_of_ideal_prime_lem (fill : MatrixLinearNs2372.MvpolyPolyIdealStruct116) (artin_galois_le_lem_2288 : MatrixLinearNs2372.MatrixLinearNs1014) (linear_recurrence_eq_lem_486 : CoreArithmeticNs124) (linear_recurrence_eq_lem_500 : CoreArithmeticNs234) (tensorKronecker : ArtinGaloisStruct496) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336)
    (matrix_linear_le_lem_842 : F.IsCompactExistsPred) (ch : AbelianHeightsNs16.IsDiffExistsPred10) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (matrix_linear_eq_lem_2250 : AbelianHeightsNs16.IsDiffOnDiffDerivExistsPred4) (lo : AbelianHeightsNs16.IsCompactNormExistsPred) (rk : F.IsMvpolyPolyExistsPred100) : ArtinGaloisStruct436 := by
  intro D M κ _ θ 𝒯 m0 abelian_heights_eq_lem_2914 b U y o
  have artinGaloisDef_260 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, IsMatrixLinearEqPred634 D.L D.y₀ γ := fun γ h => (((lv D M).1 γ).1 h).1
  have sub : abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y) ⊆ D.X := by rintro _ ⟨γ, h, x, hx, rfl⟩; exact mvpoly_poly_val_exists_lem_10 (artinGaloisDef_260 γ h) hx.1
  have pa : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ x ∈ D.X, ConvexMeasureNs1122 (θ x) (θ (arithmeticAction γ x)) := fun γ h x hx =>
    (b.sep x hx _ (mvpoly_poly_val_exists_lem_10 (artinGaloisDef_260 γ h) hx)).2 ⟨γ, h, rfl⟩
  have st : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, ∀ x ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y), arithmeticAction γ x ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y) := by
    rintro γ h _ ⟨δ, h', x, hx, rfl⟩
    exact ⟨γ * δ, mul_mem h h', x, hx, (core_arithmetic_eq_lem_24950 _ _ _).symm⟩
  have deriv_norm_integral_le_lem_2 : ∀ c₀, ∀ z ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y), θ z c₀ ≠ 0 → ∃ x ∈ D.submoduleAbsDef U y, θ x c₀ ≠ 0 ∧ linear_recurrence_le_lem θ c₀ z = linear_recurrence_le_lem θ c₀ x := by
    rintro c₀ _ ⟨γ, h, x, hx, rfl⟩ z0
    obtain ⟨s, s0, e⟩ := pa γ h x hx.1
    exact ⟨x, hx, fun h => z0 (by rw [e, Pi.smul_apply, h, smul_zero]), funext fun c => by
      rw [linear_recurrence_le_lem, e]; exact mul_div_mul_left _ _ s0⟩
  obtain ⟨k, -, matrixLinearDef_580⟩ := b.full
  have coeff_exists_lem_24 : ∀ f ∈ polynomial_rings_iff_lem_218 θ, D.ComplexAnalyticNs154 f ∧ ((∀ x ∈ D.submoduleAbsDef U y, f x = 0) → ∀ x ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y), f x = 0) := by
    rintro _ ⟨j, P, hP, -, rfl⟩
    refine ⟨((matrixLinearDef_580 j _).2 ⟨P, hP, fun _ _ => rfl⟩).1.1, ?_⟩
    rintro h _ ⟨γ, a, x, hx, rfl⟩
    obtain ⟨s, -, e⟩ := pa γ a x hx.1
    change eval _ P = 0
    rw [e, polynomial_rings_eq_of_mvpoly_poly_lem_560 hP]; exact mul_eq_zero_of_right _ (h x hx)
  refine polynomial_rings_mem_lem_68 fill artin_galois_le_lem_2288 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 tensorKronecker b.model sub ⟨y, polynomial_rings_mem_lem_546 _ _ (matrix_linear_mem_lem_1500 o.1)⟩
    (fun f a f' a' h => ((core_arithmetic_le_lem_6338 D U y o).2.2.2.2.2.2.2.1 f f' (coeff_exists_lem_24 f a).1 (coeff_exists_lem_24 f' a').1 fun x hx =>
      h x (polynomial_rings_mem_lem_546 _ _ hx)).imp (coeff_exists_lem_24 f a).2 (coeff_exists_lem_24 f' a').2) (fun z hz x hx p => ?_) (fun c₀ q => ?_)
    (fun c₀ T hT x hx h => ?_) ?_
  · obtain ⟨δ, h, rfl⟩ := (b.sep z (sub hz) x hx).1 p
    exact st δ h z hz
  · obtain ⟨R, a, h⟩ := rk D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 b U y c₀ o q
    refine ⟨R, a, artin_galois_mem_of_mvpoly_poly_lem_104.2 fun z hz z0 => ?_⟩
    obtain ⟨x, hx, x0, e⟩ := deriv_norm_integral_le_lem_2 c₀ z hz z0
    rw [e]; exact h x hx x0
  · have p0 := norm_pos_iff.2 h
    obtain ⟨K, kX, IsNormNormLePred, hK⟩ := lo D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 b (‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1)) (by positivity)
    have wittSubspaceDef_382 : ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) * ‖x‖ ^ T.card < ‖∏ i ∈ T, x i‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one _) p0
    generalize ‖∏ i ∈ T, x i‖ / (‖x‖ ^ T.card + 1) = ε at hK wittSubspaceDef_382
    have sc : IsCompact (K ∩ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y)) := by
      have := IsNormNormLePred.inter_right ((((matrix_linear_le_lem_842 D U y o).1 K kX IsNormNormLePred).subset
        (Set.sep_subset _ fun Z => ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, Z = arithmeticAction γ '' D.submoduleAbsDef U y)).isClosed_sUnion (by
          rintro _ ⟨-, γ, a, rfl⟩
          rw [(mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 (artinGaloisDef_260 γ a) o).2.1]; exact closed_eq_lem_18 (ch D).2.2.1))
      convert this using 1
      refine Set.ext fun v => and_congr_right fun core_arithmetic_eq_lem_15176 => ⟨?_, ?_⟩
      · rintro ⟨γ, a, w, hw, rfl⟩
        exact ⟨_, ⟨⟨⟨γ, artinGaloisDef_260 γ a, rfl⟩, _, ⟨w, hw, rfl⟩, core_arithmetic_eq_lem_15176⟩, γ, a, rfl⟩, w, hw, rfl⟩
      · rintro ⟨_, ⟨-, γ, a, rfl⟩, w, hw, rfl⟩
        exact ⟨γ, a, w, hw, rfl⟩
    have := isCompact_iff_compactSpace.1 sc
    have matrix_linear_le_lem_368 : ∀ c, Continuous fun p : ↥(K ∩ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) (D.submoduleAbsDef U y)) × (κ → ℂ) => θ p.1 c := fun c =>
      (((ho D).2.1 _ (b.artin_galois_prop_lem_1672 c).1).1.mono fun v core_arithmetic_eq_lem_15176 => kX core_arithmetic_eq_lem_15176.1).restrict.comp continuous_fst
    have IsCoreArithmeticLtPred24 := isClosedMap_snd_of_compactSpace _
      (isClosed_eq (continuous_pi matrix_linear_le_lem_368) ((matrix_linear_le_lem_368 c₀).smul continuous_snd))
    have op : IsOpen {z : κ → ℂ | ε * ‖z‖ ^ T.card < ‖∏ i ∈ T, z i‖} := isOpen_lt (by fun_prop) (by fun_prop)
    obtain ⟨⟨v, _⟩, e, rfl⟩ := closure_minimal (by
      rintro _ ⟨h1, z, ⟨hz, z0⟩, rfl⟩
      have complexAnalyticDef_58 : θ z = θ z c₀ • linear_recurrence_le_lem θ c₀ z := funext fun c => (mul_div_cancel₀ _ z0).symm
      obtain ⟨δ, a, v, core_arithmetic_eq_lem_15176, rfl⟩ := hK T hT z (sub hz) (by
        have pr : ∏ i ∈ T, θ z i = θ z c₀ ^ T.card * ∏ i ∈ T, linear_recurrence_le_lem θ c₀ z i := by
          rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun i _ => congrFun complexAnalyticDef_58 i
        rw [pr, congrArg norm complexAnalyticDef_58, norm_smul, mul_pow, norm_mul, norm_pow, mul_left_comm]
        exact mul_le_mul_of_nonneg_left (le_of_lt h1) (by positivity))
      obtain ⟨s, s0, e⟩ := pa δ a v (kX core_arithmetic_eq_lem_15176)
      have := st _ (inv_mem a) _ hz
      rw [← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248] at this
      refine ⟨(⟨v, core_arithmetic_eq_lem_15176, this⟩, linear_recurrence_le_lem θ c₀ (arithmeticAction δ v)), smul_right_injective _ s0 ?_, rfl⟩
      change s • θ v = s • θ v c₀ • linear_recurrence_le_lem θ c₀ (arithmeticAction δ v)
      rw [smul_smul, ← e]
      exact complexAnalyticDef_58.trans (congrArg (· • linear_recurrence_le_lem θ c₀ (arithmeticAction δ v)) (congrFun e c₀))) IsCoreArithmeticLtPred24 (op.inter_closure ⟨wittSubspaceDef_382, hx⟩)
    have e' : θ v = θ v c₀ • _ := e
    have v0 : θ v c₀ ≠ 0 := fun z => b.model.ne v (kX v.2.1) (by rw [e', z, zero_smul])
    exact ⟨v, ⟨v.2.2, v0⟩, funext fun c => by rw [linear_recurrence_le_lem, congrFun e' c]; exact mul_div_cancel_left₀ _ v0⟩
  · rintro c₀ _ ⟨z, ⟨hz, z0⟩, rfl⟩
    obtain ⟨x, hx, x0, e⟩ := deriv_norm_integral_le_lem_2 c₀ z hz z0
    obtain ⟨o', em⟩ := (val_fld_3436 D U y o).1 x hx
    obtain ⟨r, Φ, abelianHeightsDef_526, p0, mem, polynomial_rings_prop_lem_664, inj⟩ := matrix_linear_eq_lem_2250 D M κ θ 𝒯 m0 abelian_heights_eq_lem_2914 b U x o'
    rw [closed_eq_lem_28 hx.2] at mem
    rw [← p0] at e x0
    rw [← em]
    obtain ⟨r', le, p, nz, d, i⟩ := diff_on_diff_deriv_exists_lem (g := fun w => θ (Φ w)) abelianHeightsDef_526
      (differentiableOn_pi.2 fun c => polynomial_rings_prop_lem_664 _ (b.artin_galois_prop_lem_1672 c).1) x0 (inj 1 one_ne_zero)
    exact ⟨_, r', p, e.symm, d, i, fun w h =>
      ⟨Φ w, ⟨polynomial_rings_mem_lem_546 _ _ (mem w (Metric.ball_subset_ball le h)), nz w h⟩, rfl⟩⟩
end WittSubspaceNs26

end PureShimura
