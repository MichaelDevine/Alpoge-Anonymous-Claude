import Proofs.ComplexAnalytic.ComplexAnalyticNs34MatrixLinear920
import Proofs.TensorLiouville.MatrixLinearNs1842ArtinGalois1108
import Proofs.MatrixLinear.MatrixLinearNs1842IdealAbsExists
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842
open Matrix Complex Filter Topology MatrixLinearNs2372
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_90 sym mvpolyPolySuppDef_10)
open MvPolynomial (X aeval rename)

theorem tensor_liouville_eq_zero_lem_6 {𝒰 : Ultrafilter ℕ} (δ : Derivation ℤ (Germ (𝒰 : Filter ℕ) ℂ) (Germ (𝒰 : Filter ℕ) ℂ)) {ζ : ℂ} {n : ℕ}
    (h : ζ ^ (n + 1) = 1) : δ (fun _ => ζ : ℕ → ℂ) = 0 := by
  let G := artinGaloisDef_1108 𝒰 fun _ => RingHom.id ℂ
  have a1 := δ.leibniz_pow (G ζ) (n + 1)
  rw [← map_pow, h, map_one, Derivation.map_one_eq_zero, nsmul_eq_mul, smul_eq_mul, ← mul_assoc, ← map_pow,
    ← map_natCast G, ← map_mul] at a1
  refine (mul_eq_zero.1 a1.symm).resolve_left ((_root_.map_ne_zero G).2 (mul_ne_zero (Nat.cast_ne_zero.2 n.succ_ne_zero)
    (pow_ne_zero _ ?_)))
  rintro rfl
  simp at h

theorem tensor_liouville_ne_zero_lem_14 {M : ℕ} (M0 : 0 < M) : MatrixLinearNs1842.hasDerivDef_8 M ^ (8 * M ^ 2 - 1 + 1) = 1 := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M0.ne'
  rw [Nat.sub_add_cancel (show 0 < 8 * M ^ 2 by positivity), MatrixLinearNs1842.hasDerivDef_8, ex, ← Complex.exp_nat_mul]
  refine Eq.trans (congrArg exp ?_) Complex.exp_two_pi_mul_I
  push_cast
  field_simp

theorem tensor_liouville_prop_lem_102 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_eq_lem_9840 : MatrixLinearNs1428.CoreArithmeticNs820) (h_step_hyp_16924 : MatrixLinearNs1428.IsComplexAnalyticEqPred162) (prop_fld_68 : MatrixLinearNs1428.CoreArithmeticNs2978) (c0 : MatrixLinearNs1428.CoreArithmeticNs100) (ci : MatrixLinearNs1428.DerivInjStruct) (dq : ComplexAnalyticNs108.PolynomialRingsStruct336) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122)
    (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_5106 : IsMatrixLinearIffPred6) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (good : IsAbelianHeightsLtPred4) (coreArithmeticDef_2492 : ConvexMeasureNs1604) (gc : IsComplexAnalyticExistsPred40) (cl : CoreArithmeticNs2082) : IsHasDerivEventuallyPred4 := by
  intro g
  obtain ⟨M₀, h₀, hM⟩ := good g
  refine ⟨M₀, h₀, fun M M0 hd r 𝒰 T h_step_hyp_11046 δ hT h1 h2 => ?_⟩
  obtain ⟨c', 𝒯, tac_step_4⟩ := hM M M0 hd
  have b := coreArithmeticDef_2492 g r M c' 𝒯 tac_step_4
  have U := ComplexAnalyticNs34.threeSiteGhzOrWittVar sqrtNormIntegralDef core_arithmetic_eq_lem_9840 prop_fld_68 log_sum_prod_exists_lem abelian_heights_eq_lem_2914 mvpoly_poly_eq_lem_1986 b
  obtain ⟨𝔭, -, hp⟩ := (val_fld_5106 g r).2.1
  obtain ⟨c₀, hc₀⟩ := Ultrafilter.eventually_exists_iff.1
    (Eventually.of_forall (f := (𝒰 : Filter ℕ)) fun m => (b.off _ (hT m)).2 none)
  obtain ⟨𝓔, CoreArithmeticNs3744, E2⟩ := ComplexAnalyticNs34.coeff_tot_deg_le_of_abs_lem dq (Y := absDef_574 g r) (θ := OptimalSubvarieties.co M) (ζ := MatrixLinearNs1842.hasDerivDef_8 M)
    (O := fun x => MatrixLinearNs2764 𝒯 x) (fun x o => (hp _ (hT 0)).2.1 ▸
      (cl g r M c' 𝒯 tac_step_4 𝔭 _ (hp _ (hT 0)).1).2.2.2 x o) (fun σ u p v => (gc g r M tac_step_4.polynomial_rings_prop_lem_952.1 tac_step_4.galois_mem_lem_4 σ (by
        rw [CoreArithmeticNs3844.artin_galois_eq_lem_3402, map_pow]; exact congrArg (· ^ 4) u) p v).imp fun _ w => w.elim fun _ w => w.2) (none, c₀)
  have hz : δ (fun _ => MatrixLinearNs1842.hasDerivDef_8 M : ℕ → ℂ) = 0 := tensor_liouville_eq_zero_lem_6 δ (tensor_liouville_ne_zero_lem_14 M0)
  have PolynomialRingsStruct202 : ∀ᶠ m in (𝒰 : Filter ℕ), ∀ k, OptimalSubvarieties.co M (T m) k ≠ 0 → ∀ᶠ m' in (𝒰 : Filter ℕ), OptimalSubvarieties.co M (T m') k ≠ 0 :=
    eventually_all.2 fun k => (𝒰.em fun m => OptimalSubvarieties.co M (T m) k ≠ 0).elim (fun h => .of_forall fun _ _ => h)
      fun h => h.mono fun _ a a' => absurd a' a
  filter_upwards [hc₀, PolynomialRingsStruct202, mvpoly_poly_eventually_of_has_deriv_lem (δ := δ) c0 (fun m (o : Option (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M)) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) (IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M (T m))))
    (fun m o => o.elim 0 (h_step_hyp_11046 m)) {none} (by rintro (_ | j); exacts [hz, h1 j]) (by rintro _ rfl m; rfl)]
    with m n0 pm ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, core_arithmetic_le_lem_2382⟩
  have h_step_hyp_38604 : sym (mvpolyPolySuppDef_10 (T m)) = T m := CoreArithmeticNs3844.matrix_eq_lem_2478 (hT m).1
  have v0 : mvpolyPolySuppDef_10 (T m) ∈ {v : complexAnalyticDef_90 (g + r) | sym v ∈ absDef_574 g r} := show sym _ ∈ absDef_574 g r by rw [h_step_hyp_38604]; exact hT m
  let y : ℂ → tensorLiouvilleDef_74 g r M → ℂ := fun s k => x s (some (k, (none, c₀)))
  have xa := analyticAt_pi_iff.1 x1
  have core_arithmetic_le_lem_1694 : AnalyticAt ℂ y 0 := analyticAt_pi_iff.2 fun k => xa _
  have sumDef_200 : ∀ k, y 0 k = OptimalSubvarieties.co M (T m) k / OptimalSubvarieties.co M (T m) (none, c₀) := fun k => congrFun core_arithmetic_le_lem_5742 _
  have on : ComplexAnalyticNs34.ArtinGaloisNs2186 {v : complexAnalyticDef_90 (g + r) | sym v ∈ absDef_574 g r} (fun v => OptimalSubvarieties.co M (sym v)) (none, c₀) (mvpolyPolySuppDef_10 (T m)) (y 0) :=
    ⟨v0, by simpa only [h_step_hyp_38604] using n0, funext fun k => by simp only [F.linear_recurrence_le_lem, h_step_hyp_38604, sumDef_200]⟩
  obtain ⟨ψ, polynomial_rings_eq_lem_7434, norm_abs_exists_lem_14, polynomial_rings_eq_lem_4440⟩ := U.lift ci h_step_hyp_16924 on
  have polynomial_rings_eq_lem_1186 : ψ (y 0) = mvpolyPolySuppDef_10 (T m) := on.2.2 ▸ norm_abs_exists_lem_14.self_of_nhds
  have ne : ∀ k, OptimalSubvarieties.co M (T m) k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((sumDef_200 k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, MatrixLinearNs2764 𝒯 (y s) := by
    obtain ⟨⟨V, hV, a1⟩, a2⟩ := b.off _ (hT m)
    choose c hc using a2
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (hc o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c o, s2 o⟩⟩
  have mvpoly_poly_exists_lem_76 : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (x s) (rename (Option.map (·, (none, c₀))) f) = 0 :=
    𝓔.eventually_all.2 fun f hf => core_arithmetic_le_lem_2382 _ (hc₀.mono fun m' hm' => by
      rw [MvPolynomial.aeval_rename, ← CoreArithmeticNs3744 _ (hT m') hm' f hf]
      congr 2
      funext o; cases o <;> rfl)
  have mvpoly_poly_le_of_submodule_lem : ∀ᶠ s in 𝓝 0, ComplexAnalyticNs34.ArtinGaloisNs2186 {v : complexAnalyticDef_90 (g + r) | sym v ∈ absDef_574 g r} (fun v => OptimalSubvarieties.co M (sym v)) (none, c₀) (ψ (y s)) (y s) := by
    filter_upwards [off, mvpoly_poly_exists_lem_76, core_arithmetic_le_lem_306, core_arithmetic_le_lem_1694.continuousAt.eventually polynomial_rings_eq_lem_4440] with s s1 s2 witt_subspace_eq_lem_2272 witt_subspace_eq_lem_3180
    obtain ⟨τ, t1, t2, matrix_linear_le_lem_2088⟩ := E2 (y s) (fun f hf => by
      rw [← s2 f hf, MvPolynomial.aeval_rename]
      congr 2
      funext o
      cases o
      exacts [(witt_subspace_eq_lem_2272 none rfl).symm, rfl]) s1
    have := CoreArithmeticNs3844.matrix_eq_lem_2478 t1.1
    exact witt_subspace_eq_lem_3180 ⟨mvpolyPolySuppDef_10 τ, show sym _ ∈ absDef_574 g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.linear_recurrence_le_lem, this] using congrFun matrix_linear_le_lem_2088 k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (polynomial_rings_eq_lem_7434.comp core_arithmetic_le_lem_1694).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => mvpolyPolySuppDef_10 (T m) + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (mvpolyPolySuppDef_10 (T m))
  have sl : ∀ s : ℂ, sym (mvpolyPolySuppDef_10 (T m) + s • w) = T m + s • sym w := fun s =>
    ((CoreArithmeticNs3844.matrixLinearDef_920 _).map_add _ _).trans (congrArg₂ (· + ·) h_step_hyp_38604 ((CoreArithmeticNs3844.matrixLinearDef_920 _).map_smul _ _))
  have matrix_deriv_coeff_eq_lem := analyticAt_pi_iff.1 (U.matrix_linear_eq_lem_6810 _ v0)
  have main : ∀ j : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M, OptimalSubvarieties.co M (T m) j.2 ≠ 0 →
      HasDerivAt (fun s : ℂ => IsMvpolyPolyCoeffNeZeroPred (OptimalSubvarieties.co M (T m + s • sym w)) j) (h_step_hyp_11046 m j) 0 := fun j hj => by
    have a1 := ((matrix_deriv_coeff_eq_lem j.1).fun_div (matrix_deriv_coeff_eq_lem j.2) (by simpa only [h_step_hyp_38604] using hj)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw polynomial_rings_eq_lem_1186.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    have polynomial_rings_le_lem_1128 : HasDerivAt (fun s => x s (some j)) (h_step_hyp_11046 m j) 0 := hasDerivAt_pi.1 core_arithmetic_le_lem_5916 (some j)
    rw [← (a2.congr_of_eventuallyEq ?_).unique polynomial_rings_le_lem_1128]
    · simp only [Function.comp_def, sl] at a3
      exact a3
    filter_upwards [mvpoly_poly_le_of_submodule_lem, ne _ hj, core_arithmetic_le_lem_2382 (X (some j) * X (some (j.2, (none, c₀))) - X (some (j.1, (none, c₀))))
      ((pm _ hj).mono fun m' hm' => by
        simp only [map_sub, map_mul, MvPolynomial.aeval_X, Option.elim, IsMvpolyPolyCoeffNeZeroPred]
        rw [div_mul_div_cancel₀ hm', sub_self])] with s s1 s2 witt_subspace_eq_lem_2272
    simp only [map_sub, map_mul, MvPolynomial.aeval_X] at witt_subspace_eq_lem_2272
    show _ = OptimalSubvarieties.co M (sym (ψ (y s))) j.1 / OptimalSubvarieties.co M (sym (ψ (y s))) j.2
    rw [congrFun s1.eq j.1, congrFun s1.eq j.2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ s1.2.1, eq_div_iff s2]
    exact sub_eq_zero.1 witt_subspace_eq_lem_2272
  refine ⟨sym w, core_arithmetic_eq_lem_4058 w, ?_, main⟩
  have d0 := (matrix_deriv_coeff_eq_lem (none, c₀)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => OptimalSubvarieties.co M (sym v) (none, c₀)) (mvpolyPolySuppDef_10 (T m)) w = D at d0
  refine tac_step_4.base.core_arithmetic_eq_lem_19028 (tau_2 (T m)) (hT m).2 _ (D / OptimalSubvarieties.co M (T m) (none, c₀)) ((core_arithmetic_eq_lem_4058 w).submatrix _) fun i => ?_
  have a1 := (main ((none, i), (none, c₀)) n0).fun_mul d0
  rw [h2, zero_mul, zero_add, zero_smul, add_zero] at a1
  rw [← (((mvpoly_poly_eq_lem_1986 g r).1 _ (hT m)).2.2.2 M (none, i)).2, div_mul_comm]
  refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
  filter_upwards [ln.continuousAt.eventually_mem (U.op.mem_nhds (by simpa using v0)),
    d0.continuousAt.eventually_ne (by simpa using n0)] with s s1 s2
  have witt_subspace_eq_lem_2272 : T m + s • sym w ∈ absDef_574 g r := sl s ▸ s1
  rw [IsMvpolyPolyCoeffNeZeroPred, div_mul_cancel₀ _ s2, (((mvpoly_poly_eq_lem_1986 g r).1 _ witt_subspace_eq_lem_2272).2.2.2 M (none, i)).2]
  rfl

end OptimalSubvarieties.MatrixLinearNs1842
