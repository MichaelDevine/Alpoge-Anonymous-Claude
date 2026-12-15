import Proofs.PolynomialRings.ArtinGaloisNs298PolynomialRingsNs256
import Proofs.CoreArithmetic.MatrixLinearNs1428ConvexMeasureNs1754

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

def IsMatrixExistsPred76 (inf_place_fld_8 : ℕ) : Prop := ∀ g, PolynomialRingsNs256 inf_place_fld_8 g fun M => ∀ r (c₀ : tensorLiouvilleDef_74 g r M), ∃ L, 0 < L ∧ M ∣ L ∧ ∃ 𝒞 : Set (ComplexAnalyticNs30 g r M L c₀), 𝒞.Finite ∧
  ∀ v ∈ MatrixLinearNs1970 g r, co M (sym v) c₀ ≠ 0 → ∃ X ∈ 𝒞, v ∈ X.U.Ω

end OptimalSubvarieties.MatrixLinearNs1428
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

theorem complex_analytic_prop_lem_66 {inf_place_fld_8 : ℕ} :
    IsMatrixExistsPred246 inf_place_fld_8 → OptimalSubvarieties.WittSubspaceNs1172 → ConvexMeasureNs1604 → IsComplexAnalyticEqPred322 → IsZmodEqPred → IsDerivInjExistsPred8 → IsDerivInjAbsExistsPred → IsDetExistsPred4 → IsDetExistsPred28 → IsDetDerivInjExistsPred → IsAnalyticAbsExistsPred6 → IsDerivInjExistsPred6 → IsMatrixExistsPred76 inf_place_fld_8 := by
  intro good _ coreArithmeticDef_2492 val_fld_3542 IsMatrixLinearLePred76 matrix_linear_le_lem_562 h_step_hyp_2760 h_step_hyp_3256 matrix_linear_mem_lem_2754 h_step_hyp_37036 complex_analytic_eq_lem_332 complex_analytic_exists_of_deriv_inj_lem g
  classical
  have h_step_hyp_24042 := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r c₀ => ⟨M * M, Nat.mul_pos hM hM, dvd_mul_right _ _, ?_⟩
  obtain ⟨c, 𝒯, hG⟩ := h_step_hyp_24042 M hM hd
  obtain ⟨c', h_step_hyp_59978, hG'⟩ := h_step_hyp_24042 (M * M) (Nat.mul_pos hM hM) (hd.mul_right M)
  have h_ne_hyp_404 : 2 ∣ M := (show 2 ∣ 4 by norm_num).trans hG.polynomial_rings_prop_lem_952.2.1
  let up : tensorLiouvilleDef_74 g r M → tensorLiouvilleDef_74 g r (M * M) := fun k => (k.1, fun i => ⟨k.2 i * M, Nat.mul_lt_mul_of_pos_right (k.2 i).2 hM⟩)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ T k, co (M * M) T (up k) = co M T k := fun T k => by
    have : ∀ n : ℕ, ((n * M : ℕ) : ℚ) / ((M * M : ℕ) : ℚ) = (n : ℚ) / M := fun n => by
      rw [Nat.cast_mul, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 hM.ne')]
    simp only [co, up, this]
  obtain ⟨-, -, 𝓗, hH, -, -, matrix_linear_eq_lem_10524, hpure⟩ := IsMatrixLinearLePred76 g r
  let Ok : Finset (tensorLiouvilleDef_74 g r (M * M)) × (complexAnalyticDef_106 (g + r) → tensorLiouvilleDef_74 g r M) × MatrixLinearNs1568 g M × (Fin g → MatrixLinearNs1568 g M) × (Fin r → MatrixLinearNs1568 g M) →
      complexAnalyticDef_90 (g + r) → Prop := fun i v => (ContainsSpecialLinear h_step_hyp_59978 i.1 ∧ up c₀ ∈ i.1 ∧ up (none, i.2.2.1) ∈ i.1) ∧
    sym v ∈ absProdDef (absDef_574 g r) (co (M * M)) i.1 ∧ (ArtinGaloisNs1126 M i.2.2.1 i.2.2.2.1 i.2.2.2.2 v).det ≠ 0 ∧
      Function.Injective (fderiv ℂ (fun y p => F.linear_recurrence_le_lem (co M) c₀ (sym y) (i.2.1 p)) v)
  have key : ∀ i : {i // ∃ v, Ok i v}, ∃ X : ComplexAnalyticNs30 g r M (M * M) c₀, ∀ v, Ok i.1 v → v ∈ X.U.Ω := by
    rintro ⟨⟨𝒰, f, θ, y, k⟩, v1, ⟨h_eq_hyp_6070, hc₀, hθ⟩, hv1⟩
    obtain ⟨U, h_le_hyp_13870, hU, IsConvexMeasureExistsPred82⟩ := (matrix_linear_le_lem_562 g r _ c' h_step_hyp_59978 hG').2 𝒰 h_eq_hyp_6070 _ hc₀
    obtain ⟨𝓜, absDef_164, hinv, h_eq_hyp_1204, hM'⟩ := h_step_hyp_2760 g r _ c' h_step_hyp_59978 hG' 𝒰 h_eq_hyp_6070 _ hc₀ U h_le_hyp_13870 hU
    obtain ⟨hΓ, h_step_hyp_61992, hx⟩ := h_le_hyp_13870
    have hO : ∀ v, v ∈ U.Ω ↔ sym v ∈ absProdDef (absDef_574 g r) (co (M * M)) 𝒰 := fun v => by rw [h_step_hyp_61992]; rfl
    have hxr : ∀ v j, U.x v (some (up j)) = F.linear_recurrence_le_lem (co M) c₀ (sym v) j := fun v j => by
      rw [hx]
      simp only [cardProdDef, Option.elim, F.linear_recurrence_le_lem, mvpoly_poly_ideal_exists_lem_42]
    have coeff_ne_zero_of_val_lem : ∀ v ∈ U.Ω, ∀ j, up j ∈ 𝒰 → co M (sym v) j ≠ 0 := fun v core_arithmetic_eq_lem_15176 j hj =>
      mvpoly_poly_ideal_exists_lem_42 _ _ ▸ Finset.prod_ne_zero_iff.1 ((hO v).1 core_arithmetic_eq_lem_15176).2 _ hj
    have h_ne_zero_hyp_2022 : ∀ v ∈ U.Ω, matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym v)) θ ≠ 0 := fun v core_arithmetic_eq_lem_15176 => matrix_linear_eq_lem_7618 M _ θ ▸ coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176 _ hθ
    obtain ⟨P, hP⟩ := IsConvexMeasureExistsPred82 ⟨v1, (hO _).2 hv1.1⟩
    have h_step_hyp_568 := hM' P (fun p => up (f p)) hP ⟨v1, (hO _).2 hv1.1, by simpa only [hxr] using hv1.2.2⟩
    have h_step_hyp_23456 := hinv _ hθ
    simp only [mvpoly_poly_ideal_exists_lem_42] at h_step_hyp_23456
    obtain ⟨h_step_hyp_28838, -, n, hn, hw⟩ := matrix_linear_mem_lem_2754 g r M _ c' h_step_hyp_59978 hG' hM h_ne_hyp_404 (by rw [sq]) θ y k
    obtain ⟨δ, hδ, h_step_hyp_21936, prop_fld_1244, hC⟩ := h_step_hyp_37036 _ _ U _ 𝓜 h_step_hyp_568 (ArtinGaloisNs1126 M θ y k) (fun v => (co M (sym v) (none, θ))⁻¹ ^ (2 * n)) n hn
      (fun a b => by
        refine Fin.addCases (fun b => ?_) (fun i => ?_) b
        · refine Fin.addCases (fun j => ?_) (fun j => ?_) a
          · have h1 := absDef_164 _ ((hH _).1 (hpure _ ((val_fld_3542 g fun i => ((y b i : ℕ) : ℚ) / M).2 j)))
            have h2 : ∀ v : complexAnalyticDef_90 (g + r), sym (mvpolyPolySuppDef_10 (tau_2 (sym v))) = tau_2 (sym v) := fun v =>
              matrix_eq_lem_2478 (by rw [tau_2, transpose_submatrix, matrix_linear_eq_lem_8988])
            simp only [h2, Rat.cast_div, Rat.cast_natCast] at h1
            simp only [ArtinGaloisNs1126, of_apply, Fin.addCases_left, ← matrix_linear_eq_lem_7618, div_eq_mul_inv (sumDef_598 _ _ _)]
            exact 𝓜.mul_mem h1 h_step_hyp_23456
          · simp only [ArtinGaloisNs1126, of_apply, Fin.addCases_left, Fin.addCases_right]
            exact matrix_mem_lem_250 _
        · simp only [ArtinGaloisNs1126, of_apply, Fin.addCases_right]
          exact h_step_hyp_568.deriv_sum_eq_of_coeff_lem _ (𝓜.mul_mem (absDef_164 _ ((hH _).1 (matrix_linear_eq_lem_10524 M _))) h_step_hyp_23456) _)
      (𝓜.pow_mem h_step_hyp_23456 _) (fun γ hγ => by
        obtain ⟨ε, hε, hl⟩ := h_step_hyp_28838 γ (hΓ ▸ hγ)
        refine ⟨ε, hε, fun v core_arithmetic_eq_lem_15176 => ⟨hl v (hU.mem v core_arithmetic_eq_lem_15176) (h_ne_zero_hyp_2022 v core_arithmetic_eq_lem_15176), ?_⟩⟩
        have h5 := hw γ (hΓ ▸ hγ) v (hU.mem v core_arithmetic_eq_lem_15176)
        have core_arithmetic_eq_lem_23628 := U.schemes_curves_eq_lem_3268 γ hγ v core_arithmetic_eq_lem_15176
        have h7 := h_ne_zero_hyp_2022 v core_arithmetic_eq_lem_15176
        simp only [matrix_linear_eq_lem_7618]
        rw [inv_pow, inv_pow, h5]
        field_simp)
    have h_step_hyp_7150 : ∀ v, Ok (𝒰, f, θ, y, k) v → v ∈ U.Ω ∧ δ v ≠ 0 := fun v h =>
      ⟨(hO _).2 h.2.1, prop_fld_1244 v ((hO _).2 h.2.1) h.2.2.1 (pow_ne_zero _ (inv_ne_zero (coeff_ne_zero_of_val_lem v ((hO _).2 h.2.1) _ hθ)))
        (by simpa only [hxr] using h.2.2.2)⟩
    obtain ⟨h1, h2⟩ := h_step_hyp_7150 v1 ⟨⟨h_eq_hyp_6070, hc₀, hθ⟩, hv1⟩
    obtain ⟨C, hCf, h_step_hyp_21702, h_log_le_hyp_870, h_step_hyp_55322, h_step_hyp_44032⟩ := hC v1 h1 h2
    obtain ⟨n', U', C', ι, e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308, core_arithmetic_eq_lem_18972, h_eq_hyp_5750, witt_subspace_eq_lem_2668⟩ := complex_analytic_eq_lem_332 _ _ U v1 C δ (h_step_hyp_568.matrix_linear_eq_lem_6810 δ hδ) h_log_le_hyp_870
      (hCf ▸ (h_step_hyp_568.alg δ hδ h_step_hyp_21936).mono C.sub) fun γ hγ v core_arithmetic_eq_lem_15176 => ⟨h_step_hyp_21936 γ hγ v (C.sub core_arithmetic_eq_lem_15176), (h_step_hyp_44032 γ hγ).1 v core_arithmetic_eq_lem_15176⟩
    have hsub : U'.Ω ⊆ U.Ω := e2 ▸ C.sub
    have hnorm : ∀ v, ‖U.x v‖ ≤ ‖U'.x v‖ := fun v =>
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => h_eq_hyp_5750 v j ▸ norm_le_pi_norm _ _
    have hcon : IsPreconnected U'.Ω := by rw [e2, h_log_le_hyp_870]; exact (h_eq_hyp_1204 δ hδ).2
    have core_arithmetic_eq_lem_7230 : C'.W = U'.Ω := matrix_linear_eq_lem_9940.trans e2.symm
    obtain ⟨P', hP'⟩ := complex_analytic_exists_of_deriv_inj_lem _ _ U' C'.f hcon ⟨v1, C'.sub C'.mem, C'.artin_galois_eq_lem_7100 v1 C'.mem⟩ (core_arithmetic_eq_lem_7230 ▸ C'.abs_eq_lem_1334)
    refine ⟨⟨n', U', v1, C', P', fun j => ι (some (up j)), ⟨e1 ▸ hU.prop_fld_1120, fun v core_arithmetic_eq_lem_15176 => hU.mem v (hsub core_arithmetic_eq_lem_15176), ?_,
      fun v core_arithmetic_eq_lem_15176 v' hv' h => e1 ▸ hU.sep v (hsub core_arithmetic_eq_lem_15176) v' (hsub hv') (funext fun j => by rw [← h_eq_hyp_5750, ← h_eq_hyp_5750, h]), hcon⟩,
      ⟨⟨core_arithmetic_eq_lem_7230, matrix_linear_eq_lem_662.trans h_step_hyp_21702⟩, fun γ hγ => ?_, fun i j β hβ => ?_, fun a i j => (witt_subspace_eq_lem_2668 a i j).imp fun _ h v _ => h v⟩, hP',
      e1.trans hΓ, fun v core_arithmetic_eq_lem_15176 => ⟨coeff_ne_zero_of_val_lem v (hsub core_arithmetic_eq_lem_15176) _ hc₀, fun j => (h_eq_hyp_5750 v _).trans (hxr v j)⟩,
      fun p => ⟨f p, by rw [core_arithmetic_eq_lem_18972, hCf]; rfl⟩⟩, fun v h => ?_⟩
    · obtain ⟨K, hK⟩ := hU.submodule_mem_lem_284
      refine ⟨|K|, fun v core_arithmetic_eq_lem_15176 i j => (hK v (hsub core_arithmetic_eq_lem_15176) i j).trans ?_⟩
      have := norm_nonneg (U.x v)
      exact mul_le_mul (le_abs_self _) (Real.log_le_log (by positivity) (by linarith [hnorm v]))
        (Real.log_nonneg (by linarith)) (abs_nonneg _)
    · rw [matrix_linear_eq_lem_8308]
      exact (h_step_hyp_44032 γ (e1 ▸ hγ)).2.imp fun ε h => ⟨h.1, fun v core_arithmetic_eq_lem_15176 => h.2 v (hsub core_arithmetic_eq_lem_15176)⟩
    · rw [matrix_linear_eq_lem_8308]
      exact (h_eq_hyp_1204 _ (h_step_hyp_55322 i j)).1 β ⟨hβ.1, fun u hu => hsub (hβ.2.1 hu),
        hβ.2.2.imp fun K hK u hu => (hnorm _).trans (hK u hu)⟩
    · show v ∈ U'.Ω
      rw [e2, h_log_le_hyp_870]
      exact h_step_hyp_7150 v h
  choose X hX using key
  refine ⟨Set.range X, Set.finite_range X, fun v core_arithmetic_eq_lem_15176 h0 => ?_⟩
  obtain ⟨𝒰, h_eq_hyp_6070, h𝒰⟩ := complex_analytic_iff_lem_4 ((coreArithmeticDef_2492 g r _ c' h_step_hyp_59978 hG').off _ core_arithmetic_eq_lem_15176)
  obtain ⟨f, hf⟩ := (matrix_linear_le_lem_562 g r M c 𝒯 hG).1 c₀ v core_arithmetic_eq_lem_15176 h0
  choose k hk using ((coreArithmeticDef_2492 g r M c 𝒯 hG).off _ core_arithmetic_eq_lem_15176).2
  have h2 : sym (mvpolyPolySuppDef_10 (tau_2 (sym v))) = tau_2 (sym v) := matrix_eq_lem_2478 core_arithmetic_eq_lem_15176.2.1
  obtain ⟨y, hy⟩ := (h_step_hyp_3256 g M hM h_ne_hyp_404).1 (mvpolyPolySuppDef_10 (tau_2 (sym v))) (by show sym _ ∈ absDef_314 g; rw [h2]; exact core_arithmetic_eq_lem_15176.2)
  rw [h2] at hy
  have h_step_hyp_7150 : Ok (𝒰, f, k none, y, fun i => k (some ⟨(i, i), le_rfl⟩)) v :=
    ⟨⟨h_eq_hyp_6070, (h𝒰 _).2 (by rwa [mvpoly_poly_ideal_exists_lem_42]), (h𝒰 _).2 (by rw [mvpoly_poly_ideal_exists_lem_42]; exact hk none)⟩,
      ⟨core_arithmetic_eq_lem_15176, Finset.prod_ne_zero_iff.2 fun j hj => (h𝒰 j).1 hj⟩,
      (matrix_linear_mem_lem_2754 g r M _ c' h_step_hyp_59978 hG' hM h_ne_hyp_404 (by rw [sq]) _ y _).2.1 v core_arithmetic_eq_lem_15176 (matrix_linear_eq_lem_7618 M _ _ ▸ hk none) (fun i => hk _) hy, hf⟩
  exact ⟨_, ⟨⟨_, v, h_step_hyp_7150⟩, rfl⟩, hX _ v h_step_hyp_7150⟩

end OptimalSubvarieties.MatrixLinearNs1428
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

theorem complex_analytic_prop_lem_80 {inf_place_fld_8 : ℕ} :
    WittSubspaceWeightNs10 → MatrixLinearNs1506 → IsComplexAnalyticEqPred148 → IsComplexAnalyticEqPred184 → IsDerivEqZeroPred2 → MatrixLinearNs2746 → MatrixLinearNs2372.MatrixLinearNs1428.WittSubspaceNs1172 → NormStruct38 → SumStruct94 → IsMatrixLinearIffPred28 → IsMvpolyPolyAnalyticEventuallyPred → IsMatrixExistsPred76 inf_place_fld_8 → IsPolynomialRingsEqPred1350 → IsMatrixExistsPred24 inf_place_fld_8 := by
  intro n1 polynomial_rings_le_lem_1756 val_fld_2420 val_fld_6470 val_fld_2770 val_fld_6070 mvpoly_poly_eq_lem_1986 val_fld_4210 val_fld_5112 h_step_hyp_21946 germ atlas fin g
  classical
  have h_step_hyp_24042 := fun M h1 h2 => atlas g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r T c₀ ⟨artin_galois_prop_lem_1672, hs⟩ ⟨t1, core_arithmetic_eq_lem_1284, coeff_ne_zero_of_val_lem⟩ h0 => ?_
  obtain ⟨L, -, -, 𝒞, -, hcov⟩ := h_step_hyp_24042 M hM hd r c₀
  have hz : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hsym : ∀ t ∈ ball (0 : ℂ) 1, sym (mvpolyPolySuppDef_10 (T t)) = T t := fun t ht => matrix_eq_lem_2478 (hs t ht).1
  set α : ℂ → complexAnalyticDef_90 (g + r) := fun t => mvpolyPolySuppDef_10 (T t) with hα
  have h_step_hyp_16344 : ∀ t ∈ ball (0 : ℂ) 1, sym (α t) ∈ absDef_574 g r := fun t ht => by rw [hsym t ht]; exact hs t ht
  have han : AnalyticOnNhd ℂ α (ball 0 1) := fun t ht =>
    analyticAt_pi_iff.2 fun p => (artin_galois_prop_lem_1672 p.1).analyticOnNhd isOpen_ball t ht
  obtain ⟨Y, -, hY⟩ := hcov (α 0) (h_step_hyp_16344 0 hz) (by rw [hsym 0 hz]; exact h0 0 hz)
  let C : ComplexAnalyticNs122 Y.U (α 0) := { Y.C with mem := Y.full.all.1 ▸ hY }
  have hF : Full Y.U C := ⟨Y.full.all, Y.full.sign, Y.full.core_arithmetic_prop_of_prime_lem_8, Y.full.mvpolyPolySuppDef_10⟩
  obtain ⟨s, t, ρ, a, hP, hind⟩ := polynomial_rings_le_lem_1756 _ _ Y.U α C (han 0 hz) fun h => by
    have := han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const (convex_ball _ _).isPreconnected hz h core_arithmetic_eq_lem_1284
    exact coeff_ne_zero_of_val_lem (by rw [← hsym _ core_arithmetic_eq_lem_1284, ← hsym _ hz]; exact congrArg sym this)
  obtain ⟨R⟩ := val_fld_2420 _ _ s t Y.U _ C α ρ a hP
  obtain ⟨X⟩ := val_fld_6470 _ _ s t Y.U _ C α ρ a hP R
  obtain ⟨hcan, diff_det_eq_of_matrix_lem_6, matrix_linear_le_lem_796, h_step_hyp_18406, h_step_hyp_23160⟩ := val_fld_6070 _ _ s t Y.U _ C α ρ a X
  have core_arithmetic_eq_lem_23628 := val_fld_2770 _ _ s t Y.U _ C α ρ a hP X
  obtain ⟨core_arithmetic_eq_lem_20322, hu2, hsum, h_lin_indep_hyp_32, hmem⟩ := mvpoly_poly_eq_lem_1986 _ _ X.c a X.Δ X.D X.abs_ne_zero_of_mvpoly_poly_lem_22 hcan diff_det_eq_of_matrix_lem_6 matrix_linear_le_lem_796 h_step_hyp_18406
  have hw0 : a core_arithmetic_eq_lem_20322 ∈ X.D := X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu2
  have hD : ∀ᶠ w in 𝓝 (a core_arithmetic_eq_lem_20322), w ∈ X.D := X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956.mem_nhds hw0
  have hΔ : ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, u ∈ X.Δ := X.abs_ne_zero_of_mvpoly_poly_lem_22.isOpen.mem_nhds hu2
  have hG : C.G = C.IsPrimeAbsMemPred := funext fun v => by simp [ComplexAnalyticNs122.G, hF.all.2]
  have hc : (fun w => 1 * X.artinGaloisDef_1108 w * (C.IsPrimeAbsMemPred (X.s w))⁻¹) = X.c := funext fun w => by
    rw [Matrix.one_mul, ← hG]; rfl
  have hg0 : IsAnalyticMatrixMatrixEqPred ℂ X.artinGaloisDef_1108 {a core_arithmetic_eq_lem_20322} := fun i j w hw => by
    rw [Set.mem_singleton_iff.1 hw]; exact X.convexMeasureDef_704 i j _ hw0
  have core_arithmetic_eq_lem_15176 : ∀ i : t, ev (sym (α core_arithmetic_eq_lem_20322)) (artinGaloisDef_26 X.c (.inr i) (a core_arithmetic_eq_lem_20322)) = 0 := fun i => by
    have hz := (core_arithmetic_eq_lem_23628 _ hw0).2.2 (Pi.single (.inr i) 1) (fun k => by simp)
    rw [h_step_hyp_23160 _ hw0 _ hz.2, ← (X.val core_arithmetic_eq_lem_20322 hu2).1]
    exact val_fld_4210 _ _ X.artinGaloisDef_1108 X.σ _ _ hg0 (X.analytic_fld_4 _ hw0) (hD.mono fun w hw => (core_arithmetic_eq_lem_23628 w hw).2.1) (X.matrix_linear_eventually_lem_18 _ hw0).2.1 hz.1
  obtain ⟨E, hE, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := val_fld_5112 _ s t (sym (α core_arithmetic_eq_lem_20322)) (fun i => artinGaloisDef_26 X.c i (a core_arithmetic_eq_lem_20322))
    (fun i => deriv (fun t => a t i) core_arithmetic_eq_lem_20322) core_arithmetic_eq_lem_15176 hsum (X.polynomial_rings_eq_lem_5700 core_arithmetic_eq_lem_20322 hu2)
  have hdn : LinearRecurrenceNs12 X.c (a core_arithmetic_eq_lem_20322) := by
    rintro ψ hψ ⟨D', hD', P, hP0, hP1⟩ det_exists_lem_30
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff_ball.1 (hψ.eventually_analyticAt.and hD')
    have core_arithmetic_prop_lem_2528 := (X.abs_ne_zero_of_mvpoly_poly_lem_22.matrix_linear_eq_lem_6810 core_arithmetic_eq_lem_20322 hu2).continuousAt.tendsto
    have h1 : ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, DifferentiableAt ℂ (fun u => ψ (a u)) u ∧ fderiv ℂ (fun u => ψ (a u)) u = 0 := by
      filter_upwards [hΔ, core_arithmetic_prop_lem_2528.eventually det_exists_lem_30, core_arithmetic_prop_lem_2528.eventually hψ.eventually_analyticAt] with u hu hk h_integrable_hyp_66
      have hau := (X.abs_ne_zero_of_mvpoly_poly_lem_22.matrix_linear_eq_lem_6810 u hu).differentiableAt
      refine ⟨h_integrable_hyp_66.differentiableAt.comp u hau, ?_⟩
      rw [fderiv_fun_comp u h_integrable_hyp_66.differentiableAt hau]
      ext1
      refine hk (fderiv ℂ a u 1) ?_
      rw [← deriv_eq_of_diff_matrix_lem_4 (fun i j => (hcan i j _ (X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu)).differentiableAt) hau,
        complex_analytic_eq_of_matrix_lem_34 (Filter.mem_of_superset (X.abs_ne_zero_of_mvpoly_poly_lem_22.isOpen.mem_nhds hu) matrix_linear_le_lem_796), matrix_eq_zero_lem_218]
    obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
    have h3 : ∀ᶠ u in 𝓝 core_arithmetic_eq_lem_20322, ψ (a u) - ψ (a core_arithmetic_eq_lem_20322) = 0 := Filter.mem_of_superset (ball_mem_nhds _ hη) fun u hu =>
      sub_eq_zero.2 (isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℂ) (convex_ball _ _).isPreconnected
        (fun y hy => (h2 y hy).1.differentiableWithinAt) (fun y hy => (h2 y hy).2) hu (mem_ball_self hη))
    have h4 := (n1 _).1 (ball (a core_arithmetic_eq_lem_20322) ε) (fun w => ψ w - ψ (a core_arithmetic_eq_lem_20322)) a core_arithmetic_eq_lem_20322 isOpen_ball (convex_ball _ _).isPreconnected
      (fun w hw => (hb w hw).1.sub analyticAt_const)
      ⟨P.comp (Polynomial.X + Polynomial.C (MvPolynomial.C (ψ (a core_arithmetic_eq_lem_20322)))),
        Polynomial.comp_X_add_C_ne_zero_iff.2 hP0, fun w hw => by
          simpa [zmodDef_250, Polynomial.map_comp, Polynomial.eval_comp] using hP1 w (hb w hw).2⟩
      (X.abs_ne_zero_of_mvpoly_poly_lem_22.ind core_arithmetic_eq_lem_20322 hu2) ((core_arithmetic_prop_lem_2528.eventually (ball_mem_nhds _ hε)).and h3)
    exact Filter.mem_of_superset (ball_mem_nhds _ hε) fun w hw => sub_eq_zero.1 (h4 w hw)
  have IsTensorLiouvillePropPred10 := fin g r _ _ Y.U _ C X.Q X.D (a core_arithmetic_eq_lem_20322) X.s X.artinGaloisDef_1108 1 Y.mu hF
    ⟨⟨X.abs_ne_zero_of_mvpoly_poly_lem_22.val_fld_3956, X.abs_ne_zero_of_mvpoly_poly_lem_22.conv, hw0⟩, ⟨X.card_ne_zero_of_mvpoly_poly_lem, X.convexMeasureDef_704⟩, fun w hw => ⟨⟨(X.mvpoly_poly_exists_lem_76 w hw).1, C.sub (X.matrix_linear_eventually_lem_18 w hw).1, fun j => by
      have := (X.mvpoly_poly_exists_lem_76 w hw).2 j
      rw [← (core_arithmetic_eq_lem_23628 w hw).1] at this
      exact this⟩, (X.matrix_linear_eventually_lem_18 w hw).2.1⟩, by rw [Matrix.one_mul, X.val_prod_le_lem core_arithmetic_eq_lem_20322 hu2, ← hG]; exact (X.val core_arithmetic_eq_lem_20322 hu2).2.2⟩
  simp only [hc] at IsTensorLiouvillePropPred10
  obtain ⟨S, Γ, 𝔩, 𝔫, -, hn, h_step_hyp_7254, h_finrank_le_hyp_74⟩ := IsTensorLiouvillePropPred10 hdn h_lin_indep_hyp_32 hmem
  rw [X.val_prod_le_lem core_arithmetic_eq_lem_20322 hu2] at h_finrank_le_hyp_74
  have hB : ∀ u ∈ X.Δ, sym (α u) ∈ (fun p : WittSubspaceNs134 (g + r) (s ⊕ t) (PolynomialRingsNs1822 (g + r) × PolynomialRingsNs1822 (g + r)) => sym p.2.1) '' S :=
    fun u hu => ⟨_, h_step_hyp_7254 _ (X.abs_ne_zero_of_mvpoly_poly_lem_22.maps hu), congrArg sym (X.val_prod_le_lem u hu)⟩
  obtain ⟨h_step_hyp_32212, hsub, -⟩ := hn.matrix_linear_prop_lem_2132 _ (hB core_arithmetic_eq_lem_20322 hu2)
  have g1 := (germ g r 𝔩 (sym (α core_arithmetic_eq_lem_20322))).2 α (ball 0 ρ) (convex_ball _ _).isPreconnected hP.analytic_fld_2
    (fun u hu => Y.mu.mem _ (C.sub (hP.mem hu))) core_arithmetic_eq_lem_20322 (X.sub hu2) (hΔ.mono fun u hu => hsub (hB u hu))
  have g2 := (germ g r 𝔩 (sym (α core_arithmetic_eq_lem_20322))).2 α (ball 0 1) (convex_ball _ _).isPreconnected han h_step_hyp_16344 0 hz
    (Filter.mem_of_superset (ball_mem_nhds _ hP.pos) g1)
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := (h_step_hyp_21946 g r 𝔩 _ h_step_hyp_32212).2.1 _ (g2 0 hz)
  rw [hsym 0 hz] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320
  refine ⟨𝔩, linear_recurrence_eq_lem_486, fun u hu => by rw [linear_recurrence_eq_lem_500, ← hsym u hu]; exact g2 u hu, fun a' b ha hb => ?_⟩
  choose f hf using Y.cf
  have h_inj_hyp_40 : IsMvpolyPolyEventuallyPred6 0 fun u (i : s) => Sum.elim (α u) (fun p => F.linear_recurrence_le_lem (co M) c₀ (T u) (f p)) i.1 := fun P hP' => by
    refine hind P ?_
    filter_upwards [hP', ball_mem_nhds _ hP.pos, ball_mem_nhds (0 : ℂ) one_pos] with u h1 h2 h3
    have : (fun p => Y.U.x (α u) (C.f p)) = fun p => F.linear_recurrence_le_lem (co M) c₀ (T u) (f p) := funext fun p => by
      rw [show C.f p = Y.ι (f p) from hf p, (Y.rat _ (C.sub (hP.mem h2))).2, hsym u h3]
    rw [this]
    exact h1
  have h1 := card_le_lem_864 s _ h_inj_hyp_40 (s.filter fun i => i.isLeft) (Finset.filter_subset _ _) a' _ ha (by
    rintro (p | p) hp
    · exact ⟨p.1, fun u _ => rfl⟩
    · simp at hp)
  have h2 := card_le_lem_864 s _ h_inj_hyp_40 (s.filter fun i => ¬ i.isLeft) (Finset.filter_subset _ _) b _ hb (by
    rintro (p | p) hp
    · simp at hp
    · exact ⟨f p, fun u _ => rfl⟩)
  have h4 := Finset.card_filter_add_card_filter_not (s := s) fun i => i.isLeft
  have h5 := h_finrank_le_hyp_74 E matrix_linear_eq_of_mvpoly_poly_lem_12
  rw [Fintype.card_coe] at hE
  omega

end OptimalSubvarieties.MatrixLinearNs1428
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

theorem complex_analytic_prop_lem_36 {inf_place_fld_8 : ℕ} :
    IsMatrixExistsPred246 inf_place_fld_8 → IsMatrixLinearIffPred6 → ConvexMeasureNs1604 → CoreArithmeticNs2082 → IsComplexAnalyticEqPred162 → MvpolyPolyIdealStruct112 → IsDerivInjExistsPred8 → IsPolyDiffExistsPred → IsMvpolyPolyIdealExistsPred170 → IsMvpolyPolyExistsPred42 → IsComplexAnalyticLePred2 → IsPolynomialRingsExistsPred334 inf_place_fld_8 := by
  intro good h_step_hyp_42168 coreArithmeticDef_2492 cl complex_analytic_mem_lem_50 linear_recurrence_iff_lem_14 matrix_linear_le_lem_562 root abs_le_lem_1374 h_step_hyp_61652 least g
  have h_step_hyp_24042 := fun M h1 h2 => good g M ⟨h1, h2⟩
  refine fun M ⟨hM, hd⟩ r W hW => ?_
  obtain ⟨c, 𝒯, hG⟩ := h_step_hyp_24042 M hM hd
  have hB := coreArithmeticDef_2492 g r M c 𝒯 hG
  have hWs : ∀ T ∈ W, T ∈ absDef_574 g r := fun T h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨T1, val_fld_5822⟩ := hW.2.1
  obtain ⟨𝒰, h_eq_hyp_6070, h𝒰⟩ := complex_analytic_iff_lem_4 (hB.off T1 (hWs _ val_fld_5822))
  obtain ⟨c₀, hc₀⟩ := h_eq_hyp_6070.2 none
  obtain ⟨U, ⟨hΓ, h_step_hyp_61992, hx⟩, hU, -⟩ := (matrix_linear_le_lem_562 g r M c 𝒯 hG).2 𝒰 h_eq_hyp_6070 _ hc₀
  obtain ⟨hhom, hprime⟩ := linear_recurrence_iff_lem_14 _ _ (absDef_574 g r) (co M) 𝒰 _ hc₀
  obtain ⟨𝔭, -, h_step_hyp_14842⟩ := (h_step_hyp_42168 g r).2.1
  obtain ⟨P, hP, IsConvexMeasureExistsPred82, hiff⟩ := hprime (fun x hx0 hrel => by
    have := (cl g r M c 𝒯 hG 𝔭 T1 (h_step_hyp_14842 T1 (hWs _ val_fld_5822)).1).2.2.2 x (complex_analytic_prop_of_prod_lem h_eq_hyp_6070 hx0)
    rw [(h_step_hyp_14842 T1 (hWs _ val_fld_5822)).2.1] at this
    exact this hrel) W hW ⟨T1, val_fld_5822, hWs _ val_fld_5822, Finset.prod_ne_zero_iff.2 fun k hk => (h𝒰 k).1 hk⟩
  have h_mem_hyp_3800 : ∀ T ∈ absProdDef (absDef_574 g r) (co M) 𝒰, mvpolyPolySuppDef_10 T ∈ U.Ω ∧ U.x (mvpolyPolySuppDef_10 T) = cardProdDef (co M) (none, c₀) 𝒰 T := fun T h => by
    rw [h_step_hyp_61992, hx, Set.mem_preimage]
    simp only [matrix_eq_lem_2478 h.1.1]
    exact ⟨h, trivial⟩
  obtain ⟨n, i, Q, S, Γ, hle, hcov, hconn, hS, h_step_hyp_22042⟩ := abs_le_lem_1374 _ _ U P hP fun z hz => by
    obtain ⟨T, hT, rfl⟩ := IsConvexMeasureExistsPred82 hz
    exact ⟨_, (h_mem_hyp_3800 T hT).1, (h_mem_hyp_3800 T hT).2⟩
  have h_subset_hyp_100 : ∀ p ∈ S, p.2.1 ∈ U.Ω := fun p hp => (hS p hp).1.2.1
  have hO : ∀ p ∈ S, sym p.2.1 ∈ absProdDef (absDef_574 g r) (co M) 𝒰 := fun p hp => by
    have := h_subset_hyp_100 p hp
    rwa [h_step_hyp_61992] at this
  have hxp : ∀ v, U.x v = cardProdDef (co M) (none, c₀) 𝒰 (sym v) := fun v => by rw [hx]
  obtain ⟨𝔩, 𝔫, hn⟩ := h_step_hyp_61652 g r _ _ Q.h S Γ ⟨hcov, hconn, fun γ hγ => (hU.prop_fld_1120 γ (hle hγ)).1,
    fun p hp => hU.mem _ (h_subset_hyp_100 p hp), fun β hβ => hU.lift (root _ _ _ _ U Q S β (fun p hp => (hS p hp).1) hβ).1⟩
  obtain ⟨Φ, hΦ, h_step_hyp_7622⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_step_hyp_7622
  have h_mem_hyp_3230 : ∀ p ∈ S, sym p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp)).1 (hxp _ ▸ (hS p hp).2.1)
  refine ⟨(fun p => sym p.2.1) '' S, Φ, 𝔩, ?_, hΦ, ?_, fun T hT h0 => ?_,
    fun T hT => ⟨(hn.matrix_linear_prop_lem_2132 T hT).1, (hn.matrix_linear_prop_lem_2132 T hT).2.1, least g r _ Γ 𝔩 𝔫 hn T hT⟩, fun A hA => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_mem_hyp_3230 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_mem_hyp_3230 p hp, (h_step_hyp_7622 _ (hO p hp).1).2 ⟨hO p hp, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (h_step_hyp_7622 _ (hWs T hT)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_step_hyp_22042 _ ((hiff _ h3).2 hT) h4
    obtain ⟨γ, hγ, hh⟩ := hU.sep _ (h_subset_hyp_100 p hp) _ (h_mem_hyp_3800 T h3).1 (hpx.trans (h_mem_hyp_3800 T h3).2.symm)
    refine ⟨γ, hΓ ▸ hγ, _, ⟨p, hp, rfl⟩, ?_⟩
    rw [← ((complex_analytic_mem_lem_50 _ _).2 γ (U.schemes_curves_eq_lem_3268 γ hγ _ (h_subset_hyp_100 p hp))).2.1, ← hh, matrix_eq_lem_2478 (hWs T hT).1]
  · obtain ⟨k, t, γ, h1, h2⟩ := hn.span A hA
    exact ⟨k, t, γ, fun j => ⟨hΓ ▸ hle (h1 j), (hn.schemes_curves_eq_lem_248 _ (h1 j)).2.1⟩, h2⟩

end OptimalSubvarieties.MatrixLinearNs1428
end
end

section
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open ArtinGaloisNs298 (PolynomialRingsNs256 IsPolynomialRingsEqPred918)

theorem complex_analytic_eq_lem_718 {inf_place_fld_8 : ℕ} (r : ConvexMeasureNs1754) (e : Ext) (go : IsMatrixExistsPred246 inf_place_fld_8) : IsMatrixExistsPred24 inf_place_fld_8 ∧ IsPolynomialRingsExistsPred334 inf_place_fld_8 :=
  have val_fld_3392 : DiffOnDiffAnalyticStruct := r.val_fld_3392
  have val_fld_1514 : MvpolyPolyIdealStruct112 := r.val_fld_1514
  have val_fld_5182 : IsZmodEqPred := r.val_fld_5182 e.val_fld_5744 e.val_fld_1560
  have val_fld_526 : AnalyticConvexAbsStruct := r.val_fld_526
  have val_fld_5000 : IsDerivInjExistsPred8 := r.val_fld_5000 e.hL2 e.val_fld_346 e.val_fld_1226 e.val_fld_5166 e.val_fld_3830 e.val_fld_5778 e.val_fld_5832 e.val_fld_4704 val_fld_526 val_fld_1514 val_fld_5182
  have val_fld_1490 : IsPolyDiffExistsPred := r.val_fld_1490
  have val_fld_2556 : IsMvpolyPolyAnalyticExistsPred6 := r.val_fld_2556 e.val_fld_5778 e.val_fld_3024
  have val_fld_242 : MvpolyPolyAnalyticStruct4 := r.val_fld_242 e.val_fld_6304
  have val_fld_3696 : IsMvpolyPolyMemPred2 := r.val_fld_3696 e.val_fld_5778 e.val_fld_6304 val_fld_2556 val_fld_242
  have val_fld_5200 : IsAnalyticDerivInjMemPred := r.val_fld_5200 e.val_fld_1898 e.val_fld_5486 e.val_fld_6320 e.val_fld_5094 e.val_fld_1424 e.val_fld_2760 e.val_fld_6084 val_fld_1490 val_fld_3696
  have val_fld_4080 : IsAnalyticAbsExistsPred4 := r.val_fld_4080
  have val_fld_5014 : IsDerivInjExistsPred6 := r.val_fld_5014 e.val_fld_1272 e.val_fld_6320 e.val_fld_2760
  have val_fld_6392 : IsDiffOnDiffMatrixLePred := abs_eq_zero_lem_254 e.val_fld_5832 e.val_fld_4070 val_fld_3392 val_fld_1514 val_fld_5182 val_fld_5000 val_fld_5200 val_fld_4080 val_fld_5014
  have val_fld_3468 : IsComplexAnalyticMemPred4 := r.val_fld_3468 e.val_fld_4958 e.polynomial_rings_le_lem_644
  have val_fld_3270 : IsMvpolyPolyAnalyticEventuallyPred := r.val_fld_3270 e.val_fld_5744 e.val_fld_5548 e.val_fld_5166 val_fld_3468
  have val_fld_384 : IsNormExistsPred36 := r.val_fld_384 e.val_fld_4382 e.hJ2 e.val_fld_5778
  have val_fld_1672 : IsAnalyticNormAbsExistsPred2 := r.val_fld_1672 e.hJ1 e.hJ2 e.val_fld_5744 e.val_fld_1542
  have val_fld_2634 : IsDiscrFinrankLogExistsPred22 := r.val_fld_2634 e.val_fld_1226 val_fld_1672
  have val_fld_136 : IsDerivInjAbsExistsPred := r.val_fld_136 e.val_fld_1560 val_fld_526 val_fld_5182 val_fld_384 val_fld_2634 val_fld_5200
  have val_fld_5040 : IsDetExistsPred4 := r.val_fld_5040 e.val_fld_3134 e.val_fld_2852 e.val_fld_170 e.val_fld_4216
  have val_fld_3796 : IsDetExistsPred28 := r.val_fld_3796 e.hL2 e.val_fld_346 e.val_fld_1226 e.val_fld_5778 e.val_fld_6440 e.val_fld_1560 e.val_fld_5832 val_fld_5182 val_fld_5040
  have h_step_hyp_6830 : IsDetDerivInjExistsPred := complex_analytic_eq_lem_186 e.val_fld_5778 e.val_fld_6440 e.val_fld_4070
  have val_fld_6186 : IsAnalyticAbsExistsPred6 := r.val_fld_6186 e.val_fld_4070 val_fld_4080
  have h_eq_hyp_6726 := complex_analytic_prop_lem_66 go e.val_fld_1560 e.val_fld_5832 e.val_fld_196 val_fld_5182 val_fld_5000 val_fld_136 val_fld_5040 val_fld_3796 h_step_hyp_6830 val_fld_6186 val_fld_5014
  have val_fld_1018 : IsMvpolyPolyEqPred36 := r.val_fld_1018
  have val_fld_5230 : ArtinGaloisNs3144 := r.val_fld_5230 e.val_fld_4958 e.hJ1 e.val_fld_5744 e.val_fld_6672
  have hHT : ComplexAnalyticNs108 := r.hHT e.val_fld_5744
  have val_fld_5736 : IsMvpolyPolySubmoduleMemPred := r.val_fld_5736 val_fld_5230 hHT e.val_fld_1100
  have val_fld_6212 : IsSubmoduleIffPred6 := r.val_fld_6212 e.val_fld_318 val_fld_5230 hHT e.val_fld_2034 val_fld_5736
  have val_fld_5850 : IsMvpolyPolyMemPred12 := r.val_fld_5850 e.hJ1 e.val_fld_5744 e.val_fld_3732 e.val_fld_2980 e.val_fld_2940
  have val_fld_5946 : IsComplexAnalyticLePred8 := r.val_fld_5946
  have val_fld_558 : IsMvpolyPolyExistsPred188 := r.val_fld_558 e.hL2 e.val_fld_346 e.val_fld_1226 e.val_fld_5778 val_fld_1672 val_fld_3468 val_fld_5946
  have val_fld_976 : IsPolynomialRingsEqPred18 := r.val_fld_976 val_fld_5230 hHT
  have val_fld_5042 : IsMvpolyPolyDerivEventuallyPred2 := r.val_fld_5042 e.val_fld_5548
  have val_fld_6544 : CoreArithmeticNs3092 := r.val_fld_6544 e.val_fld_4958 e.polynomial_rings_le_lem_644 e.val_fld_5744 e.val_fld_750 e.val_fld_1100 val_fld_5042
  have val_fld_4998 : IsMvpolyPolyEqPred84 := r.val_fld_4998 hHT val_fld_976 val_fld_6544
  have val_fld_3994 : SubmoduleMatrixStruct := r.val_fld_3994
  have val_fld_3286 : IsSubmoduleExistsPred42 := r.val_fld_3286
  have val_fld_1866 : IsMatrixLinearExistsPred242 := r.val_fld_1866 e.hJ1 val_fld_1672
  have val_fld_250 : IsMvpolyPolyEventuallyPred14 := r.val_fld_250 e.val_fld_6038 e.val_fld_5548 e.hK2 val_fld_2556
  have val_fld_1256 : PolynomialRingsNs1400 := r.val_fld_1256 e.val_fld_4958
  have val_fld_344 : IsMatrixLinearExistsPred408 := r.val_fld_344 val_fld_5230 hHT val_fld_6544
  have val_fld_4974 : IsMatrixLinearExistsPred496 := r.val_fld_4974 e.val_fld_4958 e.hJ1 e.val_fld_5744 e.val_fld_6672 val_fld_250 val_fld_1256 val_fld_5042 val_fld_344
  have val_fld_5022 : TorsionPoints := r.val_fld_5022
  have hD0 : CoreArithmeticNs646 := r.hD0 val_fld_5022 val_fld_4998 val_fld_3286 val_fld_1866 val_fld_4974
  have val_fld_1042 : IsSubmoduleAbsExistsPred48 := r.val_fld_1042 val_fld_5042 val_fld_6212
  have val_fld_3716 : CoreArithmeticNs1616 := r.val_fld_3716 val_fld_4998 val_fld_3994 val_fld_3286 val_fld_1866 val_fld_4974 hD0 val_fld_1042
  have val_fld_2698 : IsDiffOnDiffAbsExistsPred2 := r.val_fld_2698 e.val_fld_1542
  have val_fld_456 : IsMatrixLinearExistsPred298 := r.val_fld_456 e.hJ1 val_fld_6212 val_fld_344
  have val_fld_5446 : IsDiffOnDiffEqPred4 := r.val_fld_5446 e.val_fld_4958 e.hJ1 e.val_fld_5744 val_fld_1672 val_fld_250 val_fld_2698 val_fld_5042 val_fld_6212 val_fld_456
  have val_fld_2744 : CoreArithmeticNs3740 := r.val_fld_2744 val_fld_4998 val_fld_6212 val_fld_3994 val_fld_1866 val_fld_5446
  have val_fld_2008 : IsSubmoduleSumMemPred := r.val_fld_2008 val_fld_5022
  have val_fld_5514 : IsArtinGaloisExistsPred578 := r.val_fld_5514 val_fld_5022 val_fld_2008
  have val_fld_844 : IsSubmoduleAbsProdEventuallyPred := r.val_fld_844 e.val_fld_388 e.val_fld_346 val_fld_5022 val_fld_5514
  have h_step_hyp_28030 : IsMvpolyPolyExistsPred42 := matrix_linear_eq_lem_4658 e.hL2 e.val_fld_5648 e.val_fld_388 e.val_fld_346 e.val_fld_1226 e.val_fld_5166 e.val_fld_1450 e.val_fld_4914 e.val_fld_5778 e.val_fld_5798 e.val_fld_2940 val_fld_6212 val_fld_5850 val_fld_558 val_fld_3716 val_fld_2744 val_fld_844
  have val_fld_1964 : ArtinGaloisStruct484 := r.val_fld_1964 e.hL2 e.val_fld_5750 e.val_fld_5648 e.val_fld_14 e.val_fld_346 e.val_fld_1226
  have val_fld_5702 : IsMvpolyPolyExistsPred184 := r.val_fld_5702 e.val_fld_4958 e.val_fld_4070 e.val_fld_5548 val_fld_3696
  have val_fld_1406 : IsComplexAnalyticNeZeroPred := r.val_fld_1406 e.val_fld_4420 e.val_fld_2330 e.val_fld_346
  have val_fld_2484 : IsSubmoduleEventuallyPred2 := r.val_fld_2484 e.val_fld_4958 e.polynomial_rings_le_lem_644 e.val_fld_388
  have val_fld_2486 : IsMvpolyPolyExistsPred266 := r.val_fld_2486 e.val_fld_5668 e.val_fld_2330
  have val_fld_4666 : IsComplexAnalyticExistsPred2 := r.val_fld_4666 e.val_fld_4420 e.val_fld_2330
  have val_fld_2722 : IsSubmoduleMemPred16 := r.val_fld_2722 e.val_fld_388 e.val_fld_5166 e.val_fld_4914 val_fld_2486 val_fld_4666
  have val_fld_2064 : IsMatrixLinearEqPred862 := r.val_fld_2064 e.val_fld_388 e.val_fld_346 e.val_fld_5166 e.val_fld_1450 val_fld_2722
  have h_step_hyp_62550 : IsPolynomialRingsEqPred1350 := matrix_linear_eq_lem_714 e.val_fld_4958 e.val_fld_5094 e.val_fld_1708 e.val_fld_2436 e.val_fld_2610 val_fld_1018 val_fld_1490 h_step_hyp_28030 val_fld_1964 val_fld_5702 val_fld_1406 val_fld_2484 val_fld_2064
  have val_fld_2280 := complex_analytic_prop_lem_80 e.hN1 e.val_fld_3076 e.val_fld_1662 e.val_fld_3380 e.val_fld_2786 e.val_fld_5110 e.val_fld_6118 e.val_fld_1848 e.val_fld_4436 e.val_fld_546 val_fld_3270 h_eq_hyp_6726 h_step_hyp_62550
  have h_step_hyp_47990 : IsMvpolyPolyIdealExistsPred170 := complex_analytic_eq_lem_598 e.val_fld_1898 e.val_fld_5486 e.val_fld_5094 e.val_fld_1708 e.val_fld_5548 e.val_fld_1424 e.val_fld_6084 e.val_fld_4034
  have val_fld_234 : IsComplexAnalyticLePred2 := r.val_fld_234 e.hL2 e.val_fld_4420 e.val_fld_5648 e.val_fld_388 e.val_fld_346 e.val_fld_5166 e.val_fld_1450 e.val_fld_4914
  have val_fld_3236 := complex_analytic_prop_lem_36 go e.val_fld_3830 e.val_fld_5832 e.val_fld_4704 e.val_fld_5778 val_fld_1514 val_fld_5000 val_fld_1490 h_step_hyp_47990 h_step_hyp_28030 val_fld_234
  ⟨val_fld_2280, val_fld_3236⟩

end OptimalSubvarieties.MatrixLinearNs1428
end
end

