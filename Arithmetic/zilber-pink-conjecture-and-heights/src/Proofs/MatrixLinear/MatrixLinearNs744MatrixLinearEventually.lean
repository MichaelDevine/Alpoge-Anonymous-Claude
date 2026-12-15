import Proofs.MatrixLinear.MatrixLinearNs744DerivEq8
set_option autoImplicit false
noncomputable section
namespace PureShimura.H.MatrixLinearNs744
open Matrix Complex Filter Topology Metric MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties.MatrixLinearNs1428 PureShimura.ComplexAnalyticNs6 PureShimura.L NormedSpace
def IsMatrixLinearEventuallyPred28 : Prop := IsZetaLseriesLtPred2 fun D M _ _ θ => ∀ W, MatrixLinearNs2372.F.Subvariety D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) W →
  ∃ (B : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (h : IsPolynomialRingsEqPred490 D.n ℝ → ℂ) (U : MatrixLinearNs1520 D.n), B ⊆ W ∧ h ∈ MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ ∧ (∃ y ∈ W, h y ≠ 0) ∧
    (∀ y ∈ W, h y ≠ 0 → y ∈ abelian_heights_le_lem_94 (D.core_arithmetic_eq_of_matrix_lem_476 M) B) ∧ D.IsMvpolyPolyEqZeroPred22 B ∧
    (∀ y ∈ B, D.CoreArithmeticNs236 U y ∧ B ⊆ D.submoduleAbsDef U y ∧ ∀ f, D.ComplexAnalyticNs154 f → (∀ᶠ x in 𝓝[B] y, f x = 0) → ∀ x ∈ B, f x = 0) ∧
    ∃ Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 M, ∃ 𝓡 : Subalgebra ℂ (IsPolynomialRingsEqPred490 D.n ℝ → ℂ), (∀ γ ∈ Γ, ∀ y ∈ B, arithmeticAction γ y ∈ B) ∧ N.CoreArithmeticNs322.MatrixLinearNs2564 𝓡 mvpoly_poly_eq_lem_10 ∧
      ∀ F ∈ 𝓡, ∀ x, (∀ γ ∈ Γ, F (arithmeticAction γ x) = 0) → ∀ y ∈ B, ∀ z ∈ matrixLinearDef_666 U, ∀ γ ∈ Γ,
        F (arithmeticAction γ (exp (ad D.L ℝ (ad D.L ℝ y *ᵥ z)) *ᵥ x)) = 0
theorem matrix_linear_prop_lem_1834 (u1 : PolynomialRingsNs994) (core_arithmetic_eq_lem_20322 : PolynomialRingsNs2000) (key : PolynomialRingsNs954) (matrix_linear_eq_lem_1488 : IsMatrixLinearExistsPred256) (norm_exists_lem_134 : IsDiffExistsPred10) (finrankDef_12 : ArtinGaloisStruct8) (linear_recurrence_iff_lem_14 : MvpolyPolyIdealStruct112) (val_fld_3594 : ComplexAnalyticNs6.CardZmodStruct) (val_fld_1970 : ComplexAnalyticNs6.IsMvpolyPolyEqZeroPred20)
    (abs_le_lem_1374 : ComplexAnalyticNs6.IsMvpolyPolyIdealExistsPred170) (mon : ComplexAnalyticNs6.IsMatrixLinearNeZeroPred52) (ub : UniformBounds) : IsMatrixLinearEventuallyPred28 := by
  intro D M κ _ θ 𝒯 hM h3 hB W hW
  obtain ⟨c, hc⟩ := norm_exists_lem_134 D
  obtain ⟨a, ρ, MatrixLinearNs1262, WittSubspaceNs282, polynomial_rings_eq_lem_4404, h₁, h₂⟩ := hc M
  obtain ⟨-, -, -, -, artin_galois_prop_lem_1672⟩ := finrankDef_12 D c
  have hWs : ∀ y ∈ W, y ∈ D.X := fun y h => by
    obtain ⟨_, -, rfl⟩ := hW.1
    exact h.1
  obtain ⟨core_arithmetic_le_lem_1694, hy1⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hB.model.ne core_arithmetic_le_lem_1694 (hWs _ hy1))
  obtain ⟨T, hT, 𝒰, s1, s2, witt_subspace_eq_lem_2272⟩ := coreArithmeticDef_100 hB.model (hWs _ hy1) h0
  obtain ⟨U, -, h_step_hyp_61992, hx, sep, -⟩ := ub D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 κ θ 𝒯 hM hB T hT 𝒰 s1 c₀ s2
  obtain ⟨hhom, hprime⟩ := linear_recurrence_iff_lem_14 _ _ D.X θ 𝒰 _ s2
  obtain ⟨P, hP, IsConvexMeasureExistsPred82, hiff⟩ := hprime (fun x hx0 => hB.model.image x
    (Function.ne_iff.2 ⟨c₀, Finset.prod_ne_zero_iff.1 hx0 _ s2⟩) ⟨T, hT, Finset.prod_ne_zero_iff.2 fun k hk =>
      Finset.prod_ne_zero_iff.1 hx0 _ (s1 hk)⟩) W hW ⟨core_arithmetic_le_lem_1694, hy1, witt_subspace_eq_lem_2272⟩
  have hxp : ∀ v, U.x v = cardProdDef θ c₀ 𝒰 (c.pt v) := fun v => by rw [hx]
  have h_mem_hyp_3800 : ∀ y ∈ absProdDef D.X θ 𝒰, c.cd y ∈ U.Ω ∧ U.x (c.cd y) = cardProdDef θ c₀ 𝒰 y := fun y h =>
    ⟨h_step_hyp_61992 ▸ ⟨(c.bij.2 y h.1).1, by rwa [Set.mem_preimage, (c.bij.2 y h.1).2.1]⟩, by rw [hxp, (c.bij.2 y h.1).2.1]⟩
  obtain ⟨n, i, Q, S, Γ, -, hcov, hconn, hS, h_step_hyp_22042⟩ := abs_le_lem_1374 _ _ U P hP fun z hz => by
    obtain ⟨y, hy, rfl⟩ := IsConvexMeasureExistsPred82 hz
    exact ⟨_, (h_mem_hyp_3800 y hy).1, (h_mem_hyp_3800 y hy).2⟩
  have hO := fun p hp => h_step_hyp_61992.subset (hS p hp).1.2.1
  have ac := fun (γ : D.core_arithmetic_eq_of_matrix_lem_476 M) p hp => (congrArg c.pt (complex_analytic_eq_lem_334 γ (hO p hp).1)).trans (polynomial_rings_eq_lem_4404.IsConvexMeasureExistsPred2 γ (hO p hp).1)
  obtain ⟨V, hV⟩ := mon D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404 _ _ _ S Γ hcov hconn
  obtain ⟨R, r1, r2⟩ := matrix_linear_eq_lem_1488 D c M a ρ MatrixLinearNs1262 WittSubspaceNs282 h₁ h₂ polynomial_rings_eq_lem_4404
  obtain ⟨Φ, hΦ, h_step_hyp_7622⟩ := hhom (MvPolynomial.rename i Q.h)
  simp only [MvPolynomial.eval_rename] at h_step_hyp_7622
  have h_mem_hyp_3230 : ∀ p ∈ S, c.pt p.2.1 ∈ W := fun p hp => (hiff _ (hO p hp).2).1 (hxp _ ▸ (hS p hp).2.1)
  have matrix_linear_eq_lem_6810 := fun f hf p hp => ((artin_galois_prop_lem_1672 f).1 hf _ (hO p hp).1).comp_of_eq (analyticAt_fst.comp (analyticAt_snd (p := p))) rfl
  have matrix_linear_le_lem_238 : ∀ γ x, card_iff_lem_18 (R.ρ γ) *ᵥ x = arithmeticAction γ.1 x := fun γ x => congrArg (card_iff_lem_18 · *ᵥ x) (r1 γ)
  refine ⟨(fun p => c.pt p.2.1) '' S, Φ, V, ?_, hΦ, ?_, fun y hy h0 => ?_, fun f f' hf hf' h => ?_,
    fun y hy => ⟨(hV.matrix_linear_eq_zero_lem_1696 y hy).1, (hV.matrix_linear_eq_zero_lem_1696 y hy).2, fun f hf z => ?_⟩, Γ.map (D.core_arithmetic_eq_of_matrix_lem_476 M).subtype,
    Subgroup.map_subtype_le _, mvpoly_poly_exists_of_ideal_prime_lem R, ?_, ArtinGaloisStruct12 u1 core_arithmetic_eq_lem_20322 D.mem (fun γ => r1 γ ▸ matrix_linear_eq_lem_11240 (WittSubspaceNs1056.combinatorics_graph_le_lem_676 γ.2))
      fun w => ⟨_, (r2 w).trans (matrix_linear_eq_zero_lem_1314 _ _).symm⟩, fun F hF x z => ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact h_mem_hyp_3230 p hp
  · obtain ⟨p, hp⟩ := hconn.nonempty
    exact ⟨_, h_mem_hyp_3230 p hp, (h_step_hyp_7622 _ (hO p hp).2.1).2 ⟨(hO p hp).2, by rw [← hxp, (hS p hp).2.2]; exact (hcov.mem p hp).1⟩⟩
  · obtain ⟨h3, h4⟩ := (h_step_hyp_7622 _ (hWs y hy)).1 h0
    obtain ⟨p, hp, hpx⟩ := h_step_hyp_22042 _ ((hiff _ h3).2 hy) h4
    obtain ⟨γ, -, hh⟩ := sep _ (hS p hp).1.2.1 _ (h_mem_hyp_3800 y h3).1 (hpx.trans (h_mem_hyp_3800 y h3).2.symm)
    exact ⟨γ.1, γ.2, _, ⟨p, hp, rfl⟩, (c.bij.2 y h3.1).2.1.symm.trans ((congrArg c.pt hh).trans (ac γ p hp))⟩
  · simp only [Set.forall_mem_image] at h ⊢
    exact val_fld_1970 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1)) (fun p => f' (c.pt p.2.1)) fun p hp =>
      ⟨matrix_linear_eq_lem_6810 f hf p hp, matrix_linear_eq_lem_6810 f' hf' p hp, h hp⟩
  · obtain ⟨p, hp, rfl⟩ := hy
    obtain ⟨r, abelianHeightsDef_526, 𝓑, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := hcov.loc p.1 (hcov.mem p hp).1
    obtain ⟨γ, hγ, σ, hσ, e⟩ := polynomial_rings_eq_lem_4406 p hp (mem_ball_self abelianHeightsDef_526)
    have m := (mvpoly_poly_eq_lem_1986 σ hσ).2 _ (mem_ball_self abelianHeightsDef_526)
    have t := ((mvpoly_poly_eq_lem_1986 σ hσ).1 _ (mem_ball_self abelianHeightsDef_526)).continuousAt
    have t1 := (((complex_analytic_mem_lem_50 _ (σ p.1).1).2 γ ((hcov.mem _ m).2 γ hγ)).1.continuousAt.comp (f := fun w => (σ w).1) t.fst).prodMk t.snd
    have ev := mem_of_superset (ball_mem_nhds p.1 abelianHeightsDef_526) fun w hw => hcov.schemes_curves_eq_lem_248 γ hγ _ ((mvpoly_poly_eq_lem_1986 σ hσ).2 w hw)
    have tt : Tendsto (fun w => c.pt (IsAbsEqPred26 γ (σ w)).1) (𝓝 p.1) (𝓝[(fun p => c.pt p.2.1) '' S] c.pt p.2.1) :=
      tendsto_nhdsWithin_iff.2 ⟨(c.matrix_linear_eq_lem_6810.1 _ (hO p hp).1).continuousAt.tendsto.comp (by rw [e]; exact t1.fst),
        mem_of_superset ev fun w hw => ⟨_, hw, rfl⟩⟩
    exact Set.forall_mem_image.2 (val_fld_3594 _ _ _ _ S Γ hcov hconn.isPreconnected (fun p => f (c.pt p.2.1))
      (fun p hp => (matrix_linear_eq_lem_6810 f hf p hp).restrictScalars) ⟨p.1, fun w => IsAbsEqPred26 γ (σ w), t1, Filter.Eventually.and ev
        (tt.eventually z)⟩)
  · rintro _ ⟨δ, hδ, rfl⟩ _ ⟨p, hp, rfl⟩
    exact ⟨_, hcov.schemes_curves_eq_lem_248 δ hδ p hp, ac δ p hp⟩
  rintro _ ⟨p, hp, rfl⟩ w hw _ ⟨δ, hδ, rfl⟩
  refine (congrArg F (matrix_linear_le_lem_238 δ _)).symm.trans (sum_prop_of_coeff_lem key hcov hconn hF (fun γ m => matrix_linear_le_lem_238 γ x ▸ z _ ⟨γ, m, rfl⟩)
    (Submodule.mem_comap.1 (matrix_linear_mem_of_submodule_lem_232 (L := D.L) (y := c.pt p.2.1) (W := Submodule.comap (matrixDef_478 D.L ℝ) _) (fun x hx => ?_) w hw)) δ hδ)
  obtain ⟨m, t, γ, h1, h2⟩ := hV.span x hx
  have e : ad D.L ℚ x = ∑ j, t j • (submoduleDef_162 (γ j) - 1) := Matrix.ext_of_mulVec_single fun k => matrix_inj_exists_lem D.mem (by
    rw [matrix_linear_eq_lem_4996, h2, sum_mulVec, sum_mem_lem_2116]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_mulVec, matrix_linear_eq_zero_lem_1314, sub_mulVec, one_mulVec, matrix_linear_eq_lem_7996, show submoduleDef_162 (γ j) = artinGaloisDef_1108 ℚ (γ j) from rfl,
        matrix_linear_eq_lem_7176 (WittSubspaceNs1056.combinatorics_graph_le_lem_676 (M := M) ((h1 j).elim fun δ z => z.2 ▸ δ.2))])
  rw [matrix_eq_lem_1910, matrix_eq_lem_2154, e, show submoduleMatrixMatrixDef_2 (∑ j, t j • (submoduleDef_162 (γ j) - 1)) = ∑ j, (t j : ℝ) • (artinGaloisDef_1108 ℝ (γ j) - 1) from
    Matrix.ext fun i l => by simp [submoduleMatrixMatrixDef_2, submoduleDef_162, Matrix.sum_apply, one_apply, apply_ite (Rat.cast : ℚ → ℝ)], sum_mulVec]
  refine neg_mem (sum_mem fun j _ => ?_)
  obtain ⟨β, hβ, b⟩ := h1 j
  rw [smul_mulVec, sub_mulVec, one_mulVec]
  refine Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ (two_ne_zero' ℝ)).1
    (Submodule.subset_span ⟨_, hcov.schemes_curves_eq_lem_248 β hβ p hp, p, hp, ?_⟩))
  rw [r2, r2, map_smul, map_sub, smul_sub, ← b]
  exact congrArg (fun y => (2 : ℝ) • ad D.L ℝ y - _) (ac β p hp).symm

theorem matrix_linear_eq_lem_10080 (ch : N.PolynomialRingsMapsNs) (val_fld_3436 : F.MatrixLinearNs2856) (al : ArtinGaloisStruct436) (matrix_linear_le_lem_842 : F.IsCompactExistsPred) (sum_le_lem_864 : IsMatrixLinearEventuallyPred28) : IsMvpolyPolyExistsPred248 := fun D M κ _ θ 𝒯 M0 LinearRecurrenceNs110 hB => by
  have a1 : ∀ x : IsPolynomialRingsEqPred490 D.n ℝ, arithmeticAction 1 x = x := fun x => (congrArg (· *ᵥ x) matrix_eq_lem_1670).trans (one_mulVec x)
  refine ⟨fun x hx P z y' hy' => ?_, fun W hW => ?_⟩
  · have n0 : D.ArtinGaloisNs1668 ⊤ D.y₀ := ⟨WittSubspaceNs1056.matrix_linear_mem_lem_1022, fun _ _ _ _ => trivial, fun _ _ => matrix_linear_mem_lem_2534⟩
    have hW := (al D M _ θ 𝒯 M0 LinearRecurrenceNs110 hB _ _ n0).1
    obtain ⟨B, h, U, -, h1, ⟨y₁, m1, n1⟩, h2, -, h3, Γ, le, 𝓡, -, coreArithmeticDef_584, k⟩ := sum_le_lem_864 D M _ θ 𝒯 M0 LinearRecurrenceNs110 hB _ hW
    obtain ⟨-, -, y, hy, -⟩ := h2 _ m1 n1
    obtain ⟨t, sub, -⟩ := h3 y hy
    have h5 := (hW.2.2 _ {x ∈ D.X | ∀ f ∈ ({h} : Set _), f x = 0} (al D M _ θ 𝒯 M0 LinearRecurrenceNs110 hB _ _ t.1).1.1
      ⟨_, Set.singleton_subset_iff.2 h1, rfl⟩ fun x m => (ne_or_eq (h x) 0).imp
        (fun k => (h2 x m k).imp fun _ k => ⟨k.1, k.2.imp fun _ k => ⟨sub k.1, k.2⟩⟩)
        fun k => ⟨hW.1.elim fun _ e => (e.2.le m).1, fun f e => e ▸ k⟩).resolve_right fun k => n1 ((k m1).2 h rfl)
    obtain ⟨γ, hγ, core_arithmetic_eq_lem_23628⟩ := (matrix_linear_le_lem_842 D U y t.1).2 M _ _ n0 fun x m => h5 ⟨1, one_mem _, x, m, (a1 x).symm⟩
    have h7 : D.X ⊆ D.submoduleAbsDef U y := by
      have := Set.image_mono (f := arithmeticAction γ⁻¹) (show D.X ⊆ _ from fun x m => core_arithmetic_eq_lem_23628 ⟨m, matrix_linear_mem_lem_2534⟩)
      rwa [(WittSubspaceNs1056.combinatorics_graph_le_lem_676 (inv_mem hγ)).2, ← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248] at this
    obtain ⟨F, hF, e⟩ := abelian_heights_le_lem_14 ch coreArithmeticDef_584 P
    obtain ⟨z₁, core_arithmetic_le_lem_4728, e1⟩ := matrix_linear_exists_lem_372 val_fld_3436 t.1 (h7 hx)
    obtain ⟨z₂, core_arithmetic_le_lem_2850, e2⟩ := matrix_linear_exists_lem_372 val_fld_3436 t.1 (h7 hy')
    have := k F hF _ (k F hF x (fun γ m => (e _ (WittSubspaceNs1056.polynomial_rings_mem_lem_578 (WittSubspaceNs1056.combinatorics_graph_le_lem_676 (le m)) hx)).1 (z γ (le m))) y hy _ (neg_mem core_arithmetic_le_lem_4728))
      y hy _ core_arithmetic_le_lem_2850 1 (one_mem _)
    rw [a1, e1, mulVec_neg, matrix_linear_eq_lem_11984, mulVec_mulVec y, mul_eq_one_comm.1 (matrix_exp_eq_lem _), one_mulVec, ← e2] at this
    exact (e _ hy').2 this
  obtain ⟨B, h, U, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, Γ, -, 𝓡, st, coreArithmeticDef_584, k⟩ := sum_le_lem_864 D M _ θ 𝒯 M0 LinearRecurrenceNs110 hB _ hW
  refine ⟨B, h, U, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, fun y hy => ⟨(val_fld_2500 y hy).1, (val_fld_2500 y hy).2.1, (val_fld_2500 y hy).2.2, fun P z x hx => ?_⟩⟩
  obtain ⟨F, hF, e⟩ := abelian_heights_le_lem_14 ch coreArithmeticDef_584 P
  obtain ⟨w, i, e1⟩ := matrix_linear_exists_lem_372 val_fld_3436 (val_fld_2500 y hy).1.1 hx
  have := k F hF y (fun γ m => (e _ ((val_fld_2500 y hy).2.1 (st γ m y hy)).1).1 (z _ (st γ m y hy))) y hy w i 1 (one_mem _)
  rw [a1, ← e1] at this
  exact (e _ hx.1).2 this
end PureShimura.H.MatrixLinearNs744
