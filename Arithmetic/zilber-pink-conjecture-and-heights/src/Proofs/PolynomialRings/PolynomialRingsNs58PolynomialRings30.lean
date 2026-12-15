import Proofs.PolynomialRings.PolynomialRingsNs58PolynomialRingsEqPart4
import Proofs.PolynomialRings.PolynomialRingsNs58AbsSubset32

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372 MvPolynomial ArtinGaloisNs298.PolynomialRingsNs58
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem polynomial_rings_prop_lem_30 (H : MatrixLinearNs44) (complex_analytic_eq_of_nat_deg_lem : IsDiffOnDiffMatrixIffPred) (val_fld_5106 : IsMatrixLinearIffPred6) (linear_recurrence_eq_lem_96 : PolynomialRingsNs2240) (val_fld_2816 : IsMatrixLinearMemPred62) (tr : AbsStruct106) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hb : ConvexMeasureNs1604) (core_arithmetic_eq_lem_23704 : AbsStruct78) (matrixDef_896 : IsDiffOnDiffMatrixLePred)
    (matrix_linear_prop_lem_2298 : IsMatrixLinearIffPred72) (f2 : IsPolynomialRingsIffPred38 H) {g n M N : ℕ} {c : ℝ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))} (G : CoreArithmeticNs3170 g M c 𝒯) (MatrixLinearNs996 : 0 < N)
    (val_iff_lem_160 : N ∣ M) (D : TensorLiouvilleNs16 g (n + 1) M (submoduleDef_44 n))
    (sp : F.Spec (absDef_574 g (n + 1)) D.θ D.PolynomialRingsNs272 D.coreArithmeticDef_62 D.CoreArithmeticNs2664 (ex (1 / (2 * M ^ 2)))) {Γ : Subgroup (IsMultiplicativeSpectrumPoint g)}
    (hN : ∀ γ : IsMultiplicativeSpectrumPoint g, (∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j) → γ ∈ Γ) : IsPolynomialRingsPropPred52 (convex_measure_eq_lem g n) (absDef_574 g (n + 1)) D.θ sumDef_8 D.PolynomialRingsNs272
      (IsSubmoduleAbsSumExistsPred2 Γ n) (IsSubmoduleAbsExistsPred4 Γ) (IsMatrixLinearExistsPred542 Γ) {Y | Y ⊆ convex_measure_eq_lem g n ∧ D.PolynomialRingsNs272 (up (absDef_574 g (n + 1)) D.θ sumDef_8 Y)} := by
  have coreArithmeticDef_2492 := hb g (n + 1) M c 𝒯 G
  obtain ⟨u1, 𝔥, T, v1, v2, v3, -⟩ := matrix_linear_prop_lem_2298 g n M c 𝒯 G D
  have matrix_linear_le_lem_2338 := fun p (h : p ∈ convex_measure_eq_lem g n) => (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem h).1
  have polynomial_rings_eq_lem_2330 := fun p (a : p ∈ convex_measure_eq_lem g n) q (b : q ∈ convex_measure_eq_lem g n) =>
    polynomial_rings_exists_lem_722 (Γ := Γ) H complex_analytic_eq_of_nat_deg_lem val_fld_5106 coreArithmeticDef_2492 D mvpoly_poly_eq_lem_1986 (fun γ₀ h => hN γ₀ (PolynomialRingsNs244.matrix_linear_eq_lem_9064 (val_iff_lem_160.mul_left 2) h)) a b
  have hl : ∀ Y ⊆ convex_measure_eq_lem g n, ∀ Y' ⊆ convex_measure_eq_lem g n, up (absDef_574 g (n + 1)) D.θ sumDef_8 Y = up (absDef_574 g (n + 1)) D.θ sumDef_8 Y' →
      IsAbsExistsPred14 (IsMatrixLinearExistsPred542 Γ) Y ⊆ IsAbsExistsPred14 (IsMatrixLinearExistsPred542 Γ) Y' := by
    rintro Y a Y' b e q ⟨p, hp, k⟩
    obtain ⟨γ, x, rfl⟩ := (matrix_linear_iff_lem_1076 H complex_analytic_eq_of_nat_deg_lem (a hp)).1 k
    obtain ⟨-, p', hp', k⟩ := e.subset ⟨matrix_linear_le_lem_2338 p (a hp), p, hp, combinatorics_graph_eq_lem_5790 _⟩
    obtain ⟨δ, y, rfl⟩ := polynomial_rings_eq_lem_2330 p' (b hp') p (a hp) k
    exact ⟨p', hp', (matrix_linear_iff_lem_1076 H complex_analytic_eq_of_nat_deg_lem (b hp')).2 ⟨_, mul_mem x y, (matrix_linear_eq_lem_6116 H complex_analytic_eq_of_nat_deg_lem y x (b hp')).symm⟩⟩
  have dX : ∀ 𝔥 B v₀ L w₀, matrix_linear_eq_lem_14106 𝔥 B v₀ L w₀ ⊆ convex_measure_eq_lem g n := fun 𝔥 B v₀ L w₀ p ⟨a, _, w, _, e⟩ =>
    ⟨a.1, fun j => (congrFun e j).trans_ne (exp_ne_zero _)⟩
  refine polynomial_rings_prop_lem_388 linear_recurrence_eq_lem_96.val_fld_2810 linear_recurrence_eq_lem_96.val_fld_1230 tr (R := IsMatrixLinearExistsPred542 Γ) (a := matrixLinearDef_96) (Γ := IsPrimeAbsMemPred H Γ n) (σ := sumDef_8) (θ := D.θ)
    (linear_recurrence_eq_lem_96.val_fld_4112 _ _ _ _ _ D.model).1 (linear_recurrence_eq_lem_96.val_fld_6206 _ _ _ _ _ _ _ _ _ D.model sp).1 D.model.ne
    matrix_linear_le_lem_2338 ⟨𝔥, T, v1, v2, v3⟩
    (fun p a => ⟨by rw [matrixLinearDef_96, PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef, (matrix_linear_mem_lem_812 H complex_analytic_eq_of_nat_deg_lem a).2], fun γ b => ⟨(matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem b a).1,
      fun δ d => matrix_linear_eq_lem_6116 H complex_analytic_eq_of_nat_deg_lem b d a⟩⟩) (fun p a q => matrix_linear_iff_lem_1076 H complex_analytic_eq_of_nat_deg_lem a) (fun γ a W cl => ?_) ?_ polynomial_rings_eq_lem_2330
    (fun f hf => ⟨abs_eq_zero_lem_392 H linear_recurrence_eq_lem_96.val_fld_528 val_fld_5106 mvpoly_poly_eq_lem_1986 matrixDef_896 core_arithmetic_eq_lem_23704 complex_analytic_eq_of_nat_deg_lem G coreArithmeticDef_2492 D MatrixLinearNs996 hN val_iff_lem_160 hf, fun γ a p b => polynomial_rings_eq_zero_lem_310 H complex_analytic_eq_of_nat_deg_lem hf a b⟩) (f2 g n M c 𝒯 G D Γ)
    {Y | Y ⊆ convex_measure_eq_lem g n ∧ D.PolynomialRingsNs272 (up (absDef_574 g (n + 1)) D.θ sumDef_8 Y)} ?_ (fun S => ⟨?_, ?_⟩) fun S' s => ⟨fun h => ?_, ?_⟩
  · have k : F.Closed2 (absDef_574 g (n + 1)) D.polynomial_rings_iff_lem_218 {T ∈ absDef_574 g (n + 1) | arithmeticAction γ.1 T ∈ W} :=
      core_arithmetic_eq_lem_5108 (fun _ h => h.1) fun T t mvpoly_poly_eq_lem_1152 => by
        obtain ⟨f', x, y, w⟩ := polynomial_rings_exists_lem_650 cl (H.mvpoly_poly_val_exists_lem_10 a.1.1 t) fun c => mvpoly_poly_eq_lem_1152 ⟨t, c⟩
        obtain ⟨f, x', e⟩ := ((core_arithmetic_eq_lem_23704 g _ M c 𝒯 G _ D).2.2 γ a.1.1).bwd f' x
        exact ⟨f, x', fun q hq => (e q _ ⟨hq.1, rfl⟩).2 (y _ hq.2), fun c => w ((e T _ ⟨t, rfl⟩).1 c)⟩
    convert ideal_prime_eq_zero_lem matrix_linear_le_lem_2338 k using 1
    refine Set.ext fun p => and_congr_right fun hp => ?_
    obtain ⟨x, t, e⟩ := matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem a hp
    have m := H.mvpoly_poly_val_exists_lem_10 a.1.1 (matrix_linear_le_lem_2338 p hp)
    exact (witt_subspace_mem_lem_272 cl m (matrix_linear_le_lem_2338 _ x) ((matrix_linear_iff_lem_686 H val_fld_5106 D m (matrix_linear_le_lem_2338 _ x)).2 ⟨1, one_mem _, t, by
      rw [PolynomialRingsNs244.core_arithmetic_eq_lem_248 H.sqrtNormIntegralDef, e, matrix_linear_mem_lem_2532 H a.1.1 (matrix_linear_le_lem_2338 p hp)]⟩)).trans (and_iff_right (matrix_linear_le_lem_2338 p hp)).symm
  · obtain ⟨S, nm⟩ := coreArithmeticDef_2492.fin
    obtain ⟨S', x, y⟩ := polynomial_rings_exists_lem_764 (Γ := IsPrimeAbsMemPred H Γ n) (Γ₁ := artin_galois_eq_lem_4852 g (n + 1) M) S.finite_toSet fun γ a =>
      (nm γ a.1.1).2.imp fun _ h => ⟨h.1, h.2.2⟩
    refine ⟨S', x, fun γ a => (y γ a).imp fun γ' h => ⟨h.1, h.2.1, fun p hp => ?_⟩⟩
    obtain ⟨w, e⟩ := matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem (mul_mem (inv_mem h.2.1) a) hp
    exact (matrix_linear_iff_lem_686 H val_fld_5106 D (matrix_linear_le_lem_2338 p hp) (matrix_linear_le_lem_2338 _ w)).2 ⟨_, h.2.2, e⟩
  · rintro Y ⟨hY, 𝔨, T', a, b, e⟩
    refine ⟨hY, fun γ x => ⟨by rintro _ ⟨p, hp, rfl⟩; exact (matrix_linear_exists_lem_1118 H complex_analytic_eq_of_nat_deg_lem x (hY hp)).1, ?_⟩⟩
    have polynomialRingsDef_1072 := ((H.log_sum_prod_exists_lem g _).2.2.1 γ x.1.1).1
    obtain ⟨h_step_hyp_25170, j⟩ := ArtinGaloisNs1838.det_exists_lem_54 (ArtinGaloisNs1838.det_iff_lem_4 polynomialRingsDef_1072) 𝔨
    obtain ⟨-, linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_500⟩ := val_fld_2816 g _ _ polynomialRingsDef_1072
    obtain ⟨-, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, -⟩ := (linear_recurrence_eq_lem_500 𝔨 h_step_hyp_25170 j).2.2 T' a.1
    refine ⟨h_step_hyp_25170, _, linear_recurrence_eq_lem_320 a, (ArtinGaloisNs1838.matrix_linear_iff_of_det_lem_4 (ArtinGaloisNs1838.det_iff_lem_4 polynomialRingsDef_1072) (linear_recurrence_eq_lem_486 _) j).1 b, ?_⟩
    rw [polynomial_rings_eq_lem_4162 H complex_analytic_eq_of_nat_deg_lem val_fld_5106 coreArithmeticDef_2492 D x hY, e, ← matrix_linear_eq_lem_14052 H coreArithmeticDef_2492 x.1.1 fun _ h => h.1, ← linear_recurrence_eq_lem_844,
      show arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) from funext (matrix_linear_eq_lem_6006 _)]
  · rintro ⟨𝔨, B, v₀, L, w₀, a, b, e⟩
    exact ⟨matrix_linear_eq_lem_14106 𝔨 B v₀ L w₀, ⟨dX _ _ _ _ _, ((u1 _).2 ⟨𝔨, B, v₀, L, w₀, a, b, rfl⟩).2⟩, e⟩
  · rintro ⟨Y, ⟨hY, s⟩, rfl⟩
    obtain ⟨𝔨, B, v₀, L, w₀, a, b, e⟩ := (u1 (up (absDef_574 g (n + 1)) D.θ sumDef_8 Y)).1
      ⟨fun _ ⟨t, p, hp, k⟩ => ⟨t, p, hY hp, k⟩, s⟩
    exact ⟨𝔨, B, v₀, L, w₀, a, b, (hl _ hY _ (dX _ _ _ _ _) e).antisymm (hl _ (dX _ _ _ _ _) _ hY e.symm)⟩
  · have e := abs_mem_lem_6 matrix_linear_le_lem_2338 (sp.sub S' h).1.1 s
    exact ⟨_, ⟨fun _ h => h.1, e.symm ▸ h⟩, e.symm⟩
  · rintro ⟨Y, h, rfl⟩
    exact h.2

end OptimalSubvarieties.PolynomialRingsNs58
