import Proofs.MatrixLinear.CanonicalHeightsWittSubspaceNs1120
import Proofs.ComplexAnalytic.KMvpolyPolyStruct30
import Proofs.ConvexMeasure.KDiffDiffOn
import Proofs.MatrixLinear.SubGen
set_option autoImplicit false

open SchemesCurvesNs286.T CoreArithmeticNs1168.K MvPolynomial CanonicalHeights.P.Sub in
theorem CanonicalHeights.P.core_arithmetic_prop_lem_12 : CanonicalHeights.IsMatrixLinearEqPred912 := by
  intro g G _ e Λ u bs I _ H ϑ y U n matrix_linear_eq_zero_of_norm_lem_2 ne val inj n0 sp polynomial_rings_eq_lem_148
  obtain ⟨k, Λ', f, le, idealDef_134⟩ := bs.matrix_linear_iff_of_submodule_lem_24
  refine eq_top_iff.2 fun z _ => (Submodule.span_le (p := U.restrictScalars ℝ)).2 (core_arithmetic_eq_zero_lem_8 bs.polynomial_rings_ne_zero_of_matrix_abs_lem.1 fun x m => ?_) (bs.polynomial_rings_ne_zero_of_matrix_abs_lem.2.ge trivial)
  by_contra! no
  have polynomial_rings_not_lem_24 : 2 * n ≠ 0 := by omega
  obtain ⟨z₀, rfl⟩ : ∃ z₀, (2 * n) • z₀ = x := ⟨((2 * n : ℕ) : ℂ)⁻¹ • x, by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 polynomial_rings_not_lem_24)]⟩
  obtain ⟨b, hb⟩ := bs.tor z₀ _ polynomial_rings_not_lem_24 m
  obtain ⟨T, _, t, t1, t2⟩ := IsSubmoduleIffPred (U := U) bs.polynomial_rings_ne_zero_of_matrix_abs_lem.1 n0
  obtain ⟨B, cc, hB⟩ := matrix_linear_exists_lem_198 sp
  have convex_measure_exists_lem_240 : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, ϑ z = c • ϑ w := fun z w h => (matrix_linear_eq_zero_of_norm_lem_2.convex_measure_exists_lem_240 _ h).elim fun χ p => ⟨_, (congrArg ϑ (add_sub_cancel w z).symm).trans (p.2 w)⟩
  have polynomial_rings_eq_lem_1228 : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, c ≠ 0 ∧ e ∘ y a ≠ 0 ∧ ϑ z = c • e ∘ y a := fun z a h => (val z a h).imp fun c q =>
    ⟨(smul_ne_zero_iff.1 (q ▸ ne z)).1, (smul_ne_zero_iff.1 (q ▸ ne z)).2, q⟩
  have cn : ComplexAnalyticNs (J := Unit) (ι := fun _ => Fin k) Set.univ fun _ (w : U) => f w :=
    ⟨isOpen_univ, isPreconnected_univ, fun _ => analytic_prop_of_diff_on_diff_lem_2 isOpen_univ (idealDef_134.diff.comp U.subtypeL.differentiable).differentiableOn, fun w _ _ => idealDef_134.ne _,
      ⟨B, cc, Set.subset_univ _, fun w _ => (hB w).imp fun x h => ⟨h.1, fun _ => (idealDef_134.inj _ _).2 (le h.2)⟩⟩, fun w _ s h => (h ()).elim fun c q =>
        Subtype.ext (idealDef_134.core_arithmetic_eq_lem_19028 w s c ((congrArg (· s) ((idealDef_134.diff (U.subtypeL w)).hasFDerivAt.comp w U.subtypeL.hasFDerivAt).fderiv).symm.trans q))⟩
  obtain ⟨c₀, -, matrix_linear_eq_lem_4104, artin_galois_le_lem_2990⟩ := polynomial_rings_eq_lem_1228 _ _ hb
  have key : ∀ i, ∃ q : MvPolynomial I ℂ, eval (e ∘ y b) q ≠ 0 ∧ ∀ (w : U) (P : I → ℂ) (c s : ℂ), P ≠ 0 → P = c • ϑ (t i + w) → eval (s • P) q = 0 := fun i => by
    obtain ⟨S, hS⟩ := cn.complex_analytic_iff_of_mvpoly_poly_lem_16 (J := Unit) (ι := fun _ => I) (f := fun _ (w : U) => ϑ (t i + w))
      (fun _ => analytic_prop_of_diff_on_diff_lem_2 isOpen_univ (matrix_linear_eq_zero_of_norm_lem_2.diff.comp (U.subtypeL.differentiable.const_add (t i))).differentiableOn) (fun w _ _ => ne _)
      ⟨B, cc, Set.subset_univ _, fun w _ => (hB w).imp fun x h => ⟨h.1, fun _ => convex_measure_exists_lem_240 _ _ (by rw [add_sub_add_left_eq_sub]; exact h.2), fun _ => (idealDef_134.inj _ _).2 (le h.2)⟩⟩
    obtain ⟨c, r, hr, abelianHeightsDef_526⟩ : ∃ c : Unit → ℂ, ∃ r ∈ S, eval₂ (RingHom.id ℂ) (fun x => c x.1 * (e ∘ y b) x.2) r ≠ 0 := by
      by_contra! h
      obtain ⟨w, -, h⟩ := (hS (fun _ => e ∘ y b) fun _ => matrix_linear_eq_lem_4104).1 h
      obtain ⟨c, h⟩ := h ()
      refine no _ (add_mem (nsmul_mem (inj z₀ (t i + w) (c₀ * c) (artin_galois_le_lem_2990.trans ((congrArg _ h).trans (smul_smul _ _ _)))) n) (t1 i)) ?_
      rw [show (2 * n) • z₀ - 2 • (n • (z₀ - (t i + w)) + n • t i) = (2 * n) • (w : Fin g → ℂ) by module]
      exact nsmul_mem w.2 _
    obtain ⟨q, hq⟩ := submodule_eq_lem_242 (fun x : Σ _ : Unit, I => x.2) (c ()) r
    refine ⟨q, (hq _).trans_ne abelianHeightsDef_526, fun w P c' s P0 h => (hq _).trans ?_⟩
    simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc] using (hS (fun _ => P) fun _ => P0).2 ⟨w, trivial, fun _ => ⟨c', h⟩⟩ (fun _ => c () * s) r hr
  choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using key
  obtain ⟨S, s1, s2⟩ := complex_analytic_eq_zero_of_mvpoly_poly_lem_18 e (∏ i, q i)
  refine Finset.prod_ne_zero_iff.2 (fun i _ => witt_subspace_eq_lem_336 i) ((map_prod _ _ _).symm.trans (s1 _ fun p hp => ?_))
  rw [← eval₂_comp, map_eq_zero]
  by_contra p0
  obtain ⟨d, φ, f1, f2⟩ := sum_eq_lem_32 p p0
  refine f1 (polynomial_rings_eq_lem_148 b d φ ?_)
  rintro a ⟨z, l, m, hu, hU⟩
  obtain ⟨i, w, h⟩ := t2 z l m hU
  obtain ⟨c, hc⟩ := convex_measure_exists_lem_240 _ _ h
  obtain ⟨c', c0, a0, matrix_linear_eq_lem_13958⟩ := polynomial_rings_eq_lem_1228 _ _ hu
  refine f2 _ fun s => s2 (s • y a) ?_ p hp
  rw [map_prod, show (fun j => e ((s • y a) j)) = e s • e ∘ y a from _root_.funext fun j => map_mul e _ _]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (core_arithmetic_exists_lem_182 i w _ (c'⁻¹ * c) _ a0 (by rw [mul_smul, ← hc, matrix_linear_eq_lem_13958, inv_smul_smul₀ c0]))
