import Proofs.PolynomialRings.PolynomialRingsNs754PolynomialRingsEqPart2

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs754

open MvPolynomial V.SchemeSetting V.EffectiveForm Module AbcStatement

theorem poly_ne_zero_lem_28 (hL : IsMvpolyPolyDerivIffPred) {K : Type} [CommRing K] (Q : SearchProcedure) (a : K) (y : ℕ → K)
    (h1 : (Q.tendsto_exists_lem 0).val (computable_eq_lem_6 a y) ≠ 0) : Q.val (computable_eq_lem_6 Polynomial.X fun i => Polynomial.C (y i)) ≠ 0 := by
  intro hq
  let w : ℕ → Polynomial K := computable_eq_lem_6 Polynomial.X fun i => Polynomial.C (y i)
  change Q.val w = 0 at hq
  have hw : ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) ∘ w = computable_eq_lem_6 a y := by
    funext i
    cases i <;> simp [w]
  have hd := sum_mem_lem_1608 hL (Polynomial.derivative' (R := K)) w {0} ?_ Q
  · rw [hq, map_zero, Finset.sum_singleton] at hd
    have h2 : (Q.tendsto_exists_lem 0).val w = 0 := by simpa [w] using hd.symm
    have h3 := artin_galois_eq_lem_8756 ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) w (Q.tendsto_exists_lem 0)
    rw [h2, hw, map_zero] at h3
    exact h1 h3.symm
  · intro i hi
    cases i with
    | zero => simp at hi
    | succ i => simp [w]

theorem abelian_heights_prop_of_prime_lem_14 (P : Pair) (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b)) {y : P.K}
    (h : y ∈ P.artin_galois_eq_lem_7100 b) : P.ArtinGaloisRegularNs b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simpa using h⟩

variable {c : ArtinGaloisNs2698} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (core_arithmetic_eq_lem_15176 : c.CoreArithmeticModelNs N T η) (hT : ∀ i ∈ T, i < N)

include core_arithmetic_eq_lem_15176 in
theorem coeff_sum_mem_of_mvpoly_poly_lem_54 : c.2.1.length - 1 + 1 = c.2.1.length := by
  have := polynomial_rings_lt_lem_228 core_arithmetic_eq_lem_15176
  omega

abbrev mvpoly_poly_eq_lem_28 (δ : Basis (Fin T.length) (polynomialRingsDef_528 c N T η) (Derivation ℚ (polynomialRingsDef_528 c N T η) (polynomialRingsDef_528 c N T η))) : Pair where
  K := polynomialRingsDef_528 c N T η
  M := c.2.1.length - 1
  x j := mvpolyPolySuppDef_10 c N T η j
  x_zero := by
    show mvpolyPolySuppDef_10 c N T η ((0 : Fin _) : ℕ) = 1
    rw [Fin.val_zero]
    exact Subtype.ext core_arithmetic_eq_lem_15176.2.1
  x_ne b h := (core_arithmetic_eq_lem_15176.2.2.2.1 b (by have := b.2; have := polynomial_rings_lt_lem_228 core_arithmetic_eq_lem_15176; omega)).1 (congrArg Subtype.val h)
  adjoin_x := polynomial_rings_eq_lem_4848 c N T η (coeff_sum_mem_of_mvpoly_poly_lem_54 core_arithmetic_eq_lem_15176)
  n := T.length
  deriv_sum_eq_of_coeff_lem := δ
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

variable (δ : Basis (Fin T.length) (polynomialRingsDef_528 c N T η) (Derivation ℚ (polynomialRingsDef_528 c N T η) (polynomialRingsDef_528 c N T η)))
  (hδ : ∀ l a, δ l (schemesCurvesDef_850 core_arithmetic_eq_lem_15176 hT a) = if l = a then 1 else 0)

theorem polynomial_rings_mem_lem_510 (b : Fin ((mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1)) (j : ℕ) :
    mvpolyPolySuppDef_10 c N T η j / mvpolyPolySuppDef_10 c N T η b ∈ (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).artin_galois_eq_lem_7100 b := by
  by_cases h : j < (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).M + 1
  · exact Algebra.subset_adjoin ⟨⟨j, h⟩, rfl⟩
  · rw [polynomial_rings_eq_zero_lem_284 c N T η (by have := polynomial_rings_lt_lem_228 core_arithmetic_eq_lem_15176; have h2 : ¬ j < c.2.1.length - 1 + 1 := h; omega), zero_div]
    exact zero_mem _

include hδ in
theorem polynomial_rings_prop_lem_1836 (hL : IsMvpolyPolyDerivIffPred) (h_step_hyp_57816 : IsMatrixDetSumExistsPred8) {i : ℕ} (hi : i < T.length + 1) :
    (mvpoly_poly_eq_lem_28 core_arithmetic_eq_lem_15176 δ).IsSumProdExistsPred2 c.2.2.2.1 0 (polynomialRingsDef_1020 c N T η i) := by
  apply h_step_hyp_57816
  intro b q
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := polynomial_rings_lt_lem_228 core_arithmetic_eq_lem_15176
    omega
  refine ⟨_, fun a => ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : polynomialRingsDef_528 c N T η)⁻¹ *
      (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => mvpolyPolySuppDef_10 c N T η j / mvpolyPolySuppDef_10 c N T η b),
    fun a k l => mvpolyPolySuppDef_10 c N T η (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD l 0) /
      mvpolyPolySuppDef_10 c N T η b, fun a => abelian_heights_prop_of_prime_lem_14 _ _ _ ?_, fun a k l => abelian_heights_prop_of_prime_lem_14 _ _ _ ?_,
    matrix_eq_of_sum_prod_lem core_arithmetic_eq_lem_15176 hT δ hδ hL hi hb⟩
  · refine mul_mem ?_ (artin_galois_mem_lem_720 _ _ (fun j => polynomial_rings_mem_lem_510 core_arithmetic_eq_lem_15176 δ b j) _)
    have e : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : polynomialRingsDef_528 c N T η)⁻¹ =
        algebraMap ℚ (polynomialRingsDef_528 c N T η) ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℚ) + 1)⁻¹ := by
      simp
    rw [e]
    exact Subalgebra.algebraMap_mem _ _
  · exact polynomial_rings_mem_lem_510 core_arithmetic_eq_lem_15176 δ b _

end Arithmetic2.SearchHeights.PolynomialRingsNs754

