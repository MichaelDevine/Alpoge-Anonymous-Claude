module
public import Proofs.MatrixLinear.CurveReductionCoreArithmeticNs30

@[expose] public section

noncomputable section

namespace Arithmetic2.CurveReduction

open NumberField AbcStatement Module Polynomial IntermediateField
open scoped Polynomial.Bivariate

private theorem mvpoly_poly_coeff_eq_lem_190 {R : Type*} [CommSemiring R] (G : R[X][Y]) (m : Fin 2 →₀ ℕ) :
    (Bivariate.equivMvPolynomial R G).coeff m = (G.coeff (m 1)).coeff (m 0) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial j p =>
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial i a =>
      have hm : Bivariate.equivMvPolynomial R (monomial j (monomial i a)) =
          MvPolynomial.monomial (Finsupp.single 0 i + Finsupp.single 1 j) a := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, C_pow, map_mul, map_mul, map_pow,
          map_pow, Bivariate.equivMvPolynomial_C_C, Bivariate.equivMvPolynomial_C_X,
          Bivariate.equivMvPolynomial_X, MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one]
      have hs : Finsupp.single 0 i + Finsupp.single 1 j = m ↔ i = m 0 ∧ j = m 1 := by
        constructor
        · rintro rfl
          simp
        · rintro ⟨rfl, rfl⟩
          ext k
          fin_cases k <;> simp
      rw [hm, MvPolynomial.coeff_monomial, coeff_monomial]
      simp only [hs]
      by_cases h2 : j = m 1 <;> simp [h2, coeff_monomial, and_comm]

theorem polynomial_rings_prop_of_coeff_lem {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {x y : K}
    {G : F[X][Y]} (h : ArtinGaloisNs1122 x y G) {n : ℕ} (hn : ArtinGaloisNs2758 n G) {B : ℝ}
    (hB : ∀ i j, ht ((G.coeff j).coeff i) ≤ B) : HasPlaneModel F K n ((n + 1) ^ 2 * B) := by
  have := h.matrix_linear_eq_lem_48
  have hirr : Irreducible G := by
    refine h.monic.irreducible_of_irreducible_map
      (aeval (AdjoinSimple.gen F x) : F[X] →ₐ[F] F⟮x⟯).toRingHom G ?_
    rw [← h.matrix_linear_eq_of_lin_indep_nat_deg_lem]
    exact minpoly.irreducible (IsIntegral.of_finite _ _)
  have hB0 : 0 ≤ B := (log_height_le_lem_88 _).trans (hB 0 0)
  have hcard : (Bivariate.equivMvPolynomial F G).support.card ≤ (n + 1) ^ 2 := by
    calc _ ≤ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => (m 0, m 1)) (fun m hm => ?_) fun m _ m' _ hmm => ?_
          · rw [Finset.mem_coe, MvPolynomial.mem_support_iff, mvpoly_poly_coeff_eq_lem_190] at hm
            have := hn _ _ hm
            simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
            omega
          · simp only [Prod.mk.injEq] at hmm
            ext k
            fin_cases k
            exacts [hmm.1, hmm.2]
      _ = (n + 1) ^ 2 := by simp [sq]
  refine ⟨![x, y], Bivariate.equivMvPolynomial F G, ?_, (MulEquiv.irreducible_iff _).2 hirr, ?_, ?_, ?_⟩
  · rw [Matrix.range_cons_cons_empty]
    exact h.artin_galois_eq_lem_5068
  · have hc : (MvPolynomial.aeval ![x, y]).comp
        (Bivariate.equivMvPolynomial F : F[X][Y] →ₐ[F] MvPolynomial (Fin 2) F) = aevalAeval x y := by
      ext <;> simp
    exact (DFunLike.congr_fun hc G).trans h.aeval_eq_zero
  · refine Finset.sup_le fun m hm => ?_
    rw [MvPolynomial.mem_support_iff, mvpoly_poly_coeff_eq_lem_190] at hm
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two]
    exact hn _ _ hm
  · calc _ ≤ ∑ _m ∈ (Bivariate.equivMvPolynomial F G).support, B :=
          Finset.sum_le_sum fun m _ => by rw [mvpoly_poly_coeff_eq_lem_190]; exact hB _ _
      _ ≤ (n + 1) ^ 2 * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0

private theorem HasPlaneModel.mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : HasPlaneModel F K n B) (hB : B ≤ B') : HasPlaneModel F K n B' := by
  obtain ⟨z, G, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, G, h1, h2, h3, h4, h5.trans hB⟩

private theorem polynomial_rings_exists_lem_438 {g d : ℕ} (hg : 2 ≤ g) {c : ℕ}
    (la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (c + 1)) : ∃ C : ℝ,
      ∀ (X : SchemesCurvesNs262 g d) (J : ℝ) (e : Fin (abelianHeightsDef_646 g d) → X.K), X.CoreArithmeticNs10 J e →
        (∃ G, X.PolynomialRingsNs2092 e la G) → HasPlaneModel X.F X.K (8 * g - 8) (C * max 1 J) := by
  by_contra hcon
  push Not at hcon
  choose X J e he hG hno using fun n : ℕ => hcon n
  obtain ⟨G, -, -, h_ne_zero_hyp_72⟩ := matrix_linear_eq_lem_13686 hg he hG
  obtain ⟨C0, -, hC⟩ := PolynomialRingsNs822.poly_coeff_le_lem_6 G
  obtain ⟨o, ho⟩ := exists_nat_ge ((((8 * g - 8 : ℕ) : ℝ) + 1) ^ 2 * C0)
  refine hno o ((polynomial_rings_prop_of_coeff_lem (h_ne_zero_hyp_72 o).artin_galois_eq_lem_3658 ((h_ne_zero_hyp_72 o).coeff_nat_deg_le_lem_88 hg)
    fun i j => hC i j o).mono ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ho (zero_le_one.trans (le_max_left _ _))

theorem polynomial_rings_le_lem_254 {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X : SchemesCurvesNs262 g d) (J : ℝ) (e : Fin (abelianHeightsDef_646 g d) → X.K), X.CoreArithmeticNs10 J e →
      HasPlaneModel X.F X.K (8 * g - 8) (C * max 1 J) := by
  choose C hC using fun la : Fin 3 → Fin (abelianHeightsDef_646 g d) → Fin (8 * (8 * g - 8) ^ 4 + 1) =>
    polynomial_rings_exists_lem_438 hg la
  refine ⟨∑ la, max 0 (C la), Finset.sum_nonneg fun _ _ => le_max_left _ _, fun X J e he => ?_⟩
  obtain ⟨la, -, G, -, hG, -⟩ := SchemesCurvesNs262.artin_galois_exists_lem_578 (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  refine (hC la X J e he ⟨G, hG⟩).mono (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _)))
  exact (le_max_right 0 (C la)).trans
    (Finset.single_le_sum (fun _ _ => le_max_left 0 _) (Finset.mem_univ la))

end Arithmetic2.CurveReduction
