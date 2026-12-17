module
public import Proofs.NumberField.NumberFieldMvpolyPoly54

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField aux_sym_4157 Module Polynomial IntermediateField
open scoped Polynomial.Bivariate

private theorem coeff_eq_of_poly_lem_57 {R : Type*} [CommSemiring R] (G : R[X][Y]) (m : Fin 2 →₀ ℕ) :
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

theorem of_number_field_poly_lem_2 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {x y : K}
    {G : F[X][Y]} (h : AuxNs2547 x y G) {n : ℕ} (hn : AuxNs5989 n G) {B : ℝ}
    (hB : ∀ i j, ht ((G.coeff j).coeff i) ≤ B) : AuxNs5508 F K n ((n + 1) ^ 2 * B) := by
  have := h.aux_lem_142
  have hirr : Irreducible G := by
    refine h.monic.irreducible_of_irreducible_map
      (aeval (AdjoinSimple.gen F x) : F[X] →ₐ[F] F⟮x⟯).toRingHom G ?_
    rw [← h.aux_eq_lem_276]
    exact minpoly.irreducible (IsIntegral.of_finite _ _)
  have hB0 : 0 ≤ B := (aux_sym_6339 _).trans (hB 0 0)
  have hcard : (Bivariate.equivMvPolynomial F G).support.card ≤ (n + 1) ^ 2 := by
    calc _ ≤ (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).card := by
          refine Finset.card_le_card_of_injOn (fun m : Fin 2 →₀ ℕ => (m 0, m 1)) (fun m hm => ?_) fun m _ m' _ hmm => ?_
          · rw [Finset.mem_coe, MvPolynomial.mem_support_iff, coeff_eq_of_poly_lem_57] at hm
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
    exact h.aux_sym_5582
  · have hc : (MvPolynomial.aeval ![x, y]).comp
        (Bivariate.equivMvPolynomial F : F[X][Y] →ₐ[F] MvPolynomial (Fin 2) F) = aevalAeval x y := by
      ext <;> simp
    exact (DFunLike.congr_fun hc G).trans h.aeval_eq_zero
  · refine Finset.sup_le fun m hm => ?_
    rw [MvPolynomial.mem_support_iff, coeff_eq_of_poly_lem_57] at hm
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two]
    exact hn _ _ hm
  · calc _ ≤ ∑ _m ∈ (Bivariate.equivMvPolynomial F G).support, B :=
          Finset.sum_le_sum fun m _ => by rw [coeff_eq_of_poly_lem_57]; exact hB _ _
      _ ≤ (n + 1) ^ 2 * B := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0

private theorem AuxNs5508.mono {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {n : ℕ}
    {B B' : ℝ} (h : AuxNs5508 F K n B) (hB : B ≤ B') : AuxNs5508 F K n B' := by
  obtain ⟨z, G, h1, h2, h3, h4, h5⟩ := h
  exact ⟨z, G, h1, h2, h3, h4, h5.trans hB⟩

private theorem aux_exists_lem_285 {g d : ℕ} (hg : 2 ≤ g) {c : ℕ}
    (la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (c + 1)) : ∃ C : ℝ,
      ∀ (X : aux_sym_2482 g d) (J : ℝ) (e : Fin (aux_sym_8316 g d) → X.K), X.AuxStruct J e →
        (∃ G, X.AuxNs6201 e la G) → AuxNs5508 X.F X.K (8 * g - 8) (C * max 1 J) := by
  by_contra hcon
  push Not at hcon
  choose X J e he hG hno using fun n : ℕ => hcon n
  obtain ⟨G, -, -, h_step_2180⟩ := poly_exists_lem_11 hg he hG
  obtain ⟨C0, -, hC⟩ := AuxNs2579.poly_coeff_le_lem_46 G
  obtain ⟨o, ho⟩ := exists_nat_ge ((((8 * g - 8 : ℕ) : ℝ) + 1) ^ 2 * C0)
  refine hno o ((of_number_field_poly_lem_2 (h_step_2180 o).aux_lem_11925 ((h_step_2180 o).aux_sym_7283 hg)
    fun i j => hC i j o).mono ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ho (zero_le_one.trans (le_max_left _ _))

theorem aux_le_lem_1253 {g : ℕ} (hg : 2 ≤ g) (d : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (X : aux_sym_2482 g d) (J : ℝ) (e : Fin (aux_sym_8316 g d) → X.K), X.AuxStruct J e →
      AuxNs5508 X.F X.K (8 * g - 8) (C * max 1 J) := by
  choose C hC using fun la : Fin 3 → Fin (aux_sym_8316 g d) → Fin (8 * (8 * g - 8) ^ 4 + 1) =>
    aux_exists_lem_285 hg la
  refine ⟨∑ la, max 0 (C la), Finset.sum_nonneg fun _ _ => le_max_left _ _, fun X J e he => ?_⟩
  obtain ⟨la, -, G, -, hG, -⟩ := aux_sym_2482.aux_lem_18817 (c := 8 * (8 * g - 8) ^ 4) hg le_rfl he.span_eq
  refine (hC la X J e he ⟨G, hG⟩).mono (mul_le_mul_of_nonneg_right ?_ (zero_le_one.trans (le_max_left _ _)))
  exact (le_max_right 0 (C la)).trans
    (Finset.single_le_sum (fun _ _ => le_max_left 0 _) (Finset.mem_univ la))

end aux_sym_5167.aux_sym_3096
