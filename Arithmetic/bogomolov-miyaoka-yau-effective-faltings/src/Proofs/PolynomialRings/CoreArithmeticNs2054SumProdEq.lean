module
public import Proofs.PolynomialRings.PolynomialRingsNs858PolynomialRings126
public import Proofs.MatrixLinear.PolynomialRingsNs1784MatrixDetProdPart2
public import Proofs.PolynomialRings.PolynomialRingsNs1784PolynomialRings274
public import Proofs.PolynomialRings.PolynomialRingsNs1784PolynomialRingsMem
public import Proofs.CoreArithmetic.PolynomialRingsNs1784SumMem590

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs858.CoreArithmeticNs2054
open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs768.HeightTransfer Arithmetic2.PolynomialRingsNs264 Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784

theorem sum_prod_eq_lem_136 {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K) (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_36 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) :
    aeval (fun i => P.x i / P.x b) p ∈ P.artin_galois_eq_lem_7100 b := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C, eq_intCast]; exact intCast_mem _ a
  | add p p' hp hp' => rw [map_add]; exact add_mem hp hp'
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Algebra.subset_adjoin (Set.mem_range_self i))

theorem val_exists_of_ideal_prime_lem_2 (P : Pair) (O : ValuationSubring P.K) (b : Fin (P.M + 1))
    (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O) (q : PrimeSpectrum (P.artin_galois_eq_lem_7100 b))
    (hq : ∀ s : P.artin_galois_eq_lem_7100 b, s ∉ q.asIdeal → O.valuation (s : P.K) = 1) {j : Fin P.r}
    (hj : O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) {u : P.K} (hu : P.IsPrimeExistsPred4 b q u) :
    O.valuation u = 1 ∧ ∃ s ∈ P.artin_galois_eq_lem_7100 b, O.valuation s = 1 ∧ s * u ∈ P.artin_galois_eq_lem_7100 b := by
  obtain ⟨hu0, hreg⟩ := hu
  obtain ⟨N, h1, h2⟩ := hreg j
  have hle := (O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_ideal_prime_lem P O b hQ hx q hq h1)
  have hle' := (O.valuation_le_one_iff _).2 (polynomial_rings_mem_of_ideal_prime_lem P O b hQ hx q hq h2)
  rw [map_mul, map_pow, hj, one_pow, one_mul] at hle hle'
  have hmul : O.valuation u * O.valuation u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ hu0, map_one]
  refine ⟨le_antisymm hle ?_, ?_⟩
  · calc (1 : _) = O.valuation u * O.valuation u⁻¹ := hmul.symm
      _ ≤ O.valuation u * 1 := by gcongr
      _ = O.valuation u := mul_one _
  · obtain ⟨s, hs, artin_galois_eq_lem_9628⟩ := h1
    refine ⟨s * aeval (fun i => P.x i / P.x b) (P.g j) ^ N,
      mul_mem s.2 (pow_mem (polynomial_rings_mem_of_mvpoly_poly_lem_36 P b (P.g j)) N), ?_, ?_⟩
    · rw [map_mul, map_pow, hj, one_pow, mul_one, hq s hs]
    · rw [mul_assoc]
      exact artin_galois_eq_lem_9628

theorem val_eq_lem_258 (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
    (hi : P.x i / P.x b ∈ O) :
    ∃ e : Fin 2, O.valuation (IsMvpolyPolySuppLePred18 P (polynomialRingsDef_274 P.M (e, b, i))) = 1 ∧
      ∀ j, P.deriv_sum_eq_of_coeff_lem j (IsMvpolyPolySuppLePred18 P (polynomialRingsDef_274 P.M (e, b, i))) = P.deriv_sum_eq_of_coeff_lem j (P.x i / P.x b) := by
  by_cases h : O.valuation (P.x i / P.x b) = 1
  · exact ⟨0, by rw [polynomial_rings_eq_lem_1768]; exact ⟨h, fun _ => rfl⟩⟩
  · refine ⟨1, ?_⟩
    rw [polynomial_rings_eq_lem_3642]
    refine ⟨Valuation.map_one_add_of_lt _
      (lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr hi) h), fun j => ?_⟩
    rw [map_add, Derivation.map_one_eq_zero, zero_add]

theorem polynomial_rings_ne_zero_of_val_lem (P : Pair) {t : ℕ} (u : Fin t → P.K) (ι : Fin (2 * (P.M + 1) ^ 2) → Fin t)
    (hι : ∀ l, u (ι l) = IsMvpolyPolySuppLePred18 P l) {m k N : ℕ} (f : Fin N → P.K) (hf : ∀ i, P.IsSumProdExistsPred2 m k (f i))
    (O : ValuationSubring P.K) (b : Fin (P.M + 1)) (hQ : ∀ q : ℚ, (q : P.K) ∈ O) (hx : ∀ i, P.x i / P.x b ∈ O)
    {j : Fin P.r} (hj : O.valuation (aeval (fun i => P.x i / P.x b) (P.g j)) = 1) :
    ∃ I : Fin P.n → Fin t, P.matrixDetDef_90 (u ∘ I) ≠ 0 ∧ (∀ i, f i / (P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m) ∈ O) ∧
      ∀ l, O.valuation (u (I l)) = 1 := by
  obtain ⟨q, hq⟩ := polynomial_rings_exists_lem_780 P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := matrix_det_ne_zero_lem_94 P b
  obtain ⟨σ₀, h_step_hyp_41162⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := h_step_hyp_41162 σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => val_eq_lem_258 P O b (σ₀ i) (hx _)
  let I₀ : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => polynomialRingsDef_274 P.M (e i, b, σ₀ i)
  have hI : u ∘ (ι ∘ I₀) = IsMvpolyPolySuppLePred18 P ∘ I₀ := funext fun i => hι (I₀ i)
  have hu : ∀ i, O.valuation ((IsMvpolyPolySuppLePred18 P ∘ I₀) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.deriv_sum_eq_of_coeff_lem j ((IsMvpolyPolySuppLePred18 P ∘ I₀) i) = P.deriv_sum_eq_of_coeff_lem j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨ι ∘ I₀, ?_, fun i => ?_, fun l => ?_⟩
  · rw [hI]
    exact matrix_linear_ne_zero_of_matrix_det_lem_16 P O b σ₀ h₀ _ hu hdu
  · obtain ⟨t', c, w, hc, hw, heq⟩ := hf i b q
    rw [hI, ← div_div, heq, sum_prod_eq_lem_136]
    refine sum_mem fun a _ =>
      mul_mem (polynomial_rings_mem_of_ideal_prime_lem P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
    have hw' := fun i => val_exists_of_ideal_prime_lem_2 P O b hQ hx q hq hj (hw a l i)
    exact matrix_linear_prop_of_matrix_det_lem_94 P O b hQ hx σ₀ h_step_hyp_41162 h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
      fun i => (hw' i).2
  · show O.valuation (u (ι (I₀ l))) = 1
    rw [hι]
    exact hu l

end Arithmetic2.PolynomialRingsNs858.CoreArithmeticNs2054
