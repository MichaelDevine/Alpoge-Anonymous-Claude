module
public import Proofs.WittSubspace.PolynomialRingsNs264CoreArithmetic2072
public import Proofs.PolynomialRings.PolynomialRingsNs1784PolynomialRings274
public import Proofs.PolynomialRings.PolynomialRingsNs1784PolynomialRingsMem
public import Proofs.CoreArithmetic.PolynomialRingsNs1784SumMem590
public import Proofs.MatrixLinear.PolynomialRingsNs1784MatrixDetProdPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264
open AbcStatement Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1784

private theorem sum_prod_eq_lem_136 {K : Type*} [Field K] {t m : ℕ} (c : Fin t → K)
    (w : Fin t → Fin m → K) (J : K) :
    (∑ a, c a * ∏ e, w a e) / J ^ m = ∑ a, c a * ∏ e, (w a e / J) := by
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    mul_div_assoc]

private theorem val_eq_lem_222 (P : Pair) (O : ValuationSubring P.K) (b i : Fin (P.M + 1))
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

theorem combinatorics_graph_eq_lem_6170 : PolynomialRingsNs1784 := by
  intro P m k N f hf
  obtain ⟨⟨j, hj⟩, diff_on_diff_exists_lem_8⟩ := hf
  refine ⟨2 * (P.M + 1) ^ 2, le_rfl, IsMvpolyPolySuppLePred18 P, polynomial_rings_prop_lem_1680 P, ?_⟩
  intro O b hQ hx
  obtain ⟨q, hq⟩ := polynomial_rings_exists_lem_780 P O b hQ hx
  obtain ⟨σ₁, h₁⟩ := matrix_det_ne_zero_lem_94 P b
  obtain ⟨σ₀, h_step_hyp_41162⟩ := Finite.exists_max fun σ : Fin P.n → Fin (P.M + 1) =>
    O.valuation (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ i) / P.x b)).det
  have h₀ : (Matrix.of fun i j => P.deriv_sum_eq_of_coeff_lem j (P.x (σ₀ i) / P.x b)).det ≠ 0 := by
    intro h
    have h' := h_step_hyp_41162 σ₁
    simp only [h, map_zero] at h'
    exact h₁ ((Valuation.zero_iff _).mp (le_antisymm h' zero_le))
  choose e he using fun i => val_eq_lem_222 P O b (σ₀ i) (hx _)
  let I : Fin P.n → Fin (2 * (P.M + 1) ^ 2) := fun i => polynomialRingsDef_274 P.M (e i, b, σ₀ i)
  have hu : ∀ i, O.valuation ((IsMvpolyPolySuppLePred18 P ∘ I) i) = 1 := fun i => (he i).1
  have hdu : ∀ i j, P.deriv_sum_eq_of_coeff_lem j ((IsMvpolyPolySuppLePred18 P ∘ I) i) = P.deriv_sum_eq_of_coeff_lem j (P.x (σ₀ i) / P.x b) :=
    fun i => (he i).2
  refine ⟨I, matrix_linear_ne_zero_of_matrix_det_lem_16 P O b σ₀ h₀ _ hu hdu, fun i => ?_, fun _ => hu⟩
  obtain ⟨t, c, w, hc, hw, heq⟩ := diff_on_diff_exists_lem_8 i b q
  rw [← div_div, heq, sum_prod_eq_lem_136]
  refine sum_mem fun a _ =>
    mul_mem (polynomial_rings_mem_of_ideal_prime_lem P O b hQ hx q hq (hc a)) (prod_mem fun l _ => ?_)
  have hw' := fun i => val_exists_of_ideal_prime_lem P O b hQ hx q hq hj (hw a l i)
  exact matrix_linear_prop_of_matrix_det_lem_94 P O b hQ hx σ₀ h_step_hyp_41162 h₀ _ hu hdu (w a l) (fun i => (hw' i).1)
    fun i => (hw' i).2

end Arithmetic2.PolynomialRingsNs264
