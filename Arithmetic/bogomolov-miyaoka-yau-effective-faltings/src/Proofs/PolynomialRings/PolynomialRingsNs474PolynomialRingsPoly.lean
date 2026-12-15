module
public import Proofs.PolynomialRings.PolynomialRingsNs474CardLeNcard
public import Proofs.ArtinGalois.ArtinGaloisNs996ArtinGaloisExists

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs474
open MvPolynomial PolynomialRingsNs2204

theorem polynomial_rings_prop_of_poly_prime_lem (S : MatrixLinearNs708) (h_eq_hyp_8782 : PolynomialRingsNs924) (h_finrank_le_hyp_46 : PolynomialRingsNs1814)
    {O : ValuationSubring S.E}
    (h_step_hyp_58940 : S.ArtinGaloisNs3078 O) {p : ℕ} (hp : p.Prime) (h_step_hyp_45388 : O.valuation (p : S.E) < 1) (R : ArtinGaloisNs70 S O)
    (hG₀ : R.G₀ = ⊤) (hunit : O.valuation (R.n : S.E) = 1) (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (h_lt_hyp_1852 : IsArtinGaloisPropPred74 O p I) (σ : S.E ≃ₐ[S.k] S.E) (Φ₀ : Polynomial ℤ)
    (h_step_hyp_60184 : ∀ u : S.G.CoreArithmeticNs62 S.E, IsOfFinAddOrder u → S.CoreArithmeticNs22 O (Polynomial.aeval
        (S.arithmeticAction σ) Φ₀ u) 0)
    {A : Set (S.G.CoreArithmeticNs62 S.E)} (h_eq_hyp_1136 : ∀ x ∈ A, S.arithmeticAction σ x ∈ A) (core_arithmetic_prop_lem_2620 : ∀ τ ∈ I, ∀ x ∈ A,
        S.arithmeticAction τ x - x ∈ R.S₀)
    {x x' : S.G.CoreArithmeticNs62 S.E} (hx : x ∈ A) (hx' : x' ∈ A) (h_exists_hyp_262 : IsOfFinAddOrder (x' - x)) :
    Polynomial.aeval (S.arithmeticAction σ) ((R.n * p ^ h_lt_hyp_1852.toFinset.card) • Φ₀) (x' - x) ∈ R.S₀ := by
  obtain ⟨-, H₁, -, hH₁, -⟩ := h_eq_hyp_8782 S O h_step_hyp_58940
  set y := Polynomial.aeval (S.arithmeticAction σ) Φ₀ (x' - x) with hy
  have hyc : S.CoreArithmeticNs22 O y 0 := h_step_hyp_60184 _ h_exists_hyp_262
  have polynomial_rings_le_lem_1006 : IsOfFinAddOrder y := by
    obtain ⟨m, hm, h_norm_le_hyp_160⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h_exists_hyp_262
    exact isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, hm, by rw [hy, ← map_nsmul, h_norm_le_hyp_160, map_zero]⟩
  obtain ⟨a, ha⟩ := ArtinGaloisNs996.artin_galois_eq_zero_of_prime_val_lem S hp h_step_hyp_45388 (h_finrank_le_hyp_46 S O h_step_hyp_58940).2 hH₁
      ((hH₁ y).2 hyc)
    polynomial_rings_le_lem_1006.addOrderOf_pos.ne' (addOrderOf_nsmul_eq_zero y)
  have h_step_hyp_53676 : ∀ j : ℕ, ∀ t ∈ A, (S.arithmeticAction σ ^ j) t ∈ A := by
    intro j
    induction j with
    | zero => intro t ht; simpa using ht
    | succ j ih => intro t ht; rw [pow_succ, Module.End.mul_apply]; exact ih _ (h_eq_hyp_1136 t ht)
  have matrix_linear_mem_of_ideal_lem_42 : ∀ τ ∈ I, S.arithmeticAction τ y - y ∈ R.S₀ := by
    intro τ hτ
    let M : AddSubgroup (S.G.CoreArithmeticNs62 S.E) :=
      R.S₀.comap (S.arithmeticAction τ - 1 : Module.End ℤ (S.G.CoreArithmeticNs62 S.E)).toAddMonoidHom
    have h_iff_hyp_30 : ∀ z, z ∈ M ↔ S.arithmeticAction τ z - z ∈ R.S₀ := fun z => Iff.rfl
    have h_step_hyp_61512 : ∀ i : ℕ, ((S.arithmeticAction σ) ^ i) (x' - x) ∈ M := by
      intro i
      rw [h_iff_hyp_30, map_sub, map_sub, show ∀ a b : S.G.CoreArithmeticNs62 S.E, S.arithmeticAction τ a - S.arithmeticAction τ b - (a - b) =
        (S.arithmeticAction τ a - a) - (S.arithmeticAction τ b - b) from fun a b => by abel]
      exact sub_mem (core_arithmetic_prop_lem_2620 τ hτ _ (h_step_hyp_53676 i _ hx')) (core_arithmetic_prop_lem_2620 τ hτ _ (h_step_hyp_53676 i _ hx))
    have core_arithmetic_eq_lem_15176 : y ∈ M := by
      rw [hy, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
      exact M.sum_mem fun i _ => by rw [LinearMap.smul_apply]; exact M.zsmul_mem (h_step_hyp_61512 i) _
    exact (h_iff_hyp_30 _).1 core_arithmetic_eq_lem_15176
  have h := polynomial_rings_prop_of_prime_coeff_lem R hunit p hp h_step_hyp_45388 I hI h_lt_hyp_1852 y a (by rw [hG₀]; trivial)
    (ComplexAnalyticNs64.polynomial_rings_eq_lem_6956 R.toComplexAnalyticNs64 hyc) ha matrix_linear_mem_of_ideal_lem_42
  rw [map_nsmul, LinearMap.smul_apply]
  exact h

end Corollaries.LogCotangent.PolynomialRingsNs474
