module
public import Proofs.CoreArithmetic.ArtinGaloisNs438CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs438PolynomialRingsFinite
public import Proofs.ArtinGalois.ArtinGaloisNs438ArtinGaloisMvpoly

@[expose] public section

namespace Arithmetic2.CompleteVarieties

open ArtinGaloisNs438 in
theorem artin_galois_eq_lem_9092 : ArtinGaloisNs438 := by
  intro hden matrix_linear_mem_lem_1702 k K ι _ _ _ _ _ n τ b hτ hfg
  have : FiniteDimensional (IntermediateField.adjoin k (Set.range τ)) K :=
    polynomial_rings_finite_lem_6 hτ hfg
  set d := Module.finrank (IntermediateField.adjoin k (Set.range τ)) K
  let β := Module.finBasis (IntermediateField.adjoin k (Set.range τ)) K
  let b' : ι ⊕ Fin d ⊕ Unit → K := Sum.elim b (Sum.elim (fun a => (β a : K)) fun _ => 1)
  obtain ⟨q, c, polynomial_rings_eq_lem_1442, h_eq_hyp_2706⟩ := hden k K (ι ⊕ Fin d ⊕ Unit) n τ b' hτ
  have hq : IsValLePred22 k τ c (MvPolynomial.aeval τ q) := by
    simpa [b'] using h_eq_hyp_2706 (Sum.inr (Sum.inr ()))
  have hqb : ∀ i, IsValLePred22 k τ c (MvPolynomial.aeval τ q * b i) := fun i => by
    simpa [b'] using h_eq_hyp_2706 (Sum.inl i)
  have h_lt_hyp_1752 : ∀ a, IsValLePred22 k τ c (MvPolynomial.aeval τ q * β a) := fun a => by
    simpa [b'] using h_eq_hyp_2706 (Sum.inr (Sum.inl a))
  have hs0 : MvPolynomial.aeval τ q ≠ 0 := fun h => polynomial_rings_eq_lem_1442 (hτ.1.eq_zero_of_aeval_eq_zero q h)
  refine ⟨d * (c + 1) ^ n, fun e N f hf hfb => ?_⟩
  have mvpoly_poly_log_height_exists_lem_14 : ∀ j a, IsValLePred22 k τ (c * (e + 1))
      (MvPolynomial.aeval τ q ^ (e + 1) * f j * β a) := fun j a =>
    core_arithmetic_eq_lem_19780 hq hqb (h_lt_hyp_1752 a) (hfb j)
  choose Q h_step_hyp_24324 h_step_hyp_57456 using fun j a => matrix_linear_mem_lem_1702 k K n (c * (e + 1)) τ _ hτ.1 (mvpoly_poly_log_height_exists_lem_14 j a)
  have hN := artin_galois_prop_of_mvpoly_poly_lem_178 β (pow_ne_zero (e + 1) hs0) hf Q h_step_hyp_24324 h_step_hyp_57456
  calc N ≤ d * (c * (e + 1) + 1) ^ n := hN
    _ ≤ d * ((c + 1) * (e + 1)) ^ n := by
        gcongr
        nlinarith
    _ = d * (c + 1) ^ n * (e + 1) ^ n := by rw [mul_pow, mul_assoc]

end Arithmetic2.CompleteVarieties
