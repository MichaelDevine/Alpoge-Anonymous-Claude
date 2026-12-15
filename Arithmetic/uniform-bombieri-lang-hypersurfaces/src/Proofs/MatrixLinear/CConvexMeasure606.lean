import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.ArtinGalois.ArtinGaloisNs2750ArtinGaloisExists

set_option autoImplicit false
noncomputable section
namespace UniformPoints2.MatrixLinearNs324.C
open Set MvPowerSeries UniformBounds
theorem convexMeasureDef_606 (sumDef_528 : UniformBounds.IsSumIffPred26) : UniformPoints2.C.CoeffSumStruct2 := by
  intro k K _ _ _ _ fg σ _ _ f D polynomial_rings_iff_lem_218 N V θ core_arithmetic_exists_lem_50 h
  obtain ⟨⟨τ, ty⟩, e⟩ := sumDef_528.1 k K fg σ f D polynomial_rings_iff_lem_218
  generalize hU : Submodule.span k (insert 1 (range f)) = U at h
  have x : ∀ i, (X i : MvPowerSeries σ K) ∈ CoreArithmeticStepNs2 τ (U : Set K) := fun i => by
    have := ArtinGaloisNs2750.artin_galois_mem_lem_730 (τ := τ) (S := (U : Set K)) (u := ![1, f i]) (Fin.forall_fin_two.2 ⟨hU.le (Submodule.subset_span (.inl rfl)), hU.le (Submodule.subset_span (.inr ⟨i, rfl⟩))⟩) ![f i, -1]
    simpa [coeffSumDef_2, e τ ty] using this
  have p : ∀ s : Finset σ, (∏ i ∈ s, X i : MvPowerSeries σ K) ∈ CoreArithmeticStepNs2 τ ((U ^ s.card :) : Set K) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact ArtinGaloisNs2750.submodule_deg_abs_le_lem (ArtinGaloisNs2750.artin_galois_mem_lem_1060 U.zero_mem) 0
    | insert i s n ih =>
      rw [Finset.prod_insert n, Finset.card_insert_of_notMem n, _root_.pow_succ, _root_.mul_comm (X i)]
      exact ArtinGaloisNs2750.artin_galois_mem_lem_518 ih (x i)
  have q := ArtinGaloisNs2750.submodule_deg_abs_le_lem (p Finset.univ) N
  rw [← _root_.pow_mul, ← Finset.prod_pow] at q
  simp only [X_pow_eq, prod_monomial, Finset.prod_const_one] at q
  obtain ⟨n, u, c, m, q⟩ := q
  have r : coeffSumDef_2 τ (fun j => θ * u j) c = C θ * monomial (∑ i, Finsupp.single i N) 1 := by
    rw [q]
    simp only [coeffSumDef_2, _root_.map_mul, Finset.mul_sum, _root_.mul_assoc]
  refine ⟨σ, inferInstance, inferInstance, f, D, τ, fun _ => 1, ∑ i, Finsupp.single i N, ty, fun i => ⟨one_pos, by simp [Finsupp.single_apply]⟩, coeffSumDef_2 τ (fun j => θ * u j) c, ArtinGaloisNs2750.artin_galois_mem_lem_730 (fun j => h _ (m ⟨j, rfl⟩)) c, ?_, fun γ n z => (z ?_).elim⟩
  · rwa [r, coeff_C_mul, coeff_monomial_same, _root_.mul_one]
  · rw [r, coeff_C_mul, coeff_monomial_ne n, mul_zero]
end UniformPoints2.MatrixLinearNs324.C
