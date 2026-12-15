import Proofs.PolynomialRings.UniformPoints2CoreArithmetic830
import Proofs.PolynomialRings.ArtinGaloisNs568ThreeSiteGhz
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs568
open Set

theorem artin_galois_eq_lem_6422 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (deriv_sum_eq_of_coeff_lem : UniformBounds.IsAnalyticDerivExistsPred) : UniformPoints2.IsValNePred2 := by
  intro k K _ _ _ _ fg σ _ _ _ _ _ ι _ ξ top J Δ O u i galois_mem_lem tb mem v1 artin_galois_exists_lem_586 hu
  obtain ⟨D, mvpolyPolyDerivDef_68, -⟩ := (matrixLinearDef_1116 k K fg σ _ tb).1
  obtain ⟨⟨val_iff_lem_160, matrix_linear_eventually_lem_124⟩, -, -, matrix_eq_lem_724, -⟩ := val_abs_ne_zero_lem_4 k K fg σ O u i artin_galois_exists_lem_586
  obtain ⟨π, un, fac⟩ := threeSiteGhzOrWittVar O
  have d' := matrix_eq_lem_724 π un
  obtain ⟨E, artinGaloisDef_1418, -⟩ := (matrixLinearDef_1116 k K fg σ _ d'.1).1
  have abs_ne_zero_lem_140 : ∀ δ : Derivation k K K, δ π ∈ O → (∀ j ≠ i, δ (u j) ∈ O) → ∀ a ∈ O, δ a ∈ O := fun δ h h' a m => by
    refine deriv_sum_eq_of_coeff_lem k K fg σ O _ i (δ.restrictScalars ℤ) d' (by rwa [Function.update_self]) ?_ a trivial m
    rintro _ (⟨c, rfl⟩ | ⟨j, rfl⟩) -
    · show δ _ ∈ O
      rw [δ.map_algebraMap]
      exact zero_mem O
    · show δ _ ∈ O
      rcases eq_or_ne j i with rfl | n
      · rwa [Function.update_self]
      · rw [Function.update_of_ne n]
        exact h' j n
  have CoreArithmeticNs3744 : E i π = 1 := by simpa using artinGaloisDef_1418.dual i i
  have PolynomialRingsNs1206 : ∀ j ≠ i, E i (u j) = 0 := fun j n => by simpa [n, n.symm] using artinGaloisDef_1418.dual i j
  have LinearRecurrenceNs164 : ∀ a ∈ Algebra.adjoin k (range ξ), a ∈ O := fun a m => by
    induction m using Algebra.adjoin_induction with
    | mem x m => exact m.elim fun l e => e ▸ mem l
    | algebraMap c => exact matrix_linear_eventually_lem_124 c
    | add _ _ _ _ a b => exact add_mem a b
    | mul _ _ _ _ a b => exact mul_mem a b
  refine ⟨fun a => mem _, D, mvpolyPolyDerivDef_68, fun a x _ m => ?_⟩
  have st : ∀ y ∈ Algebra.adjoin k (range ξ), (Δ • D a) y ∈ Algebra.adjoin k (range ξ) := artin_galois_exists_of_submodule_lem (D a) galois_mem_lem.1 (by
    rintro _ ⟨b, rfl⟩
    have := mvpolyPolyDerivDef_68.dual a b
    rcases eq_or_ne a b with rfl | n
    · rw [show D a (ξ (J a)) = 1 by simpa using this]
      exact one_mem _
    · rw [show D a (ξ (J b)) = 0 by simpa [n, n.symm] using this]
      exact zero_mem _) galois_mem_lem.2
  have mvpoly_poly_ideal_mem_lem_34 : ∀ j ≠ i, (Δ • D a) (u j) ∈ O := fun j n => LinearRecurrenceNs164 _ (st _ (Algebra.subset_adjoin (hu j n)))
  have q := abs_ne_zero_lem_140 _ (matrix_linear_prop_of_matrix_lem un.1 un.2.1 fac LinearRecurrenceNs164 (IntermediateField.mem_adjoin_iff_div.1 (top.ge (show π ∈ (⊤ : IntermediateField k K) from trivial))) (Δ • D a) st
    fun y my => ⟨E i y, abs_ne_zero_lem_140 _ (CoreArithmeticNs3744 ▸ one_mem O) (fun j n => PolynomialRingsNs1206 j n ▸ zero_mem O) y my, abs_ne_zero_lem_140 (Δ • D a - (Δ • D a) π • E i) (by
      show (Δ • D a) π - (Δ • D a) π * E i π ∈ O
      rw [CoreArithmeticNs3744, mul_one, sub_self]
      exact zero_mem O) (fun j n => by
      show (Δ • D a) (u j) - (Δ • D a) π * E i (u j) ∈ O
      rw [PolynomialRingsNs1206 j n, mul_zero, sub_zero]
      exact mvpoly_poly_ideal_mem_lem_34 j n) y my⟩) mvpoly_poly_ideal_mem_lem_34 x m
  rwa [← O.valuation_le_one_iff, Derivation.smul_apply, smul_eq_mul, map_mul, v1, one_mul, O.valuation_le_one_iff] at q

end UniformPoints2.ArtinGaloisNs568
