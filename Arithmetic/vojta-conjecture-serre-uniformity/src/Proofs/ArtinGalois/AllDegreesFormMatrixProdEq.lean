import Proofs.WittSubspace.AllDegreesFormLinIndepEq

noncomputable section
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module Polynomial

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽]

private lemma matrix_prod_eq_lem_18 {R n o : Type*} [CommRing R] [Fintype n]
    [DecidableEq n] [Fintype o] [DecidableEq o] (M : o → Matrix n n R) :
    (Matrix.blockDiagonal M).charpoly = ∏ k, (M k).charpoly := by
  have h : (Matrix.blockDiagonal M).charmatrix = Matrix.blockDiagonal fun k => (M k).charmatrix := by
    ext ⟨i, k⟩ ⟨j, k'⟩
    simp only [Matrix.charmatrix_apply, Matrix.blockDiagonal_apply, Matrix.diagonal_apply]
    by_cases hk : k = k'
    · subst hk
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · simp [hk]
  rw [Matrix.charpoly, h, Matrix.det_blockDiagonal]
  rfl

open IntermediateField in
private lemma artin_galois_eq_lem_2800 (x : 𝔽) :
    ∃ r : ℕ, (LinearMap.mul ℚ 𝔽 x).charpoly = minpoly ℚ x ^ r := by
  have hx : IsIntegral ℚ x := Algebra.IsIntegral.isIntegral x
  let pb := IntermediateField.adjoin.powerBasis hx
  let c := Module.Free.chooseBasis ℚ⟮x⟯ 𝔽
  refine ⟨Fintype.card (Module.Free.ChooseBasisIndex ℚ⟮x⟯ 𝔽), ?_⟩
  have hgen : algebraMap ℚ⟮x⟯ 𝔽 pb.gen = x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen]
  have artin_galois_exists_of_submodule_matrix_lem : minpoly ℚ pb.gen = minpoly ℚ x := by
    simp [pb, IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen]
  rw [← LinearMap.charpoly_toMatrix _ (pb.basis.smulTower c)]
  have h_eq_hyp_8270 : LinearMap.toMatrix (pb.basis.smulTower c) (pb.basis.smulTower c)
      (LinearMap.mul ℚ 𝔽 x) = Algebra.leftMulMatrix (pb.basis.smulTower c) x := rfl
  have h_step_hyp_9594 : Algebra.leftMulMatrix (pb.basis.smulTower c) x =
      Matrix.blockDiagonal fun _ => Algebra.leftMulMatrix pb.basis pb.gen := by
    rw [← Algebra.smulTower_leftMulMatrix_algebraMap (S := ℚ⟮x⟯) (T := 𝔽), hgen]
  rw [h_eq_hyp_8270, h_step_hyp_9594, matrix_prod_eq_lem_18, Finset.prod_const, Finset.card_univ,
    charpoly_leftMulMatrix, artin_galois_exists_of_submodule_matrix_lem]

private lemma artin_galois_eq_lem_9598 (θ : 𝓞 𝔽) :
    (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom ℚ) =
      (LinearMap.mul ℚ 𝔽 (θ : 𝔽)).charpoly := by
  rw [← LinearMap.charpoly_toMatrix _ (RingOfIntegers.basis 𝔽),
    ← LinearMap.charpoly_toMatrix _ (integralBasis 𝔽), ← Matrix.charpoly_map]
  congr 1
  ext i j
  simp only [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.mul_apply', integralBasis_apply]
  rw [show (θ : 𝔽) * algebraMap (𝓞 𝔽) 𝔽 (RingOfIntegers.basis 𝔽 j) =
      algebraMap (𝓞 𝔽) 𝔽 (θ * RingOfIntegers.basis 𝔽 j) by simp, integralBasis_repr_apply]
  simp

theorem finrank_nat_deg_eq_of_deriv_prime_lem (P : Nat.Primes) (θ : 𝓞 𝔽) (y : PrimeZmodPrimeStruct P)
    (hy : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (PrimeZmodPrimeStruct P))).IsRoot y)
    (hy' : ((LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly.map (Int.castRingHom (PrimeZmodPrimeStruct P))).derivative.eval y ≠ 0) :
    (minpoly ℚ (θ : 𝔽)).natDegree = finrank ℚ 𝔽 := by
  obtain ⟨r, hr⟩ := artin_galois_eq_lem_2800 (θ : 𝔽)
  set m := minpoly ℤ (θ : 𝔽)
  have h_le_hyp_11174 : minpoly ℚ (θ : 𝔽) = m.map (Int.castRingHom ℚ) := by
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ (RingOfIntegers.isIntegral_coe θ)]
    rfl
  have hχ : (LinearMap.mul ℤ (𝓞 𝔽) θ).charpoly = m ^ r := by
    apply Polynomial.map_injective (Int.castRingHom ℚ) (RingHom.injective_int _)
    rw [artin_galois_eq_lem_9598, hr, h_le_hyp_11174, Polynomial.map_pow]
  rw [hχ, Polynomial.map_pow] at hy hy'
  set coreArithmeticDef_2492 := m.map (Int.castRingHom (PrimeZmodPrimeStruct P))
  have hr1 : r = 1 := by
    rcases Nat.lt_or_ge r 2 with h | h
    · interval_cases r
      · simp at hy
      · rfl
    · exfalso
      apply hy'
      have h_step_hyp_32508 : coreArithmeticDef_2492.eval y = 0 := by
        rw [IsRoot, eval_pow] at hy
        exact pow_eq_zero_iff (by omega) |>.mp hy
      obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      simp [derivative_pow, h_step_hyp_32508]
  subst hr1
  rw [← LinearMap.charpoly_natDegree (LinearMap.mul ℚ 𝔽 (θ : 𝔽)), hr, pow_one]

end Arithmetic2.AllDegreesForm
