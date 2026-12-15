module
public import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPolyWeightedPart2

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open Arithmetic2.AbelianHeights MvPolynomial

private theorem supp_iff_lem_8 {σ : Type*} (w : σ → ℕ) (s : σ →₀ ℕ) :
    Finsupp.weight w s = 0 ↔ ∀ v ∈ s.support, w v = 0 := by
  simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Finset.sum_eq_zero_iff,
    mul_eq_zero, Finsupp.mem_support_iff]
  exact forall_congr' fun v => ⟨fun h core_arithmetic_eq_lem_15176 => (h core_arithmetic_eq_lem_15176).resolve_left core_arithmetic_eq_lem_15176, fun h core_arithmetic_eq_lem_15176 => .inr (h core_arithmetic_eq_lem_15176)⟩

private theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_200 {σ R : Type*} [CommSemiring R]
    (w : σ → ℕ) (φ : MvPolynomial σ R) :
    weightedHomogeneousComponent w 0 φ = aeval (fun v => if w v = 0 then X v else 0) φ := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [weightedHomogeneousComponent_of_mem (isWeightedHomogeneous_monomial w s a rfl),
      aeval_monomial, algebraMap_eq]
    by_cases hs : Finsupp.weight w s = 0
    · simp only [hs, ↓reduceIte, monomial_eq]
      congr 1
      refine Finsupp.prod_congr fun v core_arithmetic_eq_lem_15176 => ?_
      simp only [(supp_iff_lem_8 w s).mp hs v core_arithmetic_eq_lem_15176, ↓reduceIte]
    · simp only [Ne.symm hs, ↓reduceIte]
      obtain ⟨v, core_arithmetic_eq_lem_15176, hwv⟩ := not_forall₂.mp (mt (supp_iff_lem_8 w s).mpr hs)
      rw [Finsupp.prod, Finset.prod_eq_zero core_arithmetic_eq_lem_15176 (by
        simp only [hwv, ↓reduceIte, zero_pow (Finsupp.mem_support_iff.mp core_arithmetic_eq_lem_15176)]), mul_zero]
  | add p q hp hq => simp [hp, hq]

private theorem polynomial_rings_mem_of_mvpoly_poly_lem_118 (𝒞 : Cone) {y : 𝒞.η}
    {q : Polynomial (MvPolynomial 𝒞.θ ℤ)} (hy : 𝒞.wt y = 0)
    (hq : q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) :
    (q.map constantCoeff).eval₂ C (X (.inr y)) ∈ 𝒞.I := by
  have h := 𝒞.IsMatrixLinearIffPred80 _ hq 0
  rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_200, ← AlgHom.coe_toRingHom,
    Polynomial.hom_eval₂] at h
  convert h using 1
  rw [Polynomial.eval₂_map]
  congr 1
  · ext t <;> simp
  · simp [hy]

theorem polynomial_rings_eq_lem_3258 : IsMvpolyPolyEqZeroPred28 := by
  intro 𝒞 y q hy hq A _ z hz
  have h := hz _ (polynomial_rings_mem_of_mvpoly_poly_lem_118 𝒞 hy hq)
  rw [← AlgHom.coe_toRingHom, Polynomial.hom_eval₂] at h
  rw [Polynomial.aeval_def, ← h]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

end Arithmetic2.AbelianHeights.ExplicitInequalities
