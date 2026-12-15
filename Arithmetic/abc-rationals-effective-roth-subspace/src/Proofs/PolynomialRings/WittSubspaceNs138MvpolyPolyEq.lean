import Proofs.WittSubspace.WittSubspaceNs138Poly94

section

namespace ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private lemma mvpoly_poly_eq_lem_774 {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem polynomial_rings_eq_lem_6632 : IsMvpolyPolyPrimeNeZeroPred6 := by
  classical
  intro p _ K _ ι n e m D q _ hq
  obtain ⟨b, hb⟩ := ne_zero_iff.mp hq
  let Φ : WittSubspaceNs940.WittMvpolyPolyStruct12 K (m + 1) ι →ₐ[K] WittSubspaceNs940.mvpolyPolyDef_128 (MvPolynomial (Fin n) K)
      n m :=
    aeval fun v => if h : (v.1.2 : ℕ) = 0 then C (X (e v.1.1)) else
      X (e v.1.1, ⟨v.1.2 - 1, by have h' : v.1.2 < m + 1 := v.2; omega⟩)
  have hsum : ∀ b' : Fin n × Fin m →₀ ℕ,
      Φ (rename (fun i => polyDef_94 m (e.symm i)) (q.coeff b') *
        (∏ i, X (polyDef_94 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p
            i) b')) *
        ∏ v ∈ b'.support, X (mvpolyPolyDef_342 m (e.symm v.1, v.2)) ^ b' v) =
      C (q.coeff b' * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b')) *
          monomial b' 1 := by
    intro b'
    have h1 : Φ (rename (fun i => polyDef_94 m (e.symm i)) (q.coeff b')) = C (q.coeff b') := by
      simp only [Φ, aeval_rename]
      convert mvpoly_poly_eq_lem_774 (τ := Fin n × Fin m) (q.coeff b') using 2
      congr 1
      funext i
      change C (X (e (e.symm i))) = C (X i)
      rw [e.apply_symm_apply]
    have h2 : Φ (∏ i, X (polyDef_94 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight
        (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b')) =
        C (∏ i, X i ^ (D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b')) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow]
      congr 1
      simp only [Φ]
      rw [aeval_X]
      simp [polyDef_94]
    have h3 :
        Φ (∏ v ∈ b'.support, X (mvpolyPolyDef_342 m (e.symm v.1, v.2)) ^ b' v) = monomial b' 1 := by
      rw [← prod_X_pow_eq_monomial]
      simp only [Φ, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [mvpolyPolyDef_342]
    rw [map_mul, map_mul, h1, h2, h3, map_mul]
  intro h0
  have key : (Φ (mvpolyPolyDef_234 p K e m D q)).coeff b =
      q.coeff b * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (WittSubspaceNs940.IsWittPrimeMonoLePred p i) b) := by
    unfold mvpolyPolyDef_234
    rw [map_sum, coeff_sum, Finset.sum_eq_single b]
    · rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b' _ coeff_ne_zero_of_val_lem
      rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h coeff_ne_zero_of_val_lem, mul_zero]
    · intro hb'
      exact absurd (mem_support_iff.mpr hb) hb'
  rw [h0, map_zero, coeff_eq_of_mvpoly_poly_lem_16] at key
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)) key.symm

end ExplicitBounds.PolynomialRingsNs1930.WittSubspaceNs138
