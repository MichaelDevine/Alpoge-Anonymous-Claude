import Proofs.WittVector.WittMvpolyMatrix63

section

namespace aux_sym_4781.aux_sym_9190.AuxNs896
open MvPolynomial aux_sym_6310 aux_sym_4249.AuxNs4096.aux_sym_9450

private lemma mvpoly_aeval_eq_lem_38 {K σ τ : Type} [Field K] (c : MvPolynomial σ K) :
    aeval (fun i => (C (X i) : MvPolynomial τ (MvPolynomial σ K))) c = C c := by
  induction c using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.algebraMap_apply]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf]

theorem aux_lem_29770 : mvpolyPrimeFinsuppDef := by
  classical
  intro p _ K _ ι n e m D q _ hq
  obtain ⟨b, hb⟩ := ne_zero_iff.mp hq
  let Φ : aux_sym_8528.auxDef_4972 K (m + 1) ι →ₐ[K] aux_sym_8528.mvpolyDef_24 (MvPolynomial (Fin n) K)
      n m :=
    aeval fun v => if h : (v.1.2 : ℕ) = 0 then C (X (e v.1.1)) else
      X (e v.1.1, ⟨v.1.2 - 1, by have h' : v.1.2 < m + 1 := v.2; omega⟩)
  have hsum : ∀ b' : Fin n × Fin m →₀ ℕ,
      Φ (rename (fun i => auxDef_8925 m (e.symm i)) (q.coeff b') *
        (∏ i, X (auxDef_8925 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p
            i) b')) *
        ∏ v ∈ b'.support, X (auxDef_3207 m (e.symm v.1, v.2)) ^ b' v) =
      C (q.coeff b' * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b')) *
          monomial b' 1 := by
    intro b'
    have h1 : Φ (rename (fun i => auxDef_8925 m (e.symm i)) (q.coeff b')) = C (q.coeff b') := by
      simp only [Φ, aeval_rename]
      convert mvpoly_aeval_eq_lem_38 (τ := Fin n × Fin m) (q.coeff b') using 2
      congr 1
      funext i
      change C (X (e (e.symm i))) = C (X i)
      rw [e.apply_symm_apply]
    have h2 : Φ (∏ i, X (auxDef_8925 m (e.symm i)) ^ (D * p ^ m - Finsupp.weight
        (aux_sym_8528.auxDef_4189 p i) b')) =
        C (∏ i, X i ^ (D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b')) := by
      rw [map_prod, map_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, map_pow]
      congr 1
      simp only [Φ]
      rw [aeval_X]
      simp [auxDef_8925]
    have h3 :
        Φ (∏ v ∈ b'.support, X (auxDef_3207 m (e.symm v.1, v.2)) ^ b' v) = monomial b' 1 := by
      rw [← prod_X_pow_eq_monomial]
      simp only [Φ, map_prod, map_pow, aeval_X]
      refine Finset.prod_congr rfl fun v _ => ?_
      simp [auxDef_3207]
    rw [map_mul, map_mul, h1, h2, h3, map_mul]
  intro h0
  have key : (Φ (mvpolyCoeffFinsuppDef_2 p K e m D q)).coeff b =
      q.coeff b * ∏ i, X i ^ (D * p ^ m - Finsupp.weight (aux_sym_8528.auxDef_4189 p i) b) := by
    unfold mvpolyCoeffFinsuppDef_2
    rw [map_sum, coeff_sum, Finset.sum_eq_single b]
    · rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h), mul_one]
    · intro b' _ aux_sym_8036
      rw [hsum, coeff_C_mul, coeff_monomial, ite_eq_right_iff.mpr fun h => absurd h aux_sym_8036, mul_zero]
    · intro hb'
      exact absurd (mem_support_iff.mpr hb) hb'
  rw [h0, map_zero, aux_lem_572] at key
  exact mul_ne_zero hb (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (X_ne_zero i)) key.symm

end aux_sym_4781.aux_sym_9190.AuxNs896
