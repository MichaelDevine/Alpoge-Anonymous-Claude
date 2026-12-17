module
public import Proofs.Measure.MeasureMvpolyPoly9

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

variable {ι : Type} {d : ℕ}

private lemma aux_eq_lem_8128 (𝒢 : AuxNs6719 ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.aux_sym_313 x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, AuxNs6719.aux_sym_313]

private lemma aeval_eval_eq_of_mvpoly_lem_50 (𝒢 : AuxNs6719 ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = auxDef_8561 E (𝒢.aux_sym_313 x) (eval x q) := by
  rw [auxDef_8561, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.aux_sym_313 x) from
      RingHom.ext fun R => aux_eq_lem_8128 𝒢 x R]

private lemma eval_eq_zero_of_mvpoly_complex_lem_8 {P : Ideal (MvPolynomial ι ℂ)} {x : ι → ℂ}
    (hx : x ∈ zeroLocus ℂ P) {p : MvPolynomial ι ℂ} (hp : p ∈ P) : eval x p = 0 := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using hx p hp

private lemma aux_mem_lem_775 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)} (hP : P.IsPrime)
    (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) : q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma aux_lem_25432 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)} (hP : P.IsPrime)
    (𝒢 : AuxNs6719 ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, auxDef_8561 E (𝒢.aux_sym_313 x) (x i) = 0)
    (q : MvPolynomial ι ℂ) :
    letI : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
      ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom).toAlgebra
    IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q) := by
  let : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom).toAlgebra
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, hE, h_step_9502⟩ := hint i
    refine ⟨E, hE, ?_⟩
    have hmem : E.eval₂ (aeval 𝒢.coord).toRingHom (X i) ∈ P :=
      aux_mem_lem_775 hP _ fun x hx => by rw [aeval_eval_eq_of_mvpoly_lem_50, eval_X]; exact h_step_9502 x hx
    have h1 := (Ideal.Quotient.eq_zero_iff_mem).2 hmem
    rw [Polynomial.hom_eval₂] at h1
    exact h1
  induction q using MvPolynomial.induction_on with
  | C c =>
    have : Ideal.Quotient.mk P (C c) =
        algebraMap (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) (C c) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [this]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)

public theorem aux_lem_717 : mvpolyIdealComplexDef_55 := by
  intro ι _ P h d 𝒢 hP hpres g hg
  have := hP
  let : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom).toAlgebra
  obtain ⟨Q, h_step_30683, hQ⟩ := aux_lem_25432 hP 𝒢 hpres.2.2.2.2.1 g
  have hg' : Ideal.Quotient.mk P g ≠ 0 := fun h0 => hg (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨q, hQq, h_step_22107⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q h_step_30683.ne_zero 0
  have aux_sym_2439 : q.coeff 0 ≠ 0 := by
    intro h0
    apply h_step_22107
    simpa [Polynomial.X_dvd_iff] using h0
  have h_step_21268 : q.eval₂ ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom)
      (Ideal.Quotient.mk P g) = 0 := by
    have h2 : Q.eval₂ ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom)
        (Ideal.Quotient.mk P g) = 0 := hQ
    rw [hQq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, map_zero, sub_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hg')
  rw [← Polynomial.hom_eval₂] at h_step_21268
  have hmem := Ideal.Quotient.eq_zero_iff_mem.1 h_step_21268
  refine ⟨q.coeff 0, aux_sym_2439, fun x hx hgx => ?_⟩
  have h3 := eval_eq_zero_of_mvpoly_complex_lem_8 hx hmem
  rw [Polynomial.hom_eval₂, hgx, Polynomial.eval₂_at_zero] at h3
  exact (aux_eq_lem_8128 𝒢 x _).symm.trans h3

end aux_sym_5167.aux_sym_6953
