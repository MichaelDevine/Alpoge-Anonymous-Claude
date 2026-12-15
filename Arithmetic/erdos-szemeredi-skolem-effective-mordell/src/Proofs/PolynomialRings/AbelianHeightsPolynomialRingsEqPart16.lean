module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPoly954

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial

variable {ι : Type} {d : ℕ}

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_672 (𝒢 : PolynomialRingsNs2284 ι d) (x : ι → ℂ) (R : MvPolynomial (Fin d) ℂ) :
    eval x (aeval 𝒢.coord R) = eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) R := by
  induction R using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp, PolynomialRingsNs2284.combinatorics_graph_eq_of_finrank_lem]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_854 (𝒢 : PolynomialRingsNs2284 ι d) (x : ι → ℂ) (q : MvPolynomial ι ℂ)
    (E : Polynomial (MvPolynomial (Fin d) ℂ)) :
    eval x (E.eval₂ (aeval 𝒢.coord).toRingHom q) = mvpolyPolyMvpolyDef_266 E (𝒢.combinatorics_graph_eq_of_finrank_lem x) (eval x q) := by
  rw [mvpolyPolyMvpolyDef_266, Polynomial.eval_map, Polynomial.hom_eval₂,
    show (eval x).comp (aeval 𝒢.coord).toRingHom = eval (𝒢.combinatorics_graph_eq_of_finrank_lem x) from
      RingHom.ext fun R => polynomial_rings_eq_of_mvpoly_poly_lem_672 𝒢 x R]

private lemma polynomial_rings_eq_zero_of_mvpoly_poly_lem_54 {P : Ideal (MvPolynomial ι ℂ)} {x : ι → ℂ}
    (hx : x ∈ zeroLocus ℂ P) {p : MvPolynomial ι ℂ} (hp : p ∈ P) : eval x p = 0 := by
  simpa [MvPolynomial.coe_aeval_eq_eval] using hx p hp

private lemma polynomial_rings_mem_of_mvpoly_poly_lem_68 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)} (hP : P.IsPrime)
    (q : MvPolynomial ι ℂ) (hq : ∀ x ∈ zeroLocus ℂ P, eval x q = 0) : q ∈ P := by
  have : q ∈ vanishingIdeal ℂ (zeroLocus ℂ P) := by
    rw [mem_vanishingIdeal_iff]
    intro x hx
    simpa [MvPolynomial.coe_aeval_eq_eval] using hq x hx
  rwa [vanishingIdeal_zeroLocus_eq_radical, hP.radical] at this

private lemma mvpoly_poly_prop_lem_292 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)} (hP : P.IsPrime)
    (𝒢 : PolynomialRingsNs2284 ι d)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, mvpolyPolyMvpolyDef_266 E (𝒢.combinatorics_graph_eq_of_finrank_lem x) (x i) = 0)
    (q : MvPolynomial ι ℂ) :
    letI : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
      ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom).toAlgebra
    IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P q) := by
  let : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom).toAlgebra
  have hX : ∀ i, IsIntegral (MvPolynomial (Fin d) ℂ) (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, hE, h_step_hyp_10822⟩ := hint i
    refine ⟨E, hE, ?_⟩
    have hmem : E.eval₂ (aeval 𝒢.coord).toRingHom (X i) ∈ P :=
      polynomial_rings_mem_of_mvpoly_poly_lem_68 hP _ fun x hx => by rw [polynomial_rings_eq_of_mvpoly_poly_lem_854, eval_X]; exact h_step_hyp_10822 x hx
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

public theorem polynomial_rings_eq_lem_134 : MvpolyPolyIdealStruct140 := by
  intro ι _ P h d 𝒢 hP hpres g hg
  have := hP
  let : Algebra (MvPolynomial (Fin d) ℂ) (MvPolynomial ι ℂ ⧸ P) :=
    ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom).toAlgebra
  obtain ⟨Q, h_eq_hyp_5318, hQ⟩ := mvpoly_poly_prop_lem_292 hP 𝒢 hpres.2.2.2.2.1 g
  have hg' : Ideal.Quotient.mk P g ≠ 0 := fun h0 => hg (Ideal.Quotient.eq_zero_iff_mem.1 h0)
  obtain ⟨q, hQq, h_dvd_hyp_104⟩ :=
    Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q h_eq_hyp_5318.ne_zero 0
  have polynomial_rings_eq_lem_1442 : q.coeff 0 ≠ 0 := by
    intro h0
    apply h_dvd_hyp_104
    simpa [Polynomial.X_dvd_iff] using h0
  have h_step_hyp_23992 : q.eval₂ ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom)
      (Ideal.Quotient.mk P g) = 0 := by
    have h2 : Q.eval₂ ((Ideal.Quotient.mk P).comp (aeval 𝒢.coord).toRingHom)
        (Ideal.Quotient.mk P g) = 0 := hQ
    rw [hQq, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C, map_zero, sub_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero _ hg')
  rw [← Polynomial.hom_eval₂] at h_step_hyp_23992
  have hmem := Ideal.Quotient.eq_zero_iff_mem.1 h_step_hyp_23992
  refine ⟨q.coeff 0, polynomial_rings_eq_lem_1442, fun x hx hgx => ?_⟩
  have h3 := polynomial_rings_eq_zero_of_mvpoly_poly_lem_54 hx hmem
  rw [Polynomial.hom_eval₂, hgx, Polynomial.eval₂_at_zero] at h3
  exact (polynomial_rings_eq_of_mvpoly_poly_lem_672 𝒢 x _).symm.trans h3

end Arithmetic2.AbelianHeights
