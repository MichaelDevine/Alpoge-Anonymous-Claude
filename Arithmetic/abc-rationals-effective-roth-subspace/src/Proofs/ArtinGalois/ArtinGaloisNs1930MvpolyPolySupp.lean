import Proofs.ArtinGalois.ArtinGaloisNs1930ModelCoreArithmeticNs2430

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {F : Type} [Field F]

def mvpolyPolySuppDef_58 (D : ℕ) (p : F[X]) : ArtinGaloisNs1316 F :=
  ∑ k ∈ p.support, MvPolynomial.monomial (Finsupp.single 0 (D - k) + Finsupp.single 1 k) (p.coeff k)

private def polynomialRingsDef_1234 (D k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 (D - k) + Finsupp.single 1 k

private lemma inj_eq_lem_392 (D k : ℕ) : polynomialRingsDef_1234 D k 1 = k := by
  simp [polynomialRingsDef_1234]

private lemma mvpoly_poly_inj_eq_lem_8 (D : ℕ) : Function.Injective (polynomialRingsDef_1234 D) := fun j k h => by
  simpa [inj_eq_lem_392] using congrArg (· 1) h

private lemma coeff_eq_lem_34 (D : ℕ) (p : F[X]) (k : ℕ) :
    (mvpolyPolySuppDef_58 D p).coeff (polynomialRingsDef_1234 D k) = p.coeff k := by
  classical
  rw [mvpolyPolySuppDef_58, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  change ∑ j ∈ p.support, (if polynomialRingsDef_1234 D j = polynomialRingsDef_1234 D k then p.coeff j else 0) = p.coeff k
  simp_rw [(mvpoly_poly_inj_eq_lem_8 D).eq_iff]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (Polynomial.notMem_support_iff.mp h).symm

private lemma coeff_eq_zero_lem_238 (D : ℕ) (p : F[X]) {m : Fin 2 →₀ ℕ}
    (hm : ∀ k, polynomialRingsDef_1234 D k ≠ m) : (mvpolyPolySuppDef_58 D p).coeff m = 0 := by
  classical
  rw [mvpolyPolySuppDef_58, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right_iff]
  exact fun h => absurd h (hm k)

private lemma supp_eq_lem_24 (D : ℕ) (p : F[X]) :
    (mvpolyPolySuppDef_58 D p).support = p.support.map ⟨polynomialRingsDef_1234 D, mvpoly_poly_inj_eq_lem_8 D⟩ := by
  ext m
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk, MvPolynomial.mem_support_iff,
    Polynomial.mem_support_iff]
  constructor
  · intro h
    by_contra coeff_ne_zero_of_val_lem
    simp only [not_exists, not_and] at coeff_ne_zero_of_val_lem
    refine h (coeff_eq_zero_lem_238 D p fun k hk => ?_)
    subst hk
    exact coeff_ne_zero_of_val_lem k (by rwa [coeff_eq_lem_34] at h) rfl
  · rintro ⟨k, hk, rfl⟩
    rwa [coeff_eq_lem_34]

theorem tot_deg_prop_of_mvpoly_poly_lem_6 {D : ℕ} {p : F[X]} (hp : p.natDegree ≤ D) :
    (mvpolyPolySuppDef_58 D p).IsHomogeneous D := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun k hk => MvPolynomial.isHomogeneous_monomial _ ?_
  have hk : k ≤ D := (Polynomial.le_natDegree_of_mem_supp k hk).trans hp
  rw [map_add, Finsupp.degree_single, Finsupp.degree_single, Nat.sub_add_cancel hk]

theorem mvpoly_poly_eq_lem_2236 {S : Type} [CommRing S] (φ : F →+* S) (t : S) (D : ℕ) (p : F[X]) :
    MvPolynomial.eval₂Hom φ ![1, t] (mvpolyPolySuppDef_58 D p) = p.eval₂ φ t := by
  rw [mvpolyPolySuppDef_58, map_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _)]
  simp

theorem supp_coeff_sum_mem_lem_6 [NumberField F] (D : ℕ) (p : F[X]) :
    hP_2 (mvpolyPolySuppDef_58 D p) = ∑ k ∈ p.support, AbcStatement.ht (p.coeff k) := by
  rw [hP_2, supp_eq_lem_24, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, coeff_eq_lem_34]

end ExplicitBounds.ArtinGaloisNs1930
