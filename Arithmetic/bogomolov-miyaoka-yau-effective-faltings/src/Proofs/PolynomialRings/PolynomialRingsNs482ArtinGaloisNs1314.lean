import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.WittSubspaceTowerNsDerivEqMvpoly
import Proofs.PolynomialRings.PolynomialRingsNs1452PolynomialRings204
import Proofs.PolynomialRings.PolynomialRingsNs1290ArtinGaloisEq
import Proofs.PolynomialRings.PolynomialRingsNs482PolynomialRingsStruct396

noncomputable section

open MvPolynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open WittSubspaceTowerNs PolynomialRingsNs1452 PolynomialRingsNs1290 PolynomialRingsNs164

namespace PolynomialRingsNs358

abbrev ArtinGaloisNs1314 : Type := MvPolynomial (Option PolynomialRingsStruct396) ℤ

def polynomialRingsDef_382 (i : Fin 3) (δ : ℕ) : PolynomialRingsNs232 ArtinGaloisNs1314 :=
  map (rename (some : PolynomialRingsStruct396 → Option PolynomialRingsStruct396)).toRingHom (idealSumDef_2 δ - polynomialRingsDef_204 i δ (idealSumDef_2 δ) (wittSubspaceDef_876 i))

def polynomialRingsDef_1070 (i : Fin 3) (u : Fin 3 → ℤ) : Fin 3 → ArtinGaloisNs1314 :=
  fun j => rename some (wittSubspaceDef_876 i j) + X none * (u j : ArtinGaloisNs1314)

def IsSumEqZeroPred6 (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) : CoreArithmeticNs46 →+* ArtinGaloisNs1314 :=
  eval₂Hom (Int.castRingHom ArtinGaloisNs1314) (Sum.elim (fun j => X (some (Sum.inl j)))
    fun m => rename some (matrixMatrixDef_8 i δ (X (Sum.inr m))) - (polynomialRingsDef_204 i δ (polynomialRingsDef_382 i δ) (polynomialRingsDef_1070 i u)).coeff m)

private lemma polynomial_rings_eq_lem_3414 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map, MvPolynomial.eval, coe_eval₂Hom, eval₂_comp_left, RingHom.comp_id]

private lemma coeff_eq_of_deg_lem_2 (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (idealSumDef_2 δ).coeff m = if m ∈ Finset.finsuppAntidiag Finset.univ δ then X (Sum.inr m) else 0 := by
  simp [idealSumDef_2, coeff_monomial]

private lemma coeff_eq_zero_of_mvpoly_poly_lem_30 {A : Type} [CommRing A] {δ : ℕ} {p : MvPolynomial (Fin 3) A}
    (hp : p.IsHomogeneous δ) {m : Fin 3 →₀ ℕ} (hm : m ∉ Finset.finsuppAntidiag Finset.univ δ) :
    p.coeff m = 0 := by
  apply hp.coeff_eq_zero
  intro h
  apply hm
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, by simp⟩
  rw [← h, Finsupp.degree_eq_sum]

private lemma polynomial_rings_eq_lem_424 (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) :
    (IsSumEqZeroPred6 i δ u : CoreArithmeticNs46 → ArtinGaloisNs1314) ∘ wittSubspaceDef_876 i = fun j => rename some (wittSubspaceDef_876 i j) := by
  funext j
  by_cases h : j = i <;> simp [wittSubspaceDef_876, h, IsSumEqZeroPred6]

private lemma polynomial_rings_eq_lem_6958 {i : Fin 3} {u : Fin 3 → ℤ} (hu : u i = 0) : polynomialRingsDef_1070 i u i = 1 := by
  simp [polynomialRingsDef_1070, wittSubspaceDef_876, hu]

private lemma polynomial_rings_eq_lem_136 (i : Fin 3) (u : Fin 3 → ℤ) :
    polynomialRingsDef_1070 i u = (fun j => rename some (wittSubspaceDef_876 i j)) + (X none : ArtinGaloisNs1314) • fun j => (u j : ArtinGaloisNs1314) := by
  funext j
  simp [polynomialRingsDef_1070]

private lemma polynomial_rings_eq_zero_lem_178 (i : Fin 3) (δ : ℕ) :
    eval (fun j => rename some (wittSubspaceDef_876 i j)) (polynomialRingsDef_382 i δ) = 0 := by
  have h := polynomial_rings_eq_lem_3414 (rename (some : PolynomialRingsStruct396 → Option PolynomialRingsStruct396)).toRingHom (wittSubspaceDef_876 i)
    (idealSumDef_2 δ - polynomialRingsDef_204 i δ (idealSumDef_2 δ) (wittSubspaceDef_876 i))
  rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_218 δ (idealSumDef_2 δ) (by simp [wittSubspaceDef_876]), map_zero] at h
  exact h.symm

private lemma deriv_eq_zero_lem_144 {i k : Fin 3} (δ : ℕ) (hk : k ≠ i) :
    eval (fun j => rename some (wittSubspaceDef_876 i j)) (pderiv k (polynomialRingsDef_382 i δ)) = 0 := by
  have h := polynomial_rings_eq_lem_3414 (rename (some : PolynomialRingsStruct396 → Option PolynomialRingsStruct396)).toRingHom (wittSubspaceDef_876 i)
    (pderiv k (idealSumDef_2 δ - polynomialRingsDef_204 i δ (idealSumDef_2 δ) (wittSubspaceDef_876 i)))
  rw [deriv_eq_zero_of_mvpoly_poly_lem_32 δ (idealSumDef_2 δ) (by simp [wittSubspaceDef_876]) hk, map_zero, ← pderiv_map] at h
  exact h.symm

private lemma polynomial_rings_le_lem_1764 (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) : (polynomialRingsDef_382 i δ).IsHomogeneous δ :=
  ((polynomial_rings_le_lem_1646 δ).sub (polynomial_rings_prop_of_mvpoly_poly_lem_1030 i _ _ hδ)).map _

theorem polynomial_rings_eq_lem_4018 {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) :
    map (IsSumEqZeroPred6 i δ u) (idealSumDef_2 δ) =
      polynomialRingsDef_382 i δ - polynomialRingsDef_204 i δ (polynomialRingsDef_382 i δ) (polynomialRingsDef_1070 i u) := by
  ext m
  have hB : (polynomialRingsDef_382 i δ).coeff m = rename some ((idealSumDef_2 δ).coeff m -
      (polynomialRingsDef_204 i δ (idealSumDef_2 δ) (wittSubspaceDef_876 i)).coeff m) := by
    simp [polynomialRingsDef_382, coeff_map]
  rw [coeff_map, coeff_sub, hB, coeff_eq_of_deg_lem_2]
  split_ifs with hm
  · simp [IsSumEqZeroPred6, matrixMatrixDef_8]
  · rw [coeff_eq_zero_of_mvpoly_poly_lem_30 (polynomial_rings_prop_of_mvpoly_poly_lem_1030 _ _ _ hδ) hm,
      coeff_eq_zero_of_mvpoly_poly_lem_30 (polynomial_rings_prop_of_mvpoly_poly_lem_1030 _ _ _ hδ) hm]
    simp

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_132 {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : IsSuppCoeffSumIffPred δ Δ) {u : Fin 3 → ℤ} (hu : u i = 0) : IsSumEqZeroPred6 i δ u (value_2 Δ (idealSumDef_2 δ)) = 0 := by
  rw [← artin_galois_eq_of_mvpoly_poly_lem_134, polynomial_rings_eq_lem_4018 hδ]
  exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_174 hΔ _ (polynomialRingsDef_1070 i u) i
    ((polynomial_rings_le_lem_1764 i hδ).sub (polynomial_rings_prop_of_mvpoly_poly_lem_1030 i _ _ hδ)) (polynomial_rings_eq_lem_6958 hu)
    (polynomial_rings_eq_zero_of_mvpoly_poly_lem_218 δ _ (polynomial_rings_eq_lem_6958 hu)) fun k hk => deriv_eq_zero_of_mvpoly_poly_lem_32 δ _ (polynomial_rings_eq_lem_6958 hu) hk

private lemma ideal_mem_lem_222 {i : Fin 3} (u : Fin 3 → ℤ) (p : PolynomialRingsNs232 ArtinGaloisNs1314)
    (hp : eval (fun j => rename some (wittSubspaceDef_876 i j)) p = 0) :
    eval (polynomialRingsDef_1070 i u) p ∈ Ideal.span {(X none : ArtinGaloisNs1314)} := by
  have h := ideal_mem_of_mvpoly_poly_lem_10 p (fun j => rename some (wittSubspaceDef_876 i j)) (fun j => (u j : ArtinGaloisNs1314)) (X none)
  rwa [← polynomial_rings_eq_lem_136, hp, sub_zero] at h

theorem ideal_mem_lem_260 (i : Fin 3) (δ : ℕ) (u : Fin 3 → ℤ) (p : CoreArithmeticNs46) :
    IsSumEqZeroPred6 i δ u p - rename some (matrixMatrixDef_8 i δ p) ∈ Ideal.span {(X none : ArtinGaloisNs1314)} := by
  set J : Ideal ArtinGaloisNs1314 := Ideal.span {(X none : ArtinGaloisNs1314)}
  have hcoeff : ∀ m, (polynomialRingsDef_204 i δ (polynomialRingsDef_382 i δ) (polynomialRingsDef_1070 i u)).coeff m ∈ J := by
    intro m
    rw [polynomialRingsDef_204, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul]
    simp only [MvPolynomial.coeff_C_mul]
    refine J.add_mem (J.mul_mem_right _ (ideal_mem_lem_222 u _ (polynomial_rings_eq_zero_lem_178 i δ)))
      (J.sum_mem fun j hj => J.mul_mem_right _ (ideal_mem_lem_222 u _ ?_))
    exact deriv_eq_zero_lem_144 δ (by simpa using hj)
  have key : (Ideal.Quotient.mk J).comp (IsSumEqZeroPred6 i δ u) =
      (Ideal.Quotient.mk J).comp (((rename (some : PolynomialRingsStruct396 → Option PolynomialRingsStruct396)).toRingHom).comp (matrixMatrixDef_8 i δ)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · rintro (j | m)
      · simp [IsSumEqZeroPred6, matrixMatrixDef_8]
      · simp only [RingHom.comp_apply]
        rw [Ideal.Quotient.eq]
        simpa [IsSumEqZeroPred6, matrixMatrixDef_8] using J.neg_mem (hcoeff m)
  have := congrArg (fun f => f p) key
  simp only [RingHom.comp_apply] at this
  rw [← Ideal.Quotient.eq]
  simpa using this

theorem deriv_sum_eq_lem_54 {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    IsSumEqZeroPred6 i δ u (eval (wittSubspaceDef_876 i) (idealSumDef_2 δ)) = - eval (polynomialRingsDef_1070 i u) (polynomialRingsDef_382 i δ) +
      X none * ∑ j, (u j : ArtinGaloisNs1314) * eval (polynomialRingsDef_1070 i u) (pderiv j (polynomialRingsDef_382 i δ)) := by
  rw [polynomial_rings_eq_lem_3414, polynomial_rings_eq_lem_424, polynomial_rings_eq_lem_4018 hδ, map_sub, polynomial_rings_eq_zero_lem_178, deriv_sum_mem_of_mvpoly_poly_lem_8,
    ← Finset.sum_compl_add_sum {i}]
  simp only [Finset.sum_singleton, hu, Int.cast_zero, zero_mul, add_zero, Finset.mul_sum]
  have h1 : rename some (wittSubspaceDef_876 i i) = (1 : ArtinGaloisNs1314) := by simp [wittSubspaceDef_876]
  rw [h1, one_pow, mul_one]
  have h2 : ∀ j, rename some (wittSubspaceDef_876 i j) - polynomialRingsDef_1070 i u j * 1 = -(X none * (u j : ArtinGaloisNs1314)) := by
    intro j; simp [polynomialRingsDef_1070]
  simp only [one_pow, one_mul, h2]
  rw [zero_sub, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem deriv_eq_lem_328 {i k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (u : Fin 3 → ℤ) (hk : k ≠ i) :
    IsSumEqZeroPred6 i δ u (eval (wittSubspaceDef_876 i) (pderiv k (idealSumDef_2 δ))) =
      - eval (polynomialRingsDef_1070 i u) (pderiv k (polynomialRingsDef_382 i δ)) := by
  rw [polynomial_rings_eq_lem_3414, polynomial_rings_eq_lem_424, ← pderiv_map, polynomial_rings_eq_lem_4018 hδ, map_sub, map_sub,
    deriv_eq_zero_lem_144 δ hk, deriv_eq_of_mvpoly_poly_lem_8 δ _ _ _ hk]
  simp [wittSubspaceDef_876]

end PolynomialRingsNs358

end Arithmetic2.MilnorWood.PolynomialRingsNs482
