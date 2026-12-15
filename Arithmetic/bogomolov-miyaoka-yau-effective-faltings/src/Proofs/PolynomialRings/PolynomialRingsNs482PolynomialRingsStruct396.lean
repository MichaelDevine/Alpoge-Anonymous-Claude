import Proofs.CoreArithmetic.PolynomialRingsNs482ArtinGaloisNs440
import Proofs.PolynomialRings.PolynomialRingsNs1452PolynomialRings204
import Proofs.PolynomialRings.PolynomialRingsNs1290ArtinGaloisEq

noncomputable section

open MvPolynomial

namespace Arithmetic2.MilnorWood.PolynomialRingsNs482
open PolynomialRingsNs1452 PolynomialRingsNs1290

namespace PolynomialRingsNs164

abbrev PolynomialRingsStruct396 : Type := Fin 3 ⊕ (Fin 3 →₀ ℕ)

abbrev CoreArithmeticNs46 : Type := MvPolynomial PolynomialRingsStruct396 ℤ

def wittSubspaceDef_876 (i : Fin 3) : Fin 3 → CoreArithmeticNs46 := fun j => if j = i then 1 else X (Sum.inl j)

def idealSumDef_2 (δ : ℕ) : PolynomialRingsNs232 CoreArithmeticNs46 :=
  ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (X (Sum.inr m))

def idealDerivDef (i : Fin 3) (δ : ℕ) : Ideal CoreArithmeticNs46 :=
  Ideal.span (insert (eval (wittSubspaceDef_876 i) (idealSumDef_2 δ))
    (Set.range fun j => eval (wittSubspaceDef_876 i) (pderiv j (idealSumDef_2 δ))))

def specialize {R : Type} [CommRing R] (G : PolynomialRingsNs232 R) (x : Fin 3 → R) : CoreArithmeticNs46 →+* R :=
  eval₂Hom (Int.castRingHom R) (Sum.elim x fun m => G.coeff m)

private theorem deg_iff_lem_6 {δ : ℕ} {m : Fin 3 →₀ ℕ} :
    m ∈ Finset.finsuppAntidiag Finset.univ δ ↔ m.degree = δ := by
  simp [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]

private theorem coeff_sum_mem_lem_4 {R : Type} [CommRing R] {δ : ℕ} {P : PolynomialRingsNs232 R}
    (hP : P.IsHomogeneous δ) :
    ∑ m ∈ Finset.finsuppAntidiag Finset.univ δ, monomial m (P.coeff m) = P := by
  conv_rhs => rw [P.as_sum]
  symm
  apply Finset.sum_subset
  · intro m hm
    rw [deg_iff_lem_6]
    by_contra h
    exact (mem_support_iff.mp hm) (hP.coeff_eq_zero h)
  · intro m _ hm
    rw [notMem_support_iff.mp hm, monomial_zero]

private theorem polynomial_rings_eq_of_coeff_deg_lem {R : Type} [CommRing R] {δ : ℕ} (φ : CoreArithmeticNs46 →+* R) {P : PolynomialRingsNs232 R}
    (hP : P.IsHomogeneous δ) (hφ : ∀ m, m.degree = δ → φ (X (Sum.inr m)) = P.coeff m) :
    map φ (idealSumDef_2 δ) = P := by
  conv_rhs => rw [← coeff_sum_mem_lem_4 hP]
  simp only [idealSumDef_2, map_sum, map_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [hφ m (deg_iff_lem_6.mp hm)]

private theorem coeff_eq_of_deg_lem_2 {δ : ℕ} {m : Fin 3 →₀ ℕ} (hm : m.degree = δ) :
    (idealSumDef_2 δ).coeff m = X (Sum.inr m) := by
  classical
  rw [idealSumDef_2, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  simp [deg_iff_lem_6.mpr hm]

private theorem polynomial_rings_eq_lem_3414 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : PolynomialRingsNs232 R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem polynomial_rings_eq_lem_4718 {R : Type} [CommRing R] {δ : ℕ} {G : PolynomialRingsNs232 R} (x : Fin 3 → R)
    (hG : G.IsHomogeneous δ) : map (specialize G x) (idealSumDef_2 δ) = G :=
  polynomial_rings_eq_of_coeff_deg_lem _ hG fun m _ => by simp [specialize]

theorem polynomial_rings_eq_lem_2300 {R : Type} [CommRing R] {i : Fin 3} (G : PolynomialRingsNs232 R) {x : Fin 3 → R}
    (hx : x i = 1) (p : PolynomialRingsNs232 CoreArithmeticNs46) :
    specialize G x (eval (wittSubspaceDef_876 i) p) = eval x (map (specialize G x) p) := by
  have hc : specialize G x ∘ wittSubspaceDef_876 i = x := by
    funext j
    by_cases h : j = i
    · subst h; simp [wittSubspaceDef_876, hx]
    · simp [wittSubspaceDef_876, h, specialize]
  rw [polynomial_rings_eq_lem_3414, hc]

def matrixMatrixDef_8 (i : Fin 3) (δ : ℕ) : CoreArithmeticNs46 →+* CoreArithmeticNs46 :=
  eval₂Hom (Int.castRingHom CoreArithmeticNs46) (Sum.elim (fun j => X (Sum.inl j))
    fun m => X (Sum.inr m) - (polynomialRingsDef_204 i δ (idealSumDef_2 δ) (wittSubspaceDef_876 i)).coeff m)

theorem polynomial_rings_le_lem_1646 (δ : ℕ) : (idealSumDef_2 δ).IsHomogeneous δ :=
  IsHomogeneous.sum _ _ _ fun _ hm => isHomogeneous_monomial _ (deg_iff_lem_6.mp hm)

theorem polynomial_rings_eq_lem_6086 (i : Fin 3) {δ : ℕ} (hδ : 1 ≤ δ) :
    map (matrixMatrixDef_8 i δ) (idealSumDef_2 δ) = idealSumDef_2 δ - polynomialRingsDef_204 i δ (idealSumDef_2 δ) (wittSubspaceDef_876 i) :=
  polynomial_rings_eq_of_coeff_deg_lem _ ((polynomial_rings_le_lem_1646 δ).sub (polynomial_rings_prop_of_mvpoly_poly_lem_1030 i _ _ hδ)) fun m hm => by
    simp [matrixMatrixDef_8, coeff_eq_of_deg_lem_2 hm]

theorem polynomial_rings_eq_lem_2640 (i j : Fin 3) (δ : ℕ) : matrixMatrixDef_8 i δ (wittSubspaceDef_876 i j) = wittSubspaceDef_876 i j := by
  by_cases h : j = i
  · simp [wittSubspaceDef_876, h]
  · simp only [wittSubspaceDef_876, h, ↓reduceIte, matrixMatrixDef_8, coe_eval₂Hom, eval₂_X, Sum.elim_inl]

private theorem coeff_mem_lem_218 (i : Fin 3) (δ : ℕ) : matrixMatrixDef_8 i δ ∘ wittSubspaceDef_876 i = wittSubspaceDef_876 i := by
  funext j
  exact polynomial_rings_eq_lem_2640 i j δ

private theorem coeff_mem_lem_26 (i : Fin 3) (δ : ℕ) (m : Fin 3 →₀ ℕ) :
    (polynomialRingsDef_204 i δ (idealSumDef_2 δ) (wittSubspaceDef_876 i)).coeff m ∈ idealDerivDef i δ := by
  have matrix_linear_le_lem_250 : ∀ p q : PolynomialRingsNs232 CoreArithmeticNs46, (p + q).coeff m = p.coeff m + q.coeff m := fun p q => by simp
  rw [polynomialRingsDef_204, matrix_linear_le_lem_250, coeff_sum]
  refine Ideal.add_mem _ ?_ (Ideal.sum_mem _ fun j _ => ?_)
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))
  · rw [coeff_C_mul]
    exact Ideal.mul_mem_right _ _
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩))

theorem mvpoly_poly_ideal_mem_lem_22 (i : Fin 3) (δ : ℕ) (p : CoreArithmeticNs46) : p - matrixMatrixDef_8 i δ p ∈ idealDerivDef i δ := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [matrixMatrixDef_8]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]
    exact Ideal.add_mem _ hp hq
  | mul_X p v hp =>
    rw [map_mul, show p * X v - matrixMatrixDef_8 i δ p * matrixMatrixDef_8 i δ (X v) =
      (p - matrixMatrixDef_8 i δ p) * X v + matrixMatrixDef_8 i δ p * (X v - matrixMatrixDef_8 i δ (X v)) by ring]
    refine Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ ?_)
    rcases v with j | m
    · simp [matrixMatrixDef_8]
    · simpa [matrixMatrixDef_8] using coeff_mem_lem_26 i δ m

theorem deriv_eq_lem_572 {i j k : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) (hj : j ≠ i) (hk : k ≠ i) :
    matrixMatrixDef_8 i δ (eval (wittSubspaceDef_876 i) (pderiv j (pderiv k (idealSumDef_2 δ)))) =
      eval (wittSubspaceDef_876 i) (pderiv j (pderiv k (idealSumDef_2 δ))) := by
  rw [polynomial_rings_eq_lem_3414, coeff_mem_lem_218, ← pderiv_map, ← pderiv_map, polynomial_rings_eq_lem_6086 i hδ, map_sub, map_sub,
    deriv_eq_zero_of_mvpoly_poly_lem_36 δ _ _ hj hk, sub_zero]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_24 {i : Fin 3} {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 1 ≤ δ)
    (hΔ : IsSuppCoeffSumIffPred δ Δ) : matrixMatrixDef_8 i δ (value_2 Δ (idealSumDef_2 δ)) = 0 := by
  rw [← artin_galois_eq_of_mvpoly_poly_lem_134, polynomial_rings_eq_lem_6086 i hδ]
  have hp : wittSubspaceDef_876 i i = 1 := by simp [wittSubspaceDef_876]
  exact polynomial_rings_eq_zero_of_mvpoly_poly_lem_174 hΔ _ (wittSubspaceDef_876 i) i
    ((polynomial_rings_le_lem_1646 δ).sub (polynomial_rings_prop_of_mvpoly_poly_lem_1030 i _ _ hδ)) hp
    (polynomial_rings_eq_zero_of_mvpoly_poly_lem_218 δ _ hp) fun k hk => deriv_eq_zero_of_mvpoly_poly_lem_32 δ _ hp hk

private def IsDerivNeZeroPred2 (i : Fin 3) (δ : ℕ) : PolynomialRingsNs232 ℤ := X i ^ (δ - 2) * (X (i + 1) ^ 2 + X (i + 2) ^ 2)

theorem deriv_ne_zero_lem_30 (i : Fin 3) {δ : ℕ} (hδ : 2 ≤ δ) :
    eval (wittSubspaceDef_876 i) (pderiv (i + 1) (pderiv (i + 1) (idealSumDef_2 δ))) *
        eval (wittSubspaceDef_876 i) (pderiv (i + 2) (pderiv (i + 2) (idealSumDef_2 δ))) -
      eval (wittSubspaceDef_876 i) (pderiv (i + 1) (pderiv (i + 2) (idealSumDef_2 δ))) *
        eval (wittSubspaceDef_876 i) (pderiv (i + 2) (pderiv (i + 1) (idealSumDef_2 δ))) ≠ 0 := by
  intro h
  let ψ : CoreArithmeticNs46 →+* ℤ := eval₂Hom (RingHom.id ℤ)
    (Sum.elim (fun _ => 0) fun m => (IsDerivNeZeroPred2 i δ).coeff m)
  have hT : (IsDerivNeZeroPred2 i δ).IsHomogeneous δ := by
    have h2 : δ = (δ - 2) + 2 := by omega
    rw [IsDerivNeZeroPred2]; conv_rhs => rw [h2]
    exact ((isHomogeneous_X_pow _ _).mul
      (((isHomogeneous_X_pow _ _)).add (isHomogeneous_X_pow _ _)))
  have mvpoly_poly_coeff_eq_lem_106 : map ψ (idealSumDef_2 δ) = IsDerivNeZeroPred2 i δ := polynomial_rings_eq_of_coeff_deg_lem ψ hT fun m _ => by simp [ψ]
  have matrix_linear_exists_lem_288 : ψ ∘ wittSubspaceDef_876 i = fun j => if j = i then 1 else 0 := by
    funext j; by_cases hj : j = i
    · simp [wittSubspaceDef_876, hj]
    · simp [wittSubspaceDef_876, hj, ψ]
  have key : ∀ j k, ψ (eval (wittSubspaceDef_876 i) (pderiv j (pderiv k (idealSumDef_2 δ)))) =
      eval (fun l => if l = i then 1 else 0) (pderiv j (pderiv k (IsDerivNeZeroPred2 i δ))) := by
    intro j k
    rw [polynomial_rings_eq_lem_3414, matrix_linear_exists_lem_288, ← pderiv_map, ← pderiv_map, mvpoly_poly_coeff_eq_lem_106]
  have e := congrArg ψ h
  rw [map_sub, map_mul, map_mul, key, key, key, key, map_zero] at e
  have h1 : i + 1 ≠ i := by fin_cases i <;> decide
  have h2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  simp [IsDerivNeZeroPred2, Derivation.leibniz, Derivation.leibniz_pow, pderiv_X, h1, h2, h12,
    h1.symm, h2.symm, h12.symm] at e

theorem deriv_sum_exists_lem_2 {i : Fin 3} {δ : ℕ} {p : CoreArithmeticNs46} (hp : p ∈ idealDerivDef i δ) :
    ∃ (a : CoreArithmeticNs46) (b : Fin 3 → CoreArithmeticNs46), p = eval (wittSubspaceDef_876 i) (idealSumDef_2 δ) * a +
      ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (wittSubspaceDef_876 i) (pderiv j (idealSumDef_2 δ)) * b j := by
  obtain ⟨a, z, hz, rfl⟩ := Ideal.mem_span_insert.mp hp
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hz
  have hi : wittSubspaceDef_876 i i = 1 := by simp [wittSubspaceDef_876]
  have euler : eval (wittSubspaceDef_876 i) (pderiv i (idealSumDef_2 δ)) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      wittSubspaceDef_876 i j * eval (wittSubspaceDef_876 i) (pderiv j (idealSumDef_2 δ)) = δ * eval (wittSubspaceDef_876 i) (idealSumDef_2 δ) := by
    have e := congrArg (eval (wittSubspaceDef_876 i)) (polynomial_rings_le_lem_1646 δ).sum_X_mul_pderiv
    rw [map_sum, Fintype.sum_eq_add_sum_compl i, map_nsmul, nsmul_eq_mul] at e
    simp only [map_mul, eval_X, hi, one_mul] at e
    exact e
  refine ⟨a + c i * δ, fun j => c j - c i * wittSubspaceDef_876 i j, ?_⟩
  have hs : ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), eval (wittSubspaceDef_876 i) (pderiv j (idealSumDef_2 δ)) *
      (c j - c i * wittSubspaceDef_876 i j) = ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), c j * eval (wittSubspaceDef_876 i) (pderiv j (idealSumDef_2 δ)) -
      c i * ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), wittSubspaceDef_876 i j * eval (wittSubspaceDef_876 i) (pderiv j (idealSumDef_2 δ)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Fintype.sum_eq_add_sum_compl i, hs]
  linear_combination (c i) * euler

end PolynomialRingsNs164

end Arithmetic2.MilnorWood.PolynomialRingsNs482
