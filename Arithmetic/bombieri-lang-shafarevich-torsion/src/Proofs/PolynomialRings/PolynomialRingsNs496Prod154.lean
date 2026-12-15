module
public import Proofs.MatrixLinear.PolynomialRingsNs496MatrixLinearEq

@[expose] public section

namespace Arithmetic2.V.PolynomialRingsNs496

open MvPolynomial AbcStatement

variable {k : ℕ}

noncomputable def prodDef_154 (i : Fin (k + 2)) : MvpolyPolyStruct318 k :=
  mvpolyPolyDef_540 k i / ∏ j, mvpolyPolyDef_540 k j

theorem polynomial_rings_mem_lem_478 (b i : Fin (k + 2)) :
    mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b ∈ (artinGaloisDef_110 k).artin_galois_eq_lem_7100 b :=
  Algebra.subset_adjoin ⟨i, rfl⟩

theorem polynomial_rings_prop_of_prime_lem_56 {b : Fin (k + 2)} {q : PrimeSpectrum ((artinGaloisDef_110 k).artin_galois_eq_lem_7100 b)}
    {y : MvpolyPolyStruct318 k} (h : y ∈ (artinGaloisDef_110 k).artin_galois_eq_lem_7100 b) : (artinGaloisDef_110 k).ArtinGaloisRegularNs b q y :=
  ⟨1, fun h1 => q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one), by
    change (1 : MvpolyPolyStruct318 k) * y ∈ _
    rw [one_mul]; exact h⟩

theorem prod_mem_lem_134 (b a l : Fin (k + 2)) :
    (∏ i, mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b) * (mvpolyPolyDef_540 k a / mvpolyPolyDef_540 k l) ∈
      (artinGaloisDef_110 k).artin_galois_eq_lem_7100 b := by
  have hl := sum_ne_zero_lem_6 k l
  have hb := sum_ne_zero_lem_6 k b
  have h : (∏ i, mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b) * (mvpolyPolyDef_540 k a / mvpolyPolyDef_540 k l) =
      (mvpolyPolyDef_540 k a / mvpolyPolyDef_540 k b) *
        ∏ i ∈ Finset.univ.erase l, mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b := by
    rw [← Finset.mul_prod_erase Finset.univ (fun i => mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b)
      (Finset.mem_univ l)]
    field_simp
  rw [h]
  exact mul_mem (polynomial_rings_mem_lem_478 b a) (Subalgebra.prod_mem _ fun i _ => polynomial_rings_mem_lem_478 b i)

theorem polynomial_rings_mem_lem_118 {b : Fin (k + 2)} {y z : MvpolyPolyStruct318 k} (h : y * z ∈ (artinGaloisDef_110 k).artin_galois_eq_lem_7100 b) :
    y ^ 1 * z ∈ (artinGaloisDef_110 k).artin_galois_eq_lem_7100 b := by
  rwa [pow_one]

theorem polynomial_rings_mem_lem_54 {b : Fin (k + 2)} {y z w : MvpolyPolyStruct318 k}
    (h : y * (w / z) ∈ (artinGaloisDef_110 k).artin_galois_eq_lem_7100 b) : y ^ 1 * (z / w)⁻¹ ∈ (artinGaloisDef_110 k).artin_galois_eq_lem_7100 b := by
  rwa [pow_one, inv_div]

theorem polynomial_rings_prop_of_prime_lem_26 (b : Fin (k + 2)) (q : PrimeSpectrum ((artinGaloisDef_110 k).artin_galois_eq_lem_7100 b)) (a l : Fin (k + 2)) :
    (artinGaloisDef_110 k).IsPrimeExistsPred4 b q (mvpolyPolyDef_540 k a / mvpolyPolyDef_540 k l) := by
  have hg : ∀ j : Fin (artinGaloisDef_110 k).r,
      @Eq (MvpolyPolyStruct318 k) (aeval (fun i => (artinGaloisDef_110 k).x i / (artinGaloisDef_110 k).x b) ((artinGaloisDef_110 k).g j))
        (∏ i, mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b) := by
    intro j
    change aeval (fun i => mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b) (mvpolyPolyProdDef_28 k) = _
    simp [mvpolyPolyProdDef_28]
  refine ⟨div_ne_zero (sum_ne_zero_lem_6 k a) (sum_ne_zero_lem_6 k l), fun j => ⟨1, ?_, ?_⟩⟩
  · apply polynomial_rings_prop_of_prime_lem_56
    rw [hg]
    exact polynomial_rings_mem_lem_118 (prod_mem_lem_134 b a l)
  · apply polynomial_rings_prop_of_prime_lem_56
    rw [hg]
    exact polynomial_rings_mem_lem_54 (prod_mem_lem_134 b l a)

noncomputable def prodDef_16 (o : Fin (k + 2)) : MvpolyPolyStruct318 k := (artinGaloisDef_110 k).matrixDetDef_90 (matrixLinearDef_478 k o)

theorem prod_eq_lem_112 (o : Fin (k + 2)) :
    prodDef_16 o = matrixLinearDef_190 k o * mvpolyPolyDef_540 k o / ∏ i, mvpolyPolyDef_540 k i :=
  prod_prop_lem_20 o

noncomputable def sumDef_254 (i b o : Fin (k + 2)) : MvpolyPolyStruct318 k :=
  if o = b then 0 else if o = Fin.last (k + 1) then -(mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b)
    else mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b

theorem polynomial_rings_prop_of_sum_lem_36 (i b : Fin (k + 2)) :
    prodDef_154 i = ∑ o : Fin (k + 2), sumDef_254 i b o * prodDef_16 o := by
  have hP : ∏ j, mvpolyPolyDef_540 k j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => sum_ne_zero_lem_6 k j
  have hb := sum_ne_zero_lem_6 k b
  simp only [prod_eq_lem_112, prodDef_154, sumDef_254]
  have h_abs_hyp_36 : ∀ o : Fin (k + 2), (if o = b then (0 : MvpolyPolyStruct318 k) else
      if o = Fin.last (k + 1) then -(mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b)
        else mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b) *
        (matrixLinearDef_190 k o * mvpolyPolyDef_540 k o / ∏ j, mvpolyPolyDef_540 k j) =
      -(mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b) * mvpolyPolyDef_540 k o / ∏ j, mvpolyPolyDef_540 k j -
        if o = b then -(mvpolyPolyDef_540 k i / mvpolyPolyDef_540 k b) * mvpolyPolyDef_540 k o /
          ∏ j, mvpolyPolyDef_540 k j else 0 := by
    intro o
    unfold matrixLinearDef_190
    split_ifs <;> push_cast <;> ring
  rw [Finset.sum_congr rfl fun o _ => h_abs_hyp_36 o, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ b,
    if_pos (Finset.mem_univ b), ← Finset.sum_div, ← Finset.mul_sum, mvpoly_poly_sum_eq_zero_lem_4]
  field_simp
  ring

theorem polynomial_rings_prop_of_sum_prod_lem (i b : Fin (k + 2)) :
    prodDef_154 i / mvpolyPolyDef_540 k b ^ 0 =
      ∑ o : Fin (k + 2), sumDef_254 i b o * ∏ _e : Fin 1, prodDef_16 o := by
  rw [pow_zero, div_one, polynomial_rings_prop_of_sum_lem_36 i b]
  simp

theorem polynomial_rings_prop_lem_858 (i : Fin (k + 2)) :
    (artinGaloisDef_110 k).IsSumProdExistsPred2 1 0 (prodDef_154 i) := by
  intro b q
  refine ⟨k + 2, sumDef_254 i b, fun o _ => matrixLinearDef_478 k o, ?_, ?_, ?_⟩
  · intro o
    apply polynomial_rings_prop_of_prime_lem_56
    unfold sumDef_254
    split_ifs
    · exact zero_mem _
    · exact neg_mem (polynomial_rings_mem_lem_478 b i)
    · exact polynomial_rings_mem_lem_478 b i
  · intro o _ j
    exact polynomial_rings_prop_of_prime_lem_26 b q _ _
  · exact polynomial_rings_prop_of_sum_prod_lem i b

end Arithmetic2.V.PolynomialRingsNs496
