module
public import Proofs.MatrixLinear.RothMvpolyPoly1302
public import Proofs.WittSubspace.RothLogAbsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open MvPolynomial

theorem abs_le_of_mvpoly_poly_lem_16 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) {x y : ℤ} {X : ℝ}
    (hx : |(x : ℝ)| ≤ X) (hy : |(y : ℝ)| ≤ X) : |(polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y : ℝ)| ≤ PolynomialRingsNs2010 F * X ^ d := by
  unfold polynomial_rings_eq_of_mvpoly_poly_lem_288 PolynomialRingsNs2010
  rw [eval_eq', Finset.sum_mul]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have IsPolyCoeffNatDegLePred6 : a.degree = d := by
    by_contra h
    exact (mem_support_iff.mp ha) (hF.coeff_eq_zero h)
  rw [← IsPolyCoeffNatDegLePred6, Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => ?_)
  rw [abs_pow]
  refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
  fin_cases i
  · simpa using hx
  · simpa using hy

theorem polynomial_rings_prop_of_mvpoly_poly_lem_760 {d k Q R : ℕ} {J : ℝ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) (hdk : d ≤ k)
    (h_mem_hyp_4110 : R ≤ k) (hk : 2 ≤ k) (hL : 1 ≤ PolynomialRingsNs2010 F) (hQ : (Q : ℝ) * Real.log (PolynomialRingsNs2010 F) ≤ J) (j : PolynomialRingsStruct322 R) :
    ArtinGaloisNs60 k Q J (mvpolyPolyAbsDef_42 F R j) := by
  have matrix_eq_zero_lem_168 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hL)) hQ
  have small : ∀ P : MvPolynomial (PolynomialRingsStruct234 R) ℤ, P.totalDegree ≤ k → (∀ a, |P.coeff a| ≤ 1) →
      ArtinGaloisNs60 k Q J P := fun P hP hc => ⟨hP, fun a => by
        rw [Liouville.log_eq_zero_of_abs_lem (hc a), mul_zero]
        exact matrix_eq_zero_lem_168⟩
  have diff : ∀ s t : PolynomialRingsStruct234 R →₀ ℕ, s ≠ t → ∀ a,
      |(monomial s (1 : ℤ) - monomial t 1).coeff a| ≤ 1 := by
    intro s t hst a
    rw [coeff_sub, coeff_monomial, coeff_monomial]
    split_ifs with h1 h2 <;> first | exact absurd (h1.trans h2.symm) hst | simp
  have hXm : ∀ i : PolynomialRingsStruct234 R, (X i : MvPolynomial (PolynomialRingsStruct234 R) ℤ) = monomial (Finsupp.single i 1) 1 :=
    fun _ => rfl
  rcases j with j | e
  · obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · have h0 : mvpolyPolyAbsDef_42 F R (Sum.inl 0) = X (Sum.inl 2) - rename (mvpolyPolyDef_292 R) F := rfl
      rw [h0]
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        ((totalDegree_rename_le _ _).trans (hF.totalDegree_le.trans hdk))), fun a => ?_⟩
      have hinj : Function.Injective (mvpolyPolyDef_292 R) := by
        intro i i' h
        simpa [mvpolyPolyDef_292] using h
      have hc : |(((X (Sum.inl 2) - rename (mvpolyPolyDef_292 R) F : MvPolynomial (PolynomialRingsStruct234 R) ℤ).coeff a : ℤ) : ℝ)|
          ≤ PolynomialRingsNs2010 F := by
        rw [coeff_sub, coeff_X]
        by_cases h : ∃ u : Fin 2 →₀ ℕ, u.mapDomain (mvpolyPolyDef_292 R) = a
        · obtain ⟨u, rfl⟩ := h
          rw [coeff_rename_mapDomain _ hinj]
          have hr : (Sum.inl 2 : PolynomialRingsStruct234 R) ∉ Set.range (mvpolyPolyDef_292 R) := by
            rintro ⟨i, hi⟩
            fin_cases i <;> simp [mvpolyPolyDef_292] at hi
          have coeff_ne_zero_of_val_lem : Finsupp.single (Sum.inl 2 : PolynomialRingsStruct234 R) 1 ≠ u.mapDomain (mvpolyPolyDef_292 R) := by
            intro h'
            have := congrArg (fun f => f (Sum.inl 2)) h'
            simp [Finsupp.mapDomain_of_notMem_range _ _ hr] at this
          simp only [coeff_ne_zero_of_val_lem, ↓reduceIte, zero_sub, Int.cast_neg, abs_neg]
          exact Liouville.supp_coeff_le_of_mvpoly_poly_lem_18 F u
        · push Not at h
          rw [coeff_rename_eq_zero _ _ _ (fun u hu => absurd hu (h u)), sub_zero]
          split_ifs
          · simpa using hL
          · simpa using Liouville.mvpoly_poly_coeff_le_lem_76 F
      have h1 := Liouville.log_abs_le_lem_86 hL hc
      calc (Q : ℝ) * artinGaloisDef ((X (Sum.inl 2) - rename (mvpolyPolyDef_292 R) F : MvPolynomial (PolynomialRingsStruct234 R) ℤ).coeff a)
          ≤ Q * Real.log (PolynomialRingsNs2010 F) := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ ≤ J := hQ
    · have h0 : mvpolyPolyAbsDef_42 F R (Sum.inl 1) = X (Sum.inl 1) - X (Sum.inl 3) * X (Sum.inl 4) := rfl
      rw [h0]
      refine small _ ((totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
        ((totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X]; omega)))) ?_
      rw [hXm, hXm, hXm, monomial_mul_monomial, one_mul]
      refine diff _ _ ?_
      intro h'
      have := congrArg (fun f => f (Sum.inl 1)) h'
      simp at this
  · have h0 : mvpolyPolyAbsDef_42 F R (Sum.inr e) = X (Sum.inl 2) - X (Sum.inr (e, 0)) ^ (e : ℕ) * X (Sum.inr (e, 1)) :=
      rfl
    rw [h0]
    have he := e.isLt
    refine small _ ((totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega))
      ((totalDegree_mul _ _).trans ?_))) ?_
    · refine (add_le_add (totalDegree_pow _ _) (totalDegree_X _).le).trans ?_
      rw [totalDegree_X]
      omega
    · rw [X_pow_eq_monomial, hXm, hXm, monomial_mul_monomial, one_mul]
      refine diff _ _ ?_
      intro h'
      have := congrArg (fun f => f (Sum.inl 2)) h'
      simp at this

theorem polynomial_rings_prop_lem_474 {k Q R : ℕ} {J : ℝ} (hk : 1 ≤ k) (matrix_eq_zero_lem_168 : 0 ≤ J) (j : ℕ) (f : PolynomialRingsStruct320 R) :
    ArtinGaloisNs60 k Q J (mvpolyPolyDef_512 R j f) := by
  have key : ∀ P : MvPolynomial (PolynomialRingsStruct234 R) ℤ, P.totalDegree ≤ 1 → (∀ a, |P.coeff a| ≤ 1) →
      ArtinGaloisNs60 k Q J P := fun P hP hc => ⟨hP.trans hk, fun a => by
        rw [Liouville.log_eq_zero_of_abs_lem (hc a), mul_zero]
        exact matrix_eq_zero_lem_168⟩
  have hX : ∀ i : PolynomialRingsStruct234 R, ArtinGaloisNs60 k Q J (X i) := fun i =>
    key _ (totalDegree_X i).le fun a => by
      rw [coeff_X]
      split_ifs <;> simp
  have h1 : ArtinGaloisNs60 k Q J (1 : MvPolynomial (PolynomialRingsStruct234 R) ℤ) :=
    key _ (by rw [totalDegree_one]; omega) fun a => by
      rw [coeff_one]
      split_ifs <;> simp
  rcases j with _ | j <;> rcases f with f | e
  · obtain rfl | rfl : f = 0 ∨ f = 1 := by fin_cases f <;> simp
    · exact hX _
    · exact h1
  · exact hX _
  · obtain rfl | rfl : f = 0 ∨ f = 1 := by fin_cases f <;> simp
    · exact hX _
    · exact hX _
  · exact h1

end Arithmetic2.Roth
