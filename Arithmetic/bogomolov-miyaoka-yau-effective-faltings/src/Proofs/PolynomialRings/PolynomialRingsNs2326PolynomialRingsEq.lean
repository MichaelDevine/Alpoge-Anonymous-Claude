module
public import Proofs.PolynomialRings.PolynomialRingsNs2326CombinatoricsGraphAbs

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs2326
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem polynomial_rings_eq_of_mvpoly_poly_lem_346 {K ι : Type} [CommRing K] [Algebra ℚ K] (z : ι → K) (x : K)
    (P : MvPolynomial (Option ι) ℚ) :
    (optionEquivLeft ℚ ι P).eval₂ (aeval z).toRingHom x = aeval (fun o : Option ι => o.elim x z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_30 {K σ : Type} [CommRing K] [Algebra ℚ K] (x : σ → K) (P : MvPolynomial σ ℤ) :
    aeval x (P.map (Int.castRingHom ℚ)) = aeval x P := by
  rw [← algebraMap_int_eq, aeval_map_algebraMap]

theorem mvpoly_poly_eq_zero_lem_284 {K : Type} [Field K] [CharZero K] {r : ℕ} (y : Fin r → K)
    (hy : AlgebraicIndependent ℚ y) (u : K) (hu : IsIntegral (Algebra.adjoin ℚ (Set.range y)) u) {b : ℕ}
    {R : MvPolynomial (Option (Fin r)) ℤ} (hR : Bounded2 b R) (h_step_hyp_14068 : R ≠ 0)
    (h_step_hyp_18228 : aeval (fun o : Option (Fin r) => o.elim u y) R = 0) :
    ∃ P : MvPolynomial (Option (Fin r)) ℤ, Bounded2 ((b + 2) ^ (r + 3)) P ∧
      aeval (fun o : Option (Fin r) => o.elim u y) P = 0 ∧
      (∀ Q : MvPolynomial (Option (Fin r)) ℚ, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 →
        P.map (Int.castRingHom ℚ) ∣ Q) ∧
      ∀ (L : Type) [Field L] [CharZero L] (y' : Fin r → L), ∃ s : Finset L, s.card ≤ b ∧
        ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = 0 → α ∈ s := by
  classical
  let A := MvPolynomial (Fin r) ℚ
  letI : Algebra A K := (aeval y).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap A K) := algebraicIndependent_iff_injective_aeval.1 hy
  have hint : IsIntegral A u := by
    obtain ⟨p, hm, hp⟩ := hu
    refine ⟨p.map hy.aevalEquiv.symm.toRingHom, hm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (hy.aevalEquiv.apply_symm_apply s)
  have : Module.IsTorsionFree A K := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  set m := minpoly A u with h_eq_hyp_2040
  set e := optionEquivLeft ℚ (Fin r)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = Polynomial.aeval u (e Q) := fun Q => by
    rw [Polynomial.aeval_def]
    exact (polynomial_rings_eq_of_mvpoly_poly_lem_346 y u Q).symm
  have hdvd : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 → m ∣ e Q := fun Q hQ =>
    minpoly.isIntegrallyClosed_dvd hint (p := e Q) (by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hQ)
  have h_prod_dvd_hyp_2 : ∀ Q, aeval (fun o : Option (Fin r) => o.elim u y) Q = 0 → e.symm m ∣ Q := fun Q hQ => by
    obtain ⟨S, hS⟩ := hdvd Q hQ
    exact ⟨e.symm S, by apply e.injective; simp [hS]⟩
  set R' := R.map (Int.castRingHom ℚ)
  have h_step_hyp_60688 : aeval (fun o : Option (Fin r) => o.elim u y) R' = 0 := by rw [polynomial_rings_eq_of_mvpoly_poly_lem_30]; exact h_step_hyp_18228
  have h_step_hyp_32862 : R' ≠ 0 := fun h => h_step_hyp_14068 (map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa [R'] using h))
  obtain ⟨P, c, hc, hPc, hPb⟩ := mvpoly_poly_card_exists_lem_8 hR h_step_hyp_14068 (h_prod_dvd_hyp_2 R' h_step_hyp_60688)
  rw [Fintype.card_option, Fintype.card_fin] at hPb
  have hunit : IsUnit (C c : MvPolynomial (Option (Fin r)) ℚ) := (isUnit_iff_ne_zero.mpr hc).map C
  have h_eq_hyp_7688 : ∀ x : Option (Fin r) → K, aeval x P = c • aeval x (e.symm m) := fun x => by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_30, hPc, map_mul, aeval_C, Algebra.smul_def]
  refine ⟨P, hPb, ?_, fun Q hQ => ?_, fun L _ _ y' => ?_⟩
  · rw [h_eq_hyp_7688, matrix_linear_eq_of_mvpoly_poly_lem_12, AlgEquiv.apply_symm_apply, minpoly.aeval, smul_zero]
  · rw [hPc]
    exact hunit.mul_left_dvd.mpr (h_prod_dvd_hyp_2 Q hQ)
  ·
    let φ : A →+* L := (aeval y' : A →ₐ[ℚ] L).toRingHom
    let p : Polynomial L := (Polynomial.C (c : L)) * m.map φ
    have h_step_hyp_18768 : (m.map φ).Monic := (minpoly.monic hint).map φ
    have hp0 : p ≠ 0 := mul_ne_zero (Polynomial.C_ne_zero.mpr (by exact_mod_cast hc)) h_step_hyp_18768.ne_zero
    have h_step_hyp_25392 : ∀ α, aeval (fun o : Option (Fin r) => o.elim α y') P = p.eval α := fun α => by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_30, hPc, map_mul, aeval_C, ← polynomial_rings_eq_of_mvpoly_poly_lem_346 y' α, AlgEquiv.apply_symm_apply]
      simp only [p, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map, eq_ratCast]
      rfl
    have IsPolyCoeffNatDegLePred6 : p.natDegree ≤ b := by
      rw [Polynomial.natDegree_C_mul (by exact_mod_cast hc), (minpoly.monic hint).natDegree_map φ]
      have coeff_ne_zero_of_val_lem : e R' ≠ 0 := fun h => h_step_hyp_32862 (e.injective (by simpa using h))
      refine (Polynomial.natDegree_le_of_dvd (hdvd R' h_step_hyp_60688) coeff_ne_zero_of_val_lem).trans ?_
      rw [natDegree_optionEquivLeft]
      exact (degreeOf_le_totalDegree _ _).trans ((Finset.sup_mono (support_map_subset _ _)).trans hR.1)
    refine ⟨p.roots.toFinset, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans IsPolyCoeffNatDegLePred6),
      fun α hα => ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot, ← h_step_hyp_25392]
    exact hα

end Corollaries.LogCotangent.PolynomialRingsNs2326
