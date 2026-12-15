import Mathlib
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.MatrixLinear.MatrixLinearLocNsLocMatrixLinearLe
import Proofs.ArtinGalois.PolynomialRingsNs1158ArtinGalois2648

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.X.PolynomialRingsNs1158

open Polynomial

theorem coeff_eq_lem_468 {R : Type*} [CommRing R] (p : R[X]) (a : R) (n : ℕ) :
    (p.comp (C a * X)).coeff n = p.coeff n * a ^ n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [add_comp, hp, hq, add_mul]
  | monomial k b =>
    rw [monomial_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul, coeff_C_mul_X_pow, coeff_monomial]
    split_ifs with h1 h2 h2
    · subst h1; rfl
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · simp

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem polynomial_rings_prop_of_inj_lem_34 {ackermannBound MvpolyPolyStruct378 : Type} [Field ackermannBound] [CharZero ackermannBound] [Field MvpolyPolyStruct378]
    [Algebra ackermannBound MvpolyPolyStruct378] {σ : MvpolyPolyStruct378} (hK : FiniteDimensional (IntermediateField.adjoin ackermannBound {σ}) MvpolyPolyStruct378)
    (A : Subalgebra ackermannBound MvpolyPolyStruct378) (hA : A = Algebra.adjoin ackermannBound {σ})
    {PolynomialRingsNs1156 : Type} [CommRing PolynomialRingsNs1156] [IsDomain PolynomialRingsNs1156] [UniqueFactorizationMonoid PolynomialRingsNs1156]
    (ι : PolynomialRingsNs1156 →+* A) (hι : Function.Injective ι)
    (Z : Submonoid PolynomialRingsNs1156) (IsConvexMeasureExistsPred82 : ∀ d ∈ Z, d ≠ 0 → IsUnit (ι d))
    (hlift : ∀ a : A, ∃ d ∈ Z, d ≠ 0 ∧ ∃ x : PolynomialRingsNs1156, ι x = ι d * a)
    (P : PolynomialRingsNs1156[X]) (hP : Irreducible P) (IsPolyCoeffNatDegLePred6 : 1 ≤ P.natDegree) (φ : MvpolyPolyStruct378)
    (hφ : aeval φ (P.map ι) = 0) (N : PolynomialRingsNs1156)
    (hN : ∀ (v : AddValuation MvpolyPolyStruct378 (WithTop ℤ)) (π : MvpolyPolyStruct378), AbelianHeightsNs446.G.IsWittSubspacePropPred56 (κ := ackermannBound) σ v π →
      0 < v ((ι N : A) : MvpolyPolyStruct378) → 0 ≤ v φ) :
    ∃ x y d : PolynomialRingsNs1156, d ∈ Z ∧ d ≠ 0 ∧ x * N + y * P.leadingCoeff = d := by
  classical
  have hsurj : Function.Surjective
      (aeval (⟨σ, hA ▸ Algebra.self_mem_adjoin_singleton ackermannBound σ⟩ : A) : ackermannBound[X] →ₐ[ackermannBound] A) := by
    rintro ⟨a, ha⟩
    have ha' : a ∈ Algebra.adjoin ackermannBound {σ} := hA ▸ ha
    rw [Algebra.adjoin_singleton_eq_range_aeval] at ha'
    obtain ⟨p, rfl⟩ := ha'
    exact ⟨p, Subtype.ext (by simp [Polynomial.aeval_subalgebra_coe])⟩
  have : IsPrincipalIdealRing A := IsPrincipalIdealRing.of_surjective _ hsurj
  have h_lt_hyp_2068 : ∀ d : PolynomialRingsNs1156, d ≠ 0 → ι d ≠ 0 := fun d hd h => hd (hι (h.trans (map_zero ι).symm))
  have h_step_hyp_58030 : ∀ f : A[X], ∃ d ∈ Z, d ≠ 0 ∧ ∃ F : PolynomialRingsNs1156[X], F.map ι = C (ι d) * f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add f g hf hg =>
      obtain ⟨d1, h_step_hyp_42422, core_arithmetic_eq_lem_3242, PolynomialRingsNs1186, val_fld_1424⟩ := hf
      obtain ⟨d2, h_step_hyp_10320, has_deriv_eq_lem_62, MatrixLinearNs1124, val_fld_2760⟩ := hg
      refine ⟨d1 * d2, Z.mul_mem h_step_hyp_42422 h_step_hyp_10320, mul_ne_zero core_arithmetic_eq_lem_3242 has_deriv_eq_lem_62, C d2 * PolynomialRingsNs1186 + C d1 * MatrixLinearNs1124, ?_⟩
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, val_fld_1424, val_fld_2760, map_mul]
      ring
    | monomial k a =>
      obtain ⟨d, h_step_hyp_33460, hd, x, hx⟩ := hlift a
      exact ⟨d, h_step_hyp_33460, hd, monomial k x, by rw [Polynomial.map_monomial, hx, C_mul_monomial]⟩
  have polynomial_rings_eq_lem_496 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hP.ne_zero
  have h_ne_zero_hyp_914 : ι P.leadingCoeff ≠ 0 := h_lt_hyp_2068 _ polynomial_rings_eq_lem_496
  have key : ∃ u w : A, u * ι N + w * ι P.leadingCoeff = 1 := by
    by_contra hnc
    have hI : Ideal.span {ι N, ι P.leadingCoeff} ≠ ⊤ := by
      intro h
      have h1 : (1 : A) ∈ Ideal.span {ι N, ι P.leadingCoeff} := h ▸ Submodule.mem_top
      obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.1 h1
      exact hnc ⟨u, w, huw⟩
    obtain ⟨𝔭, h_step_hyp_14842, hle⟩ := Ideal.exists_le_maximal _ hI
    have h_ne_zero_hyp_1656 : ∀ d ∈ Z, d ≠ 0 → ι d ∉ 𝔭 := fun d h_step_hyp_33460 hd hmem =>
      h_step_hyp_14842.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem (IsConvexMeasureExistsPred82 d h_step_hyp_33460 hd))
    have h_mem_hyp_1240 : ι N ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    have h_mem_hyp_3750 : ι P.leadingCoeff ∈ 𝔭 := hle (Ideal.subset_span (by simp))
    obtain ⟨π, h_mem_hyp_2074⟩ : ∃ π : A, Ideal.span {π} = 𝔭 :=
      ⟨Submodule.IsPrincipal.generator 𝔭, Ideal.span_singleton_generator 𝔭⟩
    have h_step_hyp_63438 : ∀ x : A, x ∈ 𝔭 ↔ π ∣ x := fun x => by
      rw [← h_mem_hyp_2074, Ideal.mem_span_singleton]
    have nat_deg_lt_fld_2 : π ≠ 0 := by
      rintro h0
      have := (h_step_hyp_63438 _).1 h_mem_hyp_3750
      rw [h0, zero_dvd_iff] at this
      exact h_ne_zero_hyp_914 this
    have h_prime_hyp_22 : Prime π := (Ideal.span_singleton_prime nat_deg_lt_fld_2).1 (h_mem_hyp_2074 ▸ h_step_hyp_14842.isPrime)
    have h_mem_hyp_4076 : π ∈ 𝔭 := (h_step_hyp_63438 π).2 dvd_rfl
    have h_nat_deg_eq_hyp_32 : (P.map ι).natDegree = P.natDegree := natDegree_map_eq_of_injective hι P
    have h_eq_hyp_2866 : (P.map ι).leadingCoeff = ι P.leadingCoeff := leadingCoeff_map_of_injective hι P
    have h_step_hyp_860 : IsIntegral A (((ι P.leadingCoeff : A) : MvpolyPolyStruct378) * φ) := by
      have := isIntegral_leadingCoeff_smul (P.map ι) φ hφ
      rwa [h_eq_hyp_2866, Algebra.smul_def] at this
    obtain ⟨j, c, h_ideal_hyp_106, he⟩ := WfDvdMonoid.max_power_factor h_ne_zero_hyp_914 h_prime_hyp_22.irreducible
    have hc0 : c ≠ 0 := by rintro rfl; exact h_ideal_hyp_106 (dvd_zero π)
    have h_step_hyp_63038 : c ∉ 𝔭 := fun h => h_ideal_hyp_106 ((h_step_hyp_63438 c).1 h)
    have hθ : IsIntegral A ((c : MvpolyPolyStruct378) * φ) := by
      have h := artin_galois_prop_lem_2648 hK (y := (c : MvpolyPolyStruct378) * φ) (by
        intro v π' core_arithmetic_eq_lem_15176
        have hAn : ∀ x : A, 0 ≤ v (x : MvpolyPolyStruct378) := fun x =>
          AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_le_lem_2094 v σ core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2.1 (hA ▸ x.2)
        by_cases h_val_ne_zero_hyp_6 : 0 < v (π : MvpolyPolyStruct378)
        · have h_card_hyp_180 : 0 < v ((ι N : A) : MvpolyPolyStruct378) := by
            obtain ⟨a, ha⟩ := (h_step_hyp_63438 _).1 h_mem_hyp_1240
            rw [ha, Subalgebra.coe_mul, AddValuation.map_mul]
            exact lt_of_lt_of_le h_val_ne_zero_hyp_6 (le_add_of_nonneg_right (hAn a))
          rw [AddValuation.map_mul]
          exact add_nonneg (hAn c) (hN v π' core_arithmetic_eq_lem_15176 h_card_hyp_180)
        · have abs_sum_le_lem_246 : v (π : MvpolyPolyStruct378) = 0 := le_antisymm (not_lt.1 h_val_ne_zero_hyp_6) (hAn π)
          have h1 := AbelianHeightsNs446.G.MatrixLinearLocNs.matrix_linear_le_lem_28 v A (fun x hx => hAn ⟨x, hx⟩) h_step_hyp_860
          rw [he, Subalgebra.coe_mul, Subalgebra.coe_pow, mul_assoc, AddValuation.map_mul,
            AddValuation.map_pow, abs_sum_le_lem_246, smul_zero, zero_add] at h1
          exact h1)
      subst hA
      exact h
    have h_eq_hyp_2502 : aeval ((c : MvpolyPolyStruct378) * φ) ((P.map ι).scaleRoots c) = 0 := by
      rw [aeval_def] at hφ ⊢
      exact scaleRoots_eval₂_eq_zero (algebraMap A MvpolyPolyStruct378) hφ
    obtain ⟨q, hq⟩ := minpoly.isIntegrallyClosed_dvd hθ h_eq_hyp_2502
    have hm0 : minpoly A ((c : MvpolyPolyStruct378) * φ) ≠ 0 := minpoly.ne_zero hθ
    have h_deg_hyp_10 : 0 < (minpoly A ((c : MvpolyPolyStruct378) * φ)).natDegree := minpoly.natDegree_pos hθ
    have h_eq_hyp_2462 : (minpoly A ((c : MvpolyPolyStruct378) * φ)).Monic := minpoly.monic hθ
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hq
      have := natDegree_scaleRoots (P.map ι) c
      rw [hq, natDegree_zero, h_nat_deg_eq_hyp_32] at this
      omega
    have hsum : (minpoly A ((c : MvpolyPolyStruct378) * φ)).natDegree + q.natDegree = P.natDegree := by
      rw [← natDegree_mul hm0 polynomial_rings_eq_lem_1442, ← hq, natDegree_scaleRoots, h_nat_deg_eq_hyp_32]
    have hcomp : ((P.map ι).scaleRoots c).comp (C c * X) = C (c ^ P.natDegree) * P.map ι := by
      ext n
      rw [coeff_eq_lem_468, coeff_scaleRoots, coeff_C_mul, h_nat_deg_eq_hyp_32]
      by_cases hn : n ≤ P.natDegree
      · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn, mul_comm]
      · have : (P.map ι).coeff n = 0 := coeff_eq_zero_of_natDegree_lt (by rw [h_nat_deg_eq_hyp_32]; omega)
        simp [this]
    have hfac : C (c ^ P.natDegree) * P.map ι =
        (minpoly A ((c : MvpolyPolyStruct378) * φ)).comp (C c * X) * q.comp (C c * X) := by
      rw [← hcomp, hq, mul_comp]
    have h_nat_deg_eq_hyp_42 : (C c * X : A[X]).natDegree = 1 := natDegree_C_mul_X c hc0
    obtain ⟨d1, h_step_hyp_42422, core_arithmetic_eq_lem_3242, M, hM⟩ := h_step_hyp_58030 ((minpoly A ((c : MvpolyPolyStruct378) * φ)).comp (C c * X))
    obtain ⟨d2, h_step_hyp_10320, has_deriv_eq_lem_62, Q, hQ⟩ := h_step_hyp_58030 (q.comp (C c * X))
    obtain ⟨d3, h_step_hyp_50726, h_poly_hyp_102, ch, hch⟩ := hlift c
    have heq : C (ch ^ P.natDegree * d1 * d2) * P = C (d3 ^ P.natDegree) * M * Q := by
      apply Polynomial.map_injective ι hι
      have e1 : (C (ch ^ P.natDegree * d1 * d2) * P).map ι =
          C (ι d3 ^ P.natDegree) * C (ι d1) * C (ι d2) * (C (c ^ P.natDegree) * P.map ι) := by
        rw [Polynomial.map_mul, Polynomial.map_C]
        simp only [map_mul, map_pow, hch, mul_pow, C_mul, C_pow]; ring
      have e2 : (C (d3 ^ P.natDegree) * M * Q).map ι = C (ι d3 ^ P.natDegree) *
          (C (ι d1) * (minpoly A ((c : MvpolyPolyStruct378) * φ)).comp (C c * X)) *
          (C (ι d2) * q.comp (C c * X)) := by
        rw [Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C, map_pow, hM, hQ]
      rw [e1, e2, hfac]; ring
    have hPp : Prime P := hP.prime
    have h_nat_deg_hyp_66 : M.natDegree = (minpoly A ((c : MvpolyPolyStruct378) * φ)).natDegree := by
      rw [← natDegree_map_eq_of_injective hι M, hM, natDegree_C_mul (h_lt_hyp_2068 d1 core_arithmetic_eq_lem_3242),
        natDegree_comp, h_nat_deg_eq_hyp_42, mul_one]
    have h_step_hyp_24324 : Q.natDegree = q.natDegree := by
      rw [← natDegree_map_eq_of_injective hι Q, hQ, natDegree_C_mul (h_lt_hyp_2068 d2 has_deriv_eq_lem_62),
        natDegree_comp, h_nat_deg_eq_hyp_42, mul_one]
    have hdvd : P ∣ C (d3 ^ P.natDegree) * M * Q := ⟨C (ch ^ P.natDegree * d1 * d2), by
      rw [← heq]; ring⟩
    have h_nat_deg_hyp_38 : q.natDegree = 0 := by
      rcases hPp.dvd_or_dvd hdvd with h | h
      · rcases hPp.dvd_or_dvd h with h' | h'
        · have := natDegree_le_of_dvd h' (C_ne_zero.2 (pow_ne_zero _ h_poly_hyp_102))
          rw [natDegree_C] at this; omega
        · have prop_fld_1538 : M ≠ 0 := by
            rintro rfl; rw [natDegree_zero] at h_nat_deg_hyp_66; omega
          have := natDegree_le_of_dvd h' prop_fld_1538
          omega
      · have h_ne_zero_hyp_604 : Q ≠ 0 := by
          intro h0
          have h5 := congrArg (fun f => (f.map ι).coeff q.natDegree) h0
          simp only [hQ, Polynomial.map_zero, coeff_zero, coeff_C_mul, coeff_eq_lem_468] at h5
          exact mul_ne_zero (h_lt_hyp_2068 d2 has_deriv_eq_lem_62)
            (mul_ne_zero (leadingCoeff_ne_zero.2 polynomial_rings_eq_lem_1442) (pow_ne_zero _ hc0)) h5
        have := natDegree_le_of_dvd h h_ne_zero_hyp_604
        omega
    have h_ne_zero_hyp_136 : q.coeff 0 = ι P.leadingCoeff := by
      have hlc := congrArg leadingCoeff hq
      rw [leadingCoeff_scaleRoots, h_eq_hyp_2866, eq_C_of_natDegree_eq_zero h_nat_deg_hyp_38, leadingCoeff_mul,
        h_eq_hyp_2462.leadingCoeff, one_mul, leadingCoeff_C] at hlc
      exact hlc.symm
    have h_step_hyp_26086 : ∀ n, ι (P.coeff n) ∈ 𝔭 := by
      intro n
      have h1 := congrArg (fun f => f.coeff n) hq
      simp only [coeff_scaleRoots] at h1
      rw [eq_C_of_natDegree_eq_zero h_nat_deg_hyp_38, coeff_mul_C, h_ne_zero_hyp_136, coeff_map] at h1
      have h2 : ι (P.coeff n) * c ^ ((P.map ι).natDegree - n) ∈ 𝔭 := by
        rw [h1]; exact Ideal.mul_mem_left _ _ h_mem_hyp_3750
      rcases h_step_hyp_14842.isPrime.mem_or_mem h2 with h3 | h3
      · exact h3
      · exact absurd (h_step_hyp_14842.isPrime.mem_of_pow_mem _ h3) h_step_hyp_63038
    obtain ⟨core_arithmetic_le_lem_3474, h_step_hyp_12156, h_eq_hyp_7690, IsCoreArithmeticExistsPred468, h_lt_hyp_894⟩ := hlift π
    have h_ne_zero_hyp_2048 : IsCoreArithmeticExistsPred468 ≠ 0 := by
      rintro rfl
      rw [map_zero] at h_lt_hyp_894
      exact mul_ne_zero (h_lt_hyp_2068 core_arithmetic_le_lem_3474 h_eq_hyp_7690) nat_deg_lt_fld_2 h_lt_hyp_894.symm
    have h_mem_hyp_656 : ι IsCoreArithmeticExistsPred468 ∈ 𝔭 := by rw [h_lt_hyp_894]; exact Ideal.mul_mem_left _ _ h_mem_hyp_4076
    have h_step_hyp_38664 : ∀ x : PolynomialRingsNs1156, x ≠ 0 → ι x ∈ 𝔭 → ∃ ρ : PolynomialRingsNs1156, Prime ρ ∧ ρ ∣ x ∧ ι ρ ∈ 𝔭 := by
      intro x
      induction x using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro h; exact absurd rfl h
      | h₂ x hx =>
        intro _ hmem
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hmem (hx.map ι)) h_step_hyp_14842.ne_top
      | h₃ a p ha hp ih =>
        intro _ hmem
        rw [map_mul] at hmem
        rcases h_step_hyp_14842.isPrime.mem_or_mem hmem with h | h
        · exact ⟨p, hp, dvd_mul_right p a, h⟩
        · obtain ⟨ρ, hρ, h_supp_subset_hyp_14, h_step_hyp_52268⟩ := ih ha h
          exact ⟨ρ, hρ, dvd_mul_of_dvd_right h_supp_subset_hyp_14 p, h_step_hyp_52268⟩
    obtain ⟨ρ, hρ, h_step_hyp_45866, h_step_hyp_52268⟩ := h_step_hyp_38664 IsCoreArithmeticExistsPred468 h_ne_zero_hyp_2048 h_mem_hyp_656
    have h_coeff_dvd_hyp : ∀ n, ρ ∣ P.coeff n := by
      intro n
      obtain ⟨a, ha⟩ := (h_step_hyp_63438 _).1 (h_step_hyp_26086 n)
      obtain ⟨deriv_norm_integral_le_lem_2, h_step_hyp_3946, hdn, polynomial_rings_exists_lem_116, hxn⟩ := hlift a
      have h1 : core_arithmetic_le_lem_3474 * deriv_norm_integral_le_lem_2 * P.coeff n = IsCoreArithmeticExistsPred468 * polynomial_rings_exists_lem_116 := by
        apply hι
        rw [map_mul, map_mul, map_mul, ha, h_lt_hyp_894, hxn]; ring
      have h2 : ρ ∣ (core_arithmetic_le_lem_3474 * deriv_norm_integral_le_lem_2) * P.coeff n := h1 ▸ dvd_mul_of_dvd_left h_step_hyp_45866 polynomial_rings_exists_lem_116
      rcases hρ.dvd_or_dvd h2 with h3 | h3
      · exfalso
        obtain ⟨y, hy⟩ := h3
        apply h_ne_zero_hyp_1656 (core_arithmetic_le_lem_3474 * deriv_norm_integral_le_lem_2) (Z.mul_mem h_step_hyp_12156 h_step_hyp_3946) (mul_ne_zero h_eq_hyp_7690 hdn)
        rw [hy, map_mul]
        exact Ideal.mul_mem_right _ _ h_step_hyp_52268
      · exact h3
    obtain ⟨r, hr⟩ := (C_dvd_iff_dvd_coeff ρ P).2 h_coeff_dvd_hyp
    rcases hP.isUnit_or_isUnit hr with h | h
    · exact hρ.not_isUnit (Polynomial.isUnit_C.1 h)
    · have h1 := natDegree_eq_zero_of_isUnit h
      have h2 : P.natDegree = 0 := by
        rw [hr, natDegree_C_mul hρ.ne_zero, h1]
      omega
  obtain ⟨u, w, huw⟩ := key
  obtain ⟨du, h_step_hyp_36596, hdu, contDef_48, hxu⟩ := hlift u
  obtain ⟨abs_lt_lem_58, h_step_hyp_10510, h_deg_hyp_22, tensorLiouvilleDef_118, hxw⟩ := hlift w
  refine ⟨contDef_48 * abs_lt_lem_58, tensorLiouvilleDef_118 * du, du * abs_lt_lem_58, Z.mul_mem h_step_hyp_36596 h_step_hyp_10510, mul_ne_zero hdu h_deg_hyp_22, ?_⟩
  apply hι
  simp only [map_add, map_mul, hxu, hxw]
  linear_combination (ι du * ι abs_lt_lem_58) * huw

end AbelianHeightsNs446.X.PolynomialRingsNs1158
