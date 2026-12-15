module

public import Proofs.PolynomialRings.ArtinGaloisNs2296MvpolyPolyMvpoly

public section

noncomputable section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial

private theorem nat_deg_lt_of_ideal_lem {A K : Type*} [CommRing A] [IsDomain A]
    [IsGCDMonoid A] [Field K] [Algebra A K] [IsFractionRing A K] {s : ℕ} (f : Fin s → A[X])
    (hf : ∃ i, f i ≠ 0)
    (h_mem_hyp_2074 : Ideal.span (Set.range fun i => (f i).map (algebraMap A K)) ≠ ⊤) :
    ∃ p : A[X], 0 < p.natDegree ∧ ∀ i, p ∣ f i := by
  have := Classical.arbitrary (NormalizedGCDMonoid A)
  have hinj : Function.Injective (algebraMap A K) := IsFractionRing.injective A K
  set I := Ideal.span (Set.range fun i => (f i).map (algebraMap A K)) with hI
  set h := Submodule.IsPrincipal.generator I
  have hgen : I = Ideal.span {h} := (Ideal.span_singleton_generator I).symm
  have hdvd : ∀ i, h ∣ (f i).map (algebraMap A K) := fun i => by
    rw [← Ideal.mem_span_singleton, ← hgen]
    exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨i₀, hi₀⟩ := hf
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := by
    intro h0
    apply hi₀
    have h1 := hdvd i₀
    rw [h0, zero_dvd_iff] at h1
    exact (Polynomial.map_eq_zero_iff hinj).mp h1
  have h_log_height_hyp_38 : ¬ IsUnit h := fun hu => h_mem_hyp_2074 (by rw [hgen, Ideal.span_singleton_eq_top.mpr hu])
  have IsPolyCoeffNatDegLePred6 : 0 < h.natDegree :=
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit infPlaceFinPlaceDiscrDef h_log_height_hyp_38)
  obtain ⟨b, hb, h_step_hyp_49090⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors A) h
  rw [Algebra.smul_def, Polynomial.algebraMap_apply] at h_step_hyp_49090
  have polynomial_rings_eq_lem_496 : algebraMap A K b ≠ 0 := (map_ne_zero_iff _ hinj).mpr (nonZeroDivisors.ne_zero hb)
  set p₀ := IsLocalization.integerNormalization (nonZeroDivisors A) h
  refine ⟨p₀.primPart, ?_, fun i => ?_⟩
  · rw [natDegree_primPart, ← natDegree_map_eq_of_injective hinj, h_step_hyp_49090, natDegree_C_mul polynomial_rings_eq_lem_496]
    exact IsPolyCoeffNatDegLePred6
  · apply (isPrimitive_primPart p₀).dvd_of_fraction_map_dvd_fraction_map (K := K)
    refine (Polynomial.map_dvd _ (primPart_dvd p₀)).trans ?_
    rw [h_step_hyp_49090]
    exact (isUnit_C.mpr (isUnit_iff_ne_zero.mpr polynomial_rings_eq_lem_496)).mul_left_dvd.mpr (hdvd i)

private theorem poly_eq_of_mvpoly_lem_148 {n : ℕ} (r : MvPolynomial (Fin n) ℤ) :
    MvPolynomial.finSuccEquiv ℤ n (MvPolynomial.rename Fin.succ r) = Polynomial.C r := by
  induction r using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => simp [hp, MvPolynomial.finSuccEquiv_X_succ]

theorem matrix_linear_eq_lem_11352 : IsMvpolyPolySumExistsPred6 := by
  intro n s G hG
  classical
  set φ := MvPolynomial.finSuccEquiv ℤ n with hφ
  have coeff_ne_zero_of_val_lem : ∃ i, G i ≠ 0 := by
    by_contra core_arithmetic_eq_lem_7230
    push Not at core_arithmetic_eq_lem_7230
    exact not_isUnit_zero (hG 0 fun i => by simp [core_arithmetic_eq_lem_7230 i])
  have hinj : Function.Injective
      (algebraMap (MvPolynomial (Fin n) ℤ) (FractionRing (MvPolynomial (Fin n) ℤ))) :=
    IsFractionRing.injective _ _
  by_cases h_mem_hyp_2074 : Ideal.span (Set.range fun i => (φ (G i)).map
      (algebraMap (MvPolynomial (Fin n) ℤ) (FractionRing (MvPolynomial (Fin n) ℤ)))) = ⊤
  · have h1 : (1 : (FractionRing (MvPolynomial (Fin n) ℤ))[X]) ∈ Ideal.span (Set.range fun i =>
        (φ (G i)).map (algebraMap (MvPolynomial (Fin n) ℤ)
          (FractionRing (MvPolynomial (Fin n) ℤ)))) := by
      rw [h_mem_hyp_2074]; trivial
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
    choose b hb hq using fun i => IsLocalization.integerNormalization_spec
      (nonZeroDivisors (MvPolynomial (Fin n) ℤ)) (c i)
    set d := ∏ i, b i with hd
    let u' : Fin s → Polynomial (MvPolynomial (Fin n) ℤ) := fun i =>
      Polynomial.C (∏ j ∈ Finset.univ.erase i, b j) *
        IsLocalization.integerNormalization (nonZeroDivisors (MvPolynomial (Fin n) ℤ)) (c i)
    have hu : ∀ i, (u' i).map (algebraMap (MvPolynomial (Fin n) ℤ)
        (FractionRing (MvPolynomial (Fin n) ℤ))) =
        Polynomial.C (algebraMap _ (FractionRing (MvPolynomial (Fin n) ℤ)) d) * c i := by
      intro i
      have h_ideal_mem_hyp_54 := hq i
      rw [Algebra.smul_def, Polynomial.algebraMap_apply] at h_ideal_mem_hyp_54
      simp only [u', Polynomial.map_mul, Polynomial.map_C, h_ideal_mem_hyp_54]
      rw [← mul_assoc, ← Polynomial.C_mul, ← map_mul,
        Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    have hsum : ∑ i, u' i * φ (G i) = Polynomial.C d := by
      apply Polynomial.map_injective _ hinj
      rw [← Polynomial.coe_mapRingHom, map_sum]
      simp only [Polynomial.coe_mapRingHom, Polynomial.map_mul, hu, Polynomial.map_C, mul_assoc,
        ← Finset.mul_sum, hc, mul_one]
    refine ⟨fun i => φ.symm (u' i), d, ?_, ?_⟩
    · exact Finset.prod_ne_zero_iff.mpr fun i _ => nonZeroDivisors.ne_zero (hb i)
    · apply φ.injective
      rw [map_sum, hφ, poly_eq_of_mvpoly_lem_148, ← hφ]
      simpa only [map_mul, AlgEquiv.apply_symm_apply] using hsum
  · obtain ⟨i₀, hi₀⟩ := coeff_ne_zero_of_val_lem
    obtain ⟨p, hp, hdvd⟩ := nat_deg_lt_of_ideal_lem (fun i => φ (G i))
      ⟨i₀, fun h => hi₀ (φ.injective (by rw [h, map_zero]))⟩ h_mem_hyp_2074
    have hQ : ∀ i, φ.symm p ∣ G i := fun i => by
      simpa using map_dvd φ.symm (hdvd i)
    have hunit := hG ((φ.symm p).map (Int.castRingHom ℚ)) fun i => map_dvd _ (hQ i)
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit (hunit.map (MvPolynomial.finSuccEquiv ℚ n))
    rw [MvPolynomial.natDegree_finSuccEquiv, MvPolynomial.degreeOf_eq_sup,
      MvPolynomial.support_map_of_injective _ Int.cast_injective, ← MvPolynomial.degreeOf_eq_sup,
      ← MvPolynomial.natDegree_finSuccEquiv, hφ, AlgEquiv.apply_symm_apply] at h0
    omega

end Corollaries.ArtinGaloisNs2296
