import Proofs.AbelianHeights.FieldFinPlaceLog

noncomputable section

namespace Arithmetic2.LevelSeven.Field

open Classical MvPolynomial Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven.ExplicitInequalities IntermediateField NumberField Height Module
open IsDedekindDomain ArtinGaloisNs780

namespace SchemesCurvesNs842

theorem polynomial_rings_eq_lem_6114 {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    monomial m a = C a * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]

theorem mvpoly_poly_deg_eq_lem_6 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

def matrix_linear_eq_zero_of_norm_lem_2 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) : Polynomial k :=
  aeval ![1, Polynomial.X] (homogeneousComponent Q.totalDegree Q)

def sumDef_8 {k : Type} [Field k] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  aeval ![Polynomial.X, Polynomial.X * Polynomial.C Polynomial.X]

theorem poly_eq_lem_66 {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    aeval ![1, Polynomial.X] (monomial m a) = Polynomial.C a * Polynomial.X ^ m 1 := by
  rw [polynomial_rings_eq_lem_6114]
  simp [Polynomial.algebraMap_eq]

theorem poly_coeff_eq_of_mvpoly_lem_12 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) (d : ℕ) :
    (sumDef_8 Q).coeff d = aeval ![1, Polynomial.X] (homogeneousComponent d Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a (mvpoly_poly_deg_eq_lem_6 m))]
    have e : sumDef_8 (monomial m a) =
        Polynomial.C (Polynomial.C a * Polynomial.X ^ m 1) * Polynomial.X ^ (m 0 + m 1) := by
      rw [polynomial_rings_eq_lem_6114]
      simp [sumDef_8, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [poly_eq_lem_66]
    · simp
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]

theorem coeff_tot_deg_eq_of_mvpoly_poly_lem_8 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    matrix_linear_eq_zero_of_norm_lem_2 Q = (sumDef_8 Q).coeff Q.totalDegree := (poly_coeff_eq_of_mvpoly_lem_12 Q _).symm

theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_6 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (sumDef_8 Q).natDegree ≤ Q.totalDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [poly_coeff_eq_of_mvpoly_lem_12, homogeneousComponent_eq_zero _ _ hN, map_zero]

theorem poly_nat_deg_le_of_mvpoly_lem_2 {k : Type} [Field k] (R : MvPolynomial (Fin 2) k) (N : ℕ)
    (h : ∀ m ∈ R.support, m 1 ≤ N) :
    (aeval ![(1 : Polynomial k), Polynomial.X] R).natDegree ≤ N := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [poly_eq_lem_66]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (h m hm)

theorem nat_deg_tot_deg_le_of_mvpoly_poly_lem_18 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (matrix_linear_eq_zero_of_norm_lem_2 Q).natDegree ≤ Q.totalDegree := by
  refine poly_nat_deg_le_of_mvpoly_lem_2 _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · rw [mvpoly_poly_deg_eq_lem_6] at h
    omega
  · exact absurd rfl hm

theorem deg_nat_deg_le_of_mvpoly_poly_lem_4 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (matrix_linear_eq_zero_of_norm_lem_2 Q).natDegree ≤ degreeOf 1 Q := by
  refine poly_nat_deg_le_of_mvpoly_lem_2 _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · exact monomial_le_degreeOf 1 (mem_support_iff.2 hm)
  · exact absurd rfl hm

theorem nat_deg_tot_deg_dvd_of_mvpoly_poly_lem {k : Type} [Field k] (Φ G : MvPolynomial (Fin 2) k) (hΦ : Φ ≠ 0) (hG : G ≠ 0)
    (hn : (matrix_linear_eq_zero_of_norm_lem_2 (Φ * G)).natDegree = (Φ * G).totalDegree) :
    (matrix_linear_eq_zero_of_norm_lem_2 Φ).natDegree = Φ.totalDegree ∧ matrix_linear_eq_zero_of_norm_lem_2 Φ ∣ matrix_linear_eq_zero_of_norm_lem_2 (Φ * G) := by
  have hd := totalDegree_mul_of_isDomain hΦ hG
  have h1 := nat_deg_tot_deg_le_of_mvpoly_poly_lem_18 Φ
  have h2 := nat_deg_tot_deg_le_of_mvpoly_poly_lem_18 G
  by_cases h0 : matrix_linear_eq_zero_of_norm_lem_2 (Φ * G) = 0
  · rw [h0, Polynomial.natDegree_zero] at hn
    exact ⟨by omega, h0 ▸ dvd_zero _⟩
  have hsP : (sumDef_8 (Φ * G)).natDegree = (Φ * G).totalDegree :=
    le_antisymm (nat_deg_tot_deg_le_of_mvpoly_poly_lem_6 _) (Polynomial.le_natDegree_of_ne_zero (by rw [← coeff_tot_deg_eq_of_mvpoly_poly_lem_8]; exact h0))
  have h_eq_hyp_5960 : sumDef_8 Φ ≠ 0 := fun h => h0 (by rw [coeff_tot_deg_eq_of_mvpoly_poly_lem_8, map_mul, h, zero_mul, Polynomial.coeff_zero])
  have hsG : sumDef_8 G ≠ 0 := fun h => h0 (by rw [coeff_tot_deg_eq_of_mvpoly_poly_lem_8, map_mul, h, mul_zero, Polynomial.coeff_zero])
  have hm := Polynomial.natDegree_mul h_eq_hyp_5960 hsG
  rw [← map_mul, hsP, hd] at hm
  have h3 := nat_deg_tot_deg_le_of_mvpoly_poly_lem_6 Φ
  have h4 := nat_deg_tot_deg_le_of_mvpoly_poly_lem_6 G
  have h_step_hyp_4870 : (sumDef_8 Φ).natDegree = Φ.totalDegree := by omega
  have h_deriv_eq_hyp_16 : (sumDef_8 G).natDegree = G.totalDegree := by omega
  have val_fld_2292 : matrix_linear_eq_zero_of_norm_lem_2 Φ = (sumDef_8 Φ).leadingCoeff := by rw [coeff_tot_deg_eq_of_mvpoly_poly_lem_8, Polynomial.leadingCoeff, h_step_hyp_4870]
  have h_le_hyp_10430 : matrix_linear_eq_zero_of_norm_lem_2 G = (sumDef_8 G).leadingCoeff := by rw [coeff_tot_deg_eq_of_mvpoly_poly_lem_8, Polynomial.leadingCoeff, h_deriv_eq_hyp_16]
  have coreArithmeticDef_660 : matrix_linear_eq_zero_of_norm_lem_2 (Φ * G) = (sumDef_8 (Φ * G)).leadingCoeff := by
    rw [coeff_tot_deg_eq_of_mvpoly_poly_lem_8, Polynomial.leadingCoeff, hsP]
  rw [map_mul, Polynomial.leadingCoeff_mul, ← val_fld_2292, ← h_le_hyp_10430] at coreArithmeticDef_660
  have h_step_hyp_7622 : matrix_linear_eq_zero_of_norm_lem_2 Φ ≠ 0 := fun h => h0 (by rw [coreArithmeticDef_660, h, zero_mul])
  have h_ne_zero_hyp_1506 : matrix_linear_eq_zero_of_norm_lem_2 G ≠ 0 := fun h => h0 (by rw [coreArithmeticDef_660, h, mul_zero])
  have hn' := Polynomial.natDegree_mul h_step_hyp_7622 h_ne_zero_hyp_1506
  rw [← coreArithmeticDef_660, hn, hd] at hn'
  exact ⟨by omega, ⟨matrix_linear_eq_zero_of_norm_lem_2 G, coreArithmeticDef_660⟩⟩

theorem card_tot_deg_le_of_mvpoly_poly_lem_12 {k : Type} [Field k] {r : ℕ} (Φ : Fin r → MvPolynomial (Fin 2) k)
    (h : ∀ j, Φ j ≠ 0) : (∏ j, Φ j).totalDegree = ∑ j, (Φ j).totalDegree := by
  have key : ∀ s : Finset (Fin r), (∏ j ∈ s, Φ j).totalDegree = ∑ j ∈ s, (Φ j).totalDegree := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro j s hj ih
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        totalDegree_mul_of_isDomain (h j) (Finset.prod_ne_zero_iff.2 fun i _ => h i), ih]
  exact key _

theorem tot_deg_le_of_mvpoly_poly_lem_116 {k : Type} [Field k] (Φ : MvPolynomial (Fin 2) k) (hΦ : Irreducible Φ) :
    1 ≤ Φ.totalDegree := by
  by_contra h
  push Not at h
  have e := totalDegree_eq_zero_iff_eq_C.1 (by omega : Φ.totalDegree = 0)
  apply hΦ.not_isUnit
  rw [e]
  refine (isUnit_iff_ne_zero.2 fun h0 => hΦ.ne_zero ?_).map C
  rw [e, h0, map_zero]

section
variable (P : MvPolynomial (Fin 2) ℂ) [hP : Fact (Irreducible P)]

theorem ideal_prime_eq_lem_8 : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).2
    (UniqueFactorizationMonoid.irreducible_iff_prime.1 hP.out)

attribute [local instance] ideal_prime_eq_lem_8

abbrev constantZero := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {P}
abbrev coreArithmeticDef_1042 := FractionRing (constantZero P)
abbrev ι : MvPolynomial (Fin 2) ℂ →+* coreArithmeticDef_1042 P :=
  (algebraMap (constantZero P) (coreArithmeticDef_1042 P)).comp (Ideal.Quotient.mk _)

theorem polynomial_rings_exists_lem_158 (g : coreArithmeticDef_1042 P) : ∃ p q, ι P q ≠ 0 ∧ g = ι P p / ι P q := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := constantZero P) g
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨p, q, ?_, rfl⟩
  show algebraMap (constantZero P) (coreArithmeticDef_1042 P) (Ideal.Quotient.mk _ q) ≠ 0
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

omit hP in
theorem ideal_iff_of_mvpoly_poly_lem_6 (p : MvPolynomial (Fin 2) ℂ) : ι P p = 0 ↔ P ∣ p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  simp only [ι, RingHom.coe_comp, Function.comp_apply]
  exact (IsFractionRing.injective (constantZero P) (coreArithmeticDef_1042 P)).eq_iff' (map_zero _)

omit hP in
theorem polynomial_rings_eq_lem_2760 (c : ℂ) : ι P (C c) = algebraMap ℂ (coreArithmeticDef_1042 P) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (constantZero P) (coreArithmeticDef_1042 P)]
  rfl

theorem polynomial_rings_eq_lem_6746 : ℂ⟮ι P (X 0), ι P (X 1)⟯ = ⊤ := by
  have h : ∀ p, ι P p ∈ ℂ⟮ι P (X 0), ι P (X 1)⟯ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [polynomial_rings_eq_lem_2760]; exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin ℂ _ ?_)
      fin_cases i <;> simp
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨p, q, -, rfl⟩ := polynomial_rings_exists_lem_158 P g
  exact div_mem (h p) (h q)

theorem polynomial_rings_eq_lem_5456 (ht : Transcendental ℂ (ι P (X 0))) : FiniteDimensional ℂ⟮ι P (X 0)⟯ (coreArithmeticDef_1042 P) := by
  set x := ι P (X 0) with hx
  set y := ι P (X 1) with hy
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let φ : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ⟮x⟯ := aeval fun _ => AdjoinSimple.gen ℂ x
  have core_arithmetic_eq_lem_3266 : Transcendental ℂ (AdjoinSimple.gen ℂ x) := by
    rw [← transcendental_algebraMap_iff (algebraMap ℂ⟮x⟯ (coreArithmeticDef_1042 P)).injective,
      AdjoinSimple.algebraMap_gen]
    exact ht
  have hφ : Function.Injective φ :=
    (algebraicIndependent_unique_type_iff (x := fun _ : Fin 1 => AdjoinSimple.gen ℂ x)).2 core_arithmetic_eq_lem_3266
  let PolynomialRingsNs1186 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] coreArithmeticDef_1042 P :=
    ((Polynomial.aeval y).restrictScalars ℂ).comp ((Polynomial.mapAlgHom φ).comp
      ((finSuccEquiv ℂ 1).toAlgHom.comp (rename σ)))
  have val_fld_1424 : (PolynomialRingsNs1186 : MvPolynomial (Fin 2) ℂ →+* coreArithmeticDef_1042 P) = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [show (C a : MvPolynomial (Fin 2) ℂ) = algebraMap ℂ _ a from rfl]
      simp only [RingHom.coe_coe, AlgHom.commutes]
      exact (polynomial_rings_eq_lem_2760 P a).symm
    · intro i
      fin_cases i
      · simp only [PolynomialRingsNs1186, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e : (Equiv.swap (0 : Fin 2) 1) 0 = Fin.succ (0 : Fin 1) := by decide
        erw [e, finSuccEquiv_X_succ]
        simp [φ]
        rfl
      · simp only [PolynomialRingsNs1186, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e : (Equiv.swap (0 : Fin 2) 1) 1 = 0 := by decide
        erw [e, finSuccEquiv_X_zero]
        simp
        rfl
  let Q : Polynomial ℂ⟮x⟯ := Polynomial.map φ.toRingHom (finSuccEquiv ℂ 1 (rename σ P))
  have hQ : Q ≠ 0 := by
    intro h0
    have hP0 : finSuccEquiv ℂ 1 (rename σ P) = 0 :=
      Polynomial.map_injective _ hφ (by rw [Polynomial.map_zero]; exact h0)
    have : P = 0 := rename_injective σ σ.injective
      ((finSuccEquiv ℂ 1).injective (by rw [hP0, map_zero, map_zero]))
    exact hP.out.ne_zero this
  have halg : IsAlgebraic ℂ⟮x⟯ y := by
    refine ⟨Q, hQ, ?_⟩
    have h1 : PolynomialRingsNs1186 P = ι P P := by rw [← val_fld_1424]; rfl
    have h2 : ι P P = 0 := (ideal_iff_of_mvpoly_poly_lem_6 P P).2 dvd_rfl
    rw [← h2, ← h1]
    rfl
  have htop : ℂ⟮x⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact polynomial_rings_eq_lem_6746 P
  have hfin : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional halg.isIntegral
  rw [htop] at hfin
  exact (topEquiv (F := ℂ⟮x⟯) (E := coreArithmeticDef_1042 P)).toLinearEquiv.finiteDimensional

omit hP in
theorem mvpoly_poly_eq_lem_746 (p : MvPolynomial (Fin 2) ℂ) : aeval ![ι P (X 0), ι P (X 1)] p = ι P p := by
  have : (aeval ![ι P (X 0), ι P (X 1)] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] coreArithmeticDef_1042 P).toRingHom = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [polynomial_rings_eq_lem_2760]
    · intro i
      fin_cases i <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →+* coreArithmeticDef_1042 P => φ p) this

theorem submodule_mem_lem_6 (z : coreArithmeticDef_1042 P) (hz : IsAlgebraic ℂ z) : ∃ c : ℂ, algebraMap ℂ (coreArithmeticDef_1042 P) c = z := by
  have hi : IsIntegral ℂ z := hz.isIntegral
  have h1 : (minpoly ℂ z).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi))
  exact minpoly.natDegree_eq_one_iff.1 h1

theorem mvpoly_poly_deg_eq_zero_lem_10 (p : Polynomial ℂ) :
    degreeOf 1 (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [degreeOf_le_iff]
  intro m hm
  rw [Polynomial.aeval_eq_sum_range] at hm
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.1 (support_sum hm)
  have hsub : (p.coeff i • (X 0 : MvPolynomial (Fin 2) ℂ) ^ i).support ⊆
      {Finsupp.single 0 i} := by
    rw [smul_eq_C_mul, C_mul_X_pow_eq_monomial]
    exact support_monomial_subset
  rw [Finset.mem_singleton.1 (hsub hi), Finsupp.single_apply]
  simp

theorem polynomial_rings_prop_of_nat_deg_tot_deg_lem (hn : (matrix_linear_eq_zero_of_norm_lem_2 P).natDegree = P.totalDegree) (hpos : 1 ≤ P.totalDegree) :
    Transcendental ℂ (ι P (X 0)) := by
  rw [transcendental_iff]
  intro p hp
  by_contra hp0
  have e0 := Polynomial.aeval_algHom_apply (aeval ![ι P (X 0), ι P (X 1)])
    (X 0 : MvPolynomial (Fin 2) ℂ) p
  simp only [aeval_X, Matrix.cons_val_zero] at e0
  rw [e0, mvpoly_poly_eq_lem_746, ideal_iff_of_mvpoly_poly_lem_6] at hp
  obtain ⟨G, hG⟩ := hp
  have hQ : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p ≠ 0 :=
    fun h => hp0 ((transcendental_iff.1 (transcendental_X ℂ (0 : Fin 2))) p h)
  have h_ne_zero_hyp_1506 : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hQ hG
  have hd := degreeOf_mul_eq (n := (1 : Fin 2)) hP.out.ne_zero h_ne_zero_hyp_1506
  rw [← hG, mvpoly_poly_deg_eq_zero_lem_10] at hd
  have := deg_nat_deg_le_of_mvpoly_poly_lem_4 P
  omega

end

theorem tot_deg_eq_of_mvpoly_poly_lem_42 {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} (Q : MvPolynomial (Fin 2) R)
    (hφ : Function.Injective φ) : (map φ Q).totalDegree = Q.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ hφ]

theorem mvpoly_poly_eq_lem_1232 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Q : MvPolynomial (Fin 2) R)
    (d : ℕ) : homogeneousComponent d (map φ Q) = map φ (homogeneousComponent d Q) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_978 (Ψ : MvPolynomial (Fin 2) ℤ) :
    matrix_linear_eq_zero_of_norm_lem_2 (map (Int.castRingHom ℂ) Ψ) = (top Ψ).map (algebraMap ℚ ℂ) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [matrix_linear_eq_zero_of_norm_lem_2, tot_deg_eq_of_mvpoly_poly_lem_42 _ hinj, mvpoly_poly_eq_lem_1232, top]
  set PolynomialRingsNs1186 : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ := (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp
    (aeval ![(1 : Polynomial ℚ), Polynomial.X]).toRingHom with val_fld_1424
  set MatrixLinearNs1124 : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ :=
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]).toRingHom.comp (map (Int.castRingHom ℂ)) with val_fld_2760
  have h : PolynomialRingsNs1186 = MatrixLinearNs1124 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (RingHom.ext_int (PolynomialRingsNs1186.comp C) (MatrixLinearNs1124.comp C)) a
    · intro i
      fin_cases i <;> simp [PolynomialRingsNs1186, MatrixLinearNs1124]
  exact (congrArg (fun g => g (homogeneousComponent Ψ.totalDegree Ψ)) h).symm

def schemes_curves_eq_lem_254 (K : Type) [Field K] (a b c : ℤ) : MvPolynomial (Fin 2) K :=
  C (a : K) + C (b : K) * X 0 + C (c : K) * X 1

theorem tot_deg_le_lem_138 {K : Type} [Field K] (a b c : ℤ) : (schemes_curves_eq_lem_254 K a b c).totalDegree ≤ 1 := by
  unfold schemes_curves_eq_lem_254
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_C _).le.trans zero_le_one
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem polynomial_rings_eq_zero_lem_88 {K : Type} [Field K] [CharZero K] (a b c : ℤ) (r : K) (h : schemes_curves_eq_lem_254 K a b c = C r) :
    b = 0 ∧ c = 0 := by
  have e1 := congrArg (eval ![(0 : K), 0]) h
  have e2 := congrArg (eval ![(1 : K), 0]) h
  have matrix_linear_eq_lem_9940 := congrArg (eval ![(0 : K), 1]) h
  simp only [schemes_curves_eq_lem_254, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero] at e1 e2 matrix_linear_eq_lem_9940
  constructor
  · exact_mod_cast (show (b : K) = 0 by linear_combination e2 - e1)
  · exact_mod_cast (show (c : K) = 0 by linear_combination matrix_linear_eq_lem_9940 - e1)

theorem polynomial_rings_eq_lem_2362 {F : Type} [Field F] [CharZero F] (x y : F) (a b c : ℤ) :
    aeval ![x, y] (schemes_curves_eq_lem_254 ℚ a b c) = (a : F) + b * x + c * y := by
  simp [schemes_curves_eq_lem_254]

theorem mvpoly_poly_eq_lem_556 (a b c : ℤ) : map (algebraMap ℚ ℂ) (schemes_curves_eq_lem_254 ℚ a b c) = schemes_curves_eq_lem_254 ℂ a b c := by
  simp [schemes_curves_eq_lem_254]

theorem mvpoly_poly_eq_lem_1984 (Ψ : MvPolynomial (Fin 2) ℤ) :
    map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) Ψ) = map (Int.castRingHom ℂ) Ψ := by
  rw [MvPolynomial.map_map]
  congr 1

theorem mvpoly_poly_eq_lem_1212 (R : MvPolynomial (Fin 2) ℚ) (u v : Polynomial ℚ) :
    aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)] (map (algebraMap ℚ ℂ) R) =
      (aeval ![u, v] R).map (algebraMap ℚ ℂ) := by
  set PolynomialRingsNs1186 : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]).toRingHom.comp
      (map (algebraMap ℚ ℂ)) with val_fld_1424
  set MatrixLinearNs1124 : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp (aeval ![u, v]).toRingHom with val_fld_2760
  have h : PolynomialRingsNs1186 = MatrixLinearNs1124 := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_rat (PolynomialRingsNs1186.comp C) (MatrixLinearNs1124.comp C)) r
    · intro i
      fin_cases i <;> simp [PolynomialRingsNs1186, MatrixLinearNs1124]
  exact congrArg (fun g => g R) h

theorem prod_mem_lem_28 {K : Type} [Field K] (ℓ P : MvPolynomial (Fin 2) K) (u v : Polynomial K)
    (j : Polynomial K →ₐ[K] MvPolynomial (Fin 2) K) (h0 : ℓ ∣ X 0 - j u) (h1 : ℓ ∣ X 1 - j v)
    (hP : aeval ![u, v] P = 0) : ℓ ∣ P := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  have key : (Ideal.Quotient.mkₐ K (Ideal.span {ℓ})) =
      ((Ideal.Quotient.mkₐ K (Ideal.span {ℓ})).comp j).comp (aeval ![u, v]) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h0
    · simp only [AlgHom.comp_apply, aeval_X, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq, Ideal.mem_span_singleton]
      exact h1
  have := congrArg (fun φ => φ P) key
  simp only [AlgHom.comp_apply, hP, map_zero, Ideal.Quotient.mkₐ_eq_mk] at this
  exact this

theorem polynomial_rings_exists_lem_18 (a b c : ℤ) (hbc : ¬ (b = 0 ∧ c = 0)) :
    ∃ (u v : Polynomial ℚ) (j : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ),
      schemes_curves_eq_lem_254 ℚ a b c ∣ X 0 - j u ∧ schemes_curves_eq_lem_254 ℚ a b c ∣ X 1 - j v ∧ aeval ![u, v] (schemes_curves_eq_lem_254 ℚ a b c) = 0 := by
  by_cases hc : c = 0
  · subst hc
    have hb : b ≠ 0 := fun h => hbc ⟨h, rfl⟩
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    have e1 : C (b : ℚ) * C (b : ℚ)⁻¹ = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    have e2 : Polynomial.C (b : ℚ) * Polynomial.C (b : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hb', map_one]
    refine ⟨Polynomial.C (-(a : ℚ) / b), Polynomial.X, Polynomial.aeval (X 1), ⟨C (b : ℚ)⁻¹, ?_⟩,
      ⟨0, by simp⟩, ?_⟩
    · simp only [schemes_curves_eq_lem_254, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_mul,
        map_neg, Int.cast_zero, map_zero, zero_mul, add_zero]
      linear_combination (-(X 0 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [schemes_curves_eq_lem_254, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Polynomial.algebraMap_eq, div_eq_mul_inv, Int.cast_zero, map_zero, zero_mul, add_zero,
        map_neg]
      linear_combination (-(Polynomial.C (a : ℚ))) * e2
  · have hc' : (c : ℚ) ≠ 0 := by exact_mod_cast hc
    have e1 : C (c : ℚ) * C (c : ℚ)⁻¹ = (1 : MvPolynomial (Fin 2) ℚ) := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    have e2 : Polynomial.C (c : ℚ) * Polynomial.C (c : ℚ)⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hc', map_one]
    refine ⟨Polynomial.X, Polynomial.C (-(a : ℚ) / c) + Polynomial.C (-(b : ℚ) / c) * Polynomial.X,
      Polynomial.aeval (X 0), ⟨0, by simp⟩, ⟨C (c : ℚ)⁻¹, ?_⟩, ?_⟩
    · simp only [schemes_curves_eq_lem_254, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(X 1 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [schemes_curves_eq_lem_254, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Polynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X)) * e2

theorem polynomial_rings_dvd_of_mvpoly_poly_lem_10 {F : Type} [Field F] [CharZero F] (Ψ : MvPolynomial (Fin 2) ℤ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) Ψ)) (x y : F) (matrix_linear_exists_lem_288 : aeval ![x, y] Ψ = 0)
    (Φ : MvPolynomial (Fin 2) ℂ) (hΦ : ¬ IsUnit Φ) (hdvd : Φ ∣ map (Int.castRingHom ℂ) Ψ)
    (a b c : ℤ) (core_arithmetic_eq_lem_15176 : (a : F) + b * x + c * y ≠ 0) : ¬ Φ ∣ schemes_curves_eq_lem_254 ℂ a b c := by
  intro hl
  by_cases hbc : b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hbc
    have ha : (a : ℂ) ≠ 0 := by
      intro h
      apply core_arithmetic_eq_lem_15176
      have : a = 0 := by exact_mod_cast h
      simp [this]
    apply hΦ
    refine isUnit_of_dvd_unit hl ?_
    have e : schemes_curves_eq_lem_254 ℂ a 0 0 = C (a : ℂ) := by simp [schemes_curves_eq_lem_254]
    rw [e]
    exact (isUnit_iff_ne_zero.2 ha).map C
  have h_ne_zero_hyp_608 : schemes_curves_eq_lem_254 ℂ a b c ≠ 0 := fun h0 => hbc (polynomial_rings_eq_zero_lem_88 (K := ℂ) a b c 0 (by rw [h0, map_zero]))
  obtain ⟨G', hG'⟩ := hl
  have h_step_hyp_7622 : Φ ≠ 0 := by rintro rfl; rw [zero_mul] at hG'; exact h_ne_zero_hyp_608 hG'
  have h_ne_zero_hyp_712 : G' ≠ 0 := by rintro rfl; rw [mul_zero] at hG'; exact h_ne_zero_hyp_608 hG'
  have hd := totalDegree_mul_of_isDomain h_step_hyp_7622 h_ne_zero_hyp_712
  rw [← hG'] at hd
  have core_arithmetic_eq_lem_3242 := tot_deg_le_lem_138 (K := ℂ) a b c
  have hpos : 1 ≤ Φ.totalDegree := by
    by_contra h
    push Not at h
    have e := totalDegree_eq_zero_iff_eq_C.1 (by omega : Φ.totalDegree = 0)
    apply hΦ
    rw [e]
    refine (isUnit_iff_ne_zero.2 fun h0 => h_step_hyp_7622 ?_).map C
    rw [e, h0, map_zero]
  obtain ⟨g, h_eq_hyp_7670⟩ : ∃ g, G' = C g := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
  have hg : g ≠ 0 := by rintro rfl; apply h_ne_zero_hyp_712; rw [h_eq_hyp_7670, map_zero]
  have h_le_hyp_7330 : schemes_curves_eq_lem_254 ℂ a b c ∣ map (Int.castRingHom ℂ) Ψ := by
    refine dvd_trans ⟨C g⁻¹, ?_⟩ hdvd
    rw [hG', h_eq_hyp_7670, mul_assoc, ← map_mul, mul_inv_cancel₀ hg, map_one, mul_one]
  obtain ⟨u, v, j, h0, h1, hℓ⟩ := polynomial_rings_exists_lem_18 a b c hbc
  have hρ : aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]
      (map (Int.castRingHom ℂ) Ψ) = 0 := by
    obtain ⟨H, hH⟩ := h_le_hyp_7330
    rw [hH, map_mul, ← mvpoly_poly_eq_lem_556, mvpoly_poly_eq_lem_1212, hℓ, Polynomial.map_zero, zero_mul]
  rw [← mvpoly_poly_eq_lem_1984, mvpoly_poly_eq_lem_1212] at hρ
  have h_le_hyp_10960 : aeval ![u, v] (map (Int.castRingHom ℚ) Ψ) = 0 :=
    Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by rw [hρ, Polynomial.map_zero])
  obtain ⟨H, hH⟩ := prod_mem_lem_28 _ _ u v j h0 h1 h_le_hyp_10960
  rcases hirr.isUnit_or_isUnit hH with hu | hu
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    exact hbc (polynomial_rings_eq_zero_lem_88 a b c r hr)
  · obtain ⟨r, hr0, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    apply core_arithmetic_eq_lem_15176
    have e := congrArg (aeval ![x, y]) hH
    rw [← algebraMap_int_eq, aeval_map_algebraMap, matrix_linear_exists_lem_288, map_mul, hr, aeval_C, polynomial_rings_eq_lem_2362] at e
    have hr' : algebraMap ℚ F r ≠ 0 := (map_ne_zero _).2 hr0.ne_zero
    exact (mul_eq_zero.1 e.symm).resolve_right hr'

theorem polynomial_rings_prop_of_mvpoly_poly_lem_958 {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ G P : MvPolynomial (Fin 2) ℂ}
    (h : CoreArithmeticNs150 c f P) (hP : Φ * G = P) : CoreArithmeticNs150 c f Φ := by
  intro x y h0 h1
  subst hP
  apply h x y (by rw [map_mul, h0, zero_mul])
  rcases h1 with h1 | h1
  · left
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h0, h1]
    ring
  · exact Or.inr h1

theorem irred_mem_lem {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (P : R)
    (h0 : P ≠ 0) (h1 : ¬ IsUnit P) : ∃ l : List R, l.prod = P ∧ ∀ q ∈ l, Irreducible q := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h0
  have coeff_ne_zero_of_val_lem : UniqueFactorizationMonoid.factors P ≠ 0 := by
    intro h
    apply h1
    rw [h, Multiset.prod_zero, one_mul] at hu
    rw [← hu]
    exact u.isUnit
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero coeff_ne_zero_of_val_lem
  obtain ⟨t, ht⟩ := Multiset.exists_cons_of_mem ha
  have hirr : ∀ q ∈ UniqueFactorizationMonoid.factors P, Irreducible q :=
    fun q hq => UniqueFactorizationMonoid.irreducible_of_factor q hq
  refine ⟨(a * u) :: t.toList, ?_, ?_⟩
  · rw [List.prod_cons, Multiset.prod_toList, ← hu, ht, Multiset.prod_cons]
    ring
  · intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact Associated.irreducible ⟨u, rfl⟩ (hirr a ha)
    · exact hirr q (by rw [ht]; exact Multiset.mem_cons_of_mem (Multiset.mem_toList.1 hq))

attribute [local instance] ideal_prime_eq_lem_8

theorem MvpolyPolyStruct338 {F : Type} [Field F] [NumberField F] {n : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    {c : Fin 4 → Fin 3 → ℤ} {s : Fin 4 → F} {b x y : F} (hF : Frame n Ψ c s b x y)
    {f : Polynomial ℤ} (hf : ConvexMeasurePermNs n f) (hcov : CoreArithmeticNs150 c f (map (Int.castRingHom ℂ) Ψ))
    (hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0) {Φ G : MvPolynomial (Fin 2) ℂ} (hΦ : Irreducible Φ)
    (hG : Φ * G = map (Int.castRingHom ℂ) Ψ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), CoreArithmeticNs230 n c f Φ L x y := by
  have : Fact (Irreducible Φ) := ⟨hΦ⟩
  have h_step_hyp_7622 := hΦ.ne_zero
  have h_ne_zero_hyp_1506 : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hP0 hG.symm
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have h_le_hyp_10786 : (matrix_linear_eq_zero_of_norm_lem_2 (Φ * G)).natDegree = (Φ * G).totalDegree := by
    rw [hG, polynomial_rings_eq_of_mvpoly_poly_lem_978, Polynomial.natDegree_map, tot_deg_eq_of_mvpoly_poly_lem_42 _ hinj]
    exact hF.inf.1
  obtain ⟨h_step_hyp_59244, hdvd⟩ := nat_deg_tot_deg_dvd_of_mvpoly_poly_lem Φ G h_step_hyp_7622 h_ne_zero_hyp_1506 h_le_hyp_10786
  rw [hG, polynomial_rings_eq_of_mvpoly_poly_lem_978] at hdvd
  have hpos := tot_deg_le_of_mvpoly_poly_lem_116 Φ hΦ
  have h_tot_deg_le_hyp_22 : Φ.totalDegree ≤ n := by
    have h1 := totalDegree_mul_of_isDomain h_step_hyp_7622 h_ne_zero_hyp_1506
    rw [hG, tot_deg_eq_of_mvpoly_poly_lem_42 _ hinj] at h1
    have h2 := hF.size.1.1
    omega
  have matrix_linear_mem_lem_1702 := polynomial_rings_prop_of_nat_deg_tot_deg_lem Φ h_step_hyp_59244 hpos
  refine ⟨coreArithmeticDef_1042 Φ, inferInstance, inferInstance, ι Φ (X 0), ι Φ (X 1),
    ⟨⟨hΦ, h_tot_deg_le_hyp_22⟩, ?_, hF.combinatorics_graph_eq_lem_462, ⟨hf, polynomial_rings_prop_of_mvpoly_poly_lem_958 hcov hG⟩, ?_⟩⟩
  · intro t ht
    rw [ht]
    refine ⟨h_step_hyp_59244, (hF.inf.2.1.map (f := algebraMap ℚ ℂ)).of_dvd hdvd, fun i => ?_⟩
    have h3 := (hF.inf.2.2 i).map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    rw [Polynomial.coe_mapRingHom] at h3
    have h4 := h3.of_isCoprime_of_dvd_left hdvd
    convert h4 using 2 <;> simp [matrix_linear_prop_of_mvpoly_poly_lem_16, matrix_linear_eq_zero_of_norm_lem_2]
  · have hι : ∀ a b' c' : ℤ, ι Φ (schemes_curves_eq_lem_254 ℂ a b' c') =
        (a : coreArithmeticDef_1042 Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) := by
      intro a b' c'
      simp [schemes_curves_eq_lem_254]
    have core_arithmetic_eq_lem_15176 : ∀ a b' c' : ℤ, (a : F) + b' * x + c' * y ≠ 0 →
        (a : coreArithmeticDef_1042 Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) ≠ 0 := by
      intro a b' c' h h0
      rw [← hι, ideal_iff_of_mvpoly_poly_lem_6] at h0
      exact polynomial_rings_dvd_of_mvpoly_poly_lem_10 Ψ hF.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 x y hF.point.2.2 Φ hΦ.not_isUnit ⟨G, hG.symm⟩ a b' c' h h0
    refine ⟨⟨⟨_, matrix_linear_mem_lem_1702, polynomial_rings_eq_lem_5456 Φ matrix_linear_mem_lem_1702⟩, submodule_mem_lem_6 Φ⟩, matrix_linear_mem_lem_1702, polynomial_rings_eq_lem_6746 Φ,
      by rw [mvpoly_poly_eq_lem_746, (ideal_iff_of_mvpoly_poly_lem_6 Φ Φ).2 dvd_rfl], ?_, fun i => ?_, fun i j hij => ?_⟩
    · have e : ∀ j, (∑ i, (c i j : coreArithmeticDef_1042 Φ)) = 0 := fun j => by
        rw [← Int.cast_sum, hF.sum j, Int.cast_zero]
      simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Finset.sum_add_distrib, ← Finset.sum_mul, e, zero_mul, add_zero]
    · refine core_arithmetic_eq_lem_15176 _ _ _ fun h => hF.point.1.2.1 i ?_
      rw [hF.point.2.1 i]
      simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, mul_one]
      rw [h, mul_zero]
    · have h4 := core_arithmetic_eq_lem_15176 (c i 0 + c j 0) (c i 1 + c j 1) (c i 2 + c j 2) (fun h => by
        apply hF.point.1.2.2 i j hij
        rw [hF.point.2.1 i, hF.point.2.1 j]
        simp only [matrix_linear_prop_of_mvpoly_poly_lem_16]
        push_cast at h
        linear_combination b * h)
      intro h5
      apply h4
      simp only [matrix_linear_prop_of_mvpoly_poly_lem_16] at h5
      push_cast
      linear_combination h5

end SchemesCurvesNs842

theorem SchemesCurvesNs842 : MatrixLinearNs30 := by
  intro F _ _ n Ψ c s b x y hF f hf hcov
  have h_inj_hyp_226 : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have h_eq_hyp_3550 : Ψ ≠ 0 := by
    rintro rfl
    exact hF.complex_analytic_eq_zero_of_mvpoly_poly_lem_12.ne_zero (map_zero _)
  have hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h
    exact h_eq_hyp_3550 (map_injective _ h_inj_hyp_226 (by rw [h, map_zero]))
  have h_eq_hyp_6742 : (map (Int.castRingHom ℂ) Ψ).totalDegree = Ψ.totalDegree :=
    SchemesCurvesNs842.tot_deg_eq_of_mvpoly_poly_lem_42 _ h_inj_hyp_226
  have hpos : 1 ≤ Ψ.totalDegree := by
    have := SchemesCurvesNs842.tot_deg_le_of_mvpoly_poly_lem_116 _ hF.complex_analytic_eq_zero_of_mvpoly_poly_lem_12
    rwa [SchemesCurvesNs842.tot_deg_eq_of_mvpoly_poly_lem_42 _ Int.cast_injective] at this
  have h_not_hyp_92 : ¬ IsUnit (map (Int.castRingHom ℂ) Ψ) := by
    intro hu
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have : (map (Int.castRingHom ℂ) Ψ).totalDegree = 0 := by rw [hr, totalDegree_C]
    omega
  obtain ⟨l, h_step_hyp_52124, h_step_hyp_30850⟩ := SchemesCurvesNs842.irred_mem_lem _ hP0 h_not_hyp_92
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ j : Fin l.length, l.get j = map (Int.castRingHom ℂ) Ψ := by
    rw [← Fin.prod_ofFn, List.ofFn_get, h_step_hyp_52124]
  have hmem : ∀ j : Fin l.length, Irreducible (l.get j) := fun j => h_step_hyp_30850 _ (List.get_mem l j)
  refine ⟨l.length, ?_, fun j => l.get j, mvpoly_poly_tot_deg_le_lem_206, fun j => ?_⟩
  · have hsum := SchemesCurvesNs842.card_tot_deg_le_of_mvpoly_poly_lem_12 (fun j => l.get j) fun j => (hmem j).ne_zero
    rw [mvpoly_poly_tot_deg_le_lem_206, h_eq_hyp_6742] at hsum
    calc l.length = ∑ _j : Fin l.length, 1 := by simp
      _ ≤ ∑ j : Fin l.length, (l.get j).totalDegree :=
        Finset.sum_le_sum fun j _ => SchemesCurvesNs842.tot_deg_le_of_mvpoly_poly_lem_116 _ (hmem j)
      _ = Ψ.totalDegree := hsum.symm
      _ ≤ n := hF.size.1.1
  · obtain ⟨G, hG⟩ := Finset.dvd_prod_of_mem (fun j => l.get j) (Finset.mem_univ j)
    rw [mvpoly_poly_tot_deg_le_lem_206] at hG
    exact SchemesCurvesNs842.MvpolyPolyStruct338 hF hf hcov hP0 (hmem j) hG.symm

end Arithmetic2.LevelSeven.Field
