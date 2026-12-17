import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace100

noncomputable section

namespace aux_sym_5167.aux_sym_6426.Field

open Classical MvPolynomial aux_sym_5167.AuxNs3564 aux_sym_5167.AuxNs899 aux_sym_5167.aux_sym_6426.AuxNs3439 IntermediateField NumberField Height Module
open IsDedekindDomain AuxNs1900

namespace AuxNs5936

theorem aux_lem_27308 {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    monomial m a = C a * X 0 ^ m 0 * X 1 ^ m 1 := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two, mul_assoc]

theorem aux_sym_9757 (m : Fin 2 →₀ ℕ) : Finsupp.degree m = m 0 + m 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

def aux_sym_6746 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) : Polynomial k :=
  aeval ![1, Polynomial.X] (homogeneousComponent Q.totalDegree Q)

def aux_sym_178 {k : Type} [Field k] : MvPolynomial (Fin 2) k →ₐ[k] Polynomial (Polynomial k) :=
  aeval ![Polynomial.X, Polynomial.X * Polynomial.C Polynomial.X]

theorem poly_aeval_eq_lem_5 {k : Type} [Field k] (m : Fin 2 →₀ ℕ) (a : k) :
    aeval ![1, Polynomial.X] (monomial m a) = Polynomial.C a * Polynomial.X ^ m 1 := by
  rw [aux_lem_27308]
  simp [Polynomial.algebraMap_eq]

theorem poly_coeff_eq_of_mvpoly_lem_11 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) (d : ℕ) :
    (aux_sym_178 Q).coeff d = aeval ![1, Polynomial.X] (homogeneousComponent d Q) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m a =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial a (aux_sym_9757 m))]
    have e : aux_sym_178 (monomial m a) =
        Polynomial.C (Polynomial.C a * Polynomial.X ^ m 1) * Polynomial.X ^ (m 0 + m 1) := by
      rw [aux_lem_27308]
      simp [aux_sym_178, Polynomial.algebraMap_apply, Polynomial.algebraMap_eq, Polynomial.C_mul,
        Polynomial.C_pow]
      ring
    rw [e, Polynomial.coeff_C_mul_X_pow]
    split_ifs
    · rw [poly_aeval_eq_lem_5]
    · simp
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, hp, hq, map_add, map_add]

theorem aux_eq_lem_12492 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    aux_sym_6746 Q = (aux_sym_178 Q).coeff Q.totalDegree := (poly_coeff_eq_of_mvpoly_lem_11 Q _).symm

theorem mvpoly_poly_le_lem_11 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (aux_sym_178 Q).natDegree ≤ Q.totalDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun N hN => by
    rw [poly_coeff_eq_of_mvpoly_lem_11, homogeneousComponent_eq_zero _ _ hN, map_zero]

theorem poly_aeval_le_of_mvpoly_lem_2 {k : Type} [Field k] (R : MvPolynomial (Fin 2) k) (N : ℕ)
    (h : ∀ m ∈ R.support, m 1 ≤ N) :
    (aeval ![(1 : Polynomial k), Polynomial.X] R).natDegree ≤ N := by
  conv_lhs => rw [R.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [poly_aeval_eq_lem_5]
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (h m hm)

theorem mvpoly_poly_le_lem_29 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (aux_sym_6746 Q).natDegree ≤ Q.totalDegree := by
  refine poly_aeval_le_of_mvpoly_lem_2 _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · rw [aux_sym_9757] at h
    omega
  · exact absurd rfl hm

theorem poly_le_of_mvpoly_lem_4 {k : Type} [Field k] (Q : MvPolynomial (Fin 2) k) :
    (aux_sym_6746 Q).natDegree ≤ degreeOf 1 Q := by
  refine poly_aeval_le_of_mvpoly_lem_2 _ _ fun m hm => ?_
  rw [MvPolynomial.mem_support_iff, coeff_homogeneousComponent] at hm
  split_ifs at hm with h
  · exact monomial_le_degreeOf 1 (mem_support_iff.2 hm)
  · exact absurd rfl hm

theorem mvpoly_poly_eq_lem_2 {k : Type} [Field k] (Φ G : MvPolynomial (Fin 2) k) (hΦ : Φ ≠ 0) (hG : G ≠ 0)
    (hn : (aux_sym_6746 (Φ * G)).natDegree = (Φ * G).totalDegree) :
    (aux_sym_6746 Φ).natDegree = Φ.totalDegree ∧ aux_sym_6746 Φ ∣ aux_sym_6746 (Φ * G) := by
  have hd := totalDegree_mul_of_isDomain hΦ hG
  have h1 := mvpoly_poly_le_lem_29 Φ
  have h2 := mvpoly_poly_le_lem_29 G
  by_cases h0 : aux_sym_6746 (Φ * G) = 0
  · rw [h0, Polynomial.natDegree_zero] at hn
    exact ⟨by omega, h0 ▸ dvd_zero _⟩
  have hsP : (aux_sym_178 (Φ * G)).natDegree = (Φ * G).totalDegree :=
    le_antisymm (mvpoly_poly_le_lem_11 _) (Polynomial.le_natDegree_of_ne_zero (by rw [← aux_eq_lem_12492]; exact h0))
  have h_step_34249 : aux_sym_178 Φ ≠ 0 := fun h => h0 (by rw [aux_eq_lem_12492, map_mul, h, zero_mul, Polynomial.coeff_zero])
  have hsG : aux_sym_178 G ≠ 0 := fun h => h0 (by rw [aux_eq_lem_12492, map_mul, h, mul_zero, Polynomial.coeff_zero])
  have hm := Polynomial.natDegree_mul h_step_34249 hsG
  rw [← map_mul, hsP, hd] at hm
  have h3 := mvpoly_poly_le_lem_11 Φ
  have h4 := mvpoly_poly_le_lem_11 G
  have h_step_4284 : (aux_sym_178 Φ).natDegree = Φ.totalDegree := by omega
  have h_step_25590 : (aux_sym_178 G).natDegree = G.totalDegree := by omega
  have aux_sym_3847 : aux_sym_6746 Φ = (aux_sym_178 Φ).leadingCoeff := by rw [aux_eq_lem_12492, Polynomial.leadingCoeff, h_step_4284]
  have h_step_37178 : aux_sym_6746 G = (aux_sym_178 G).leadingCoeff := by rw [aux_eq_lem_12492, Polynomial.leadingCoeff, h_step_25590]
  have aux_sym_2418 : aux_sym_6746 (Φ * G) = (aux_sym_178 (Φ * G)).leadingCoeff := by
    rw [aux_eq_lem_12492, Polynomial.leadingCoeff, hsP]
  rw [map_mul, Polynomial.leadingCoeff_mul, ← aux_sym_3847, ← h_step_37178] at aux_sym_2418
  have h_step_6692 : aux_sym_6746 Φ ≠ 0 := fun h => h0 (by rw [aux_sym_2418, h, zero_mul])
  have h_step_41509 : aux_sym_6746 G ≠ 0 := fun h => h0 (by rw [aux_sym_2418, h, mul_zero])
  have hn' := Polynomial.natDegree_mul h_step_6692 h_step_41509
  rw [← aux_sym_2418, hn, hd] at hn'
  exact ⟨by omega, ⟨aux_sym_6746 G, aux_sym_2418⟩⟩

theorem mvpoly_prod_lem_4 {k : Type} [Field k] {r : ℕ} (Φ : Fin r → MvPolynomial (Fin 2) k)
    (h : ∀ j, Φ j ≠ 0) : (∏ j, Φ j).totalDegree = ∑ j, (Φ j).totalDegree := by
  have key : ∀ s : Finset (Fin r), (∏ j ∈ s, Φ j).totalDegree = ∑ j ∈ s, (Φ j).totalDegree := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro j s hj ih
      rw [Finset.prod_insert hj, Finset.sum_insert hj,
        totalDegree_mul_of_isDomain (h j) (Finset.prod_ne_zero_iff.2 fun i _ => h i), ih]
  exact key _

theorem mvpoly_le_lem_113 {k : Type} [Field k] (Φ : MvPolynomial (Fin 2) k) (hΦ : Irreducible Φ) :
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

theorem ideal_lem_4 : (Ideal.span {P}).IsPrime :=
  (Ideal.span_singleton_prime hP.out.ne_zero).2
    (UniqueFactorizationMonoid.irreducible_iff_prime.1 hP.out)

attribute [local instance] ideal_lem_4

abbrev aux_sym_9577 := MvPolynomial (Fin 2) ℂ ⧸ Ideal.span {P}
abbrev aux_sym_3875 := FractionRing (aux_sym_9577 P)
abbrev ι : MvPolynomial (Fin 2) ℂ →+* aux_sym_3875 P :=
  (algebraMap (aux_sym_9577 P) (aux_sym_3875 P)).comp (Ideal.Quotient.mk _)

theorem aux_ne_zero_lem_214 (g : aux_sym_3875 P) : ∃ p q, ι P q ≠ 0 ∧ g = ι P p / ι P q := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := aux_sym_9577 P) g
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective b
  refine ⟨p, q, ?_, rfl⟩
  show algebraMap (aux_sym_9577 P) (aux_sym_3875 P) (Ideal.Quotient.mk _ q) ≠ 0
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

omit hP in
theorem iff_of_mvpoly_complex_lem_2 (p : MvPolynomial (Fin 2) ℂ) : ι P p = 0 ↔ P ∣ p := by
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem]
  simp only [ι, RingHom.coe_comp, Function.comp_apply]
  exact (IsFractionRing.injective (aux_sym_9577 P) (aux_sym_3875 P)).eq_iff' (map_zero _)

omit hP in
theorem alg_hom_complex_eq_lem_14 (c : ℂ) : ι P (C c) = algebraMap ℂ (aux_sym_3875 P) c := by
  rw [IsScalarTower.algebraMap_apply ℂ (aux_sym_9577 P) (aux_sym_3875 P)]
  rfl

theorem aux_lem_30252 : ℂ⟮ι P (X 0), ι P (X 1)⟯ = ⊤ := by
  have h : ∀ p, ι P p ∈ ℂ⟮ι P (X 0), ι P (X 1)⟯ := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C c => rw [alg_hom_complex_eq_lem_14]; exact IntermediateField.algebraMap_mem _ _
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      refine mul_mem hp (IntermediateField.subset_adjoin ℂ _ ?_)
      fin_cases i <;> simp
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨p, q, -, rfl⟩ := aux_ne_zero_lem_214 P g
  exact div_mem (h p) (h q)

theorem aux_sym_8133 (ht : Transcendental ℂ (ι P (X 0))) : FiniteDimensional ℂ⟮ι P (X 0)⟯ (aux_sym_3875 P) := by
  set x := ι P (X 0) with hx
  set y := ι P (X 1) with hy
  let σ : Fin 2 ≃ Fin 2 := Equiv.swap 0 1
  let φ : MvPolynomial (Fin 1) ℂ →ₐ[ℂ] ℂ⟮x⟯ := aeval fun _ => AdjoinSimple.gen ℂ x
  have aux_sym_1552 : Transcendental ℂ (AdjoinSimple.gen ℂ x) := by
    rw [← transcendental_algebraMap_iff (algebraMap ℂ⟮x⟯ (aux_sym_3875 P)).injective,
      AdjoinSimple.algebraMap_gen]
    exact ht
  have hφ : Function.Injective φ :=
    (algebraicIndependent_unique_type_iff (x := fun _ : Fin 1 => AdjoinSimple.gen ℂ x)).2 aux_sym_1552
  let aux_sym_5369 : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] aux_sym_3875 P :=
    ((Polynomial.aeval y).restrictScalars ℂ).comp ((Polynomial.mapAlgHom φ).comp
      ((finSuccEquiv ℂ 1).toAlgHom.comp (rename σ)))
  have aux_sym_2568 : (aux_sym_5369 : MvPolynomial (Fin 2) ℂ →+* aux_sym_3875 P) = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [show (C a : MvPolynomial (Fin 2) ℂ) = algebraMap ℂ _ a from rfl]
      simp only [RingHom.coe_coe, AlgHom.commutes]
      exact (alg_hom_complex_eq_lem_14 P a).symm
    · intro i
      fin_cases i
      · simp only [aux_sym_5369, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
          rename_X]
        have e : (Equiv.swap (0 : Fin 2) 1) 0 = Fin.succ (0 : Fin 1) := by decide
        erw [e, finSuccEquiv_X_succ]
        simp [φ]
        rfl
      · simp only [aux_sym_5369, σ, RingHom.coe_coe, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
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
    have h1 : aux_sym_5369 P = ι P P := by rw [← aux_sym_2568]; rfl
    have h2 : ι P P = 0 := (iff_of_mvpoly_complex_lem_2 P P).2 dvd_rfl
    rw [← h2, ← h1]
    rfl
  have htop : ℂ⟮x⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective ℂ
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact aux_lem_30252 P
  have hfin : FiniteDimensional ℂ⟮x⟯ ℂ⟮x⟯⟮y⟯ := adjoin.finiteDimensional halg.isIntegral
  rw [htop] at hfin
  exact (topEquiv (F := ℂ⟮x⟯) (E := aux_sym_3875 P)).toLinearEquiv.finiteDimensional

omit hP in
theorem aeval_eq_of_mvpoly_complex_lem_5 (p : MvPolynomial (Fin 2) ℂ) : aeval ![ι P (X 0), ι P (X 1)] p = ι P p := by
  have : (aeval ![ι P (X 0), ι P (X 1)] : MvPolynomial (Fin 2) ℂ →ₐ[ℂ] aux_sym_3875 P).toRingHom = ι P := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [alg_hom_complex_eq_lem_14]
    · intro i
      fin_cases i <;> simp
  exact congrArg (fun φ : MvPolynomial (Fin 2) ℂ →+* aux_sym_3875 P => φ p) this

theorem aux_decl_184 (z : aux_sym_3875 P) (hz : IsAlgebraic ℂ z) : ∃ c : ℂ, algebraMap ℂ (aux_sym_3875 P) c = z := by
  have hi : IsIntegral ℂ z := hz.isIntegral
  have h1 : (minpoly ℂ z).natDegree = 1 :=
    Polynomial.natDegree_eq_of_degree_eq_some
      (IsAlgClosed.degree_eq_one_of_irreducible ℂ (minpoly.irreducible hi))
  exact minpoly.natDegree_eq_one_iff.1 h1

theorem mvpoly_poly_eq_zero_lem_20 (p : Polynomial ℂ) :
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

theorem complex_of_mvpoly_poly_lem_2 (hn : (aux_sym_6746 P).natDegree = P.totalDegree) (hpos : 1 ≤ P.totalDegree) :
    Transcendental ℂ (ι P (X 0)) := by
  rw [transcendental_iff]
  intro p hp
  by_contra hp0
  have e0 := Polynomial.aeval_algHom_apply (aeval ![ι P (X 0), ι P (X 1)])
    (X 0 : MvPolynomial (Fin 2) ℂ) p
  simp only [aeval_X, Matrix.cons_val_zero] at e0
  rw [e0, aeval_eq_of_mvpoly_complex_lem_5, iff_of_mvpoly_complex_lem_2] at hp
  obtain ⟨G, hG⟩ := hp
  have hQ : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) ℂ) p ≠ 0 :=
    fun h => hp0 ((transcendental_iff.1 (transcendental_X ℂ (0 : Fin 2))) p h)
  have h_step_41509 : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hQ hG
  have hd := degreeOf_mul_eq (n := (1 : Fin 2)) hP.out.ne_zero h_step_41509
  rw [← hG, mvpoly_poly_eq_zero_lem_20] at hd
  have := poly_le_of_mvpoly_lem_4 P
  omega

end

theorem mvpoly_eq_of_ring_hom_lem_22 {R S : Type} [CommRing R] [CommRing S] {φ : R →+* S} (Q : MvPolynomial (Fin 2) R)
    (hφ : Function.Injective φ) : (map φ Q).totalDegree = Q.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ hφ]

theorem aux_lem_15158 {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S) (Q : MvPolynomial (Fin 2) R)
    (d : ℕ) : homogeneousComponent d (map φ Q) = map φ (homogeneousComponent d Q) := by
  ext m
  simp only [coeff_homogeneousComponent, coeff_map]
  split_ifs <;> simp

theorem alg_hom_complex_eq_of_mvpoly_lem_9 (Ψ : MvPolynomial (Fin 2) ℤ) :
    aux_sym_6746 (map (Int.castRingHom ℂ) Ψ) = (top Ψ).map (algebraMap ℚ ℂ) := by
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  rw [aux_sym_6746, mvpoly_eq_of_ring_hom_lem_22 _ hinj, aux_lem_15158, top]
  set aux_sym_5369 : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ := (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp
    (aeval ![(1 : Polynomial ℚ), Polynomial.X]).toRingHom with aux_sym_2568
  set aux_sym_4354 : MvPolynomial (Fin 2) ℤ →+* Polynomial ℂ :=
    (aeval ![(1 : Polynomial ℂ), Polynomial.X]).toRingHom.comp (map (Int.castRingHom ℂ)) with aux_sym_4641
  have h : aux_sym_5369 = aux_sym_4354 := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact RingHom.congr_fun (RingHom.ext_int (aux_sym_5369.comp C) (aux_sym_4354.comp C)) a
    · intro i
      fin_cases i <;> simp [aux_sym_5369, aux_sym_4354]
  exact (congrArg (fun g => g (homogeneousComponent Ψ.totalDegree Ψ)) h).symm

def aux_sym_951 (K : Type) [Field K] (a b c : ℤ) : MvPolynomial (Fin 2) K :=
  C (a : K) + C (b : K) * X 0 + C (c : K) * X 1

theorem mvpoly_le_lem_247 {K : Type} [Field K] (a b c : ℤ) : (aux_sym_951 K a b c).totalDegree ≤ 1 := by
  unfold aux_sym_951
  refine (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
  · exact (totalDegree_C _).le.trans zero_le_one
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))
  · exact (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add]))

theorem aux_eq_zero_lem_339 {K : Type} [Field K] [CharZero K] (a b c : ℤ) (r : K) (h : aux_sym_951 K a b c = C r) :
    b = 0 ∧ c = 0 := by
  have e1 := congrArg (eval ![(0 : K), 0]) h
  have e2 := congrArg (eval ![(1 : K), 0]) h
  have aux_sym_7858 := congrArg (eval ![(0 : K), 1]) h
  simp only [aux_sym_951, map_add, map_mul, eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, mul_one, add_zero] at e1 e2 aux_sym_7858
  constructor
  · exact_mod_cast (show (b : K) = 0 by linear_combination e2 - e1)
  · exact_mod_cast (show (c : K) = 0 by linear_combination aux_sym_7858 - e1)

theorem aeval_eq_lem_52 {F : Type} [Field F] [CharZero F] (x y : F) (a b c : ℤ) :
    aeval ![x, y] (aux_sym_951 ℚ a b c) = (a : F) + b * x + c * y := by
  simp [aux_sym_951]

theorem alg_hom_complex_eq_lem_7 (a b c : ℤ) : map (algebraMap ℚ ℂ) (aux_sym_951 ℚ a b c) = aux_sym_951 ℂ a b c := by
  simp [aux_sym_951]

theorem aux_lem_25266 (Ψ : MvPolynomial (Fin 2) ℤ) :
    map (algebraMap ℚ ℂ) (map (Int.castRingHom ℚ) Ψ) = map (Int.castRingHom ℂ) Ψ := by
  rw [MvPolynomial.map_map]
  congr 1

theorem aux_lem_14912 (R : MvPolynomial (Fin 2) ℚ) (u v : Polynomial ℚ) :
    aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)] (map (algebraMap ℚ ℂ) R) =
      (aeval ![u, v] R).map (algebraMap ℚ ℂ) := by
  set aux_sym_5369 : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]).toRingHom.comp
      (map (algebraMap ℚ ℂ)) with aux_sym_2568
  set aux_sym_4354 : MvPolynomial (Fin 2) ℚ →+* Polynomial ℂ :=
    (Polynomial.mapRingHom (algebraMap ℚ ℂ)).comp (aeval ![u, v]).toRingHom with aux_sym_4641
  have h : aux_sym_5369 = aux_sym_4354 := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_rat (aux_sym_5369.comp C) (aux_sym_4354.comp C)) r
    · intro i
      fin_cases i <;> simp [aux_sym_5369, aux_sym_4354]
  exact congrArg (fun g => g R) h

theorem aux_lem_3144 {K : Type} [Field K] (ℓ P : MvPolynomial (Fin 2) K) (u v : Polynomial K)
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

theorem aux_sym_350 (a b c : ℤ) (hbc : ¬ (b = 0 ∧ c = 0)) :
    ∃ (u v : Polynomial ℚ) (j : Polynomial ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ),
      aux_sym_951 ℚ a b c ∣ X 0 - j u ∧ aux_sym_951 ℚ a b c ∣ X 1 - j v ∧ aeval ![u, v] (aux_sym_951 ℚ a b c) = 0 := by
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
    · simp only [aux_sym_951, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_mul,
        map_neg, Int.cast_zero, map_zero, zero_mul, add_zero]
      linear_combination (-(X 0 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [aux_sym_951, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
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
    · simp only [aux_sym_951, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        MvPolynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(X 1 : MvPolynomial (Fin 2) ℚ)) * e1
    · simp only [aux_sym_951, map_add, map_mul, aeval_C, aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, Polynomial.algebraMap_eq, div_eq_mul_inv, map_neg]
      linear_combination (-(Polynomial.C (a : ℚ) + Polynomial.C (b : ℚ) * Polynomial.X)) * e2

theorem aux_sym_1840 {F : Type} [Field F] [CharZero F] (Ψ : MvPolynomial (Fin 2) ℤ)
    (hirr : Irreducible (map (Int.castRingHom ℚ) Ψ)) (x y : F) (aux_sym_2202 : aeval ![x, y] Ψ = 0)
    (Φ : MvPolynomial (Fin 2) ℂ) (hΦ : ¬ IsUnit Φ) (hdvd : Φ ∣ map (Int.castRingHom ℂ) Ψ)
    (a b c : ℤ) (aux_sym_6589 : (a : F) + b * x + c * y ≠ 0) : ¬ Φ ∣ aux_sym_951 ℂ a b c := by
  intro hl
  by_cases hbc : b = 0 ∧ c = 0
  · obtain ⟨rfl, rfl⟩ := hbc
    have ha : (a : ℂ) ≠ 0 := by
      intro h
      apply aux_sym_6589
      have : a = 0 := by exact_mod_cast h
      simp [this]
    apply hΦ
    refine isUnit_of_dvd_unit hl ?_
    have e : aux_sym_951 ℂ a 0 0 = C (a : ℂ) := by simp [aux_sym_951]
    rw [e]
    exact (isUnit_iff_ne_zero.2 ha).map C
  have h_step_17229 : aux_sym_951 ℂ a b c ≠ 0 := fun h0 => hbc (aux_eq_zero_lem_339 (K := ℂ) a b c 0 (by rw [h0, map_zero]))
  obtain ⟨G', hG'⟩ := hl
  have h_step_6692 : Φ ≠ 0 := by rintro rfl; rw [zero_mul] at hG'; exact h_step_17229 hG'
  have h_step_20820 : G' ≠ 0 := by rintro rfl; rw [mul_zero] at hG'; exact h_step_17229 hG'
  have hd := totalDegree_mul_of_isDomain h_step_6692 h_step_20820
  rw [← hG'] at hd
  have aux_sym_1538 := mvpoly_le_lem_247 (K := ℂ) a b c
  have hpos : 1 ≤ Φ.totalDegree := by
    by_contra h
    push Not at h
    have e := totalDegree_eq_zero_iff_eq_C.1 (by omega : Φ.totalDegree = 0)
    apply hΦ
    rw [e]
    refine (isUnit_iff_ne_zero.2 fun h0 => h_step_6692 ?_).map C
    rw [e, h0, map_zero]
  obtain ⟨g, h_step_43943⟩ : ∃ g, G' = C g := ⟨_, totalDegree_eq_zero_iff_eq_C.1 (by omega)⟩
  have hg : g ≠ 0 := by rintro rfl; apply h_step_20820; rw [h_step_43943, map_zero]
  have h_step_26212 : aux_sym_951 ℂ a b c ∣ map (Int.castRingHom ℂ) Ψ := by
    refine dvd_trans ⟨C g⁻¹, ?_⟩ hdvd
    rw [hG', h_step_43943, mul_assoc, ← map_mul, mul_inv_cancel₀ hg, map_one, mul_one]
  obtain ⟨u, v, j, h0, h1, hℓ⟩ := aux_sym_350 a b c hbc
  have hρ : aeval ![u.map (algebraMap ℚ ℂ), v.map (algebraMap ℚ ℂ)]
      (map (Int.castRingHom ℂ) Ψ) = 0 := by
    obtain ⟨H, hH⟩ := h_step_26212
    rw [hH, map_mul, ← alg_hom_complex_eq_lem_7, aux_lem_14912, hℓ, Polynomial.map_zero, zero_mul]
  rw [← aux_lem_25266, aux_lem_14912] at hρ
  have h_step_39170 : aeval ![u, v] (map (Int.castRingHom ℚ) Ψ) = 0 :=
    Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
      (by rw [hρ, Polynomial.map_zero])
  obtain ⟨H, hH⟩ := aux_lem_3144 _ _ u v j h0 h1 h_step_39170
  rcases hirr.isUnit_or_isUnit hH with hu | hu
  · obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    exact hbc (aux_eq_zero_lem_339 a b c r hr)
  · obtain ⟨r, hr0, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    apply aux_sym_6589
    have e := congrArg (aeval ![x, y]) hH
    rw [← algebraMap_int_eq, aeval_map_algebraMap, aux_sym_2202, map_mul, hr, aeval_C, aeval_eq_lem_52] at e
    have hr' : algebraMap ℚ F r ≠ 0 := (map_ne_zero _).2 hr0.ne_zero
    exact (mul_eq_zero.1 e.symm).resolve_right hr'

theorem of_mvpoly_poly_lem_105 {c : Fin 4 → Fin 3 → ℤ} {f : Polynomial ℤ} {Φ G P : MvPolynomial (Fin 2) ℂ}
    (h : AuxNs295 c f P) (hP : Φ * G = P) : AuxNs295 c f Φ := by
  intro x y h0 h1
  subst hP
  apply h x y (by rw [map_mul, h0, zero_mul])
  rcases h1 with h1 | h1
  · left
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, h0, h1]
    ring
  · exact Or.inr h1

theorem list_prod_eq_lem_3 {R : Type} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R] (P : R)
    (h0 : P ≠ 0) (h1 : ¬ IsUnit P) : ∃ l : List R, l.prod = P ∧ ∀ q ∈ l, Irreducible q := by
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod h0
  have aux_sym_8036 : UniqueFactorizationMonoid.factors P ≠ 0 := by
    intro h
    apply h1
    rw [h, Multiset.prod_zero, one_mul] at hu
    rw [← hu]
    exact u.isUnit
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero aux_sym_8036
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

attribute [local instance] ideal_lem_4

theorem complex_exists_of_number_field_mvpoly_lem {F : Type} [Field F] [NumberField F] {n : ℕ} {Ψ : MvPolynomial (Fin 2) ℤ}
    {c : Fin 4 → Fin 3 → ℤ} {s : Fin 4 → F} {b x y : F} (hF : Frame n Ψ c s b x y)
    {f : Polynomial ℤ} (hf : aux_sym_270 n f) (hcov : AuxNs295 c f (map (Int.castRingHom ℂ) Ψ))
    (hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0) {Φ G : MvPolynomial (Fin 2) ℂ} (hΦ : Irreducible Φ)
    (hG : Φ * G = map (Int.castRingHom ℂ) Ψ) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x y : L), AuxNs445 n c f Φ L x y := by
  have : Fact (Irreducible Φ) := ⟨hΦ⟩
  have h_step_6692 := hΦ.ne_zero
  have h_step_41509 : G ≠ 0 := by rintro rfl; rw [mul_zero] at hG; exact hP0 hG.symm
  have hinj : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have h_step_38524 : (aux_sym_6746 (Φ * G)).natDegree = (Φ * G).totalDegree := by
    rw [hG, alg_hom_complex_eq_of_mvpoly_lem_9, Polynomial.natDegree_map, mvpoly_eq_of_ring_hom_lem_22 _ hinj]
    exact hF.inf.1
  obtain ⟨h_step_52423, hdvd⟩ := mvpoly_poly_eq_lem_2 Φ G h_step_6692 h_step_41509 h_step_38524
  rw [hG, alg_hom_complex_eq_of_mvpoly_lem_9] at hdvd
  have hpos := mvpoly_le_lem_113 Φ hΦ
  have h_step_13267 : Φ.totalDegree ≤ n := by
    have h1 := totalDegree_mul_of_isDomain h_step_6692 h_step_41509
    rw [hG, mvpoly_eq_of_ring_hom_lem_22 _ hinj] at h1
    have h2 := hF.size.1.1
    omega
  have aux_sym_6778 := complex_of_mvpoly_poly_lem_2 Φ h_step_52423 hpos
  refine ⟨aux_sym_3875 Φ, inferInstance, inferInstance, ι Φ (X 0), ι Φ (X 1),
    ⟨⟨hΦ, h_step_13267⟩, ?_, hF.aux_sym_1139, ⟨hf, of_mvpoly_poly_lem_105 hcov hG⟩, ?_⟩⟩
  · intro t ht
    rw [ht]
    refine ⟨h_step_52423, (hF.inf.2.1.map (f := algebraMap ℚ ℂ)).of_dvd hdvd, fun i => ?_⟩
    have h3 := (hF.inf.2.2 i).map (Polynomial.mapRingHom (algebraMap ℚ ℂ))
    rw [Polynomial.coe_mapRingHom] at h3
    have h4 := h3.of_isCoprime_of_dvd_left hdvd
    convert h4 using 2 <;> simp [aux_sym_378, aux_sym_6746]
  · have hι : ∀ a b' c' : ℤ, ι Φ (aux_sym_951 ℂ a b' c') =
        (a : aux_sym_3875 Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) := by
      intro a b' c'
      simp [aux_sym_951]
    have aux_sym_6589 : ∀ a b' c' : ℤ, (a : F) + b' * x + c' * y ≠ 0 →
        (a : aux_sym_3875 Φ) * 1 + b' * ι Φ (X 0) + c' * ι Φ (X 1) ≠ 0 := by
      intro a b' c' h h0
      rw [← hι, iff_of_mvpoly_complex_lem_2] at h0
      exact aux_sym_1840 Ψ hF.aux_sym_4779 x y hF.point.2.2 Φ hΦ.not_isUnit ⟨G, hG.symm⟩ a b' c' h h0
    refine ⟨⟨⟨_, aux_sym_6778, aux_sym_8133 Φ aux_sym_6778⟩, aux_decl_184 Φ⟩, aux_sym_6778, aux_lem_30252 Φ,
      by rw [aeval_eq_of_mvpoly_complex_lem_5, (iff_of_mvpoly_complex_lem_2 Φ Φ).2 dvd_rfl], ?_, fun i => ?_, fun i j hij => ?_⟩
    · have e : ∀ j, (∑ i, (c i j : aux_sym_3875 Φ)) = 0 := fun j => by
        rw [← Int.cast_sum, hF.sum j, Int.cast_zero]
      simp only [aux_sym_378, Finset.sum_add_distrib, ← Finset.sum_mul, e, zero_mul, add_zero]
    · refine aux_sym_6589 _ _ _ fun h => hF.point.1.2.1 i ?_
      rw [hF.point.2.1 i]
      simp only [aux_sym_378, mul_one]
      rw [h, mul_zero]
    · have h4 := aux_sym_6589 (c i 0 + c j 0) (c i 1 + c j 1) (c i 2 + c j 2) (fun h => by
        apply hF.point.1.2.2 i j hij
        rw [hF.point.2.1 i, hF.point.2.1 j]
        simp only [aux_sym_378]
        push_cast at h
        linear_combination b * h)
      intro h5
      apply h4
      simp only [aux_sym_378] at h5
      push_cast
      linear_combination h5

end AuxNs5936

theorem AuxNs5936 : AuxStruct11 := by
  intro F _ _ n Ψ c s b x y hF f hf hcov
  have h_step_38312 : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have h_step_20187 : Ψ ≠ 0 := by
    rintro rfl
    exact hF.aux_sym_4779.ne_zero (map_zero _)
  have hP0 : map (Int.castRingHom ℂ) Ψ ≠ 0 := by
    intro h
    exact h_step_20187 (map_injective _ h_step_38312 (by rw [h, map_zero]))
  have h_step_38688 : (map (Int.castRingHom ℂ) Ψ).totalDegree = Ψ.totalDegree :=
    AuxNs5936.mvpoly_eq_of_ring_hom_lem_22 _ h_step_38312
  have hpos : 1 ≤ Ψ.totalDegree := by
    have := AuxNs5936.mvpoly_le_lem_113 _ hF.aux_sym_4779
    rwa [AuxNs5936.mvpoly_eq_of_ring_hom_lem_22 _ Int.cast_injective] at this
  have h_step_21319 : ¬ IsUnit (map (Int.castRingHom ℂ) Ψ) := by
    intro hu
    obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    have : (map (Int.castRingHom ℂ) Ψ).totalDegree = 0 := by rw [hr, totalDegree_C]
    omega
  obtain ⟨l, h_step_46150, h_step_27234⟩ := AuxNs5936.list_prod_eq_lem_3 _ hP0 h_step_21319
  have aux_sym_8200 : ∏ j : Fin l.length, l.get j = map (Int.castRingHom ℂ) Ψ := by
    rw [← Fin.prod_ofFn, List.ofFn_get, h_step_46150]
  have hmem : ∀ j : Fin l.length, Irreducible (l.get j) := fun j => h_step_27234 _ (List.get_mem l j)
  refine ⟨l.length, ?_, fun j => l.get j, aux_sym_8200, fun j => ?_⟩
  · have hsum := AuxNs5936.mvpoly_prod_lem_4 (fun j => l.get j) fun j => (hmem j).ne_zero
    rw [aux_sym_8200, h_step_38688] at hsum
    calc l.length = ∑ _j : Fin l.length, 1 := by simp
      _ ≤ ∑ j : Fin l.length, (l.get j).totalDegree :=
        Finset.sum_le_sum fun j _ => AuxNs5936.mvpoly_le_lem_113 _ (hmem j)
      _ = Ψ.totalDegree := hsum.symm
      _ ≤ n := hF.size.1.1
  · obtain ⟨G, hG⟩ := Finset.dvd_prod_of_mem (fun j => l.get j) (Finset.mem_univ j)
    rw [aux_sym_8200] at hG
    exact AuxNs5936.complex_exists_of_number_field_mvpoly_lem hF hf hcov hP0 (hmem j) hG.symm

end aux_sym_5167.aux_sym_6426.Field
