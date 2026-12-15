import Proofs.WittSubspace.AllDegreesFormDefsWittSubspaceExistsPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma polynomial_rings_eq_zero_lem_522 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0

private lemma polynomial_rings_eq_lem_5534 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private def mvpolyPolyExpDef (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)

private lemma exp_coeff_mem_of_mvpoly_poly_lem (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) :
    mvpolyPolyExpDef ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [polynomial_rings_eq_zero_lem_522]

private lemma polynomial_rings_le_of_mvpoly_poly_lem_64 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ mvpolyPolyExpDef ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private lemma exp_coeff_le_of_mvpoly_poly_lem (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) :
    house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ mvpolyPolyExpDef ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [polynomial_rings_eq_zero_lem_522] using polynomial_rings_le_of_mvpoly_poly_lem_64 ℓ η

private lemma mvpoly_poly_eq_zero_lem_20 (ℓ : ℝ) : mvpolyPolyExpDef ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [mvpolyPolyExpDef]

private lemma polynomial_rings_le_of_mvpoly_poly_lem_42 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    mvpolyPolyExpDef ℓ (p + q) ≤ mvpolyPolyExpDef ℓ p + mvpolyPolyExpDef ℓ q := by
  classical
  rw [exp_coeff_mem_of_mvpoly_poly_lem ℓ (S := p.support ∪ q.support) support_add,
    exp_coeff_mem_of_mvpoly_poly_lem ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    exp_coeff_mem_of_mvpoly_poly_lem ℓ (S := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _

private lemma sum_le_of_mvpoly_poly_lem_12 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) :
    mvpolyPolyExpDef ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvpolyPolyExpDef ℓ (f i) :=
  Finset.le_sum_of_subadditive (mvpolyPolyExpDef ℓ) (mvpoly_poly_eq_zero_lem_20 ℓ).le (polynomial_rings_le_of_mvpoly_poly_lem_42 ℓ) s f

private lemma exp_deg_le_lem (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    mvpolyPolyExpDef ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [exp_coeff_mem_of_mvpoly_poly_lem ℓ support_monomial_subset]
  simp

private lemma polynomial_rings_le_of_mvpoly_poly_lem_106 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    mvpolyPolyExpDef ℓ (p * q) ≤ mvpolyPolyExpDef ℓ p * mvpolyPolyExpDef ℓ q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_mvpoly_poly_lem_12 ℓ _ _).trans ?_
  rw [mvpolyPolyExpDef, mvpolyPolyExpDef, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ =>
    (sum_le_of_mvpoly_poly_lem_12 ℓ _ _).trans (Finset.sum_le_sum fun μ' _ => ?_)
  rw [monomial_mul_monomial]
  refine (exp_deg_le_lem ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  push_cast
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring

private lemma mvpoly_poly_supp_le_lem_122 (ℓ : ℝ) : mvpolyPolyExpDef ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, exp_coeff_mem_of_mvpoly_poly_lem ℓ support_monomial_subset]
  simp [polynomial_rings_eq_lem_5534]

private lemma prod_le_of_mvpoly_poly_lem_22 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) :
    mvpolyPolyExpDef ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, mvpolyPolyExpDef ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpoly_poly_supp_le_lem_122]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_106 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (polynomial_rings_le_of_mvpoly_poly_lem_64 ℓ _))

private lemma polynomial_rings_le_of_mvpoly_poly_lem_186 (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    mvpolyPolyExpDef ℓ (p ^ n) ≤ mvpolyPolyExpDef ℓ p ^ n := by
  induction n with
  | zero => simp [mvpoly_poly_supp_le_lem_122]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (polynomial_rings_le_of_mvpoly_poly_lem_106 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (polynomial_rings_le_of_mvpoly_poly_lem_64 ℓ _))

private lemma mvpoly_poly_le_lem_60 (ℓ : ℝ) (a : 𝓞 F) :
    mvpolyPolyExpDef ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (exp_deg_le_lem ℓ _ _).trans ?_
  simp

private lemma mvpoly_poly_exp_le_lem_6 (ℓ : ℝ) (i : Fin r) :
    mvpolyPolyExpDef ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (exp_deg_le_lem ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [polynomial_rings_eq_lem_5534]

private lemma polynomial_rings_le_of_mvpoly_poly_lem_96 {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k :=
  (monomial_le_degreeOf i hμ).trans (h i)

private lemma deg_le_of_mvpoly_poly_lem_6 {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => polynomial_rings_le_of_mvpoly_poly_lem_96 h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma card_supp_le_of_mvpoly_poly_lem_30 {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support,
      (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
    intro μ hμ
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => Nat.lt_succ_of_le (polynomial_rings_le_of_mvpoly_poly_lem_96 h hμ i)
  calc P.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun μ : Fin r →₀ ℕ => (⇑μ : Fin r → ℕ))
        · intro μ hμ
          exact hmaps μ hμ
        · intro μ _ ν _ hμν
          exact DFunLike.coe_injective hμν
    _ = (k + 1) ^ r := by simp

private lemma exp_le_lem_244 (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r

private lemma exp_exists_lem_6 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private lemma exp_supp_le_of_mvpoly_poly_lem {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) :
    mvpolyPolyExpDef ℓ (mvpolyPolyMvpolyDef_258 s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have matrixLinearDef_1242 : ∀ i, mvpolyPolyExpDef ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤
      2 * Real.exp ℓ := fun i => by
    have h1 := mvpoly_poly_le_lem_60 (r := r) ℓ (s i)
    have h2 := mvpoly_poly_exp_le_lem_6 (F := F) ℓ i
    linarith [polynomial_rings_le_of_mvpoly_poly_lem_42 ℓ (C (s i)) (X i), hs i]
  rw [mvpolyPolyMvpolyDef_258, aeval_def, eval₂_eq']
  refine (sum_le_of_mvpoly_poly_lem_12 ℓ _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (polynomial_rings_le_of_mvpoly_poly_lem_106 ℓ _ _).trans ?_
  have hconst : mvpolyPolyExpDef ℓ (algebraMap ℤ (MvPolynomial (Fin r) (𝓞 F)) (P.coeff μ)) ≤
      |((P.coeff μ : ℤ) : ℝ)| := by
    rw [eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F))]
    refine (mvpoly_poly_le_lem_60 ℓ _).trans ?_
    simp
  have mvpoly_poly_tot_deg_le_lem_206 : mvpolyPolyExpDef ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤
      ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (prod_le_of_mvpoly_poly_lem_22 ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => polynomial_rings_le_of_mvpoly_poly_lem_64 ℓ _)
      (fun i _ => (polynomial_rings_le_of_mvpoly_poly_lem_186 ℓ _ _).trans
        (pow_le_pow_left₀ (polynomial_rings_le_of_mvpoly_poly_lem_64 ℓ _) (matrixLinearDef_1242 i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i :=
        mul_le_mul hconst mvpoly_poly_tot_deg_le_lem_206 (polynomial_rings_le_of_mvpoly_poly_lem_64 ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ,
          Real.exp_nat_mul]
        ring

private lemma exp_prop_of_mvpoly_poly_lem {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : MatrixLinearTaylorNs2 ℓ k P B) : IsMvpolyPolyExpLePred6 ℓ m (mvpolyPolyMvpolyDef_258 s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨IsPolyCoeffNatDegLePred6, h_step_hyp_40776⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_step_hyp_40776 0)
  intro ν _
  refine (exp_coeff_le_of_mvpoly_poly_lem ℓ _ ν).trans ((exp_supp_le_of_mvpoly_poly_lem hs P).trans ?_)
  have hcard : (P.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast card_supp_le_of_mvpoly_poly_lem_30 IsPolyCoeffNatDegLePred6
  have htwo : (2 : ℝ) ^ (k * r) ≤ Real.exp (k * r) := by
    have := exp_exists_lem_6 (k * r)
    push_cast at this
    exact this
  calc ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree
      ≤ ∑ _μ ∈ P.support, B * 2 ^ (k * r) := Finset.sum_le_sum fun μ hμ =>
        mul_le_mul (h_step_hyp_40776 μ) (pow_le_pow_right₀ one_le_two (deg_le_of_mvpoly_poly_lem_6 IsPolyCoeffNatDegLePred6 hμ))
          (by positivity) hB
    _ = P.support.card * (B * 2 ^ (k * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * 2 ^ (k * r)) := by gcongr
    _ ≤ Real.exp (k * r) * (B * Real.exp (k * r)) := by
        gcongr
        exact exp_le_lem_244 k r
    _ = Real.exp (2 * k * r) * B := by
        rw [show (2 : ℝ) * k * r = k * r + k * r by ring, Real.exp_add]
        ring

open Finset.HasAntidiagonal in
private lemma exp_prop_of_mvpoly_poly_lem_6 {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : MatrixLinearTaylorNs2 ℓ k P B) (hP' : MatrixLinearTaylorNs2 ℓ k' P' B') :
    MatrixLinearTaylorNs2 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨IsPolyCoeffNatDegLePred6, h_step_hyp_40776⟩ := hP
  obtain ⟨h_finrank_le_hyp_42, h_step_hyp_26520⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_step_hyp_40776 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_step_hyp_26520 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (IsPolyCoeffNatDegLePred6 i) (h_finrank_le_hyp_42 i)), fun ν => ?_⟩
  have h_abs_hyp_36 : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) *
            (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (h_step_hyp_40776 _) (h_step_hyp_26520 _) (by positivity) hB
    · rw [notMem_support_iff.mp h]
      simp
  have hcard : ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card ≤
      P.support.card := by
    apply Finset.card_le_card_of_injOn Prod.fst
    · intro x hx
      exact (Finset.mem_filter.mp hx).2
    · intro x hx y hy hxy
      have h1 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hx).1
      have h2 := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hy).1
      refine Prod.ext hxy ?_
      rw [← h2, ← hxy] at h1
      exact add_left_cancel h1
  have h_card_le_hyp_198 : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤
      ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (card_supp_le_of_mvpoly_poly_lem_30 IsPolyCoeffNatDegLePred6)
  rw [coeff_mul]
  push_cast
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 :=
        Finset.sum_le_sum h_abs_hyp_36
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact exp_le_lem_244 k r

private def polynomialRingsDef_324 (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private lemma polynomial_rings_mem_lem_352 (J : Finset (Fin r)) (i : Fin r) :
    polynomialRingsDef_324 J i = if i ∈ J then 1 else 0 := by
  simp [polynomialRingsDef_324]

private lemma inj_prop_lem_24 :
    Function.Injective (polynomialRingsDef_324 (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [polynomial_rings_mem_lem_352] at this
  split_ifs at this <;> simp_all

private lemma card_deg_eq_lem (J : Finset (Fin r)) :
    (polynomialRingsDef_324 J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [polynomial_rings_mem_lem_352]

omit [NumberField F] in
private lemma polynomial_rings_eq_lem_2524 (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (polynomialRingsDef_324 J) a) = (a : 𝓞 F) * absProdMatrixDef s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [absProdMatrixDef, polynomial_rings_mem_lem_352, pow_ite, Finset.prod_ite_mem]

private lemma coeff_eq_lem_888 (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, polynomialRingsDef_324 J = μ ∧
        (∑ J', monomial (polynomialRingsDef_324 J') (c J')).coeff μ = c J) ∨
      (∑ J', monomial (polynomialRingsDef_324 J') (c J') : MvPolynomial (Fin r) ℤ).coeff μ = 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ J, polynomialRingsDef_324 J = μ
  · obtain ⟨J, rfl⟩ := h
    left
    refine ⟨J, rfl, ?_⟩
    simp [inj_prop_lem_24.eq_iff]
  · right
    exact Finset.sum_eq_zero fun J _ => by
      simp [show polynomialRingsDef_324 J ≠ μ from fun h' => h ⟨J, h'⟩]

omit [NumberField F] in
private lemma polynomial_rings_exists_lem_60 (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : PolynomialRingsNs1378 ℓ c B) : ∃ P, MatrixLinearTaylorNs2 ℓ 1 P B ∧ aeval s P = value_2 s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (polynomialRingsDef_324 J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases coeff_eq_lem_888 c μ with ⟨J, rfl, -⟩ | h
    · rw [polynomial_rings_mem_lem_352]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases coeff_eq_lem_888 c μ with ⟨J, rfl, h⟩ | h
    · rw [h, card_deg_eq_lem]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, value_2]
    exact Finset.sum_congr rfl fun J _ => polynomial_rings_eq_lem_2524 s J (c J)

theorem polynomial_rings_eq_lem_2512 : ExpStruct24 := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => exp_prop_of_mvpoly_poly_lem hs hP, fun P P' hP hP' => exp_prop_of_mvpoly_poly_lem_6 hP hP',
    fun c hc => polynomial_rings_exists_lem_60 s hc⟩

theorem polynomial_rings_eq_lem_3240 : ExpStruct24 := polynomial_rings_eq_lem_2512

end Arithmetic2.AllDegreesForm
