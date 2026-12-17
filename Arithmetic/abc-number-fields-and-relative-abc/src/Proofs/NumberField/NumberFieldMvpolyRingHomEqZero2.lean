import Proofs.NumberField.NumberFieldPlaceMvpoly146

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

variable {F : Type} [Field F] [NumberField F] {r : ℕ}

private lemma aux_eq_zero_lem_2164 : house (0 : F) = 0 := by
  simpa using house_intCast (K := F) 0

private lemma aux_eq_lem_12361 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private def aux_sym_6391 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) : ℝ :=
  ∑ μ ∈ η.support, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree)

private lemma exp_coeff_eq_of_mvpoly_lem (ℓ : ℝ) {η : MvPolynomial (Fin r) (𝓞 F)}
    {S : Finset (Fin r →₀ ℕ)} (h : η.support ⊆ S) :
    aux_sym_6391 ℓ η = ∑ μ ∈ S, house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree) := by
  refine Finset.sum_subset h fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ]
  simp [aux_eq_zero_lem_2164]

private lemma aux_le_lem_4554 (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F)) :
    0 ≤ aux_sym_6391 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private lemma exp_coeff_le_of_mvpoly_lem (ℓ : ℝ) (η : MvPolynomial (Fin r) (𝓞 F))
    (ν : Fin r →₀ ℕ) :
    house ((η.coeff ν : 𝓞 F) : F) * Real.exp (ℓ * ν.degree) ≤ aux_sym_6391 ℓ η := by
  by_cases hν : ν ∈ η.support
  · exact Finset.single_le_sum
      (f := fun μ => house ((η.coeff μ : 𝓞 F) : F) * Real.exp (ℓ * μ.degree))
      (fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le) hν
  · rw [notMem_support_iff.mp hν]
    simpa [aux_eq_zero_lem_2164] using aux_le_lem_4554 ℓ η

private lemma mvpoly_eq_zero_lem (ℓ : ℝ) : aux_sym_6391 ℓ (0 : MvPolynomial (Fin r) (𝓞 F)) = 0 := by
  simp [aux_sym_6391]

private lemma aux_le_lem_2677 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    aux_sym_6391 ℓ (p + q) ≤ aux_sym_6391 ℓ p + aux_sym_6391 ℓ q := by
  classical
  rw [exp_coeff_eq_of_mvpoly_lem ℓ (S := p.support ∪ q.support) support_add,
    exp_coeff_eq_of_mvpoly_lem ℓ (S := p.support ∪ q.support) Finset.subset_union_left,
    exp_coeff_eq_of_mvpoly_lem ℓ (S := p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  have hc : (((p + q).coeff μ : 𝓞 F) : F) = (p.coeff μ : F) + (q.coeff μ : F) := by simp
  rw [← add_mul, hc]
  gcongr
  exact house_add_le _ _

private lemma sum_le_of_finset_lem_18 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin r) (𝓞 F)) :
    aux_sym_6391 ℓ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, aux_sym_6391 ℓ (f i) :=
  Finset.le_sum_of_subadditive (aux_sym_6391 ℓ) (mvpoly_eq_zero_lem ℓ).le (aux_le_lem_2677 ℓ) s f

private lemma exp_le_lem_145 (ℓ : ℝ) (ν : Fin r →₀ ℕ) (a : 𝓞 F) :
    aux_sym_6391 ℓ (monomial ν a) ≤ house (a : F) * Real.exp (ℓ * ν.degree) := by
  classical
  rw [exp_coeff_eq_of_mvpoly_lem ℓ support_monomial_subset]
  simp

private lemma aux_le_lem_6539 (ℓ : ℝ) (p q : MvPolynomial (Fin r) (𝓞 F)) :
    aux_sym_6391 ℓ (p * q) ≤ aux_sym_6391 ℓ p * aux_sym_6391 ℓ q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum, Finset.sum_mul_sum]
  refine (sum_le_of_finset_lem_18 ℓ _ _).trans ?_
  rw [aux_sym_6391, aux_sym_6391, Finset.sum_mul_sum]
  refine Finset.sum_le_sum fun μ _ =>
    (sum_le_of_finset_lem_18 ℓ _ _).trans (Finset.sum_le_sum fun μ' _ => ?_)
  rw [monomial_mul_monomial]
  refine (exp_le_lem_145 ℓ _ _).trans ?_
  rw [map_add, Nat.cast_add, mul_add, Real.exp_add]
  push_cast
  calc house ((p.coeff μ : F) * (q.coeff μ' : F)) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree))
      ≤ house (p.coeff μ : F) * house (q.coeff μ' : F) *
        (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * μ'.degree)) := by
        gcongr
        exact house_mul_le _ _
    _ = _ := by ring

private lemma aux_eq_lem_10479 (ℓ : ℝ) : aux_sym_6391 ℓ (1 : MvPolynomial (Fin r) (𝓞 F)) = 1 := by
  classical
  rw [← C_1, C_apply, exp_coeff_eq_of_mvpoly_lem ℓ support_monomial_subset]
  simp [aux_eq_lem_12361]

private lemma prod_le_of_mvpoly_finset_lem_7 (ℓ : ℝ) {ι : Type} (s : Finset ι)
    (g : ι → MvPolynomial (Fin r) (𝓞 F)) :
    aux_sym_6391 ℓ (∏ i ∈ s, g i) ≤ ∏ i ∈ s, aux_sym_6391 ℓ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aux_eq_lem_10479]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact (aux_le_lem_6539 ℓ _ _).trans
      (mul_le_mul_of_nonneg_left ih (aux_le_lem_4554 ℓ _))

private lemma aux_le_lem_10171 (ℓ : ℝ) (p : MvPolynomial (Fin r) (𝓞 F)) (n : ℕ) :
    aux_sym_6391 ℓ (p ^ n) ≤ aux_sym_6391 ℓ p ^ n := by
  induction n with
  | zero => simp [aux_eq_lem_10479]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (aux_le_lem_6539 ℓ _ _).trans
      (mul_le_mul_of_nonneg_right ih (aux_le_lem_4554 ℓ _))

private lemma mvpoly_le_lem_72 (ℓ : ℝ) (a : 𝓞 F) :
    aux_sym_6391 ℓ (C a : MvPolynomial (Fin r) (𝓞 F)) ≤ house (a : F) := by
  rw [C_apply]
  refine (exp_le_lem_145 ℓ _ _).trans ?_
  simp

private lemma mvpoly_exp_le_lem_3 (ℓ : ℝ) (i : Fin r) :
    aux_sym_6391 ℓ (X i : MvPolynomial (Fin r) (𝓞 F)) ≤ Real.exp ℓ := by
  refine (exp_le_lem_145 ℓ (Finsupp.single i 1) (1 : 𝓞 F)).trans ?_
  simp [aux_eq_lem_12361]

private lemma aux_le_lem_5949 {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) (i : Fin r) : μ i ≤ k :=
  (monomial_le_degreeOf i hμ).trans (h i)

private lemma le_of_mvpoly_lem_28 {P : MvPolynomial (Fin r) ℤ} {k : ℕ}
    (h : ∀ i, P.degreeOf i ≤ k) {μ : Fin r →₀ ℕ} (hμ : μ ∈ P.support) : μ.degree ≤ k * r := by
  rw [Finsupp.degree_eq_sum]
  calc ∑ i, μ i ≤ ∑ _i : Fin r, k := Finset.sum_le_sum fun i _ => aux_le_lem_5949 h hμ i
    _ = k * r := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

private lemma aux_le_lem_8643 {P : MvPolynomial (Fin r) ℤ} {k : ℕ} (h : ∀ i, P.degreeOf i ≤ k) :
    P.support.card ≤ (k + 1) ^ r := by
  classical
  have hmaps : ∀ μ ∈ P.support,
      (⇑μ : Fin r → ℕ) ∈ Fintype.piFinset fun _ : Fin r => Finset.range (k + 1) := by
    intro μ hμ
    simp only [Fintype.mem_piFinset, Finset.mem_range]
    exact fun i => Nat.lt_succ_of_le (aux_le_lem_5949 h hμ i)
  calc P.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun μ : Fin r →₀ ℕ => (⇑μ : Fin r → ℕ))
        · intro μ hμ
          exact hmaps μ hμ
        · intro μ _ ν _ hμν
          exact DFunLike.coe_injective hμν
    _ = (k + 1) ^ r := by simp

private lemma exp_le_lem_130 (k r : ℕ) : ((k : ℝ) + 1) ^ r ≤ Real.exp (k * r) := by
  rw [mul_comm, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (k : ℝ)]) r

private lemma exp_le_lem_72 (n : ℕ) : (2 : ℝ) ^ n ≤ Real.exp n := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) n

private lemma exp_coeff_le_of_mvpoly_lem_4 {s : Fin r → 𝓞 F} {ℓ : ℝ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) (P : MvPolynomial (Fin r) ℤ) :
    aux_sym_6391 ℓ (aux_sym_6628 s P) ≤
      ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree := by
  have aux_sym_8385 : ∀ i, aux_sym_6391 ℓ (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ≤
      2 * Real.exp ℓ := fun i => by
    have h1 := mvpoly_le_lem_72 (r := r) ℓ (s i)
    have h2 := mvpoly_exp_le_lem_3 (F := F) ℓ i
    linarith [aux_le_lem_2677 ℓ (C (s i)) (X i), hs i]
  rw [aux_sym_6628, aeval_def, eval₂_eq']
  refine (sum_le_of_finset_lem_18 ℓ _ _).trans (Finset.sum_le_sum fun μ _ => ?_)
  refine (aux_le_lem_6539 ℓ _ _).trans ?_
  have hconst : aux_sym_6391 ℓ (algebraMap ℤ (MvPolynomial (Fin r) (𝓞 F)) (P.coeff μ)) ≤
      |((P.coeff μ : ℤ) : ℝ)| := by
    rw [eq_intCast, ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F))]
    refine (mvpoly_le_lem_72 ℓ _).trans ?_
    simp
  have aux_sym_8200 : aux_sym_6391 ℓ (∏ i, (C (s i) + X i : MvPolynomial (Fin r) (𝓞 F)) ^ μ i) ≤
      ∏ i, (2 * Real.exp ℓ) ^ μ i :=
    (prod_le_of_mvpoly_finset_lem_7 ℓ _ _).trans (Finset.prod_le_prod₀
      (fun i _ => aux_le_lem_4554 ℓ _)
      (fun i _ => (aux_le_lem_10171 ℓ _ _).trans
        (pow_le_pow_left₀ (aux_le_lem_4554 ℓ _) (aux_sym_8385 i) _)))
  calc _ ≤ |((P.coeff μ : ℤ) : ℝ)| * ∏ i, (2 * Real.exp ℓ) ^ μ i :=
        mul_le_mul hconst aux_sym_8200 (aux_le_lem_4554 ℓ _) (abs_nonneg _)
    _ = _ := by
        rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, mul_pow, mul_comm ℓ,
          Real.exp_nat_mul]
        ring

private lemma exp_of_mvpoly_lem {s : Fin r → 𝓞 F} {ℓ B : ℝ} {k m : ℕ}
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ) {P : MvPolynomial (Fin r) ℤ}
    (hP : AuxNs3545 ℓ k P B) : mvpolyExpCoeffDef_3 ℓ m (aux_sym_6628 s P) (Real.exp (2 * k * r) * B) := by
  obtain ⟨aux_sym_8921, h_step_36023⟩ := hP
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_step_36023 0)
  intro ν _
  refine (exp_coeff_le_of_mvpoly_lem ℓ _ ν).trans ((exp_coeff_le_of_mvpoly_lem_4 hs P).trans ?_)
  have hcard : (P.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ r := by
    exact_mod_cast aux_le_lem_8643 aux_sym_8921
  have htwo : (2 : ℝ) ^ (k * r) ≤ Real.exp (k * r) := by
    have := exp_le_lem_72 (k * r)
    push_cast at this
    exact this
  calc ∑ μ ∈ P.support, |((P.coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) * 2 ^ μ.degree
      ≤ ∑ _μ ∈ P.support, B * 2 ^ (k * r) := Finset.sum_le_sum fun μ hμ =>
        mul_le_mul (h_step_36023 μ) (pow_le_pow_right₀ one_le_two (le_of_mvpoly_lem_28 aux_sym_8921 hμ))
          (by positivity) hB
    _ = P.support.card * (B * 2 ^ (k * r)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * 2 ^ (k * r)) := by gcongr
    _ ≤ Real.exp (k * r) * (B * Real.exp (k * r)) := by
        gcongr
        exact exp_le_lem_130 k r
    _ = Real.exp (2 * k * r) * B := by
        rw [show (2 : ℝ) * k * r = k * r + k * r by ring, Real.exp_add]
        ring

open Finset.HasAntidiagonal in
private lemma exp_of_mvpoly_lem_2 {ℓ B B' : ℝ} {k k' : ℕ} {P P' : MvPolynomial (Fin r) ℤ}
    (hP : AuxNs3545 ℓ k P B) (hP' : AuxNs3545 ℓ k' P' B') :
    AuxNs3545 ℓ (k + k') (P * P') (Real.exp (k * r) * (B * B')) := by
  classical
  obtain ⟨aux_sym_8921, h_step_36023⟩ := hP
  obtain ⟨h_step_13311, h_step_23452⟩ := hP'
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_step_36023 0)
  have hB' : 0 ≤ B' := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (h_step_23452 0)
  refine ⟨fun i => (degreeOf_mul_le i P P').trans (add_le_add (aux_sym_8921 i) (h_step_13311 i)), fun ν => ?_⟩
  have h_step_12338 : ∀ x ∈ antidiagonal ν,
      |((P.coeff x.1 : ℤ) : ℝ) * (P'.coeff x.2 : ℝ)| * Real.exp (ℓ * ν.degree) ≤
        if x.1 ∈ P.support then B * B' else 0 := by
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    split_ifs with h
    · rw [← hx, map_add, Nat.cast_add, mul_add, Real.exp_add, abs_mul]
      calc _ = (|(P.coeff x.1 : ℝ)| * Real.exp (ℓ * x.1.degree)) *
            (|(P'.coeff x.2 : ℝ)| * Real.exp (ℓ * x.2.degree)) := by ring
        _ ≤ B * B' := mul_le_mul (h_step_36023 _) (h_step_23452 _) (by positivity) hB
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
  have h_step_24792 : (((antidiagonal ν).filter fun x => x.1 ∈ P.support).card : ℝ) ≤
      ((k : ℝ) + 1) ^ r := by
    exact_mod_cast hcard.trans (aux_le_lem_8643 aux_sym_8921)
  rw [coeff_mul]
  push_cast
  calc |∑ x ∈ antidiagonal ν, (P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree)
      ≤ ∑ x ∈ antidiagonal ν,
          |(P.coeff x.1 : ℝ) * P'.coeff x.2| * Real.exp (ℓ * ν.degree) := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Real.exp_pos _).le
    _ ≤ ∑ x ∈ antidiagonal ν, if x.1 ∈ P.support then B * B' else 0 :=
        Finset.sum_le_sum h_step_12338
    _ = ((antidiagonal ν).filter fun x => x.1 ∈ P.support).card * (B * B') := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((k : ℝ) + 1) ^ r * (B * B') := by gcongr
    _ ≤ Real.exp (k * r) * (B * B') := by
        gcongr
        exact exp_le_lem_130 k r

private def finsetFinsuppDef_6 (J : Finset (Fin r)) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => if i ∈ J then 1 else 0

private lemma eq_of_finset_lem_226 (J : Finset (Fin r)) (i : Fin r) :
    finsetFinsuppDef_6 J i = if i ∈ J then 1 else 0 := by
  simp [finsetFinsuppDef_6]

private lemma aux_injective_lem_59 :
    Function.Injective (finsetFinsuppDef_6 (r := r)) := by
  intro J J' h
  ext i
  have := DFunLike.congr_fun h i
  simp only [eq_of_finset_lem_226] at this
  split_ifs at this <;> simp_all

private lemma card_eq_of_finset_lem (J : Finset (Fin r)) :
    (finsetFinsuppDef_6 J).degree = J.card := by
  rw [Finsupp.degree_eq_sum]
  simp [eq_of_finset_lem_226]

omit [NumberField F] in
private lemma aeval_eq_of_finset_lem_3 (s : Fin r → 𝓞 F) (J : Finset (Fin r)) (a : ℤ) :
    aeval s (monomial (finsetFinsuppDef_6 J) a) = (a : 𝓞 F) * auxDef_10582 s ∅ J := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [auxDef_10582, eq_of_finset_lem_226, pow_ite, Finset.prod_ite_mem]

private lemma aux_sym_9704 (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ) :
    (∃ J, finsetFinsuppDef_6 J = μ ∧
        (∑ J', monomial (finsetFinsuppDef_6 J') (c J')).coeff μ = c J) ∨
      (∑ J', monomial (finsetFinsuppDef_6 J') (c J') : MvPolynomial (Fin r) ℤ).coeff μ = 0 := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases h : ∃ J, finsetFinsuppDef_6 J = μ
  · obtain ⟨J, rfl⟩ := h
    left
    refine ⟨J, rfl, ?_⟩
    simp [aux_injective_lem_59.eq_iff]
  · right
    exact Finset.sum_eq_zero fun J _ => by
      simp [show finsetFinsuppDef_6 J ≠ μ from fun h' => h ⟨J, h'⟩]

omit [NumberField F] in
private lemma aeval_eq_of_finset_lem (s : Fin r → 𝓞 F) {ℓ B : ℝ} {c : Finset (Fin r) → ℤ}
    (hc : AuxNs4017 ℓ c B) : ∃ P, AuxNs3545 ℓ 1 P B ∧ aeval s P = aux_sym_42 s c := by
  have hB : 0 ≤ B := (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le).trans (hc ∅)
  refine ⟨∑ J, monomial (finsetFinsuppDef_6 J) (c J), ⟨fun i => ?_, fun μ => ?_⟩, ?_⟩
  · refine degreeOf_le_iff.mpr fun μ hμ => ?_
    rcases aux_sym_9704 c μ with ⟨J, rfl, -⟩ | h
    · rw [eq_of_finset_lem_226]
      split_ifs <;> simp
    · exact absurd h (mem_support_iff.mp hμ)
  · rcases aux_sym_9704 c μ with ⟨J, rfl, h⟩ | h
    · rw [h, card_eq_of_finset_lem]
      exact hc J
    · rw [h]
      simpa using hB
  · rw [map_sum, aux_sym_42]
    exact Finset.sum_congr rfl fun J _ => aeval_eq_of_finset_lem_3 s J (c J)

theorem aux_lem_11458 : numberFieldExpAevalDef := by
  intro F _ _ r k k' m s ℓ B B' hs
  exact ⟨fun P hP => exp_of_mvpoly_lem hs hP, fun P P' hP hP' => exp_of_mvpoly_lem_2 hP hP',
    fun c hc => aeval_eq_of_finset_lem s hc⟩

theorem aux_lem_14593 : numberFieldExpAevalDef := aux_lem_11458

end aux_sym_5167.aux_sym_10058
