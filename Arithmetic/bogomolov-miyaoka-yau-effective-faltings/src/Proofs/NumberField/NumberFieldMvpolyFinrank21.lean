import Proofs.NumberField.NumberFieldMvpolyFinrank77
import Proofs.NumberField.NumberFieldPlaceFinrankLe13

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ}

private def finsetFinsuppSumDef (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1

private def mvpolyFinsetDef_18 (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (finsetFinsuppSumDef J) 1

private def mvpolyLinearMapFinsetDef_3 : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ mvpolyFinsetDef_18

private theorem eq_of_finset_lem_36 (J : Finset (Fin r)) (i : Fin r) :
    finsetFinsuppSumDef J i = if i ∈ J then 1 else 0 := by
  simp [finsetFinsuppSumDef, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem aux_injective_lem_168 : Function.Injective (finsetFinsuppSumDef (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [eq_of_finset_lem_36] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all

private theorem card_eq_of_finset_lem_11 (J : Finset (Fin r)) : (finsetFinsuppSumDef J).degree = J.card := by
  simp [finsetFinsuppSumDef, map_sum, Finsupp.degree_single]

private theorem aux_eq_lem_15785 (i : Fin r) : mvpolyFinsetDef_18 {i} = X i := by
  simp [mvpolyFinsetDef_18, finsetFinsuppSumDef, X]

private theorem aeval_prod_eq_of_finset_lem_2 (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (mvpolyFinsetDef_18 J) = ∏ i ∈ J, s i := by
  rw [mvpolyFinsetDef_18, finsetFinsuppSumDef, monomial_sum_one, map_prod]
  simp [aeval_monomial]

private theorem aeval_sum_eq_of_finset_lem (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (mvpolyLinearMapFinsetDef_3 c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [mvpolyLinearMapFinsetDef_3, Fintype.linearCombination_apply, map_sum, aeval_prod_eq_of_finset_lem_2]

private theorem aux_sym_2154 (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aux_sym_42 s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [aux_sym_42, auxDef_10582, zsmul_eq_mul]

private theorem aux_sym_9704 (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (mvpolyLinearMapFinsetDef_3 c).coeff (finsetFinsuppSumDef J) = c J := by
  rw [mvpolyLinearMapFinsetDef_3, Fintype.linearCombination_apply, coeff_sum]
  simp only [mvpolyFinsetDef_18, coeff_smul, coeff_monomial, smul_eq_mul, aux_injective_lem_168.eq_iff,
    mul_ite, mul_one, mul_zero]
  simp

private theorem coeff_eq_zero_of_finset_lem_2 (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, finsetFinsuppSumDef J ≠ μ) : (mvpolyLinearMapFinsetDef_3 c).coeff μ = 0 := by
  rw [mvpolyLinearMapFinsetDef_3, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [mvpolyFinsetDef_18, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]

private theorem exp_coeff_le_of_finset_lem {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : AuxNs4017 ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((mvpolyLinearMapFinsetDef_3 c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, finsetFinsuppSumDef J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [aux_sym_9704, card_eq_of_finset_lem_11]
    exact hc J
  · push Not at h
    simp [coeff_eq_zero_of_finset_lem_2 c μ h, hB]

private def aux_sym_147 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  mvpolyFinsetDef_18 p.1 * mvpolyFinsetDef_18 p.2 - mvpolyLinearMapFinsetDef_3 (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))

private theorem ideal_mem_of_linear_map_finset_lem_2 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) :
    n • aux_sym_147 s σ p ∈ Ideal.span (Set.range (aux_sym_147 s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))

private theorem aux_sym_136 [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvpolyLinearMapFinsetDef_3 (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) :
    aux_sym_147 s σ p ∈ aux_decl_31 s := by
  rw [aux_decl_31, RingHom.mem_ker]
  simp [aux_sym_147, hσ, aeval_prod_eq_of_finset_lem_2]

private theorem ideal_mem_of_mvpoly_linear_map_lem (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ c, P - mvpolyLinearMapFinsetDef_3 c ∈ Ideal.span (Set.range (aux_sym_147 s σ)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : mvpolyLinearMapFinsetDef_3 (r := r) (Pi.single ∅ a) = C a := by
      simp [mvpolyLinearMapFinsetDef_3, Fintype.linearCombination_apply_single, mvpolyFinsetDef_18, finsetFinsuppSumDef,
        smul_eq_C_mul]
    rw [this, sub_self]
    exact zero_mem _
  | add P Q hP hQ =>
    obtain ⟨c, hc⟩ := hP
    obtain ⟨c', hc'⟩ := hQ
    refine ⟨c + c', ?_⟩
    rw [map_add]
    convert add_mem hc hc' using 1
    ring
  | mul_X P i hP =>
    obtain ⟨c, hc⟩ := hP
    refine ⟨σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k)), ?_⟩
    have key : mvpolyLinearMapFinsetDef_3 c * X i -
        mvpolyLinearMapFinsetDef_3 (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • aux_sym_147 s σ (J, {i}) := by
      simp only [aux_sym_147, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← aux_eq_lem_15785, mvpolyLinearMapFinsetDef_3, Fintype.linearCombination_apply, Finset.sum_mul,
        smul_mul_assoc]
    have : P * X i - mvpolyLinearMapFinsetDef_3 (σ (∑ J, c J • ((∏ k ∈ J, s k) *
        ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - mvpolyLinearMapFinsetDef_3 c) * X i + ∑ J, c J • aux_sym_147 s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => ideal_mem_of_linear_map_finset_lem_2 s σ _ _)

private theorem ideal_mem_of_linear_map_finset_lem (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (mvpolyLinearMapFinsetDef_3 c) = 0) :
    mvpolyLinearMapFinsetDef_3 c ∈ Ideal.span (Set.range (aux_sym_147 s σ)) := by
  have key : mvpolyLinearMapFinsetDef_3 c = ∑ J, c J • aux_sym_147 s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← aeval_sum_eq_of_finset_lem, hc, map_zero]
    have h1 : ∑ J, c J • mvpolyLinearMapFinsetDef_3 (σ (∏ i ∈ J, s i)) =
        mvpolyLinearMapFinsetDef_3 (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : mvpolyFinsetDef_18 (r := r) ∅ = 1 := by simp [mvpolyFinsetDef_18, finsetFinsuppSumDef]
    simp only [aux_sym_147, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, mvpolyLinearMapFinsetDef_3, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => ideal_mem_of_linear_map_finset_lem_2 s σ _ _

private theorem ideal_eq_of_number_field_linear_map_lem [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvpolyLinearMapFinsetDef_3 (σ x)) = x) :
    Ideal.span (Set.range (aux_sym_147 s σ)) = aux_decl_31 s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact aux_sym_136 s σ hσ p
  · obtain ⟨c, hc⟩ := ideal_mem_of_mvpoly_linear_map_lem s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (aux_sym_147 s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact aux_sym_136 s σ hσ p) hQ
      rwa [aux_decl_31, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [aux_decl_31, RingHom.mem_ker] at hP
    have aux_sym_2239 : aeval s (mvpolyLinearMapFinsetDef_3 c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (ideal_mem_of_linear_map_finset_lem s σ c aux_sym_2239)
    rwa [sub_add_cancel] at this

private theorem exp_of_finset_lem {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : AuxNs4017 ℓ c B) :
    AuxNs3545 ℓ 2 (mvpolyFinsetDef_18 J * mvpolyFinsetDef_18 J' - mvpolyLinearMapFinsetDef_3 c) (Real.exp (2 * ℓ * r) + B) := by
  have aux_sym_8200 : mvpolyFinsetDef_18 J * mvpolyFinsetDef_18 J' = monomial (finsetFinsuppSumDef J + finsetFinsuppSumDef J') 1 := by
    simp [mvpolyFinsetDef_18]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, aux_sym_8200, coeff_monomial] at hμ
    by_cases h : finsetFinsuppSumDef J + finsetFinsuppSumDef J' = μ
    · subst h
      simp only [Finsupp.add_apply, eq_of_finset_lem_36]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, finsetFinsuppSumDef K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [eq_of_finset_lem_36]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (coeff_eq_zero_of_finset_lem_2 c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (finsetFinsuppSumDef J + finsetFinsuppSumDef J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| *
        Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, card_eq_of_finset_lem_11, card_eq_of_finset_lem_11]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, aux_sym_8200, Int.cast_sub]
    calc _ ≤ (|(((monomial (finsetFinsuppSumDef J + finsetFinsuppSumDef J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((mvpolyLinearMapFinsetDef_3 c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (exp_coeff_le_of_finset_lem hc hB μ)

private theorem sum_of_finset_lem_6 {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, AuxNs4017 ℓ (L i) B) (hA : 0 ≤ A) :
    AuxNs4017 ℓ (∑ i, a i • L i) (d * (A * B)) := by
  intro J
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul]
  calc _ ≤ (∑ i, |(a i : ℝ)| * |(L i J : ℝ)|) * Real.exp (ℓ * J.card) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp [abs_mul])
    _ = ∑ i, |(a i : ℝ)| * (|(L i J : ℝ)| * Real.exp (ℓ * J.card)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ _i : Fin d, A * B :=
        Finset.sum_le_sum fun i _ => mul_le_mul (ha i) (hL i J) (by positivity) hA
    _ = _ := by simp

private theorem exp_card_le_of_number_field_lem [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
    (hs : ∀ i, house ((s i : 𝓞 F) : F) ≤ Real.exp ℓ)
    (J : Finset (Fin r)) : house (((∏ i ∈ J, s i : 𝓞 F)) : F) ≤ Real.exp (ℓ * J.card) := by
  induction J using Finset.induction_on with
  | empty => simpa using (house_intCast (K := F) 1).le
  | insert a J ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    push_cast
    calc _ ≤ house ((s a : 𝓞 F) : F) * house (((∏ i ∈ J, s i : 𝓞 F)) : F) := by
          push_cast
          exact house_mul_le _ _
      _ ≤ Real.exp ℓ * Real.exp (ℓ * J.card) :=
          mul_le_mul (hs a) ih (house_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf

private theorem aux_le_lem_5758 [NumberField F] : 0 ≤ numberFieldFinrankLogDef_102 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem aux_le_lem_8524 {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (h_step_54353 : 0 ≤ X) (hX : X ≤ E ^ 2) :
    H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have aux_sym_5488 : d ≤ d ^ 2 := by nlinarith
  have h_step_2433 : R ≤ R ^ 2 := by nlinarith
  have h_step_17771 : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have h_step_53591 : 6 ≤ E := by nlinarith
  have h1 : d * S ≤ E / 6 := by
    have : d * S ≤ d ^ 2 * R ^ 2 * S := by
      have : d ≤ d ^ 2 * R ^ 2 := by nlinarith
      nlinarith
    linarith
  have h2 : 8 * d ^ 2 * (S * R) ≤ 2 * E := by
    have : d ^ 2 * S * R ≤ d ^ 2 * R ^ 2 * S := by
      have : 0 ≤ d ^ 2 * S := by positivity
      nlinarith
    nlinarith
  have h3 : d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E / 6 * E ^ 2 * (2 * E + E ^ 2) := by
    rw [← mul_assoc]
    gcongr
  have aux_sym_4735 : 1 ≤ E := by linarith
  have h_step_24191 : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ aux_sym_4735 (by norm_num)
  have h_step_13364 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ aux_sym_4735 (by norm_num)
  have h_step_47911 : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith

theorem aux_lem_32001 : auxDef_8070 := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := aux_sym_8425 F
  choose L h_step_55136 h_step_35783 using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (mvpolyLinearMapFinsetDef_3 (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (mvpolyLinearMapFinsetDef_3 (L i)) = ω i := fun i => by
      rw [aeval_sum_eq_of_finset_lem, ← aux_sym_2154, h_step_55136]
    calc aeval s (mvpolyLinearMapFinsetDef_3 (σ x)) = ((aeval s).toLinearMap ∘ₗ mvpolyLinearMapFinsetDef_3)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ mvpolyLinearMapFinsetDef_3) ∘ L) (ω.repr x) :=
          Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨aux_sym_147 s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact ideal_eq_of_number_field_linear_map_lem s σ hσ
  obtain ⟨hℓ, h_step_16932, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := finrankExpLogDef F
  set R := Real.exp (numberFieldFinrankLogDef_102 F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp aux_le_lem_5758
  have aux_sym_2947 : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h_step_53876 : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (logDef_110 F) = 6 * d ^ 2 * R ^ 2 := by
      rw [logDef_110, Real.exp_add, Real.exp_log (by unfold finrankExpDef; positivity),
        finrankExpDef]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change AuxNs3545 ℓ 2 (aux_sym_147 s σ (e.symm j)) _
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have h_step_24792 : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) *
          house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((exp_card_le_of_number_field_lem s hP.aux_sym_7599 J).trans (Real.exp_le_exp.2 (h_step_24792 J)))
          ((exp_card_le_of_number_field_lem s hP.aux_sym_7599 J').trans (Real.exp_le_exp.2 (h_step_24792 J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have h_step_28580 : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : AuxNs4017 ℓ (σ x) (d *
      ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [h_step_28580]
    refine sum_of_finset_lem_6 _ _ (fun i => hω.fld_2188 x i) (fun i K => (h_step_35783 i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [aux_sym_2947]
    gcongr
    exact hω.aux_sym_7599 i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have aux_sym_8159 := exp_of_finset_lem hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change AuxNs3545 ℓ 2 (mvpolyFinsetDef_18 J * mvpolyFinsetDef_18 J' - mvpolyLinearMapFinsetDef_3 (σ x)) _
  refine ⟨aux_sym_8159.1, fun μ => (aux_sym_8159.2 μ).trans ?_⟩
  rw [h_step_53876]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← aux_sym_2947, Real.exp_le_exp]
    linarith
  have := aux_le_lem_8524 hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this

theorem aux_lem_23653 : auxDef_8070 := aux_lem_32001

end aux_sym_5167.aux_sym_10058
