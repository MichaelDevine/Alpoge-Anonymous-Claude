import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists
import Proofs.MatrixLinear.AllDegreesFormNormLe1156Part2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial

variable {F : Type} [Field F] {r : ℕ}

private def mvpolyPolySumDef_46 (J : Finset (Fin r)) : Fin r →₀ ℕ := ∑ i ∈ J, Finsupp.single i 1

private def mvpolyPolyDef_1174 (J : Finset (Fin r)) : MvPolynomial (Fin r) ℤ := monomial (mvpolyPolySumDef_46 J) 1

private def mvpolyPolyDef_1064 : (Finset (Fin r) → ℤ) →ₗ[ℤ] MvPolynomial (Fin r) ℤ :=
  Fintype.linearCombination ℤ mvpolyPolyDef_1174

private theorem polynomial_rings_mem_lem_52 (J : Finset (Fin r)) (i : Fin r) :
    mvpolyPolySumDef_46 J i = if i ∈ J then 1 else 0 := by
  simp [mvpolyPolySumDef_46, Finsupp.finsetSum_apply, Finsupp.single_apply]

private theorem inj_eq_lem_214 : Function.Injective (mvpolyPolySumDef_46 (r := r)) := by
  intro J J' h
  ext i
  have := congrArg (· i) h
  simp only [polynomial_rings_mem_lem_52] at this
  by_cases hi : i ∈ J <;> by_cases hi' : i ∈ J' <;> simp_all

private theorem card_deg_eq_lem_4 (J : Finset (Fin r)) : (mvpolyPolySumDef_46 J).degree = J.card := by
  simp [mvpolyPolySumDef_46, map_sum, Finsupp.degree_single]

private theorem prod_mem_lem_360 (i : Fin r) : mvpolyPolyDef_1174 {i} = X i := by
  simp [mvpolyPolyDef_1174, mvpolyPolySumDef_46, X]

private theorem prod_mem_lem_278 (s : Fin r → 𝓞 F) (J : Finset (Fin r)) :
    aeval s (mvpolyPolyDef_1174 J) = ∏ i ∈ J, s i := by
  rw [mvpolyPolyDef_1174, mvpolyPolySumDef_46, monomial_sum_one, map_prod]
  simp [aeval_monomial]

private theorem sum_prod_mem_lem_236 (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    aeval s (mvpolyPolyDef_1064 c) = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [mvpolyPolyDef_1064, Fintype.linearCombination_apply, map_sum, prod_mem_lem_278]

private theorem tensor_liouville_eq_lem_180 (s : Fin r → 𝓞 F) (c : Finset (Fin r) → ℤ) :
    value_2 s c = ∑ J, c J • ∏ i ∈ J, s i := by
  simp [value_2, absProdMatrixDef, zsmul_eq_mul]

private theorem coeff_eq_lem_888 (c : Finset (Fin r) → ℤ) (J : Finset (Fin r)) :
    (mvpolyPolyDef_1064 c).coeff (mvpolyPolySumDef_46 J) = c J := by
  rw [mvpolyPolyDef_1064, Fintype.linearCombination_apply, coeff_sum]
  simp only [mvpolyPolyDef_1174, coeff_smul, coeff_monomial, smul_eq_mul, inj_eq_lem_214.eq_iff,
    mul_ite, mul_one, mul_zero]
  simp

private theorem coeff_eq_zero_lem_60 (c : Finset (Fin r) → ℤ) (μ : Fin r →₀ ℕ)
    (hμ : ∀ J, mvpolyPolySumDef_46 J ≠ μ) : (mvpolyPolyDef_1064 c).coeff μ = 0 := by
  rw [mvpolyPolyDef_1064, Fintype.linearCombination_apply, coeff_sum]
  refine Finset.sum_eq_zero fun J _ => ?_
  simp only [mvpolyPolyDef_1174, coeff_smul, coeff_monomial, smul_eq_mul, hμ J, ↓reduceIte, mul_zero]

private theorem exp_coeff_deg_le_lem {ℓ B : ℝ} {c : Finset (Fin r) → ℤ} (hc : PolynomialRingsNs1378 ℓ c B)
    (hB : 0 ≤ B) (μ : Fin r →₀ ℕ) :
    |(((mvpolyPolyDef_1064 c).coeff μ : ℤ) : ℝ)| * Real.exp (ℓ * μ.degree) ≤ B := by
  by_cases h : ∃ J, mvpolyPolySumDef_46 J = μ
  · obtain ⟨J, rfl⟩ := h
    rw [coeff_eq_lem_888, card_deg_eq_lem_4]
    exact hc J
  · push Not at h
    simp [coeff_eq_zero_lem_60 c μ h, hB]

private def artinGaloisDef_22 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (p : Finset (Fin r) × Finset (Fin r)) : MvPolynomial (Fin r) ℤ :=
  mvpolyPolyDef_1174 p.1 * mvpolyPolyDef_1174 p.2 - mvpolyPolyDef_1064 (σ ((∏ i ∈ p.1, s i) * ∏ i ∈ p.2, s i))

private theorem ideal_mem_lem_134 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (n : ℤ) (p : Finset (Fin r) × Finset (Fin r)) :
    n • artinGaloisDef_22 s σ p ∈ Ideal.span (Set.range (artinGaloisDef_22 s σ)) := by
  rw [zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_range_self p))

private theorem polynomial_rings_mem_lem_4 [NumberField F] (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvpolyPolyDef_1064 (σ x)) = x) (p : Finset (Fin r) × Finset (Fin r)) :
    artinGaloisDef_22 s σ p ∈ primePrimeDef s := by
  rw [primePrimeDef, RingHom.mem_ker]
  simp [artinGaloisDef_22, hσ, prod_mem_lem_278]

private theorem ideal_exists_of_mvpoly_poly_lem_4 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (P : MvPolynomial (Fin r) ℤ) :
    ∃ c, P - mvpolyPolyDef_1064 c ∈ Ideal.span (Set.range (artinGaloisDef_22 s σ)) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨Pi.single ∅ a, ?_⟩
    have : mvpolyPolyDef_1064 (r := r) (Pi.single ∅ a) = C a := by
      simp [mvpolyPolyDef_1064, Fintype.linearCombination_apply_single, mvpolyPolyDef_1174, mvpolyPolySumDef_46,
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
    have key : mvpolyPolyDef_1064 c * X i -
        mvpolyPolyDef_1064 (σ (∑ J, c J • ((∏ k ∈ J, s k) * ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        ∑ J, c J • artinGaloisDef_22 s σ (J, {i}) := by
      simp only [artinGaloisDef_22, smul_sub, Finset.sum_sub_distrib, map_sum, map_zsmul,
        ← prod_mem_lem_360, mvpolyPolyDef_1064, Fintype.linearCombination_apply, Finset.sum_mul,
        smul_mul_assoc]
    have : P * X i - mvpolyPolyDef_1064 (σ (∑ J, c J • ((∏ k ∈ J, s k) *
        ∏ k ∈ ({i} : Finset (Fin r)), s k))) =
        (P - mvpolyPolyDef_1064 c) * X i + ∑ J, c J • artinGaloisDef_22 s σ (J, {i}) := by
      rw [← key]; ring
    rw [this]
    exact add_mem (Ideal.mul_mem_right _ _ hc)
      (Ideal.sum_mem _ fun J _ => ideal_mem_lem_134 s σ _ _)

private theorem ideal_mem_lem_10 (s : Fin r → 𝓞 F) (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (c : Finset (Fin r) → ℤ) (hc : aeval s (mvpolyPolyDef_1064 c) = 0) :
    mvpolyPolyDef_1064 c ∈ Ideal.span (Set.range (artinGaloisDef_22 s σ)) := by
  have key : mvpolyPolyDef_1064 c = ∑ J, c J • artinGaloisDef_22 s σ (∅, J) := by
    have h0 : σ (∑ J, c J • ∏ i ∈ J, s i) = 0 := by
      rw [← sum_prod_mem_lem_236, hc, map_zero]
    have h1 : ∑ J, c J • mvpolyPolyDef_1064 (σ (∏ i ∈ J, s i)) =
        mvpolyPolyDef_1064 (σ (∑ J, c J • ∏ i ∈ J, s i)) := by
      simp only [map_sum, map_zsmul]
    have h2 : mvpolyPolyDef_1174 (r := r) ∅ = 1 := by simp [mvpolyPolyDef_1174, mvpolyPolySumDef_46]
    simp only [artinGaloisDef_22, smul_sub, Finset.sum_sub_distrib, Finset.prod_empty, one_mul]
    rw [h1, h0, map_zero, sub_zero]
    simp only [h2, one_mul, mvpolyPolyDef_1064, Fintype.linearCombination_apply]
  rw [key]
  exact Ideal.sum_mem _ fun J _ => ideal_mem_lem_134 s σ _ _

private theorem ideal_eq_lem_10 [NumberField F] (s : Fin r → 𝓞 F)
    (σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ))
    (hσ : ∀ x, aeval s (mvpolyPolyDef_1064 (σ x)) = x) :
    Ideal.span (Set.range (artinGaloisDef_22 s σ)) = primePrimeDef s := by
  refine le_antisymm (Ideal.span_le.2 ?_) fun P hP => ?_
  · rintro _ ⟨p, rfl⟩
    exact polynomial_rings_mem_lem_4 s σ hσ p
  · obtain ⟨c, hc⟩ := ideal_exists_of_mvpoly_poly_lem_4 s σ P
    have hrel : ∀ Q ∈ Ideal.span (Set.range (artinGaloisDef_22 s σ)), aeval s Q = 0 := fun Q hQ => by
      have := Ideal.span_le.2 (by rintro _ ⟨p, rfl⟩; exact polynomial_rings_mem_lem_4 s σ hσ p) hQ
      rwa [primePrimeDef, RingHom.mem_ker] at this
    have hP' : aeval s P = 0 := by rwa [primePrimeDef, RingHom.mem_ker] at hP
    have matrix_eq_lem_588 : aeval s (mvpolyPolyDef_1064 c) = 0 := by
      have := hrel _ hc
      rw [map_sub, hP', zero_sub, neg_eq_zero] at this
      exact this
    have := add_mem hc (ideal_mem_lem_10 s σ c matrix_eq_lem_588)
    rwa [sub_add_cancel] at this

private theorem exp_prop_lem_12 {ℓ B : ℝ} (hℓ : 0 ≤ ℓ) (hB : 0 ≤ B) (J J' : Finset (Fin r))
    {c : Finset (Fin r) → ℤ} (hc : PolynomialRingsNs1378 ℓ c B) :
    MatrixLinearTaylorNs2 ℓ 2 (mvpolyPolyDef_1174 J * mvpolyPolyDef_1174 J' - mvpolyPolyDef_1064 c) (Real.exp (2 * ℓ * r) + B) := by
  have mvpoly_poly_tot_deg_le_lem_206 : mvpolyPolyDef_1174 J * mvpolyPolyDef_1174 J' = monomial (mvpolyPolySumDef_46 J + mvpolyPolySumDef_46 J') 1 := by
    simp [mvpolyPolyDef_1174]
  refine ⟨fun i => ?_, fun μ => ?_⟩
  · rw [degreeOf_le_iff]
    intro μ hμ
    rw [MvPolynomial.mem_support_iff, coeff_sub, mvpoly_poly_tot_deg_le_lem_206, coeff_monomial] at hμ
    by_cases h : mvpolyPolySumDef_46 J + mvpolyPolySumDef_46 J' = μ
    · subst h
      simp only [Finsupp.add_apply, polynomial_rings_mem_lem_52]
      split_ifs <;> omega
    · simp only [h, ↓reduceIte, zero_sub, neg_ne_zero] at hμ
      by_cases h' : ∃ K, mvpolyPolySumDef_46 K = μ
      · obtain ⟨K, rfl⟩ := h'
        rw [polynomial_rings_mem_lem_52]
        split_ifs <;> omega
      · push Not at h'
        exact absurd (coeff_eq_zero_lem_60 c μ h') hμ
  · have hcard : ∀ K : Finset (Fin r), (K.card : ℝ) ≤ r := fun K => by
      exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
    have h1 : |(((monomial (mvpolyPolySumDef_46 J + mvpolyPolySumDef_46 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| *
        Real.exp (ℓ * μ.degree) ≤ Real.exp (2 * ℓ * r) := by
      rw [coeff_monomial]
      split_ifs with h
      · subst h
        rw [map_add, card_deg_eq_lem_4, card_deg_eq_lem_4]
        simp only [Int.cast_one, abs_one, one_mul, Real.exp_le_exp]
        push_cast
        nlinarith [hcard J, hcard J']
      · simp [Real.exp_pos, le_of_lt]
    rw [coeff_sub, mvpoly_poly_tot_deg_le_lem_206, Int.cast_sub]
    calc _ ≤ (|(((monomial (mvpolyPolySumDef_46 J + mvpolyPolySumDef_46 J') (1 : ℤ)).coeff μ : ℤ) : ℝ)| +
          |(((mvpolyPolyDef_1064 c).coeff μ : ℤ) : ℝ)|) * Real.exp (ℓ * μ.degree) := by
          gcongr
          exact abs_sub _ _
      _ = _ := add_mul _ _ _
      _ ≤ _ := add_le_add h1 (exp_coeff_deg_le_lem hc hB μ)

private theorem sum_prop_of_abs_lem {ℓ A B : ℝ} {d : ℕ} (a : Fin d → ℤ) (L : Fin d → Finset (Fin r) → ℤ)
    (ha : ∀ i, |(a i : ℝ)| ≤ A) (hL : ∀ i, PolynomialRingsNs1378 ℓ (L i) B) (hA : 0 ≤ A) :
    PolynomialRingsNs1378 ℓ (∑ i, a i • L i) (d * (A * B)) := by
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

private theorem exp_card_prod_le_lem [NumberField F] {ℓ : ℝ} (s : Fin r → 𝓞 F)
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

private theorem discr_abs_le_lem_26 [NumberField F] : 0 ≤ discrFinrankLogDef_4 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem abelian_heights_le_of_log_lem_6 {d S R E H X : ℝ} (hd : 1 ≤ d) (hS : 1 ≤ S) (hR : 1 ≤ R)
    (hE : 6 * d ^ 2 * R ^ 2 * S ≤ E) (hH : H ≤ E ^ 2) (h_step_hyp_61424 : 0 ≤ X) (hX : X ≤ E ^ 2) :
    H + d * (S * X) * (8 * d ^ 2 * (S * R) + E ^ 2) ≤ E ^ 8 := by
  have has_deriv_eq_lem_62 : d ≤ d ^ 2 := by nlinarith
  have h_le_hyp_668 : R ≤ R ^ 2 := by nlinarith
  have h_step_hyp_20084 : 0 ≤ d * S := by positivity
  have hM : 1 ≤ d ^ 2 * R ^ 2 * S := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by nlinarith) (by nlinarith)) hS
  have h_le_hyp_14786 : 6 ≤ E := by nlinarith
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
  have val_fld_2826 : 1 ≤ E := by linarith
  have h_le_hyp_6742 : E ^ 2 ≤ E ^ 5 := pow_le_pow_right₀ val_fld_2826 (by norm_num)
  have h_le_hyp_3688 : E ^ 4 ≤ E ^ 5 := pow_le_pow_right₀ val_fld_2826 (by norm_num)
  have h_le_hyp_13286 : 2 * E ^ 5 ≤ E ^ 8 := by
    have : (2 : ℝ) ≤ E ^ 3 := by nlinarith
    calc 2 * E ^ 5 ≤ E ^ 3 * E ^ 5 := by gcongr
      _ = E ^ 8 := by ring
  nlinarith

theorem polynomial_rings_eq_lem_7148 : IsWittSubspaceEqPred908 := by
  intro _ lift F _ _ r s ℓ Λ hP
  obtain ⟨ω, hω⟩ := matrix_linear_eq_lem_10748 F
  choose L h_step_hyp_62280 h_le_hyp_10040 using fun i => lift F r s ℓ Λ hP (ω i)
  let σ : 𝓞 F →ₗ[ℤ] (Finset (Fin r) → ℤ) := Finsupp.linearCombination ℤ L ∘ₗ ω.repr.toLinearMap
  have hσ : ∀ x, aeval s (mvpolyPolyDef_1064 (σ x)) = x := by
    intro x
    have h1 : ∀ i, aeval s (mvpolyPolyDef_1064 (L i)) = ω i := fun i => by
      rw [sum_prod_mem_lem_236, ← tensor_liouville_eq_lem_180, h_step_hyp_62280]
    calc aeval s (mvpolyPolyDef_1064 (σ x)) = ((aeval s).toLinearMap ∘ₗ mvpolyPolyDef_1064)
          (Finsupp.linearCombination ℤ L (ω.repr x)) := rfl
      _ = Finsupp.linearCombination ℤ (((aeval s).toLinearMap ∘ₗ mvpolyPolyDef_1064) ∘ L) (ω.repr x) :=
          Finsupp.apply_linearCombination _ _ _ _
      _ = Finsupp.linearCombination ℤ ω (ω.repr x) := by
          congr 2
          funext i
          exact h1 i
      _ = x := ω.linearCombination_repr x
  have hcard : Fintype.card (Finset (Fin r) × Finset (Fin r)) = 4 ^ r := by
    simp [Fintype.card_prod, Fintype.card_finset, ← mul_pow]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨artinGaloisDef_22 s σ ∘ e.symm, ?_, fun j => ?_⟩
  · rw [e.symm.surjective.range_comp]
    exact ideal_eq_lem_10 s σ hσ
  obtain ⟨hℓ, h_step_hyp_19148, hsize⟩ := hP.size
  set d : ℝ := (finrank ℚ F : ℝ)
  set S := finrankLogExpDef F
  set R := Real.exp (discrFinrankLogDef_4 F)
  set E := Real.exp Λ
  have hd : 1 ≤ d := Nat.one_le_cast.2 Module.finrank_pos
  have hS : 1 ≤ S := Real.one_le_exp (by positivity)
  have hR : 1 ≤ R := Real.one_le_exp discr_abs_le_lem_26
  have val_fld_1674 : Real.exp (2 * Λ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have h_exp_hyp_182 : Real.exp (8 * Λ) = E ^ 8 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have hE : 6 * d ^ 2 * R ^ 2 * S ≤ E := by
    have h3 : Real.exp (logDef_62 F) = 6 * d ^ 2 * R ^ 2 := by
      rw [logDef_62, Real.exp_add, Real.exp_log (by unfold finrankExpDef_4; positivity),
        finrankExpDef_4]
      ring
    have := Real.exp_le_exp.2 hsize
    rw [Real.exp_add, Real.exp_add, h3, Real.exp_log (by positivity)] at this
    have hr : 1 ≤ Real.exp (r : ℝ) := Real.one_le_exp (by positivity)
    have : 0 ≤ 6 * d ^ 2 * R ^ 2 * S := by positivity
    nlinarith
  change MatrixLinearTaylorNs2 ℓ 2 (artinGaloisDef_22 s σ (e.symm j)) _
  generalize e.symm j = p
  obtain ⟨J, J'⟩ := p
  set x : 𝓞 F := (∏ i ∈ J, s i) * ∏ i ∈ J', s i
  have hx : house ((x : 𝓞 F) : F) ≤ E ^ 2 := by
    have h_card_le_hyp_198 : ∀ K : Finset (Fin r), ℓ * K.card ≤ Λ := fun K => by
      have : (K.card : ℝ) ≤ r := by exact_mod_cast K.card_le_univ.trans_eq (Fintype.card_fin r)
      nlinarith
    calc house ((x : 𝓞 F) : F) ≤ house (((∏ i ∈ J, s i : 𝓞 F)) : F) *
          house (((∏ i ∈ J', s i : 𝓞 F)) : F) := by
          simp only [x]
          push_cast
          exact house_mul_le _ _
      _ ≤ E * E := mul_le_mul ((exp_card_prod_le_lem s hP.inf_place_exp_le_lem_6 J).trans (Real.exp_le_exp.2 (h_card_le_hyp_198 J)))
          ((exp_card_prod_le_lem s hP.inf_place_exp_le_lem_6 J').trans (Real.exp_le_exp.2 (h_card_le_hyp_198 J')))
          (house_nonneg _) (Real.exp_pos _).le
      _ = E ^ 2 := by ring
  have h_step_hyp_32424 : σ x = ∑ i, ω.repr x i • L i := by
    simp [σ, Finsupp.linearCombination_apply, Finsupp.sum_fintype]
  have hw : PolynomialRingsNs1378 ℓ (σ x) (d *
      ((S * house ((x : 𝓞 F) : F)) * (8 * d ^ 2 * (S * R) + E ^ 2))) := by
    rw [h_step_hyp_32424]
    refine sum_prop_of_abs_lem _ _ (fun i => hω.abs_le_fld_16 x i) (fun i K => (h_le_hyp_10040 i K).trans ?_)
      (mul_nonneg (by linarith) (house_nonneg _))
    rw [val_fld_1674]
    gcongr
    exact hω.inf_place_exp_le_lem_6 i
  have hB0 : 0 ≤ 8 * d ^ 2 * (S * R) + E ^ 2 :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by linarith))) (sq_nonneg _)
  have matrix_linear_eq_of_mvpoly_poly_lem_444 := exp_prop_lem_12 hℓ (mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (mul_nonneg (by linarith) (house_nonneg _)) hB0)) J J' hw
  change MatrixLinearTaylorNs2 ℓ 2 (mvpolyPolyDef_1174 J * mvpolyPolyDef_1174 J' - mvpolyPolyDef_1064 (σ x)) _
  refine ⟨matrix_linear_eq_of_mvpoly_poly_lem_444.1, fun μ => (matrix_linear_eq_of_mvpoly_poly_lem_444.2 μ).trans ?_⟩
  rw [h_exp_hyp_182]
  have hH : Real.exp (2 * ℓ * r) ≤ E ^ 2 := by
    rw [← val_fld_1674, Real.exp_le_exp]
    linarith
  have := abelian_heights_le_of_log_lem_6 hd hS hR hE hH (house_nonneg _) hx
  simpa [mul_assoc] using this

theorem polynomial_rings_eq_lem_5268 : IsWittSubspaceEqPred908 := polynomial_rings_eq_lem_7148

end Arithmetic2.AllDegreesForm
