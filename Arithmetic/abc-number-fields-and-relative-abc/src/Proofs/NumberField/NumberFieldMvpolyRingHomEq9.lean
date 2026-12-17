import Proofs.NumberField.NumberFieldPlaceMvpoly146
import Proofs.NumberField.NumberFieldPlaceMvpolyEqZero9

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial Finset AuxNs6645

section auxDef_9499

private lemma eq_of_mvpoly_lem_173 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (ha : a i₁ = 0) (hh : h i₁ = 0) :
    mvpolyAevalDef_49 i₁ a h i₁ = X i₁ := by
  simp [mvpolyAevalDef_49, ha, hh]

private lemma aux_eq_lem_14359 {F : Type} [Field F] {r : ℕ}
    (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : constantCoeff (aux_sym_6628 s P) = aeval s P := by
  unfold aux_sym_6628
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

private lemma mvpoly_finsupp_of_finset_lem {R : Type} [CommRing R] {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    ∏ i ∈ s, (X i : MvPolynomial (Fin r) R) ^ e i =
      monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private lemma mvpoly_sum_mem_lem {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (c : R) (a : ℕ) :
    (C c + X i₁ : MvPolynomial (Fin r) R) ^ a =
      ∑ k ∈ range (a + 1), C (c ^ (a - k) * (a.choose k : R)) * X i₁ ^ k := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring

private lemma aux_lem_11323 {r : ℕ} (i₁ : Fin r) (μ : Fin r →₀ ℕ) :
    let b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i)
    b i₁ = 0 ∧ (∀ j, j ≠ i₁ → b j = μ j) ∧ μ = Finsupp.single i₁ (μ i₁) + b := by
  classical
  intro b
  have hb : ∀ j, b j = if j = i₁ then 0 else μ j := by
    intro j
    simp only [b, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    rw [sum_ite_eq']
    by_cases hj : j = i₁ <;> simp [hj]
  refine ⟨by rw [hb, ite_eq_left rfl], fun j hj => by rw [hb, ite_eq_right hj], ?_⟩
  ext j
  rw [Finsupp.add_apply, hb, Finsupp.single_apply]
  by_cases hj : j = i₁
  · subst hj; simp
  · simp [hj, Ne.symm hj]

private lemma mvpoly_coeff_eq_zero_lem_2 {R : Type} [CommRing R] {r : ℕ} (i₁ i₂ : Fin r) (aux_sym_8036 : i₁ ≠ i₂)
    (c : R) (μ ν : Fin r →₀ ℕ) :
    (ν = μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 1) ∧
    (ν ≠ μ → ¬ AuxStruct306 i₁ i₂ ν μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 0) := by
  classical
  obtain ⟨hb1, hbj, hμ⟩ := aux_lem_11323 i₁ μ
  set b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i) with h_step_48490
  set a := μ i₁ with h_step_39045
  have hcoeff : ((C c + X i₁) ^ a * ∏ i ∈ univ.erase i₁, X i ^ μ i :
      MvPolynomial (Fin r) R).coeff ν = if b ≤ ν then ∑ k ∈ range (a + 1),
        c ^ (a - k) * (a.choose k : R) * (if Finsupp.single i₁ k = ν - b then 1 else 0) else 0 := by
    rw [mvpoly_finsupp_of_finset_lem, ← h_step_48490, mvpoly_sum_mem_lem, coeff_mul_monomial']
    split_ifs with h
    · rw [mul_one, coeff_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
    · rfl
  have aux_sym_4336 : ∀ k, b + Finsupp.single i₁ k = Finsupp.single i₁ k + b := fun k => add_comm _ _
  refine ⟨fun hνμ => ?_, fun hνμ hE => ?_⟩
  · rw [hcoeff, hνμ, ite_eq_left (by rw [hμ]; exact le_add_self)]
    have hsub : μ - b = Finsupp.single i₁ a := by
      conv_lhs => rw [hμ]
      rw [add_tsub_cancel_right]
    rw [hsub, sum_eq_single a]
    · simp
    · intro k _ hk
      rw [ite_eq_right fun h => hk (Finsupp.single_injective i₁ h), mul_zero]
    · intro h; exact absurd (mem_range.2 (Nat.lt_succ_self a)) h
  · rw [hcoeff]
    split_ifs with h_step_2239
    · refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_right, mul_zero]
      intro hk'
      have hν : ν = Finsupp.single i₁ k + b := by rw [hk', tsub_add_cancel_of_le h_step_2239]
      have hka : k ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rcases lt_or_eq_of_le hka with hlt | heq
      · apply hE
        right
        have e1 : ν i₁ = k := by rw [hν]; simp [hb1]
        have e2 : ν i₂ = μ i₂ := by
          rw [hν, hμ]; simp [aux_sym_8036]
        have aux_sym_7858 : ν.degree = k + b.degree := by rw [hν, map_add, Finsupp.degree_single]
        have aux_sym_755 : μ.degree = a + b.degree := by
          conv_lhs => rw [hμ]
          rw [map_add, Finsupp.degree_single]
        refine ⟨?_, e2, ?_⟩
        · rw [e1, aux_sym_7858, aux_sym_755]; omega
        · rw [e1]; omega
      · exact hνμ (by rw [hν, heq, ← hμ])
    · rfl

end auxDef_9499

section Bounds

private lemma aux_iff_lem_541 {r m : ℕ} (μ : Fin r →₀ ℕ) :
    μ ∈ aux_decl_961 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [aux_decl_961, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro h; exact ⟨_, h, rfl⟩

private lemma aux_lem_13934 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ AuxStruct306 i₁ i₂ μ μ := by
  unfold AuxStruct306 auxDef_9223; omega

private lemma aux_lem_2905 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ auxDef_9223 i₁ i₂ 0 μ := by
  unfold auxDef_9223; simp

private lemma aux_eq_lem_10939 {r : ℕ} {i₁ i₂ : Fin r} {μ : Fin r →₀ ℕ}
    (h : AuxStruct306 i₁ i₂ 0 μ) : μ.degree = μ i₁ := by
  have hle := Finsupp.le_degree i₁ μ
  unfold AuxStruct306 auxDef_9223 at h; simp at h; omega

private lemma aux_le_lem_3939 {m r : ℕ} {ℓ β A : ℝ} (hm : 2 ≤ m) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β)
    (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    (m : ℝ) ^ r * Real.exp β * ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (6 * m ^ 2 * A) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_37784 : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha : (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right h_step_37784 (Real.exp_pos _).le
  have aux_sym_4153 : 1 + (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β + 1) := by
    have h1 : 1 ≤ Real.exp (r * m + β) := Real.one_le_exp (by positivity)
    rw [Real.exp_add (r * m + β) 1]
    nlinarith [mul_le_mul_of_nonneg_left he1 (Real.exp_pos (r * m + β)).le]
  have hY : 4 * Real.exp (ℓ + A) ≤ Real.exp (ℓ + A + 2) := by
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [mul_le_mul he1 he1 (by norm_num) (Real.exp_pos 1).le]
    calc 4 * Real.exp (ℓ + A) ≤ Real.exp 2 * Real.exp (ℓ + A) :=
          mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
      _ = Real.exp (ℓ + A + 2) := by rw [← Real.exp_add]; ring_nf
  have h_step_31370 : (4 * Real.exp (ℓ + A)) ^ m ≤ Real.exp (m * (ℓ + A + 2)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hY m
  have hK : (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m ≤
      Real.exp (r * m + β + 1 + m * (ℓ + A + 2)) := by
    calc _ ≤ Real.exp (r * m + β + 1) * Real.exp (m * (ℓ + A + 2)) :=
          mul_le_mul aux_sym_4153 h_step_31370 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have h_step_38958 : ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hK m
  have aux_sym_3246 : (m : ℝ) ^ r * Real.exp β *
      ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (r * m + β + m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    calc _ ≤ Real.exp (r * m + β) * Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) :=
          mul_le_mul ha h_step_38958 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  refine aux_sym_3246.trans (Real.exp_le_exp.2 ?_)
  have aux_sym_3668 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have h_step_5902 := mul_le_mul_of_nonneg_left hA aux_sym_3668
  have e1 : (r : ℝ) * m ≤ m ^ 3 * r := by nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e2 : (m : ℝ) * (r * m) ≤ m ^ 3 * r := by
    nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have aux_sym_7858 : β ≤ m ^ 2 * β := by nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - 1)]
  have aux_sym_755 : (m : ℝ) * β ≤ m ^ 2 * β := by
    nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - m)]
  have aux_sym_6595 : (m : ℝ) ≤ m ^ 3 := by nlinarith
  have aux_sym_8197 : (m : ℝ) ^ 2 ≤ m ^ 3 := by nlinarith
  nlinarith

private lemma exp_prod_le_of_number_field_lem {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ A : ℝ)
    {i₁ i₂ : Fin r} (aux_sym_8036 : i₁ ≠ i₂) (μ : Fin r →₀ ℕ) (Γ : Fin r → MvPolynomial (Fin r) F)
    (h1 : numberFieldMvpolyExpDef_6 ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A)) (h2 : numberFieldMvpolyExpDef_6 ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A))
    (h3 : ∀ i, i ≠ i₂ → numberFieldMvpolyExpDef_6 ℓ (Γ i) ≤ 8 * Real.exp ℓ) :
    numberFieldMvpolyExpDef_6 ℓ (∏ i, Γ i ^ μ i) ≤
      8 ^ μ.degree * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A) := by
  classical
  set w : Fin r → ℝ := fun i => if i = i₁ then -A else if i = i₂ then A else 0 with hw
  have hΓ : ∀ i, numberFieldMvpolyExpDef_6 ℓ (Γ i) ≤ 8 * Real.exp (ℓ + w i) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simpa [hw, sub_eq_add_neg] using h1
    · by_cases aux_sym_3241 : i = i₂
      · subst aux_sym_3241; simpa [hw, hi1] using h2
      · simpa [hw, hi1, aux_sym_3241] using h3 i aux_sym_3241
  have aux_sym_2202 : ∀ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ i + ((if i = i₁ then -((μ i₁ : ℝ) * A) else 0) +
      (if i = i₂ then (μ i₂ : ℝ) * A else 0)) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simp [hw, aux_sym_8036]; ring
    · by_cases aux_sym_3241 : i = i₂
      · subst aux_sym_3241; simp [hw, hi1]; ring
      · simp [hw, hi1, aux_sym_3241]; ring
  have hsum : ∑ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A := by
    rw [sum_congr rfl fun i _ => aux_sym_2202 i, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq', mem_univ, ite_true, Finsupp.degree_eq_sum, Nat.cast_sum]
    ring
  calc numberFieldMvpolyExpDef_6 ℓ (∏ i, Γ i ^ μ i) ≤ ∏ i, numberFieldMvpolyExpDef_6 ℓ (Γ i ^ μ i) := prod_le_of_mvpoly_finset_lem _ _ _
    _ ≤ ∏ i, (8 * Real.exp (ℓ + w i)) ^ μ i :=
        prod_le_prod₀ (fun i _ => le_of_mvpoly_lem_58 _ _) fun i _ =>
          (le_of_mvpoly_lem_176 _ _ _).trans (pow_le_pow_left₀ (le_of_mvpoly_lem_58 _ _) (hΓ i) _)
    _ = 8 ^ μ.degree * Real.exp (∑ i, (μ i : ℝ) * (ℓ + w i)) := by
      rw [Real.exp_sum, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_pow, Real.exp_nat_mul]
    _ = _ := by rw [hsum]

private lemma aux_le_lem_2887 {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : AuxNs40 s m i₁ i₂ β A) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (h_step_22145 : β ≤ A) (hm : 1 ≤ m) (i : Fin r) :
    numberFieldMvpolyExpDef_6 ℓ (N.aux_sym_3864 i) ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
  set ι := algebraMap (𝓞 F) F
  set y : Fin r → MvPolynomial (Fin r) F := fun j => map ι (X j - C (N.a j) * X i₁) with hy
  have h_step_31635 : N.aux_sym_3864 i = y i + aeval y (map ι (N.h i)) := by
    simp only [AuxNs40.aux_sym_3864, mvpolyAevalDef_49, aux_sym_4266, map_add, aeval_X, y, ι]
  set Y := 4 * Real.exp (ℓ + A) with h_step_47949
  have h_step_40752 : 1 ≤ Y := by
    have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); rw [h_step_47949]; linarith
  have hX : ∀ j, numberFieldMvpolyExpDef_6 ℓ (X j : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
    intro j
    have h := exp_le_lem_213 (F := F) ℓ (Finsupp.single j 1) 1
    rw [← X, Finsupp.degree_single, Nat.cast_one, mul_one] at h
    exact h.trans (by have := aux_le_lem_3662 (F := F); nlinarith [Real.exp_pos ℓ])
  have ha : ∀ j, house (ι (N.a j)) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · subst hj; exact le_of_place_lem_12 _ fun w => (N.place_exp_fld w).2
    · have := N.aux_sym_3161 j hj
      have h2 : Real.exp β ≤ Real.exp A := Real.exp_le_exp.2 h_step_22145
      have h3 := Real.exp_pos A
      exact this.trans (by linarith)
  have h_step_52459 : ∀ j, numberFieldMvpolyExpDef_6 ℓ (y j) ≤ Y := by
    intro j
    have e : y j = X j - C (ι (N.a j)) * X i₁ := by simp [y]
    rw [e]
    refine (le_of_mvpoly_lem_59 _ _ _).trans ?_
    have h1 := (le_of_mvpoly_lem_13 ℓ (C (ι (N.a j))) (X i₁)).trans
      (mul_le_mul ((mvpoly_le_lem_278 _ _).trans (ha j)) (hX i₁) (le_of_mvpoly_lem_58 _ _) (by positivity))
    have h2 := hX j
    have aux_sym_4200 : Real.exp (ℓ + A) = Real.exp ℓ * Real.exp A := Real.exp_add ℓ A
    have hA1 : 1 ≤ Real.exp A := Real.one_le_exp hA
    rw [h_step_47949, aux_sym_4200]
    nlinarith [Real.exp_pos ℓ]
  have hh : numberFieldMvpolyExpDef_6 ℓ (aeval y (map ι (N.h i))) ≤ (m : ℝ) ^ r * Real.exp β * Y ^ m := by
    refine aeval_le_of_mvpoly_lem_16 ℓ y _ (fun κ hκ => ?_) (fun κ => ?_) h_step_52459 h_step_40752
    · have hκ' := support_map_subset _ _ hκ
      have := le_totalDegree hκ'
      have h2 := (N.aux_sym_5991 i).2
      have h3 : κ.degree = κ.sum fun _ e => e := Finsupp.degree_apply κ
      omega
    · rw [coeff_map]; exact N.h_le i κ
  rw [h_step_31635]
  refine (le_of_mvpoly_lem_89 _ _ _).trans ?_
  have h_step_31370 : Y ≤ Y ^ m := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ m := pow_le_pow_right₀ h_step_40752 hm
  have := h_step_52459 i
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) m]

end Bounds

private lemma aeval_eq_of_mvpoly_lem_88 {R : Type} [CommRing R] {r r' : ℕ}
    {Φ : Fin r' → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (f : MvPolynomial (Fin r') R) : constantCoeff (aeval Φ f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, hΦ n]; simp

theorem aux_lem_29818 : auxDef_11201 := by
  intro hSR h_step_366 F _ _ r m s i₁ i₂ ℓ β A N Φ γ aux_sym_8036 hℓ hβ hA hinv h_step_29846 hγ hcov μ hμ M
  classical
  set ι : 𝓞 F →+* F := algebraMap (𝓞 F) F with hι
  set G := mvpolyAevalDef_49 i₁ N.a N.h with hG
  set G' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (G i) with hG'
  set Φ' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (Φ i) with h_step_43071
  have h_step_8573 : mvpolyAevalDef_61 m Φ' G' := of_mvpoly_ring_hom_lem_20 ι hinv
  have h_step_6692 : ∀ i, constantCoeff (Φ' i) = 0 := fun i => (h_step_8573.1 i).1
  have h_step_41509 : ∀ i, constantCoeff (G' i) = 0 := fun i => (h_step_8573.1 i).2
  have h_step_18950 : Function.Injective ι := RingOfIntegers.coe_injective
  obtain ⟨hμ1, hμm⟩ := (aux_iff_lem_541 μ).1 hμ
  have aux_sym_3668 : 2 ≤ m := by omega
  have h_step_37854 : 0 ≤ A := by nlinarith
  have h_step_22145 : β ≤ A := by nlinarith
  obtain ⟨Γ, h_step_10557, h_step_1785, h_step_32461, h_step_43397⟩ := hSR F r m s i₁ i₂ ℓ β A N aux_sym_8036 hℓ hβ hA
  have h_step_46071 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ auxDef_9223 i₁ i₂ ν μ →
      (aeval Φ' (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0 :=
    fun ν hν hD => h_step_366 F r m i₁ i₂ Φ' G' Γ aux_sym_8036 h_step_8573 h_step_10557 μ ν hν hD
  have hrel : ∀ i, ∃ P : MvPolynomial (Fin r) ℤ, i ≠ i₁ → AuxNs6423 m (aux_sym_6628 s P) (G i) := by
    intro i
    by_cases hi : i = i₁
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨P, hP⟩ := N.rel i hi; exact ⟨P, fun _ => hP⟩
  choose aux_sym_7730 h_step_50477 using hrel
  have hGX : G' i₁ = X i₁ := by
    simp only [G', G, eq_of_mvpoly_lem_173 i₁ N.a N.h N.first.1 N.first.2, map_X]
  have h_step_45440 : ∀ i, AuxNs6423 m (aeval Φ' (G' i)) (X i) := by
    intro i; have := (h_step_8573.2 (X i)).1; rwa [aeval_X] at this
  set pure : Prop := μ.degree = μ i₁ with hpure
  set Q : MvPolynomial (Fin r) ℤ :=
    if pure then 0 else X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, aux_sym_7730 i ^ μ i with hQ
  set aux_sym_5078 := aeval Φ' (map ι (aux_sym_6628 s Q)) with h_step_36346
  have h_step_54929 : pure → aux_sym_5078 = 0 := by
    intro h; simp [aux_sym_5078, Q, h, aux_sym_6628]
  have h_step_27811 : ¬ pure → ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (ν = μ → aux_sym_5078.coeff ν = 1) ∧ (ν ≠ μ → ¬ AuxStruct306 i₁ i₂ ν μ → aux_sym_5078.coeff ν = 0) := by
    intro hp ν hν
    set Ψ : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
      (aeval Φ').toRingHom.comp ((map ι).comp (aeval fun i => C (s i) + X i).toRingHom) with hΨ
    have h_step_46809 : aux_sym_5078 = Ψ (X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, Ψ (aux_sym_7730 i) ^ μ i := by
      rw [h_step_36346, hQ, ite_eq_right hp]
      change Ψ (X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, aux_sym_7730 i ^ μ i) = _
      rw [map_mul, map_pow, map_prod]
      simp_rw [map_pow]
    have h_step_31866 : AuxNs6423 m (Ψ (X i₁)) (C (ι (s i₁)) + X i₁) := by
      have e : Ψ (X i₁) = C (ι (s i₁)) + aeval Φ' (G' i₁) := by
        rw [hGX]; simp [Ψ]
      rw [e]; exact of_mvpoly_lem_468 (of_mvpoly_lem_88 m _) (h_step_45440 i₁)
    have h_step_52619 : ∀ i ∈ univ.erase i₁, AuxNs6423 m (Ψ (aux_sym_7730 i) ^ μ i) (X i ^ μ i) := by
      intro i hi
      have hi' : i ≠ i₁ := ne_of_mem_erase hi
      refine of_mvpoly_lem_423 (of_mvpoly_lem_174 ?_ (h_step_45440 i)) _
      exact aeval_of_mvpoly_lem_100 h_step_6692 (of_mvpoly_ring_hom_lem_28 ι (h_step_50477 i hi'))
    have aux_sym_5952 : AuxNs6423 m aux_sym_5078 ((C (ι (s i₁)) + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i) := by
      rw [h_step_46809]; exact of_mvpoly_lem_185 (of_mvpoly_lem_423 h_step_31866 _) (prod_mem_of_mvpoly_finset_lem_4 _ h_step_52619)
    obtain ⟨h1, h2⟩ := mvpoly_coeff_eq_zero_lem_2 i₁ i₂ aux_sym_8036 (ι (s i₁)) μ ν
    exact ⟨fun e => (aux_sym_5952 ν hν).trans (h1 e), fun e hE => (aux_sym_5952 ν hν).trans (h2 e hE)⟩
  set lead : 𝓞 F := if pure then γ else 1 with hlead
  set W : MvPolynomial (Fin r) F := C (ι ((M : 𝓞 F) * lead)) * ∏ i, Γ i ^ μ i with hW
  set aux_sym_3954 := aeval Φ' W with h_step_37944
  have h_step_51404 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ auxDef_9223 i₁ i₂ ν μ →
      aux_sym_3954.coeff ν = if ν = μ then ι ((M : 𝓞 F) * lead) else 0 := by
    intro ν hν hD
    rw [h_step_37944, hW, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, h_step_46071 ν hν hD]
    split_ifs <;> simp
  choose aux_sym_3459 hzr using fun ν : Fin r →₀ ℕ =>
    aux_le_lem_9696 γ h_step_29846 (aux_sym_3954.coeff ν - (M : F) * aux_sym_5078.coeff ν)
  set S := (aux_decl_961 r m).filter fun ν => AuxStruct306 i₁ i₂ ν μ with hS
  have h_step_39378 : μ ∉ S := fun h => aux_lem_13934 i₁ i₂ μ (mem_filter.1 h).2
  obtain ⟨z, hz⟩ : ∃ z : MvPolynomial (Fin r) (𝓞 F),
      z = ∑ ν ∈ S, monomial ν (aux_sym_3459 ν) + (if pure then monomial μ (M : 𝓞 F) else 0) := ⟨_, rfl⟩
  have h_step_3067 : ∀ ν ∈ S, z.coeff ν = aux_sym_3459 ν := by
    intro ν hν
    have hne' : μ ≠ ν := fun h => h_step_39378 (h ▸ hν)
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, hne']
  have h_step_38465 : z.coeff μ = if pure then (M : 𝓞 F) else 0 := by
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, h_step_39378]
  have h_step_49849 : ∀ ν, ν ∉ S → ν ≠ μ → z.coeff ν = 0 := by
    intro ν hν hne'
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, Ne.symm hne']
  obtain ⟨P', hP'⟩ := hγ (aeval G z)
  set P : MvPolynomial (Fin r) ℤ := C M * Q + P' with hP
  set T := map ι (aux_sym_6628 s P) with hT
  have h_step_5933 : T = C (M : F) * map ι (aux_sym_6628 s Q) + map ι (aux_sym_6628 s P') := by
    simp [T, P, aux_sym_6628]
  have h_step_40667 : ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (aeval Φ' T).coeff ν = (M : F) * aux_sym_5078.coeff ν + ι γ * ι (z.coeff ν) := by
    have h1 : AuxNs6423 m (map ι (aux_sym_6628 s P')) (C (ι γ) * aeval G' (map ι z)) := by
      have := of_mvpoly_ring_hom_lem_28 ι hP'
      rwa [map_mul, map_C, aux_sym_4266] at this
    have h2 : AuxNs6423 m (aeval Φ' (map ι (aux_sym_6628 s P'))) (C (ι γ) * map ι z) := by
      refine of_mvpoly_lem_174 (aeval_of_mvpoly_lem_100 h_step_6692 h1) ?_
      rw [map_mul, aeval_C, algebraMap_eq]
      exact of_mvpoly_lem_185 (of_mvpoly_lem_88 m _) (h_step_8573.2 _).1
    intro ν hν
    rw [h_step_5933, map_add, map_mul, aeval_C, algebraMap_eq, coeff_add', coeff_C_mul, h2 ν hν,
      coeff_C_mul, coeff_map]
  obtain ⟨e, he⟩ : ∃ e : (Fin r →₀ ℕ) → F,
      e = fun ν => ι γ * ι (aux_sym_3459 ν) + (M : F) * aux_sym_5078.coeff ν - aux_sym_3954.coeff ν := ⟨_, rfl⟩
  have h_step_7478 : ∀ ν, house (e ν) ≤ Real.exp β := by
    intro ν
    have h : e ν = -((aux_sym_3954.coeff ν - (M : F) * aux_sym_5078.coeff ν) - (γ : F) * (aux_sym_3459 ν : F)) := by
      rw [he]; ring
    rw [h, aux_sym_7766]; exact (hzr ν).trans hcov
  obtain ⟨E, hE⟩ : ∃ E : MvPolynomial (Fin r) F, E = ∑ ν ∈ S, monomial ν (e ν) := ⟨_, rfl⟩
  have h_step_7328 : ∀ κ, E.coeff κ = if κ ∈ S then e κ else 0 := by
    intro κ; rw [hE]; simp [coeff_monomial]
  have h_step_20764 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ auxDef_9223 i₁ i₂ κ μ := by
    intro κ hκ hS' hD
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hD; exact aux_lem_2905 i₁ i₂ μ hD
    · exact hS' (mem_filter.2 ⟨(aux_iff_lem_541 κ).2 ⟨by omega, hκ⟩, Or.inl hD⟩)
  have h_step_49726 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ pure → ¬ AuxStruct306 i₁ i₂ κ μ := by
    intro κ hκ hS' hp h_step_42058
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at h_step_42058; exact hp (aux_eq_lem_10939 h_step_42058)
    · exact hS' (mem_filter.2 ⟨(aux_iff_lem_541 κ).2 ⟨by omega, hκ⟩, h_step_42058⟩)
  have h_step_37847 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → κ ≠ μ → aux_sym_5078.coeff κ = 0 := by
    intro κ hκ hS' hne'
    by_cases hp : pure
    · rw [h_step_54929 hp, aux_sym_8018]
    · exact (h_step_27811 hp κ hκ).2 hne' (h_step_49726 κ hκ hS' hp)
  have hJ2 : AuxNs6423 m (aeval Φ' T) (aux_sym_3954 + E) := by
    intro κ hκ
    rw [h_step_40667 κ hκ, coeff_add', h_step_7328]
    by_cases h_step_41720 : κ ∈ S
    · rw [ite_eq_left h_step_41720, h_step_3067 κ h_step_41720, he]; ring
    · rw [ite_eq_right h_step_41720, add_zero, h_step_51404 κ hκ (h_step_20764 κ hκ h_step_41720)]
      by_cases h_step_15407 : κ = μ
      · rw [ite_eq_left h_step_15407, h_step_15407, h_step_38465]
        by_cases hp : pure
        · rw [h_step_54929 hp, aux_sym_8018]; simp [lead, hp]; ring
        · rw [(h_step_27811 hp μ hμm).1 rfl]; simp [lead, hp]
      · rw [ite_eq_right h_step_15407, h_step_37847 κ hκ h_step_41720 h_step_15407, h_step_49849 κ h_step_41720 h_step_15407]; simp
  have h_step_33947 : AuxNs6423 m T (W + aeval G' E) := by
    have h1 : AuxNs6423 m T (aeval G' (aeval Φ' T)) := of_mvpoly_lem_432 (h_step_8573.2 T).2
    have h2 : AuxNs6423 m (aeval G' (aeval Φ' T)) (aeval G' (aux_sym_3954 + E)) := aeval_of_mvpoly_lem_100 h_step_41509 hJ2
    have h3 : AuxNs6423 m (aeval G' (aux_sym_3954 + E)) (W + aeval G' E) := by
      rw [map_add]; exact of_mvpoly_lem_468 (h_step_8573.2 W).2 (of_mvpoly_lem_88 m _)
    exact of_mvpoly_lem_174 h1 (of_mvpoly_lem_174 h2 h3)
  have h_step_39351 : ∀ ν, ι ((aeval Φ (aux_sym_6628 s P)).coeff ν) = (aeval Φ' T).coeff ν := by
    intro ν; rw [← coeff_map, aux_sym_4266]
  have h_step_31480 : (0 : Fin r →₀ ℕ).degree < m := by rw [map_zero]; omega
  have h_step_42514 : (0 : Fin r →₀ ℕ) ∉ S := fun h => by
    have := (aux_iff_lem_541 _).1 (mem_filter.1 h).1; rw [map_zero] at this; omega
  have h_step_18758 : (0 : Fin r →₀ ℕ) ≠ μ := fun h => by rw [← h, map_zero] at hμ1; omega
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  ·
    rw [aux_decl_31, RingHom.mem_ker]
    apply h_step_18950
    rw [map_zero]
    have h : ι (aeval s P) = (aeval Φ' T).coeff 0 := by
      rw [← aux_eq_lem_14359, ← constantCoeff_map, ← hT, ← aeval_eq_of_mvpoly_lem_88 h_step_6692,
        constantCoeff_eq]
    rw [h, h_step_40667 0 h_step_31480, h_step_37847 0 h_step_31480 h_step_42514 h_step_18758, h_step_49849 0 h_step_42514 h_step_18758]
    simp
  ·
    apply h_step_18950
    rw [h_step_39351, h_step_40667 μ hμm, h_step_38465]
    by_cases hp : pure
    · rw [h_step_54929 hp, aux_sym_8018, ite_eq_left hp, hlead, ite_eq_left hp, map_mul, map_intCast]
      ring
    · rw [(h_step_27811 hp μ hμm).1 rfl, ite_eq_right hp, hlead, ite_eq_right hp]
      simp
  ·
    intro ν hν hne' h_step_42058
    have h_step_27843 : ν ∉ S := fun h => h_step_42058 (mem_filter.1 h).2
    have h_step_18455 := ((aux_iff_lem_541 ν).1 hν).2
    apply h_step_18950
    rw [h_step_39351, h_step_40667 ν h_step_18455, h_step_37847 ν h_step_18455 h_step_27843 hne', h_step_49849 ν h_step_27843 hne']
    simp
  ·
    intro κ hκ
    have hc : (((aux_sym_6628 s P).coeff κ : 𝓞 F) : F) = W.coeff κ + (aeval G' E).coeff κ := by
      rw [← coeff_add', ← h_step_33947 κ hκ, hT, coeff_map]
    have hK1 : 1 ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
      have h1 : 1 ≤ 1 + (m : ℝ) ^ r * Real.exp β := by
        have := Real.exp_pos β; have := pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) r; nlinarith
      have h2 : 1 ≤ (4 * Real.exp (ℓ + A)) ^ m := by
        apply one_le_pow₀
        have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); linarith
      nlinarith
    have h_step_38681 : numberFieldMvpolyExpDef_6 ℓ (aeval G' E) ≤ Real.exp (6 * m ^ 2 * A) := by
      refine (aeval_le_of_mvpoly_lem_16 ℓ G' E (fun ν hν => ?_) (fun ν => ?_)
        (fun i => aux_le_lem_2887 N ℓ hℓ h_step_37854 h_step_22145 (by omega) i) hK1).trans
        (aux_le_lem_3939 aux_sym_3668 hℓ hβ hA)
      · have hν' := mem_support_iff.1 hν
        rw [h_step_7328] at hν'
        split_ifs at hν' with h_step_27843
        · exact ((aux_iff_lem_541 ν).1 (mem_filter.1 h_step_27843).1).2
        · exact absurd rfl hν'
      · rw [h_step_7328]; split_ifs
        · exact h_step_7478 ν
        · rw [aux_eq_zero_lem_1931]; exact (Real.exp_pos β).le
    have h_step_38770 : house (ι ((M : 𝓞 F) * lead)) ≤
        |(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1) := by
      rw [map_mul, map_intCast]
      refine (house_mul_le _ _).trans (mul_le_mul (aux_le_lem_4833 M) ?_ (house_nonneg _)
        (abs_nonneg _))
      rw [hlead]
      split_ifs
      · exact le_rfl
      · rw [map_one]; exact aux_le_lem_3662
    have h_step_33728 := exp_prod_le_of_number_field_lem ℓ A aux_sym_8036 μ Γ h_step_1785 h_step_32461 h_step_43397
    have h_step_21241 : (8 : ℝ) ^ μ.degree ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hμm.le
    have h_step_37676 : numberFieldMvpolyExpDef_6 ℓ W ≤ |(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) *
        8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
      rw [hW]
      refine (le_of_mvpoly_lem_13 _ _ _).trans ?_
      have h_step_14704 : 0 ≤ (if μ.degree = μ i₁ then house (γ : F) else 1) := by
        split_ifs
        · exact house_nonneg _
        · exact zero_le_one
      calc numberFieldMvpolyExpDef_6 ℓ (C (ι ((M : 𝓞 F) * lead))) * numberFieldMvpolyExpDef_6 ℓ (∏ i, Γ i ^ μ i)
          ≤ (|(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1)) *
            (8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
            refine mul_le_mul ((mvpoly_le_lem_278 _ _).trans h_step_38770) (h_step_33728.trans ?_)
              (le_of_mvpoly_lem_58 _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right h_step_21241 (Real.exp_pos _).le
        _ = _ := by ring
    rw [hc]
    calc house (W.coeff κ + (aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree)
        ≤ (house (W.coeff κ) + house ((aeval G' E).coeff κ)) * Real.exp (ℓ * κ.degree) :=
          mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
      _ = house (W.coeff κ) * Real.exp (ℓ * κ.degree) +
          house ((aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree) := by ring
      _ ≤ numberFieldMvpolyExpDef_6 ℓ W + numberFieldMvpolyExpDef_6 ℓ (aeval G' E) :=
          add_le_add (exp_coeff_le_of_mvpoly_lem_3 _ _ _) (exp_coeff_le_of_mvpoly_lem_3 _ _ _)
      _ ≤ _ := add_le_add h_step_37676 h_step_38681

theorem aux_lem_7573 : auxDef_11201 := aux_lem_29818

end aux_sym_5167.aux_sym_10058
