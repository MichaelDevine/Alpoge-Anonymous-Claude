import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists
import Proofs.WittSubspace.WittSubspaceNs1162MvpolyPolyCoeffPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial Finset WittSubspaceNs1162

section IsMeasurableExistsPred4

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_770 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (a : Fin r → R)
    (h : Fin r → MvPolynomial (Fin r) R) (ha : a i₁ = 0) (hh : h i₁ = 0) :
    mvpolyPolyMvpolyDef_194 i₁ a h i₁ = X i₁ := by
  simp [mvpolyPolyMvpolyDef_194, ha, hh]

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_1186 {F : Type} [Field F] {r : ℕ}
    (s : Fin r → 𝓞 F) (P : MvPolynomial (Fin r) ℤ) : constantCoeff (mvpolyPolyMvpolyDef_258 s P) = aeval s P := by
  unfold mvpolyPolyMvpolyDef_258
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp]; simp

private lemma mvpoly_poly_sum_mem_lem_4 {R : Type} [CommRing R] {r : ℕ} (s : Finset (Fin r)) (e : Fin r → ℕ) :
    ∏ i ∈ s, (X i : MvPolynomial (Fin r) R) ^ e i =
      monomial (∑ i ∈ s, Finsupp.single i (e i)) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, ih, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

private lemma mvpoly_poly_sum_mem_lem_36 {R : Type} [CommRing R] {r : ℕ} (i₁ : Fin r) (c : R) (a : ℕ) :
    (C c + X i₁ : MvPolynomial (Fin r) R) ^ a =
      ∑ k ∈ range (a + 1), C (c ^ (a - k) * (a.choose k : R)) * X i₁ ^ k := by
  rw [add_comm, add_pow]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul, map_pow, map_natCast]; ring

private lemma polynomial_rings_prop_lem_696 {r : ℕ} (i₁ : Fin r) (μ : Fin r →₀ ℕ) :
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

private lemma mvpoly_poly_coeff_eq_zero_lem_6 {R : Type} [CommRing R] {r : ℕ} (i₁ i₂ : Fin r) (coeff_ne_zero_of_val_lem : i₁ ≠ i₂)
    (c : R) (μ ν : Fin r →₀ ℕ) :
    (ν = μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 1) ∧
    (ν ≠ μ → ¬ IsMvpolyPolyDegLtPred4 i₁ i₂ ν μ → ((C c + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i :
        MvPolynomial (Fin r) R).coeff ν = 0) := by
  classical
  obtain ⟨hb1, hbj, hμ⟩ := polynomial_rings_prop_lem_696 i₁ μ
  set b := ∑ i ∈ univ.erase i₁, Finsupp.single i (μ i) with h_step_hyp_54758
  set a := μ i₁ with h_step_hyp_44200
  have hcoeff : ((C c + X i₁) ^ a * ∏ i ∈ univ.erase i₁, X i ^ μ i :
      MvPolynomial (Fin r) R).coeff ν = if b ≤ ν then ∑ k ∈ range (a + 1),
        c ^ (a - k) * (a.choose k : R) * (if Finsupp.single i₁ k = ν - b then 1 else 0) else 0 := by
    rw [mvpoly_poly_sum_mem_lem_4, ← h_step_hyp_54758, mvpoly_poly_sum_mem_lem_36, coeff_mul_monomial']
    split_ifs with h
    · rw [mul_one, coeff_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [coeff_C_mul, coeff_X_pow]
    · rfl
  have sumDef_264 : ∀ k, b + Finsupp.single i₁ k = Finsupp.single i₁ k + b := fun k => add_comm _ _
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
    split_ifs with h_eq_hyp_356
    · refine sum_eq_zero fun k hk => ?_
      rw [ite_eq_right, mul_zero]
      intro hk'
      have hν : ν = Finsupp.single i₁ k + b := by rw [hk', tsub_add_cancel_of_le h_eq_hyp_356]
      have hka : k ≤ a := Nat.lt_succ_iff.1 (mem_range.1 hk)
      rcases lt_or_eq_of_le hka with hlt | heq
      · apply hE
        right
        have e1 : ν i₁ = k := by rw [hν]; simp [hb1]
        have e2 : ν i₂ = μ i₂ := by
          rw [hν, hμ]; simp [coeff_ne_zero_of_val_lem]
        have matrix_linear_eq_lem_9940 : ν.degree = k + b.degree := by rw [hν, map_add, Finsupp.degree_single]
        have matrix_linear_eq_lem_662 : μ.degree = a + b.degree := by
          conv_lhs => rw [hμ]
          rw [map_add, Finsupp.degree_single]
        refine ⟨?_, e2, ?_⟩
        · rw [e1, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]; omega
        · rw [e1]; omega
      · exact hνμ (by rw [hν, heq, ← hμ])
    · rfl

end IsMeasurableExistsPred4

section Bounds

private lemma deg_iff_lem_4 {r m : ℕ} (μ : Fin r →₀ ℕ) :
    μ ∈ mvpolyPolyIdealDef_196 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [mvpolyPolyIdealDef_196, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact hk
  · intro h; exact ⟨_, h, rfl⟩

private lemma polynomial_rings_eq_lem_3094 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ IsMvpolyPolyDegLtPred4 i₁ i₂ μ μ := by
  unfold IsMvpolyPolyDegLtPred4 IsDegLtPred2; omega

private lemma deg_eq_lem_6 {r : ℕ} (i₁ i₂ : Fin r) (μ : Fin r →₀ ℕ) : ¬ IsDegLtPred2 i₁ i₂ 0 μ := by
  unfold IsDegLtPred2; simp

private lemma deg_eq_lem_72 {r : ℕ} {i₁ i₂ : Fin r} {μ : Fin r →₀ ℕ}
    (h : IsMvpolyPolyDegLtPred4 i₁ i₂ 0 μ) : μ.degree = μ i₁ := by
  have hle := Finsupp.le_degree i₁ μ
  unfold IsMvpolyPolyDegLtPred4 IsDegLtPred2 at h; simp at h; omega

private lemma discr_finrank_log_le_lem_6 {m r : ℕ} {ℓ β A : ℝ} (hm : 2 ≤ m) (hℓ : 0 ≤ ℓ) (hβ : 0 ≤ β)
    (hA : ℓ + 3 * β + 3 * m * (r + 3) ≤ A) :
    (m : ℝ) ^ r * Real.exp β * ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (6 * m ^ 2 * A) := by
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_le_hyp_10594 : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have ha : (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β) := by
    rw [Real.exp_add]; exact mul_le_mul_of_nonneg_right h_le_hyp_10594 (Real.exp_pos _).le
  have polynomial_rings_lt_lem_106 : 1 + (m : ℝ) ^ r * Real.exp β ≤ Real.exp (r * m + β + 1) := by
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
  have h_log_le_hyp_598 : (4 * Real.exp (ℓ + A)) ^ m ≤ Real.exp (m * (ℓ + A + 2)) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hY m
  have hK : (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m ≤
      Real.exp (r * m + β + 1 + m * (ℓ + A + 2)) := by
    calc _ ≤ Real.exp (r * m + β + 1) * Real.exp (m * (ℓ + A + 2)) :=
          mul_le_mul polynomial_rings_lt_lem_106 h_log_le_hyp_598 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  have h_le_hyp_10896 : ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by positivity) hK m
  have core_arithmetic_eq_lem_7230 : (m : ℝ) ^ r * Real.exp β *
      ((1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m) ^ m ≤
      Real.exp (r * m + β + m * (r * m + β + 1 + m * (ℓ + A + 2))) := by
    calc _ ≤ Real.exp (r * m + β) * Real.exp (m * (r * m + β + 1 + m * (ℓ + A + 2))) :=
          mul_le_mul ha h_le_hyp_10896 (by positivity) (Real.exp_pos _).le
      _ = _ := (Real.exp_add _ _).symm
  refine core_arithmetic_eq_lem_7230.trans (Real.exp_le_exp.2 ?_)
  have matrix_linear_eq_zero_lem_508 : (0 : ℝ) ≤ (m : ℝ) ^ 2 := sq_nonneg _
  have h_measurable_hyp_14 := mul_le_mul_of_nonneg_left hA matrix_linear_eq_zero_lem_508
  have e1 : (r : ℝ) * m ≤ m ^ 3 * r := by nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have e2 : (m : ℝ) * (r * m) ≤ m ^ 3 * r := by
    nlinarith [mul_nonneg hr0 (by linarith : (0:ℝ) ≤ m - 1)]
  have matrix_linear_eq_lem_9940 : β ≤ m ^ 2 * β := by nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - 1)]
  have matrix_linear_eq_lem_662 : (m : ℝ) * β ≤ m ^ 2 * β := by
    nlinarith [mul_nonneg hβ (by nlinarith : (0:ℝ) ≤ (m:ℝ) ^ 2 - m)]
  have matrix_linear_eq_lem_8308 : (m : ℝ) ≤ m ^ 3 := by nlinarith
  have core_arithmetic_eq_lem_18972 : (m : ℝ) ^ 2 ≤ m ^ 3 := by nlinarith
  nlinarith

private lemma exp_deg_le_of_mvpoly_poly_lem {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ A : ℝ)
    {i₁ i₂ : Fin r} (coeff_ne_zero_of_val_lem : i₁ ≠ i₂) (μ : Fin r →₀ ℕ) (Γ : Fin r → MvPolynomial (Fin r) F)
    (h1 : expSuppCoeffDef ℓ (Γ i₁) ≤ 8 * Real.exp (ℓ - A)) (h2 : expSuppCoeffDef ℓ (Γ i₂) ≤ 8 * Real.exp (ℓ + A))
    (h3 : ∀ i, i ≠ i₂ → expSuppCoeffDef ℓ (Γ i) ≤ 8 * Real.exp ℓ) :
    expSuppCoeffDef ℓ (∏ i, Γ i ^ μ i) ≤
      8 ^ μ.degree * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A) := by
  classical
  set w : Fin r → ℝ := fun i => if i = i₁ then -A else if i = i₂ then A else 0 with hw
  have hΓ : ∀ i, expSuppCoeffDef ℓ (Γ i) ≤ 8 * Real.exp (ℓ + w i) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simpa [hw, sub_eq_add_neg] using h1
    · by_cases norm_le_lem_352 : i = i₂
      · subst norm_le_lem_352; simpa [hw, hi1] using h2
      · simpa [hw, hi1, norm_le_lem_352] using h3 i norm_le_lem_352
  have matrix_linear_exists_lem_288 : ∀ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ i + ((if i = i₁ then -((μ i₁ : ℝ) * A) else 0) +
      (if i = i₂ then (μ i₂ : ℝ) * A else 0)) := by
    intro i
    by_cases hi1 : i = i₁
    · subst hi1; simp [hw, coeff_ne_zero_of_val_lem]; ring
    · by_cases norm_le_lem_352 : i = i₂
      · subst norm_le_lem_352; simp [hw, hi1]; ring
      · simp [hw, hi1, norm_le_lem_352]; ring
  have hsum : ∑ i, (μ i : ℝ) * (ℓ + w i) = ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A := by
    rw [sum_congr rfl fun i _ => matrix_linear_exists_lem_288 i, sum_add_distrib, sum_add_distrib, ← mul_sum]
    simp only [sum_ite_eq', mem_univ, ite_true, Finsupp.degree_eq_sum, Nat.cast_sum]
    ring
  calc expSuppCoeffDef ℓ (∏ i, Γ i ^ μ i) ≤ ∏ i, expSuppCoeffDef ℓ (Γ i ^ μ i) := prod_le_of_mvpoly_poly_lem _ _ _
    _ ≤ ∏ i, (8 * Real.exp (ℓ + w i)) ^ μ i :=
        prod_le_prod₀ (fun i _ => mvpoly_poly_exp_le_lem_16 _ _) fun i _ =>
          (witt_subspace_le_of_mvpoly_poly_lem_76 _ _ _).trans (pow_le_pow_left₀ (mvpoly_poly_exp_le_lem_16 _ _) (hΓ i) _)
    _ = 8 ^ μ.degree * Real.exp (∑ i, (μ i : ℝ) * (ℓ + w i)) := by
      rw [Real.exp_sum, Finsupp.degree_eq_sum, ← prod_pow_eq_pow_sum, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      rw [mul_pow, Real.exp_nat_mul]
    _ = _ := by rw [hsum]

private lemma exp_le_lem_176 {F : Type} [Field F] [NumberField F] {r m : ℕ} {s : Fin r → 𝓞 F}
    {i₁ i₂ : Fin r} {β A : ℝ} (N : DyadicSignedPlaquetteExpansion s m i₁ i₂ β A) (ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hA : 0 ≤ A)
    (h_le_hyp_6160 : β ≤ A) (hm : 1 ≤ m) (i : Fin r) :
    expSuppCoeffDef ℓ (N.mvpoly_poly_ideal_eq_zero_lem_10 i) ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
  set ι := algebraMap (𝓞 F) F
  set y : Fin r → MvPolynomial (Fin r) F := fun j => map ι (X j - C (N.a j) * X i₁) with hy
  have h_eq_hyp_5496 : N.mvpoly_poly_ideal_eq_zero_lem_10 i = y i + aeval y (map ι (N.h i)) := by
    simp only [DyadicSignedPlaquetteExpansion.mvpoly_poly_ideal_eq_zero_lem_10, mvpolyPolyMvpolyDef_194, witt_subspace_eq_of_mvpoly_poly_lem_162, map_add, aeval_X, y, ι]
  set Y := 4 * Real.exp (ℓ + A) with h_step_hyp_54166
  have h_le_hyp_11368 : 1 ≤ Y := by
    have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); rw [h_step_hyp_54166]; linarith
  have hX : ∀ j, expSuppCoeffDef ℓ (X j : MvPolynomial (Fin r) F) ≤ Real.exp ℓ := by
    intro j
    have h := exp_deg_le_lem_2 (F := F) ℓ (Finsupp.single j 1) 1
    rw [← X, Finsupp.degree_single, Nat.cast_one, mul_one] at h
    exact h.trans (by have := abs_le_lem_818 (F := F); nlinarith [Real.exp_pos ℓ])
  have ha : ∀ j, house (ι (N.a j)) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · subst hj; exact witt_subspace_le_of_inf_place_lem_6 _ fun w => (N.inf_place_exp_le_fld w).2
    · have := N.artin_galois_le_lem_954 j hj
      have h2 : Real.exp β ≤ Real.exp A := Real.exp_le_exp.2 h_le_hyp_6160
      have h3 := Real.exp_pos A
      exact this.trans (by linarith)
  have h_step_hyp_59288 : ∀ j, expSuppCoeffDef ℓ (y j) ≤ Y := by
    intro j
    have e : y j = X j - C (ι (N.a j)) * X i₁ := by simp [y]
    rw [e]
    refine (witt_subspace_le_of_mvpoly_poly_lem_28 _ _ _).trans ?_
    have h1 := (witt_subspace_le_of_mvpoly_poly_lem_4 ℓ (C (ι (N.a j))) (X i₁)).trans
      (mul_le_mul ((mvpoly_poly_le_lem_274 _ _).trans (ha j)) (hX i₁) (mvpoly_poly_exp_le_lem_16 _ _) (by positivity))
    have h2 := hX j
    have matrix_linear_eq_lem_5150 : Real.exp (ℓ + A) = Real.exp ℓ * Real.exp A := Real.exp_add ℓ A
    have hA1 : 1 ≤ Real.exp A := Real.one_le_exp hA
    rw [h_step_hyp_54166, matrix_linear_eq_lem_5150]
    nlinarith [Real.exp_pos ℓ]
  have hh : expSuppCoeffDef ℓ (aeval y (map ι (N.h i))) ≤ (m : ℝ) ^ r * Real.exp β * Y ^ m := by
    refine witt_subspace_le_of_mvpoly_poly_lem_60 ℓ y _ (fun κ hκ => ?_) (fun κ => ?_) h_step_hyp_59288 h_le_hyp_11368
    · have hκ' := support_map_subset _ _ hκ
      have := le_totalDegree hκ'
      have h2 := (N.tot_deg_lt_fld_2 i).2
      have h3 : κ.degree = κ.sum fun _ e => e := Finsupp.degree_apply κ
      omega
    · rw [coeff_map]; exact N.h_le i κ
  rw [h_eq_hyp_5496]
  refine (witt_subspace_le_of_mvpoly_poly_lem_36 _ _ _).trans ?_
  have h_log_le_hyp_598 : Y ≤ Y ^ m := by
    calc Y = Y ^ 1 := (pow_one Y).symm
      _ ≤ Y ^ m := pow_le_pow_right₀ h_le_hyp_11368 hm
  have := h_step_hyp_59288 i
  nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ Y) m]

end Bounds

private lemma polynomial_rings_eq_of_mvpoly_poly_lem_522 {R : Type} [CommRing R] {r r' : ℕ}
    {Φ : Fin r' → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (f : MvPolynomial (Fin r') R) : constantCoeff (aeval Φ f) = constantCoeff f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p n hp => rw [map_mul, map_mul, map_mul, hp, aeval_X, hΦ n]; simp

theorem polynomial_rings_eq_lem_6638 : IsWittSubspaceEqPred1258 := by
  intro hSR h_le_hyp_88 F _ _ r m s i₁ i₂ ℓ β A N Φ γ coeff_ne_zero_of_val_lem hℓ hβ hA hinv h_le_hyp_8336 hγ hcov μ hμ M
  classical
  set ι : 𝓞 F →+* F := algebraMap (𝓞 F) F with hι
  set G := mvpolyPolyMvpolyDef_194 i₁ N.a N.h with hG
  set G' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (G i) with hG'
  set Φ' : Fin r → MvPolynomial (Fin r) F := fun i => map ι (Φ i) with h_step_hyp_48670
  have h_step_hyp_9748 : IsMvpolyPolyMvpolyEqZeroPred2 m Φ' G' := witt_subspace_eq_of_mvpoly_poly_lem_284 ι hinv
  have h_step_hyp_7622 : ∀ i, constantCoeff (Φ' i) = 0 := fun i => (h_step_hyp_9748.1 i).1
  have h_ne_zero_hyp_1506 : ∀ i, constantCoeff (G' i) = 0 := fun i => (h_step_hyp_9748.1 i).2
  have h_inj_hyp_116 : Function.Injective ι := RingOfIntegers.coe_injective
  obtain ⟨hμ1, hμm⟩ := (deg_iff_lem_4 μ).1 hμ
  have matrix_linear_eq_zero_lem_508 : 2 ≤ m := by omega
  have h_ne_zero_hyp_1368 : 0 ≤ A := by nlinarith
  have h_le_hyp_6160 : β ≤ A := by nlinarith
  obtain ⟨Γ, h_step_hyp_11990, h_norm_hyp_6, h_le_hyp_9098, h_le_hyp_12074⟩ := hSR F r m s i₁ i₂ ℓ β A N coeff_ne_zero_of_val_lem hℓ hβ hA
  have h_step_hyp_52026 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ IsDegLtPred2 i₁ i₂ ν μ →
      (aeval Φ' (∏ i, Γ i ^ μ i)).coeff ν = if ν = μ then 1 else 0 :=
    fun ν hν hD => h_le_hyp_88 F r m i₁ i₂ Φ' G' Γ coeff_ne_zero_of_val_lem h_step_hyp_9748 h_step_hyp_11990 μ ν hν hD
  have hrel : ∀ i, ∃ P : MvPolynomial (Fin r) ℤ, i ≠ i₁ → MatrixLinearTaylorNs6 m (mvpolyPolyMvpolyDef_258 s P) (G i) := by
    intro i
    by_cases hi : i = i₁
    · exact ⟨0, fun h => absurd hi h⟩
    · obtain ⟨P, hP⟩ := N.rel i hi; exact ⟨P, fun _ => hP⟩
  choose CoreArithmeticInjNs2 h_prod_le_hyp_18 using hrel
  have hGX : G' i₁ = X i₁ := by
    simp only [G', G, polynomial_rings_eq_of_mvpoly_poly_lem_770 i₁ N.a N.h N.first.1 N.first.2, map_X]
  have h_step_hyp_51318 : ∀ i, MatrixLinearTaylorNs6 m (aeval Φ' (G' i)) (X i) := by
    intro i; have := (h_step_hyp_9748.2 (X i)).1; rwa [aeval_X] at this
  set pure : Prop := μ.degree = μ i₁ with hpure
  set Q : MvPolynomial (Fin r) ℤ :=
    if pure then 0 else X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, CoreArithmeticInjNs2 i ^ μ i with hQ
  set IsZmodLePred10 := aeval Φ' (map ι (mvpolyPolyMvpolyDef_258 s Q)) with h_eq_hyp_6320
  have h_step_hyp_62050 : pure → IsZmodLePred10 = 0 := by
    intro h; simp [IsZmodLePred10, Q, h, mvpolyPolyMvpolyDef_258]
  have h_not_hyp_120 : ¬ pure → ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (ν = μ → IsZmodLePred10.coeff ν = 1) ∧ (ν ≠ μ → ¬ IsMvpolyPolyDegLtPred4 i₁ i₂ ν μ → IsZmodLePred10.coeff ν = 0) := by
    intro hp ν hν
    set Ψ : MvPolynomial (Fin r) ℤ →+* MvPolynomial (Fin r) F :=
      (aeval Φ').toRingHom.comp ((map ι).comp (aeval fun i => C (s i) + X i).toRingHom) with hΨ
    have h_step_hyp_52876 : IsZmodLePred10 = Ψ (X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, Ψ (CoreArithmeticInjNs2 i) ^ μ i := by
      rw [h_eq_hyp_6320, hQ, ite_eq_right hp]
      change Ψ (X i₁ ^ μ i₁ * ∏ i ∈ univ.erase i₁, CoreArithmeticInjNs2 i ^ μ i) = _
      rw [map_mul, map_pow, map_prod]
      simp_rw [map_pow]
    have h_step_hyp_36128 : MatrixLinearTaylorNs6 m (Ψ (X i₁)) (C (ι (s i₁)) + X i₁) := by
      have e : Ψ (X i₁) = C (ι (s i₁)) + aeval Φ' (G' i₁) := by
        rw [hGX]; simp [Ψ]
      rw [e]; exact witt_subspace_prop_of_mvpoly_poly_lem_374 (mvpoly_poly_eq_lem_570 m _) (h_step_hyp_51318 i₁)
    have h_mem_hyp_4094 : ∀ i ∈ univ.erase i₁, MatrixLinearTaylorNs6 m (Ψ (CoreArithmeticInjNs2 i) ^ μ i) (X i ^ μ i) := by
      intro i hi
      have hi' : i ≠ i₁ := ne_of_mem_erase hi
      refine witt_subspace_prop_of_mvpoly_poly_lem_332 (witt_subspace_prop_of_mvpoly_poly_lem_132 ?_ (h_step_hyp_51318 i)) _
      exact polynomial_rings_prop_of_mvpoly_poly_lem_1074 h_step_hyp_7622 (witt_subspace_prop_of_mvpoly_poly_lem_316 ι (h_prod_le_hyp_18 i hi'))
    have matrix_eq_zero_lem_168 : MatrixLinearTaylorNs6 m IsZmodLePred10 ((C (ι (s i₁)) + X i₁) ^ μ i₁ * ∏ i ∈ univ.erase i₁, X i ^ μ i) := by
      rw [h_step_hyp_52876]; exact witt_subspace_prop_of_mvpoly_poly_lem_142 (witt_subspace_prop_of_mvpoly_poly_lem_332 h_step_hyp_36128 _) (prod_mem_of_mvpoly_poly_lem_10 _ h_mem_hyp_4094)
    obtain ⟨h1, h2⟩ := mvpoly_poly_coeff_eq_zero_lem_6 i₁ i₂ coeff_ne_zero_of_val_lem (ι (s i₁)) μ ν
    exact ⟨fun e => (matrix_eq_zero_lem_168 ν hν).trans (h1 e), fun e hE => (matrix_eq_zero_lem_168 ν hν).trans (h2 e hE)⟩
  set lead : 𝓞 F := if pure then γ else 1 with hlead
  set W : MvPolynomial (Fin r) F := C (ι ((M : 𝓞 F) * lead)) * ∏ i, Γ i ^ μ i with hW
  set coreArithmeticDef_1054 := aeval Φ' W with h_step_hyp_42952
  have h_step_hyp_58104 : ∀ ν : Fin r →₀ ℕ, ν.degree < m → ¬ IsDegLtPred2 i₁ i₂ ν μ →
      coreArithmeticDef_1054.coeff ν = if ν = μ then ι ((M : 𝓞 F) * lead) else 0 := by
    intro ν hν hD
    rw [h_step_hyp_42952, hW, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, h_step_hyp_52026 ν hν hD]
    split_ifs <;> simp
  choose card_iff_lem_18 hzr using fun ν : Fin r →₀ ℕ =>
    witt_subspace_le_lem_1224 γ h_le_hyp_8336 (coreArithmeticDef_1054.coeff ν - (M : F) * IsZmodLePred10.coeff ν)
  set S := (mvpolyPolyIdealDef_196 r m).filter fun ν => IsMvpolyPolyDegLtPred4 i₁ i₂ ν μ with hS
  have h_step_hyp_44590 : μ ∉ S := fun h => polynomial_rings_eq_lem_3094 i₁ i₂ μ (mem_filter.1 h).2
  obtain ⟨z, hz⟩ : ∃ z : MvPolynomial (Fin r) (𝓞 F),
      z = ∑ ν ∈ S, monomial ν (card_iff_lem_18 ν) + (if pure then monomial μ (M : 𝓞 F) else 0) := ⟨_, rfl⟩
  have h_step_hyp_3496 : ∀ ν ∈ S, z.coeff ν = card_iff_lem_18 ν := by
    intro ν hν
    have hne' : μ ≠ ν := fun h => h_step_hyp_44590 (h ▸ hν)
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, hne']
  have h_coeff_hyp_62 : z.coeff μ = if pure then (M : 𝓞 F) else 0 := by
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, h_step_hyp_44590]
  have h_coeff_ne_hyp : ∀ ν, ν ∉ S → ν ≠ μ → z.coeff ν = 0 := by
    intro ν hν hne'
    rw [hz, coeff_add', coeff_sum]
    split_ifs <;> simp [coeff_monomial, hν, Ne.symm hne']
  obtain ⟨P', hP'⟩ := hγ (aeval G z)
  set P : MvPolynomial (Fin r) ℤ := C M * Q + P' with hP
  set T := map ι (mvpolyPolyMvpolyDef_258 s P) with hT
  have h_step_hyp_6784 : T = C (M : F) * map ι (mvpolyPolyMvpolyDef_258 s Q) + map ι (mvpolyPolyMvpolyDef_258 s P') := by
    simp [T, P, mvpolyPolyMvpolyDef_258]
  have h_step_hyp_46074 : ∀ ν : Fin r →₀ ℕ, ν.degree < m →
      (aeval Φ' T).coeff ν = (M : F) * IsZmodLePred10.coeff ν + ι γ * ι (z.coeff ν) := by
    have h1 : MatrixLinearTaylorNs6 m (map ι (mvpolyPolyMvpolyDef_258 s P')) (C (ι γ) * aeval G' (map ι z)) := by
      have := witt_subspace_prop_of_mvpoly_poly_lem_316 ι hP'
      rwa [map_mul, map_C, witt_subspace_eq_of_mvpoly_poly_lem_162] at this
    have h2 : MatrixLinearTaylorNs6 m (aeval Φ' (map ι (mvpolyPolyMvpolyDef_258 s P'))) (C (ι γ) * map ι z) := by
      refine witt_subspace_prop_of_mvpoly_poly_lem_132 (polynomial_rings_prop_of_mvpoly_poly_lem_1074 h_step_hyp_7622 h1) ?_
      rw [map_mul, aeval_C, algebraMap_eq]
      exact witt_subspace_prop_of_mvpoly_poly_lem_142 (mvpoly_poly_eq_lem_570 m _) (h_step_hyp_9748.2 _).1
    intro ν hν
    rw [h_step_hyp_6784, map_add, map_mul, aeval_C, algebraMap_eq, coeff_add', coeff_C_mul, h2 ν hν,
      coeff_C_mul, coeff_map]
  obtain ⟨e, he⟩ : ∃ e : (Fin r →₀ ℕ) → F,
      e = fun ν => ι γ * ι (card_iff_lem_18 ν) + (M : F) * IsZmodLePred10.coeff ν - coreArithmeticDef_1054.coeff ν := ⟨_, rfl⟩
  have h_step_hyp_8486 : ∀ ν, house (e ν) ≤ Real.exp β := by
    intro ν
    have h : e ν = -((coreArithmeticDef_1054.coeff ν - (M : F) * IsZmodLePred10.coeff ν) - (γ : F) * (card_iff_lem_18 ν : F)) := by
      rw [he]; ring
    rw [h, prod_le_lem_174]; exact (hzr ν).trans hcov
  obtain ⟨E, hE⟩ : ∃ E : MvPolynomial (Fin r) F, E = ∑ ν ∈ S, monomial ν (e ν) := ⟨_, rfl⟩
  have h_closed_hyp_24 : ∀ κ, E.coeff κ = if κ ∈ S then e κ else 0 := by
    intro κ; rw [hE]; simp [coeff_monomial]
  have h_step_hyp_23460 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ IsDegLtPred2 i₁ i₂ κ μ := by
    intro κ hκ hS' hD
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at hD; exact deg_eq_lem_6 i₁ i₂ μ hD
    · exact hS' (mem_filter.2 ⟨(deg_iff_lem_4 κ).2 ⟨by omega, hκ⟩, Or.inl hD⟩)
  have h_step_hyp_56162 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → ¬ pure → ¬ IsMvpolyPolyDegLtPred4 i₁ i₂ κ μ := by
    intro κ hκ hS' hp h_exp_le_hyp_114
    by_cases h0 : κ.degree = 0
    · rw [(Finsupp.degree_eq_zero_iff κ).1 h0] at h_exp_le_hyp_114; exact hp (deg_eq_lem_72 h_exp_le_hyp_114)
    · exact hS' (mem_filter.2 ⟨(deg_iff_lem_4 κ).2 ⟨by omega, hκ⟩, h_exp_le_hyp_114⟩)
  have h_step_hyp_42864 : ∀ κ : Fin r →₀ ℕ, κ.degree < m → κ ∉ S → κ ≠ μ → IsZmodLePred10.coeff κ = 0 := by
    intro κ hκ hS' hne'
    by_cases hp : pure
    · rw [h_step_hyp_62050 hp, mvpoly_poly_coeff_eq_zero_lem_64]
    · exact (h_not_hyp_120 hp κ hκ).2 hne' (h_step_hyp_56162 κ hκ hS' hp)
  have hJ2 : MatrixLinearTaylorNs6 m (aeval Φ' T) (coreArithmeticDef_1054 + E) := by
    intro κ hκ
    rw [h_step_hyp_46074 κ hκ, coeff_add', h_closed_hyp_24]
    by_cases h_step_hyp_47196 : κ ∈ S
    · rw [ite_eq_left h_step_hyp_47196, h_step_hyp_3496 κ h_step_hyp_47196, he]; ring
    · rw [ite_eq_right h_step_hyp_47196, add_zero, h_step_hyp_58104 κ hκ (h_step_hyp_23460 κ hκ h_step_hyp_47196)]
      by_cases h_step_hyp_17466 : κ = μ
      · rw [ite_eq_left h_step_hyp_17466, h_step_hyp_17466, h_coeff_hyp_62]
        by_cases hp : pure
        · rw [h_step_hyp_62050 hp, mvpoly_poly_coeff_eq_zero_lem_64]; simp [lead, hp]; ring
        · rw [(h_not_hyp_120 hp μ hμm).1 rfl]; simp [lead, hp]
      · rw [ite_eq_right h_step_hyp_17466, h_step_hyp_42864 κ hκ h_step_hyp_47196 h_step_hyp_17466, h_coeff_ne_hyp κ h_step_hyp_47196 h_step_hyp_17466]; simp
  have h_eq_hyp_5894 : MatrixLinearTaylorNs6 m T (W + aeval G' E) := by
    have h1 : MatrixLinearTaylorNs6 m T (aeval G' (aeval Φ' T)) := mvpoly_poly_eq_lem_2478 (h_step_hyp_9748.2 T).2
    have h2 : MatrixLinearTaylorNs6 m (aeval G' (aeval Φ' T)) (aeval G' (coreArithmeticDef_1054 + E)) := polynomial_rings_prop_of_mvpoly_poly_lem_1074 h_ne_zero_hyp_1506 hJ2
    have h3 : MatrixLinearTaylorNs6 m (aeval G' (coreArithmeticDef_1054 + E)) (W + aeval G' E) := by
      rw [map_add]; exact witt_subspace_prop_of_mvpoly_poly_lem_374 (h_step_hyp_9748.2 W).2 (mvpoly_poly_eq_lem_570 m _)
    exact witt_subspace_prop_of_mvpoly_poly_lem_132 h1 (witt_subspace_prop_of_mvpoly_poly_lem_132 h2 h3)
  have h_step_hyp_44560 : ∀ ν, ι ((aeval Φ (mvpolyPolyMvpolyDef_258 s P)).coeff ν) = (aeval Φ' T).coeff ν := by
    intro ν; rw [← coeff_map, witt_subspace_eq_of_mvpoly_poly_lem_162]
  have h_deg_lt_hyp : (0 : Fin r →₀ ℕ).degree < m := by rw [map_zero]; omega
  have h_step_hyp_48054 : (0 : Fin r →₀ ℕ) ∉ S := fun h => by
    have := (deg_iff_lem_4 _).1 (mem_filter.1 h).1; rw [map_zero] at this; omega
  have h_ne_hyp_144 : (0 : Fin r →₀ ℕ) ≠ μ := fun h => by rw [← h, map_zero] at hμ1; omega
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  ·
    rw [primePrimeDef, RingHom.mem_ker]
    apply h_inj_hyp_116
    rw [map_zero]
    have h : ι (aeval s P) = (aeval Φ' T).coeff 0 := by
      rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1186, ← constantCoeff_map, ← hT, ← polynomial_rings_eq_of_mvpoly_poly_lem_522 h_step_hyp_7622,
        constantCoeff_eq]
    rw [h, h_step_hyp_46074 0 h_deg_lt_hyp, h_step_hyp_42864 0 h_deg_lt_hyp h_step_hyp_48054 h_ne_hyp_144, h_coeff_ne_hyp 0 h_step_hyp_48054 h_ne_hyp_144]
    simp
  ·
    apply h_inj_hyp_116
    rw [h_step_hyp_44560, h_step_hyp_46074 μ hμm, h_coeff_hyp_62]
    by_cases hp : pure
    · rw [h_step_hyp_62050 hp, mvpoly_poly_coeff_eq_zero_lem_64, ite_eq_left hp, hlead, ite_eq_left hp, map_mul, map_intCast]
      ring
    · rw [(h_not_hyp_120 hp μ hμm).1 rfl, ite_eq_right hp, hlead, ite_eq_right hp]
      simp
  ·
    intro ν hν hne' h_exp_le_hyp_114
    have h_step_hyp_31568 : ν ∉ S := fun h => h_exp_le_hyp_114 (mem_filter.1 h).2
    have h_step_hyp_20860 := ((deg_iff_lem_4 ν).1 hν).2
    apply h_inj_hyp_116
    rw [h_step_hyp_44560, h_step_hyp_46074 ν h_step_hyp_20860, h_step_hyp_42864 ν h_step_hyp_20860 h_step_hyp_31568 hne', h_coeff_ne_hyp ν h_step_hyp_31568 hne']
    simp
  ·
    intro κ hκ
    have hc : (((mvpolyPolyMvpolyDef_258 s P).coeff κ : 𝓞 F) : F) = W.coeff κ + (aeval G' E).coeff κ := by
      rw [← coeff_add', ← h_eq_hyp_5894 κ hκ, hT, coeff_map]
    have hK1 : 1 ≤ (1 + (m : ℝ) ^ r * Real.exp β) * (4 * Real.exp (ℓ + A)) ^ m := by
      have h1 : 1 ≤ 1 + (m : ℝ) ^ r * Real.exp β := by
        have := Real.exp_pos β; have := pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) r; nlinarith
      have h2 : 1 ≤ (4 * Real.exp (ℓ + A)) ^ m := by
        apply one_le_pow₀
        have := Real.one_le_exp (by linarith : 0 ≤ ℓ + A); linarith
      nlinarith
    have h_step_hyp_43784 : expSuppCoeffDef ℓ (aeval G' E) ≤ Real.exp (6 * m ^ 2 * A) := by
      refine (witt_subspace_le_of_mvpoly_poly_lem_60 ℓ G' E (fun ν hν => ?_) (fun ν => ?_)
        (fun i => exp_le_lem_176 N ℓ hℓ h_ne_zero_hyp_1368 h_le_hyp_6160 (by omega) i) hK1).trans
        (discr_finrank_log_le_lem_6 matrix_linear_eq_zero_lem_508 hℓ hβ hA)
      · have hν' := mem_support_iff.1 hν
        rw [h_closed_hyp_24] at hν'
        split_ifs at hν' with h_step_hyp_31568
        · exact ((deg_iff_lem_4 ν).1 (mem_filter.1 h_step_hyp_31568).1).2
        · exact absurd rfl hν'
      · rw [h_closed_hyp_24]; split_ifs
        · exact h_step_hyp_8486 ν
        · rw [combinatorics_graph_eq_zero_lem_558]; exact (Real.exp_pos β).le
    have h_step_hyp_43882 : house (ι ((M : 𝓞 F) * lead)) ≤
        |(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1) := by
      rw [map_mul, map_intCast]
      refine (house_mul_le _ _).trans (mul_le_mul (abs_exists_lem_260 M) ?_ (house_nonneg _)
        (abs_nonneg _))
      rw [hlead]
      split_ifs
      · exact le_rfl
      · rw [map_one]; exact abs_le_lem_818
    have h_step_hyp_38192 := exp_deg_le_of_mvpoly_poly_lem ℓ A coeff_ne_zero_of_val_lem μ Γ h_norm_hyp_6 h_le_hyp_9098 h_le_hyp_12074
    have h_dvd_hyp_98 : (8 : ℝ) ^ μ.degree ≤ 8 ^ m := pow_le_pow_right₀ (by norm_num) hμm.le
    have h_abs_le_hyp_180 : expSuppCoeffDef ℓ W ≤ |(M : ℝ)| * ((if μ.degree = μ i₁ then house (γ : F) else 1) *
        8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
      rw [hW]
      refine (witt_subspace_le_of_mvpoly_poly_lem_4 _ _ _).trans ?_
      have h_le_hyp_4022 : 0 ≤ (if μ.degree = μ i₁ then house (γ : F) else 1) := by
        split_ifs
        · exact house_nonneg _
        · exact zero_le_one
      calc expSuppCoeffDef ℓ (C (ι ((M : 𝓞 F) * lead))) * expSuppCoeffDef ℓ (∏ i, Γ i ^ μ i)
          ≤ (|(M : ℝ)| * (if μ.degree = μ i₁ then house (γ : F) else 1)) *
            (8 ^ m * Real.exp (ℓ * μ.degree - ((μ i₁ : ℝ) - μ i₂) * A)) := by
            refine mul_le_mul ((mvpoly_poly_le_lem_274 _ _).trans h_step_hyp_43882) (h_step_hyp_38192.trans ?_)
              (mvpoly_poly_exp_le_lem_16 _ _) (by positivity)
            exact mul_le_mul_of_nonneg_right h_dvd_hyp_98 (Real.exp_pos _).le
        _ = _ := by ring
    rw [hc]
    calc house (W.coeff κ + (aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree)
        ≤ (house (W.coeff κ) + house ((aeval G' E).coeff κ)) * Real.exp (ℓ * κ.degree) :=
          mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le
      _ = house (W.coeff κ) * Real.exp (ℓ * κ.degree) +
          house ((aeval G' E).coeff κ) * Real.exp (ℓ * κ.degree) := by ring
      _ ≤ expSuppCoeffDef ℓ W + expSuppCoeffDef ℓ (aeval G' E) :=
          add_le_add (exp_coeff_le_of_mvpoly_poly_lem_4 _ _ _) (exp_coeff_le_of_mvpoly_poly_lem_4 _ _ _)
      _ ≤ _ := add_le_add h_abs_le_hyp_180 h_step_hyp_43784

theorem polynomial_rings_eq_lem_1616 : IsWittSubspaceEqPred1258 := polynomial_rings_eq_lem_6638

end Arithmetic2.AllDegreesForm
