import Proofs.MatrixLinear.AllDegreesFormDefsWittSubspaceExists
import Proofs.WittSubspace.WittSubspaceNormsNs2NormsCombinatoricsGraphEqPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm
open NumberField Module MvPolynomial WittSubspaceNormsNs2

theorem polynomial_rings_eq_lem_7338 : IsWittSubspaceEqPred1492 := by
  intro h_mem_hyp_2010 F _ _ r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  obtain ⟨x, hx, hx12, hxh⟩ := h_mem_hyp_2010 F r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h_le_hyp_4022 : low F r 0 = ⊤ := by simp [low]
    refine ⟨0, ⟨by simp [h_le_hyp_4022], by simp [h_le_hyp_4022], fun i _ => by simp [h_le_hyp_4022]⟩, ?_, ?_, fun i _ => ?_⟩ <;>
      simp only [Pi.zero_apply, mvpoly_poly_eq_zero_lem_150] <;> positivity
  have hr : 1 ≤ r := by have := i₁.isLt; omega
  obtain ⟨a, hai⟩ : ∃ a : Fin r → F, ∀ j, a j = ((N.a j : 𝓞 F) : F) := ⟨_, fun j => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Fin r → MvPolynomial (Fin r) F,
      ∀ i, H i = map (algebraMap (𝓞 F) F) (N.h i) := ⟨_, fun i => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial (Fin r) F), I = Ideal.span (N.mvpoly_poly_ideal_eq_zero_lem_10 '' {i₁}ᶜ) :=
    ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : Ideal (MvPolynomial (Fin r) F), L = low F r m := ⟨_, rfl⟩
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin r → MvPolynomial (Fin r) F,
      ∀ j, δ j = X j - C (a j) * X i₁ - x j := ⟨_, fun j => rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Fin r → Fin r → MvPolynomial (Fin r) F,
      ∀ i j, e i j = aeval x (pderiv j (H i)) := ⟨_, fun i j => rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : Fin r → MvPolynomial (Fin r) F,
      ∀ j, k j = X j - x j - C (a j) * x i₁ := ⟨_, fun j => rfl⟩
  obtain ⟨w, hw⟩ : ∃ w : MvPolynomial (Fin r) F, w = X i₁ - x i₁ := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : Fin r → MvPolynomial (Fin r) F,
      ∀ i, T i = δ i + ∑ j, e i j * δ j := ⟨_, fun i => rfl⟩
  obtain ⟨S, hS⟩ : ∃ S : Fin r → MvPolynomial (Fin r) F,
      ∀ i, S i = C (a i) + ∑ j, e i j * C (a j) := ⟨_, fun i => rfl⟩
  obtain ⟨ε, hε⟩ : ∃ ε : MvPolynomial (Fin r) F, ε = ∑ j, e i₂ j * C (a j * (a i₂)⁻¹) :=
    ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : MvPolynomial (Fin r) F,
      u = C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : Fin r → MvPolynomial (Fin r) F, ∀ i, q i = S i * u := ⟨_, fun i => rfl⟩
  have h_eq_hyp_5496 : ∀ i, N.mvpoly_poly_ideal_eq_zero_lem_10 i = (X i - C (a i) * X i₁) +
      aeval (fun j => X j - C (a j) * X i₁) (H i) := by
    intro i; rw [exp_norm_sum_eq_lem N i, hH i]; simp only [hai]
  have h_mem_hyp_1576 : ∀ j, δ j ∈ I ⊔ L := by
    intro j; rw [hδ j, hI, hL, hai]; exact (hx j).2.2
  have core_arithmetic_eq_lem_1694 : k i₂ = 0 := by
    rw [hk i₂, hai]; linear_combination (-1 : MvPolynomial (Fin r) F) * hx12
  have h_le_hyp_6670 : ∀ j, δ j = k j - C (a j) * w := by
    intro j; rw [hδ j, hk j, hw]; ring
  have h_le_hyp_1782 : H i₁ = 0 := by rw [hH i₁, N.first.2, map_zero]
  have matrix_linear_exists_lem_288 : (fun j => X j - C (a j) * X i₁) = x + δ := by
    funext j; rw [Pi.add_apply, hδ j]; ring
  have h_step_hyp_14776 : ∀ i, i ≠ i₁ → N.mvpoly_poly_ideal_eq_zero_lem_10 i - T i ∈ I ^ 2 ⊔ L := by
    intro i hi
    have h1 : x i + aeval x (H i) ∈ L := by rw [hL, hH i]; exact hxh i hi
    have h2 : aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j ∈
        Ideal.span (Set.range δ) ^ 2 := by
      simp only [he]; exact ideal_deriv_mem_of_mvpoly_poly_lem_2 (H i) x δ
    have h3 : Ideal.span (Set.range δ) ^ 2 ≤ I ^ 2 ⊔ L :=
      (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr h_mem_hyp_1576)) 2).trans
        (ideal_le_lem_2 I L)
    have h4 : N.mvpoly_poly_ideal_eq_zero_lem_10 i - T i = (x i + aeval x (H i)) +
        (aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j) := by
      rw [h_eq_hyp_5496 i, matrix_linear_exists_lem_288, hT i, hδ i]; ring
    rw [h4]
    exact Ideal.add_mem _ (Ideal.mem_sup_right h1) (h3 h2)
  have h_step_hyp_58126 : ∀ j, x j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => mvpoly_poly_ideal_mem_lem_18 _ (hx j).2.1
  have h_step_hyp_49376 : ∀ i (μ : Fin r →₀ ℕ), μ.degree < 2 → (H i).coeff μ = 0 := by
    intro i μ hμ; rw [hH i, coeff_map, (N.tot_deg_lt_fld_2 i).1 μ hμ]; simp
  have h_le_hyp_6318 : ∀ i (μ : Fin r →₀ ℕ), m ≤ μ.degree → (H i).coeff μ = 0 := by
    intro i μ hμ
    rw [hH i, coeff_map]
    by_contra coeff_ne_zero_of_val_lem
    have hmem : μ ∈ (N.h i).support := mem_support_iff.mpr (fun h0 => coeff_ne_zero_of_val_lem (by rw [h0, map_zero]))
    have h5 := le_totalDegree hmem
    have core_arithmetic_eq_lem_23628 := (N.tot_deg_lt_fld_2 i).2
    have h7 : μ.degree = μ.sum fun _ e => e := rfl
    omega
  have h_ne_zero_hyp_124 : ∀ i μ, house ((H i).coeff μ) ≤ Real.exp β := by
    intro i μ; rw [hH i, coeff_map]; exact N.h_le i μ
  have heX : ∀ i j, e i j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    intro i j; rw [he i j]; exact mvpoly_poly_ideal_mem_lem_4 x h_step_hyp_58126 _ (mvpoly_poly_ideal_mem_lem_8 _ (h_step_hyp_49376 i) j)
  have h_le_hyp_8060 : ε ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    rw [hε]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (heX i₂ j)
  have h_log_lt_hyp_24 : (-ε) ^ m ∈ L := by
    rw [hL]; exact Ideal.pow_mem_pow (neg_mem h_le_hyp_8060) m
  have matrix_linear_eq_lem_2406 : a i₂ ≠ 0 := by
    rw [hai]; exact witt_subspace_ne_zero_of_inf_place_lem_4 _ (Real.exp A) (Real.exp_pos A) fun w => (N.inf_place_exp_le_fld w).1
  have hS2 : S i₂ = C (a i₂) * (1 + ε) := by
    rw [hS i₂, hε, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← C_mul]
    congr 2
    rw [mul_left_comm, mul_inv_cancel₀ matrix_linear_eq_lem_2406, mul_one]
  have h_mvpoly_poly_hyp_42 : S i₂ * u = 1 - (-ε) ^ m := by
    rw [hS2, hu]
    have hC : C (a i₂) * C (a i₂)⁻¹ = (1 : MvPolynomial (Fin r) F) := by
      rw [← C_mul, mul_inv_cancel₀ matrix_linear_eq_lem_2406, C_1]
    have hg := geom_sum_mul (-ε) m
    linear_combination ((1 + ε) * ∑ n ∈ Finset.range m, (-ε) ^ n) * hC - hg
  have h_mem_hyp_2734 : ∀ i, T i = k i + ∑ j, e i j * k j - S i * w := by
    intro i
    have hsum : ∑ j, e i j * δ j = ∑ j, e i j * k j - (∑ j, e i j * C (a j)) * w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [h_le_hyp_6670 j]; ring
    rw [hT i, hsum, hS i, h_le_hyp_6670 i]; ring
  have h_eq_hyp_1790 : ∀ i, ∑ j, (e i j - q i * e i₂ j) * k j =
      ∑ j, e i j * k j - q i * ∑ j, e i₂ j * k j := by
    intro i; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨Γ, h_norm_hyp_6, h_le_hyp_9098, hΓ⟩ : ∃ Γ : Fin r → MvPolynomial (Fin r) F, Γ i₁ = x i₁ ∧ Γ i₂ = T i₂ ∧
      ∀ i, i ≠ i₁ → i ≠ i₂ → Γ i = k i + ∑ j, (e i j - q i * e i₂ j) * k j :=
    ⟨fun i => if i = i₁ then x i₁ else if i = i₂ then T i₂ else
      k i + ∑ j, (e i j - q i * e i₂ j) * k j, by simp, by simp [h12.symm],
      fun i h1 h2 => by simp [h1, h2]⟩
  have matrix_eq_zero_lem_168 : I ^ 2 ⊔ L ≤ I ^ 2 ⊔ Ideal.span {N.mvpoly_poly_ideal_eq_zero_lem_10 i₂} ⊔ L :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) ^ (r + 1) * Real.exp β * t := ⟨_, rfl⟩
  obtain ⟨core_arithmetic_eq_lem_1284, h_mem_hyp_104, h_eq_hyp_298, h_exp_norm_lt_hyp, h_le_hyp_6160, val_fld_5760, h_step_hyp_14914⟩ := exp_le_lem_152 m r ℓ β A hm hr hℓ hβ hA
  rw [← ht] at core_arithmetic_eq_lem_1284 h_mem_hyp_104 h_eq_hyp_298 h_exp_norm_lt_hyp
  rw [← hρ] at h_exp_norm_lt_hyp
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by rw [ht]; positivity
  have h_lt_hyp_894 : 0 ≤ ρ := by rw [hρ]; positivity
  have h_step_hyp_4904 : 0 ≤ Real.exp ℓ := (Real.exp_pos ℓ).le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_hyp_46682 : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_le_hyp_8720 : Real.exp A * t = 2 * Real.exp ℓ := by
    rw [ht, mul_left_comm, ← Real.exp_add, add_sub_cancel]
  have hxn : ∀ j, expSuppCoeffDef ℓ (x j) ≤ t := fun j => by rw [ht]; exact (hx j).1
  have h_lt_hyp_1910 : ∀ j, house (a j) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · rw [hj, hai]; exact inf_place_log_le_lem _ _ fun w => (N.inf_place_exp_le_fld w).2
    · rw [hai]; exact (N.artin_galois_le_lem_954 j hj).trans (by linarith [Real.exp_pos A])
  have h_ne_hyp_242 : ∀ j, j ≠ i₂ → house (a j) ≤ Real.exp β := fun j hj => by
    rw [hai]; exact N.artin_galois_le_lem_954 j hj
  have hinv : house (a i₂)⁻¹ ≤ Real.exp (-A) := by
    rw [hai, Real.exp_neg]
    exact witt_subspace_le_of_inf_place_lem_16 _ _ (Real.exp_pos A) fun w => (N.inf_place_exp_le_fld w).1
  have abs_exists_lem_488 : ∀ i j, expSuppCoeffDef ℓ (e i j) ≤ ρ := by
    intro i j; rw [he i j, hρ]
    exact deriv_exp_le_of_mvpoly_poly_lem ℓ β t m x (H i) j matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 hxn (h_step_hyp_49376 i) (h_le_hyp_6318 i) (h_ne_zero_hyp_124 i)
  have h_le_hyp_3512 : ∀ j, expSuppCoeffDef ℓ (δ j) ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by
    intro j; rw [hδ j]
    have h1 := witt_subspace_le_of_mvpoly_poly_lem_28 ℓ (X j - C (a j) * X i₁) (x j)
    have h2 := witt_subspace_le_of_mvpoly_poly_lem_28 ℓ (X j) (C (a j) * X i₁)
    have h3 := witt_subspace_le_of_mvpoly_poly_lem_4 ℓ (C (a j)) (X i₁)
    rw [mvpoly_poly_exp_eq_lem] at h2; rw [mvpoly_poly_exp_eq_lem_2, mvpoly_poly_exp_eq_lem] at h3
    have h4 := mul_le_mul_of_nonneg_right (h_lt_hyp_1910 j) h_step_hyp_4904
    linarith [hxn j]
  have matrix_linear_eq_lem_14132 : ∀ j, expSuppCoeffDef ℓ (k j) ≤ Real.exp ℓ + t + house (a j) * t := by
    intro j; rw [hk j]
    have h1 := witt_subspace_le_of_mvpoly_poly_lem_28 ℓ (X j - x j) (C (a j) * x i₁)
    have h2 := witt_subspace_le_of_mvpoly_poly_lem_28 ℓ (X j) (x j)
    have h3 := witt_subspace_le_of_mvpoly_poly_lem_4 ℓ (C (a j)) (x i₁)
    rw [mvpoly_poly_exp_eq_lem] at h2; rw [mvpoly_poly_exp_eq_lem_2] at h3
    have h4 := mul_le_mul_of_nonneg_left (hxn i₁) (house_nonneg (a j))
    linarith [hxn j]
  have h_le_hyp_9938 : ∀ j, expSuppCoeffDef ℓ (k j) ≤ 8 * Real.exp ℓ := by
    intro j
    have h1 := mul_le_mul_of_nonneg_right (h_lt_hyp_1910 j) matrix_linear_exists_lem_1318
    have h2 : 3 * Real.exp A * t = 6 * Real.exp ℓ := by rw [mul_assoc, h_le_hyp_8720]; ring
    linarith [matrix_linear_eq_lem_14132 j]
  have h_step_hyp_17672 : expSuppCoeffDef ℓ ε ≤ 3 * r * ρ := by
    rw [hε]
    have h : ∀ j, expSuppCoeffDef ℓ (e i₂ j * C (a j * (a i₂)⁻¹)) ≤ ρ * 3 := by
      intro j
      refine (witt_subspace_le_of_mvpoly_poly_lem_4 ℓ _ _).trans ?_
      rw [mvpoly_poly_exp_eq_lem_2]
      have h1 : house (a j * (a i₂)⁻¹) ≤ 3 := by
        refine (house_mul_le _ _).trans ?_
        calc house (a j) * house (a i₂)⁻¹ ≤ (3 * Real.exp A) * Real.exp (-A) :=
              mul_le_mul (h_lt_hyp_1910 j) hinv (house_nonneg _) (by positivity)
          _ = 3 := by rw [mul_assoc, h_step_hyp_46682, mul_one]
      exact mul_le_mul (abs_exists_lem_488 i₂ j) h1 (house_nonneg _) h_lt_hyp_894
    calc _ ≤ ∑ j : Fin r, ρ * 3 := (sum_le_of_mvpoly_poly_lem_66 ℓ _ _).trans (Finset.sum_le_sum fun j _ => h j)
      _ = 3 * r * ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_nat_deg_hyp_74 : expSuppCoeffDef ℓ u ≤ 2 * Real.exp (-A) := by
    rw [hu]
    have h_step_hyp_21172 : 0 ≤ expSuppCoeffDef ℓ ε := mvpoly_poly_exp_le_lem_16 ℓ ε
    have matrix_linear_eq_lem_13028 : expSuppCoeffDef ℓ ε ≤ 1 / 2 := by linarith
    have hg : ∑ n ∈ Finset.range m, expSuppCoeffDef ℓ ε ^ n ≤ 2 := by
      have h := geom_sum_mul (expSuppCoeffDef ℓ ε) m
      have hs : 0 ≤ ∑ n ∈ Finset.range m, expSuppCoeffDef ℓ ε ^ n :=
        Finset.sum_nonneg fun n _ => pow_nonneg h_step_hyp_21172 n
      have hp : 0 ≤ expSuppCoeffDef ℓ ε ^ m := pow_nonneg h_step_hyp_21172 m
      nlinarith
    calc expSuppCoeffDef ℓ (C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n)
        ≤ expSuppCoeffDef ℓ (C (a i₂)⁻¹) * expSuppCoeffDef ℓ (∑ n ∈ Finset.range m, (-ε) ^ n) :=
          witt_subspace_le_of_mvpoly_poly_lem_4 ℓ _ _
      _ ≤ Real.exp (-A) * 2 := by
          rw [mvpoly_poly_exp_eq_lem_2]
          refine mul_le_mul hinv ?_ (mvpoly_poly_exp_le_lem_16 ℓ _) (by positivity)
          refine (sum_le_of_mvpoly_poly_lem_66 ℓ _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hg)
          rw [← mvpoly_poly_supp_le_lem_138 ℓ ε]
          exact witt_subspace_le_of_mvpoly_poly_lem_76 ℓ _ n
      _ = 2 * Real.exp (-A) := by ring
  have hSn : ∀ i, i ≠ i₂ → expSuppCoeffDef ℓ (S i) ≤ Real.exp β + r * ρ * (3 * Real.exp A) := by
    intro i hi; rw [hS i]
    have h1 := witt_subspace_le_of_mvpoly_poly_lem_36 ℓ (C (a i)) (∑ j, e i j * C (a j))
    rw [mvpoly_poly_exp_eq_lem_2] at h1
    have h2 : expSuppCoeffDef ℓ (∑ j, e i j * C (a j)) ≤ ∑ j : Fin r, ρ * (3 * Real.exp A) :=
      (sum_le_of_mvpoly_poly_lem_66 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (witt_subspace_le_of_mvpoly_poly_lem_4 ℓ _ _).trans
        (by rw [mvpoly_poly_exp_eq_lem_2]; exact mul_le_mul (abs_exists_lem_488 i j) (h_lt_hyp_1910 j) (house_nonneg _) h_lt_hyp_894))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have := h_ne_hyp_242 i hi
    linarith
  have matrix_linear_lt_lem_254 : ∀ i, i ≠ i₂ → expSuppCoeffDef ℓ (q i) ≤ 1 := by
    intro i hi; rw [hq i]
    have h1 := witt_subspace_le_of_mvpoly_poly_lem_4 ℓ (S i) u
    have h2 := mul_le_mul (hSn i hi) h_nat_deg_hyp_74 (mvpoly_poly_exp_le_lem_16 ℓ _) (by positivity)
    have h3 : (Real.exp β + r * ρ * (3 * Real.exp A)) * (2 * Real.exp (-A)) =
        2 * (Real.exp β * Real.exp (-A)) + 6 * (r * ρ) * (Real.exp A * Real.exp (-A)) := by ring
    rw [h3, h_step_hyp_46682] at h2
    linarith
  have h_eq_hyp_5220 : expSuppCoeffDef ℓ (T i₂) ≤ 8 * Real.exp (ℓ + A) := by
    rw [hT i₂]
    have h1 := witt_subspace_le_of_mvpoly_poly_lem_36 ℓ (δ i₂) (∑ j, e i₂ j * δ j)
    have h2 : expSuppCoeffDef ℓ (∑ j, e i₂ j * δ j) ≤
        ∑ j : Fin r, ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) :=
      (sum_le_of_mvpoly_poly_lem_66 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (witt_subspace_le_of_mvpoly_poly_lem_4 ℓ _ _).trans
        (mul_le_mul (abs_exists_lem_488 i₂ j) (h_le_hyp_3512 j) (mvpoly_poly_exp_le_lem_16 ℓ _) h_lt_hyp_894))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hD : Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t ≤ 4 * (Real.exp A * Real.exp ℓ) := by
      nlinarith [mul_le_mul_of_nonneg_right val_fld_5760 h_step_hyp_4904]
    have hD0 : 0 ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by positivity
    have h3 : (r : ℝ) * (ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t)) ≤
        (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) := by
      have := mul_le_mul_of_nonneg_right h_exp_norm_lt_hyp hD0
      nlinarith
    rw [Real.exp_add]
    linarith [h_le_hyp_3512 i₂]
  have h_ne_hyp_140 : ∀ i, i ≠ i₁ → i ≠ i₂ → expSuppCoeffDef ℓ (Γ i) ≤ 8 * Real.exp ℓ := by
    intro i hi1 norm_le_lem_352
    rw [hΓ i hi1 norm_le_lem_352]
    have h1 := witt_subspace_le_of_mvpoly_poly_lem_36 ℓ (k i) (∑ j, (e i j - q i * e i₂ j) * k j)
    have hc : ∀ j, expSuppCoeffDef ℓ (e i j - q i * e i₂ j) ≤ 2 * ρ := by
      intro j
      have h4 := witt_subspace_le_of_mvpoly_poly_lem_28 ℓ (e i j) (q i * e i₂ j)
      have h5 := witt_subspace_le_of_mvpoly_poly_lem_4 ℓ (q i) (e i₂ j)
      have core_arithmetic_eq_lem_23628 := mul_le_mul (matrix_linear_lt_lem_254 i norm_le_lem_352) (abs_exists_lem_488 i₂ j) (mvpoly_poly_exp_le_lem_16 ℓ _) zero_le_one
      linarith [abs_exists_lem_488 i j]
    have h2 : expSuppCoeffDef ℓ (∑ j, (e i j - q i * e i₂ j) * k j) ≤
        ∑ j : Fin r, 2 * ρ * (8 * Real.exp ℓ) :=
      (sum_le_of_mvpoly_poly_lem_66 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (witt_subspace_le_of_mvpoly_poly_lem_4 ℓ _ _).trans
        (mul_le_mul (hc j) (h_le_hyp_9938 j) (mvpoly_poly_exp_le_lem_16 ℓ _) (by positivity)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := matrix_linear_eq_lem_14132 i
    have h4 := mul_le_mul_of_nonneg_right (h_ne_hyp_242 i norm_le_lem_352) matrix_linear_exists_lem_1318
    have h5 : (r : ℝ) * (2 * ρ * (8 * Real.exp ℓ)) ≤ Real.exp ℓ := by
      have := mul_le_mul_of_nonneg_right h_exp_norm_lt_hyp h_step_hyp_4904
      nlinarith
    linarith
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · change _ ∧ _ ∧ _
    rw [← hI, ← hL]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h : Γ i₁ - N.mvpoly_poly_ideal_eq_zero_lem_10 i₁ = -δ i₁ := by
        rw [h_norm_hyp_6, h_eq_hyp_5496 i₁, h_le_hyp_1782, map_zero, add_zero, hδ i₁]; ring
      rw [h]; exact neg_mem (h_mem_hyp_1576 i₁)
    · rw [h_le_hyp_9098, ← neg_sub]; exact neg_mem (h_step_hyp_14776 i₂ h12.symm)
    · by_cases norm_le_lem_352 : i = i₂
      · rw [norm_le_lem_352, h_le_hyp_9098, ← neg_sub]; exact matrix_eq_zero_lem_168 (neg_mem (h_step_hyp_14776 i₂ h12.symm))
      · have hq' : S i - q i * S i₂ = S i * (-ε) ^ m := by
          rw [hq i, mul_assoc, mul_comm u, h_mvpoly_poly_hyp_42]; ring
        have coreArithmeticDef_2274 : Γ i - N.mvpoly_poly_ideal_eq_zero_lem_10 i = -(N.mvpoly_poly_ideal_eq_zero_lem_10 i - T i) + q i * (N.mvpoly_poly_ideal_eq_zero_lem_10 i₂ - T i₂) - q i * N.mvpoly_poly_ideal_eq_zero_lem_10 i₂ +
            (S i * (-ε) ^ m) * w := by
          rw [hΓ i hi norm_le_lem_352, h_eq_hyp_1790 i]
          linear_combination (-1 : MvPolynomial (Fin r) F) * h_mem_hyp_2734 i + q i * h_mem_hyp_2734 i₂ + q i * core_arithmetic_eq_lem_1694 +
            w * hq'
        rw [coreArithmeticDef_2274]
        refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (matrix_eq_zero_lem_168 (neg_mem (h_step_hyp_14776 i hi)))
          (matrix_eq_zero_lem_168 (Ideal.mul_mem_left _ _ (h_step_hyp_14776 i₂ h12.symm)))) (Ideal.mem_sup_left
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))))
          (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h_log_lt_hyp_24)))
  · rw [h_norm_hyp_6]; linarith [hxn i₁]
  · rw [h_le_hyp_9098]; exact h_eq_hyp_5220
  · intro i hi
    by_cases hi1 : i = i₁
    · rw [hi1, h_norm_hyp_6]; linarith [hxn i₁]
    · exact h_ne_hyp_140 i hi1 hi

end Arithmetic2.AllDegreesForm

end

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs322
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev core_arithmetic_le_lem_3196 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def IsCoreArithmeticIffPred2 (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (core_arithmetic_le_lem_3196 j) 1

def IsCardLtPred8 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem card_eq_lem_374 (J : Finset (Fin (r * k))) (i : Fin r) :
    IsCoreArithmeticIffPred2 J i = (J.filter fun j => core_arithmetic_le_lem_3196 j = i).card := by
  simp [IsCoreArithmeticIffPred2, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem card_deg_prod_mem_lem (J : Finset (Fin (r * k))) : (IsCoreArithmeticIffPred2 J).degree = J.card := by
  simp [IsCoreArithmeticIffPred2, map_sum]

theorem prod_mem_lem_184 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (IsCoreArithmeticIffPred2 J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (core_arithmetic_le_lem_3196 j) := by
  rw [IsCoreArithmeticIffPred2, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem polynomial_rings_prop_lem_1084 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    IsCoreArithmeticIffPred2 (IsCardLtPred8 (k := k) μ) = μ := by
  ext i
  rw [card_eq_lem_374]
  have : ((IsCardLtPred8 (k := k) μ).filter fun j => core_arithmetic_le_lem_3196 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [IsCardLtPred8, mem_filter, mem_univ, true_and, mem_map]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨(finProdFinEquiv.symm j).2, by rw [← h2]; exact h1, ?_⟩
      rw [← h2]
      exact finProdFinEquiv.apply_symm_apply j
    · rintro ⟨t, ht, rfl⟩
      change ((finProdFinEquiv.symm (finProdFinEquiv (i, t))).2 : ℕ) <
          μ (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 ∧
        (finProdFinEquiv.symm (finProdFinEquiv (i, t))).1 = i
      rw [Equiv.symm_apply_apply]
      exact ⟨ht, rfl⟩
  rw [this, card_map]
  have h := Fin.card_filter_val_lt (n := k) (m := μ i)
  have := hμ i
  rw [h]
  omega

theorem deg_iff_lem {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ mvpolyPolyIdealDef_196 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [mvpolyPolyIdealDef_196, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem mvpoly_poly_mem_lem_154 {m : ℕ} (I : CardStruct74 m (r * k)) : IsCoreArithmeticIffPred2 I.1 ∈ mvpolyPolyIdealDef_196 r m := by
  rw [deg_iff_lem, card_deg_prod_mem_lem]
  exact I.2

def PolynomialRingsNs1344 {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

theorem PolynomialRingsNs1344.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : PolynomialRingsNs1344 a p) (hq : PolynomialRingsNs1344 b q) : PolynomialRingsNs1344 (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem mvpoly_poly_eq_zero_lem_286 {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : PolynomialRingsNs1344 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_754 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : PolynomialRingsNs1344 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_82 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : PolynomialRingsNs1344 1 p) (n : ℕ) : PolynomialRingsNs1344 n (p ^ n) := by
  induction n with
  | zero => exact mvpoly_poly_eq_zero_lem_286 _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def mvpolyPolyDef_1418 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

theorem deg_prop_of_mvpoly_poly_lem {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    PolynomialRingsNs1344 ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact mvpoly_poly_eq_zero_lem_286 _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (polynomial_rings_prop_of_mvpoly_poly_lem_82 (polynomial_rings_prop_of_mvpoly_poly_lem_754 (hΦ i)) _).mul ih

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_248 {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    mvpolyPolyDef_1418 Φ μ ν = 0 :=
  deg_prop_of_mvpoly_poly_lem hΦ ν μ h

theorem polynomial_rings_eq_lem_1858 {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem coeff_eq_of_mvpoly_poly_lem_328 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * mvpolyPolyDef_1418 Φ μ ν := by
  rw [polynomial_rings_eq_lem_1858, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, mvpolyPolyDef_1418]

theorem coeff_sum_mem_of_mvpoly_poly_lem_70 {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ mvpolyPolyIdealDef_196 r m, T.coeff ν * mvpolyPolyDef_1418 Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [coeff_eq_of_mvpoly_poly_lem_328]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [deg_iff_lem, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_248 hΦ (by omega), mul_zero]

section ConvexMeasureNs280
variable {F : Type} [Field F]

def polynomialRingsDef_338 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * absProdMatrixDef (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def MatrixLinearNs508 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (IsCoreArithmeticIffPred2 J) (c J)

theorem sum_prod_mem_lem_30 (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    mvpolyPolyMvpolyDef_258 s (monomial (IsCoreArithmeticIffPred2 J) a) =
      ∑ I ∈ J.powerset, monomial (IsCoreArithmeticIffPred2 I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (core_arithmetic_le_lem_3196 j)) := by
  rw [mvpolyPolyMvpolyDef_258, aeval_monomial, prod_mem_lem_184]
  have matrix_linear_le_lem_250 : ∀ j : Fin (r * k),
      (C (s (core_arithmetic_le_lem_3196 j)) + X (core_arithmetic_le_lem_3196 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (core_arithmetic_le_lem_3196 j) + C (s (core_arithmetic_le_lem_3196 j)) := fun _ => add_comm _ _
  simp only [matrix_linear_le_lem_250]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (core_arithmetic_le_lem_3196 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (IsCoreArithmeticIffPred2 I) 1 := by
    rw [IsCoreArithmeticIffPred2, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem sum_eq_lem_1174 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    mvpolyPolyMvpolyDef_258 s (MatrixLinearNs508 c) = ∑ I, monomial (IsCoreArithmeticIffPred2 I) (polynomialRingsDef_338 s c I) := by
  have h1 : mvpolyPolyMvpolyDef_258 s (MatrixLinearNs508 c) = ∑ J, mvpolyPolyMvpolyDef_258 s (monomial (IsCoreArithmeticIffPred2 J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [sum_prod_mem_lem_30, polynomialRingsDef_338, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have deriv_coeff_nat_deg_le_lem_6 : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [deriv_coeff_nat_deg_le_lem_6, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold absProdMatrixDef
  split_ifs
  · rfl
  · simp

theorem polynomial_rings_eq_lem_2568 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    value_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (MatrixLinearNs508 c) := by
  rw [value_2, MatrixLinearNs508, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prod_mem_lem_184, absProdMatrixDef, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_128 {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : value_2 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (mvpolyPolyMvpolyDef_258 s (MatrixLinearNs508 c))).coeff μ =
      ∑ I : CardStruct74 m (r * k), mvpolyPolyDef_1418 Φ μ (IsCoreArithmeticIffPred2 I.1) * polynomialRingsDef_338 s c I.1 := by
  rw [sum_eq_lem_1174, map_sum, coeff_sum]
  simp_rw [coeff_eq_of_mvpoly_poly_lem_328, mul_comm (polynomialRingsDef_338 s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : polynomialRingsDef_338 s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_248 hΦ (by rw [card_deg_prod_mem_lem]; omega), zero_mul]

end ConvexMeasureNs280

end Arithmetic2.AllDegreesForm.PolynomialRingsNs322

end
