import Proofs.NumberField.NumberFieldPlaceMvpoly146
import Proofs.NumberField.NumberFieldPlaceDerivationEqZero3

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField Module MvPolynomial AuxNs4255

theorem aux_lem_32927 : auxDef_13252 := by
  intro h_step_25907 F _ _ r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  obtain ⟨x, hx, hx12, hxh⟩ := h_step_25907 F r m s i₁ i₂ ℓ β A N h12 hℓ hβ hA
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h_step_14704 : low F r 0 = ⊤ := by simp [low]
    refine ⟨0, ⟨by simp [h_step_14704], by simp [h_step_14704], fun i _ => by simp [h_step_14704]⟩, ?_, ?_, fun i _ => ?_⟩ <;>
      simp only [Pi.zero_apply, mvpoly_eq_zero_lem_32] <;> positivity
  have hr : 1 ≤ r := by have := i₁.isLt; omega
  obtain ⟨a, hai⟩ : ∃ a : Fin r → F, ∀ j, a j = ((N.a j : 𝓞 F) : F) := ⟨_, fun j => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Fin r → MvPolynomial (Fin r) F,
      ∀ i, H i = map (algebraMap (𝓞 F) F) (N.h i) := ⟨_, fun i => rfl⟩
  obtain ⟨I, hI⟩ : ∃ I : Ideal (MvPolynomial (Fin r) F), I = Ideal.span (N.aux_sym_3864 '' {i₁}ᶜ) :=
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
  have h_step_31635 : ∀ i, N.aux_sym_3864 i = (X i - C (a i) * X i₁) +
      aeval (fun j => X j - C (a j) * X i₁) (H i) := by
    intro i; rw [aux_sym_2515 N i, hH i]; simp only [hai]
  have h_step_19618 : ∀ j, δ j ∈ I ⊔ L := by
    intro j; rw [hδ j, hI, hL, hai]; exact (hx j).2.2
  have aux_sym_969 : k i₂ = 0 := by
    rw [hk i₂, hai]; linear_combination (-1 : MvPolynomial (Fin r) F) * hx12
  have h_step_23905 : ∀ j, δ j = k j - C (a j) * w := by
    intro j; rw [hδ j, hk j, hw]; ring
  have h_step_6656 : H i₁ = 0 := by rw [hH i₁, N.first.2, map_zero]
  have aux_sym_2202 : (fun j => X j - C (a j) * X i₁) = x + δ := by
    funext j; rw [Pi.add_apply, hδ j]; ring
  have h_step_13020 : ∀ i, i ≠ i₁ → N.aux_sym_3864 i - T i ∈ I ^ 2 ⊔ L := by
    intro i hi
    have h1 : x i + aeval x (H i) ∈ L := by rw [hL, hH i]; exact hxh i hi
    have h2 : aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j ∈
        Ideal.span (Set.range δ) ^ 2 := by
      simp only [he]; exact mem_of_mvpoly_lem_65 (H i) x δ
    have h3 : Ideal.span (Set.range δ) ^ 2 ≤ I ^ 2 ⊔ L :=
      (Ideal.pow_right_mono (Ideal.span_le.mpr (Set.range_subset_iff.mpr h_step_19618)) 2).trans
        (le_of_ideal_lem_2 I L)
    have h4 : N.aux_sym_3864 i - T i = (x i + aeval x (H i)) +
        (aeval (x + δ) (H i) - aeval x (H i) - ∑ j, e i j * δ j) := by
      rw [h_step_31635 i, aux_sym_2202, hT i, hδ i]; ring
    rw [h4]
    exact Ideal.add_mem _ (Ideal.mem_sup_right h1) (h3 h2)
  have h_step_51427 : ∀ j, x j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => mvpoly_ideal_mem_lem_7 _ (hx j).2.1
  have h_step_43708 : ∀ i (μ : Fin r →₀ ℕ), μ.degree < 2 → (H i).coeff μ = 0 := by
    intro i μ hμ; rw [hH i, coeff_map, (N.aux_sym_5991 i).1 μ hμ]; simp
  have h_step_22721 : ∀ i (μ : Fin r →₀ ℕ), m ≤ μ.degree → (H i).coeff μ = 0 := by
    intro i μ hμ
    rw [hH i, coeff_map]
    by_contra aux_sym_8036
    have hmem : μ ∈ (N.h i).support := mem_support_iff.mpr (fun h0 => aux_sym_8036 (by rw [h0, map_zero]))
    have h5 := le_totalDegree hmem
    have aux_sym_10106 := (N.aux_sym_5991 i).2
    have h7 : μ.degree = μ.sum fun _ e => e := rfl
    omega
  have h_step_3871 : ∀ i μ, house ((H i).coeff μ) ≤ Real.exp β := by
    intro i μ; rw [hH i, coeff_map]; exact N.h_le i μ
  have heX : ∀ i j, e i j ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    intro i j; rw [he i j]; exact aux_sym_2631 x h_step_51427 _ (aux_sym_3422 _ (h_step_43708 i) j)
  have h_step_28925 : ε ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) := by
    rw [hε]; exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_right _ _ (heX i₂ j)
  have h_step_25659 : (-ε) ^ m ∈ L := by
    rw [hL]; exact Ideal.pow_mem_pow (neg_mem h_step_28925) m
  have aux_sym_2090 : a i₂ ≠ 0 := by
    rw [hai]; exact ne_zero_of_place_lem_4 _ (Real.exp A) (Real.exp_pos A) fun w => (N.place_exp_fld w).1
  have hS2 : S i₂ = C (a i₂) * (1 + ε) := by
    rw [hS i₂, hε, mul_add, mul_one, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_left_comm, ← C_mul]
    congr 2
    rw [mul_left_comm, mul_inv_cancel₀ aux_sym_2090, mul_one]
  have h_step_13458 : S i₂ * u = 1 - (-ε) ^ m := by
    rw [hS2, hu]
    have hC : C (a i₂) * C (a i₂)⁻¹ = (1 : MvPolynomial (Fin r) F) := by
      rw [← C_mul, mul_inv_cancel₀ aux_sym_2090, C_1]
    have hg := geom_sum_mul (-ε) m
    linear_combination ((1 + ε) * ∑ n ∈ Finset.range m, (-ε) ^ n) * hC - hg
  have h_step_35489 : ∀ i, T i = k i + ∑ j, e i j * k j - S i * w := by
    intro i
    have hsum : ∑ j, e i j * δ j = ∑ j, e i j * k j - (∑ j, e i j * C (a j)) * w := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [h_step_23905 j]; ring
    rw [hT i, hsum, hS i, h_step_23905 i]; ring
  have h_step_10244 : ∀ i, ∑ j, (e i j - q i * e i₂ j) * k j =
      ∑ j, e i j * k j - q i * ∑ j, e i₂ j * k j := by
    intro i; rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  obtain ⟨Γ, h_step_1785, h_step_32461, hΓ⟩ : ∃ Γ : Fin r → MvPolynomial (Fin r) F, Γ i₁ = x i₁ ∧ Γ i₂ = T i₂ ∧
      ∀ i, i ≠ i₁ → i ≠ i₂ → Γ i = k i + ∑ j, (e i j - q i * e i₂ j) * k j :=
    ⟨fun i => if i = i₁ then x i₁ else if i = i₂ then T i₂ else
      k i + ∑ j, (e i j - q i * e i₂ j) * k j, by simp, by simp [h12.symm],
      fun i h1 h2 => by simp [h1, h2]⟩
  have aux_sym_5952 : I ^ 2 ⊔ L ≤ I ^ 2 ⊔ Ideal.span {N.aux_sym_3864 i₂} ⊔ L :=
    sup_le (le_sup_left.trans le_sup_left) le_sup_right
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (m : ℝ) ^ (r + 1) * Real.exp β * t := ⟨_, rfl⟩
  obtain ⟨aux_sym_799, h_step_1203, h_step_1908, h_step_37628, h_step_22145, aux_sym_9466, h_step_13160⟩ := exp_le_lem_79 m r ℓ β A hm hr hℓ hβ hA
  rw [← ht] at aux_sym_799 h_step_1203 h_step_1908 h_step_37628
  rw [← hρ] at h_step_37628
  have aux_sym_9449 : 0 ≤ t := by rw [ht]; positivity
  have h_step_22640 : 0 ≤ ρ := by rw [hρ]; positivity
  have h_step_4308 : 0 ≤ Real.exp ℓ := (Real.exp_pos ℓ).le
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  have h_step_41257 : Real.exp A * Real.exp (-A) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h_step_31185 : Real.exp A * t = 2 * Real.exp ℓ := by
    rw [ht, mul_left_comm, ← Real.exp_add, add_sub_cancel]
  have hxn : ∀ j, numberFieldMvpolyExpDef_6 ℓ (x j) ≤ t := fun j => by rw [ht]; exact (hx j).1
  have h_step_46259 : ∀ j, house (a j) ≤ 3 * Real.exp A := by
    intro j
    by_cases hj : j = i₂
    · rw [hj, hai]; exact le_of_place_lem_37 _ _ fun w => (N.place_exp_fld w).2
    · rw [hai]; exact (N.aux_sym_3161 j hj).trans (by linarith [Real.exp_pos A])
  have h_step_29326 : ∀ j, j ≠ i₂ → house (a j) ≤ Real.exp β := fun j hj => by
    rw [hai]; exact N.aux_sym_3161 j hj
  have hinv : house (a i₂)⁻¹ ≤ Real.exp (-A) := by
    rw [hai, Real.exp_neg]
    exact le_of_place_lem_36 _ _ (Real.exp_pos A) fun w => (N.place_exp_fld w).1
  have aux_sym_9403 : ∀ i j, numberFieldMvpolyExpDef_6 ℓ (e i j) ≤ ρ := by
    intro i j; rw [he i j, hρ]
    exact mvpoly_exp_le_of_coeff_lem ℓ β t m x (H i) j aux_sym_9449 aux_sym_799 hxn (h_step_43708 i) (h_step_22721 i) (h_step_3871 i)
  have h_step_12766 : ∀ j, numberFieldMvpolyExpDef_6 ℓ (δ j) ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by
    intro j; rw [hδ j]
    have h1 := le_of_mvpoly_lem_59 ℓ (X j - C (a j) * X i₁) (x j)
    have h2 := le_of_mvpoly_lem_59 ℓ (X j) (C (a j) * X i₁)
    have h3 := le_of_mvpoly_lem_13 ℓ (C (a j)) (X i₁)
    rw [mvpoly_exp_eq_lem] at h2; rw [mvpoly_eq_lem_113, mvpoly_exp_eq_lem] at h3
    have h4 := mul_le_mul_of_nonneg_right (h_step_46259 j) h_step_4308
    linarith [hxn j]
  have aux_sym_11025 : ∀ j, numberFieldMvpolyExpDef_6 ℓ (k j) ≤ Real.exp ℓ + t + house (a j) * t := by
    intro j; rw [hk j]
    have h1 := le_of_mvpoly_lem_59 ℓ (X j - x j) (C (a j) * x i₁)
    have h2 := le_of_mvpoly_lem_59 ℓ (X j) (x j)
    have h3 := le_of_mvpoly_lem_13 ℓ (C (a j)) (x i₁)
    rw [mvpoly_exp_eq_lem] at h2; rw [mvpoly_eq_lem_113] at h3
    have h4 := mul_le_mul_of_nonneg_left (hxn i₁) (house_nonneg (a j))
    linarith [hxn j]
  have h_step_35448 : ∀ j, numberFieldMvpolyExpDef_6 ℓ (k j) ≤ 8 * Real.exp ℓ := by
    intro j
    have h1 := mul_le_mul_of_nonneg_right (h_step_46259 j) aux_sym_9449
    have h2 : 3 * Real.exp A * t = 6 * Real.exp ℓ := by rw [mul_assoc, h_step_31185]; ring
    linarith [aux_sym_11025 j]
  have h_step_15580 : numberFieldMvpolyExpDef_6 ℓ ε ≤ 3 * r * ρ := by
    rw [hε]
    have h : ∀ j, numberFieldMvpolyExpDef_6 ℓ (e i₂ j * C (a j * (a i₂)⁻¹)) ≤ ρ * 3 := by
      intro j
      refine (le_of_mvpoly_lem_13 ℓ _ _).trans ?_
      rw [mvpoly_eq_lem_113]
      have h1 : house (a j * (a i₂)⁻¹) ≤ 3 := by
        refine (house_mul_le _ _).trans ?_
        calc house (a j) * house (a i₂)⁻¹ ≤ (3 * Real.exp A) * Real.exp (-A) :=
              mul_le_mul (h_step_46259 j) hinv (house_nonneg _) (by positivity)
          _ = 3 := by rw [mul_assoc, h_step_41257, mul_one]
      exact mul_le_mul (aux_sym_9403 i₂ j) h1 (house_nonneg _) h_step_22640
    calc _ ≤ ∑ j : Fin r, ρ * 3 := (sum_le_of_mvpoly_finset_lem_20 ℓ _ _).trans (Finset.sum_le_sum fun j _ => h j)
      _ = 3 * r * ρ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have h_step_51652 : numberFieldMvpolyExpDef_6 ℓ u ≤ 2 * Real.exp (-A) := by
    rw [hu]
    have h_step_18726 : 0 ≤ numberFieldMvpolyExpDef_6 ℓ ε := le_of_mvpoly_lem_58 ℓ ε
    have aux_sym_10234 : numberFieldMvpolyExpDef_6 ℓ ε ≤ 1 / 2 := by linarith
    have hg : ∑ n ∈ Finset.range m, numberFieldMvpolyExpDef_6 ℓ ε ^ n ≤ 2 := by
      have h := geom_sum_mul (numberFieldMvpolyExpDef_6 ℓ ε) m
      have hs : 0 ≤ ∑ n ∈ Finset.range m, numberFieldMvpolyExpDef_6 ℓ ε ^ n :=
        Finset.sum_nonneg fun n _ => pow_nonneg h_step_18726 n
      have hp : 0 ≤ numberFieldMvpolyExpDef_6 ℓ ε ^ m := pow_nonneg h_step_18726 m
      nlinarith
    calc numberFieldMvpolyExpDef_6 ℓ (C (a i₂)⁻¹ * ∑ n ∈ Finset.range m, (-ε) ^ n)
        ≤ numberFieldMvpolyExpDef_6 ℓ (C (a i₂)⁻¹) * numberFieldMvpolyExpDef_6 ℓ (∑ n ∈ Finset.range m, (-ε) ^ n) :=
          le_of_mvpoly_lem_13 ℓ _ _
      _ ≤ Real.exp (-A) * 2 := by
          rw [mvpoly_eq_lem_113]
          refine mul_le_mul hinv ?_ (le_of_mvpoly_lem_58 ℓ _) (by positivity)
          refine (sum_le_of_mvpoly_finset_lem_20 ℓ _ _).trans (le_trans (Finset.sum_le_sum fun n _ => ?_) hg)
          rw [← eq_of_mvpoly_lem_236 ℓ ε]
          exact le_of_mvpoly_lem_176 ℓ _ n
      _ = 2 * Real.exp (-A) := by ring
  have hSn : ∀ i, i ≠ i₂ → numberFieldMvpolyExpDef_6 ℓ (S i) ≤ Real.exp β + r * ρ * (3 * Real.exp A) := by
    intro i hi; rw [hS i]
    have h1 := le_of_mvpoly_lem_89 ℓ (C (a i)) (∑ j, e i j * C (a j))
    rw [mvpoly_eq_lem_113] at h1
    have h2 : numberFieldMvpolyExpDef_6 ℓ (∑ j, e i j * C (a j)) ≤ ∑ j : Fin r, ρ * (3 * Real.exp A) :=
      (sum_le_of_mvpoly_finset_lem_20 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (le_of_mvpoly_lem_13 ℓ _ _).trans
        (by rw [mvpoly_eq_lem_113]; exact mul_le_mul (aux_sym_9403 i j) (h_step_46259 j) (house_nonneg _) h_step_22640))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have := h_step_29326 i hi
    linarith
  have aux_sym_5980 : ∀ i, i ≠ i₂ → numberFieldMvpolyExpDef_6 ℓ (q i) ≤ 1 := by
    intro i hi; rw [hq i]
    have h1 := le_of_mvpoly_lem_13 ℓ (S i) u
    have h2 := mul_le_mul (hSn i hi) h_step_51652 (le_of_mvpoly_lem_58 ℓ _) (by positivity)
    have h3 : (Real.exp β + r * ρ * (3 * Real.exp A)) * (2 * Real.exp (-A)) =
        2 * (Real.exp β * Real.exp (-A)) + 6 * (r * ρ) * (Real.exp A * Real.exp (-A)) := by ring
    rw [h3, h_step_41257] at h2
    linarith
  have h_step_30236 : numberFieldMvpolyExpDef_6 ℓ (T i₂) ≤ 8 * Real.exp (ℓ + A) := by
    rw [hT i₂]
    have h1 := le_of_mvpoly_lem_89 ℓ (δ i₂) (∑ j, e i₂ j * δ j)
    have h2 : numberFieldMvpolyExpDef_6 ℓ (∑ j, e i₂ j * δ j) ≤
        ∑ j : Fin r, ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) :=
      (sum_le_of_mvpoly_finset_lem_20 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (le_of_mvpoly_lem_13 ℓ _ _).trans
        (mul_le_mul (aux_sym_9403 i₂ j) (h_step_12766 j) (le_of_mvpoly_lem_58 ℓ _) h_step_22640))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hD : Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t ≤ 4 * (Real.exp A * Real.exp ℓ) := by
      nlinarith [mul_le_mul_of_nonneg_right aux_sym_9466 h_step_4308]
    have hD0 : 0 ≤ Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t := by positivity
    have h3 : (r : ℝ) * (ρ * (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t)) ≤
        (Real.exp ℓ + 3 * Real.exp A * Real.exp ℓ + t) := by
      have := mul_le_mul_of_nonneg_right h_step_37628 hD0
      nlinarith
    rw [Real.exp_add]
    linarith [h_step_12766 i₂]
  have h_step_17352 : ∀ i, i ≠ i₁ → i ≠ i₂ → numberFieldMvpolyExpDef_6 ℓ (Γ i) ≤ 8 * Real.exp ℓ := by
    intro i hi1 aux_sym_3241
    rw [hΓ i hi1 aux_sym_3241]
    have h1 := le_of_mvpoly_lem_89 ℓ (k i) (∑ j, (e i j - q i * e i₂ j) * k j)
    have hc : ∀ j, numberFieldMvpolyExpDef_6 ℓ (e i j - q i * e i₂ j) ≤ 2 * ρ := by
      intro j
      have h4 := le_of_mvpoly_lem_59 ℓ (e i j) (q i * e i₂ j)
      have h5 := le_of_mvpoly_lem_13 ℓ (q i) (e i₂ j)
      have aux_sym_10106 := mul_le_mul (aux_sym_5980 i aux_sym_3241) (aux_sym_9403 i₂ j) (le_of_mvpoly_lem_58 ℓ _) zero_le_one
      linarith [aux_sym_9403 i j]
    have h2 : numberFieldMvpolyExpDef_6 ℓ (∑ j, (e i j - q i * e i₂ j) * k j) ≤
        ∑ j : Fin r, 2 * ρ * (8 * Real.exp ℓ) :=
      (sum_le_of_mvpoly_finset_lem_20 ℓ _ _).trans (Finset.sum_le_sum fun j _ => (le_of_mvpoly_lem_13 ℓ _ _).trans
        (mul_le_mul (hc j) (h_step_35448 j) (le_of_mvpoly_lem_58 ℓ _) (by positivity)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := aux_sym_11025 i
    have h4 := mul_le_mul_of_nonneg_right (h_step_29326 i aux_sym_3241) aux_sym_9449
    have h5 : (r : ℝ) * (2 * ρ * (8 * Real.exp ℓ)) ≤ Real.exp ℓ := by
      have := mul_le_mul_of_nonneg_right h_step_37628 h_step_4308
      nlinarith
    linarith
  refine ⟨Γ, ?_, ?_, ?_, ?_⟩
  · change _ ∧ _ ∧ _
    rw [← hI, ← hL]
    refine ⟨?_, ?_, fun i hi => ?_⟩
    · have h : Γ i₁ - N.aux_sym_3864 i₁ = -δ i₁ := by
        rw [h_step_1785, h_step_31635 i₁, h_step_6656, map_zero, add_zero, hδ i₁]; ring
      rw [h]; exact neg_mem (h_step_19618 i₁)
    · rw [h_step_32461, ← neg_sub]; exact neg_mem (h_step_13020 i₂ h12.symm)
    · by_cases aux_sym_3241 : i = i₂
      · rw [aux_sym_3241, h_step_32461, ← neg_sub]; exact aux_sym_5952 (neg_mem (h_step_13020 i₂ h12.symm))
      · have hq' : S i - q i * S i₂ = S i * (-ε) ^ m := by
          rw [hq i, mul_assoc, mul_comm u, h_step_13458]; ring
        have aux_sym_8526 : Γ i - N.aux_sym_3864 i = -(N.aux_sym_3864 i - T i) + q i * (N.aux_sym_3864 i₂ - T i₂) - q i * N.aux_sym_3864 i₂ +
            (S i * (-ε) ^ m) * w := by
          rw [hΓ i hi aux_sym_3241, h_step_10244 i]
          linear_combination (-1 : MvPolynomial (Fin r) F) * h_step_35489 i + q i * h_step_35489 i₂ + q i * aux_sym_969 +
            w * hq'
        rw [aux_sym_8526]
        refine Ideal.add_mem _ (Ideal.sub_mem _ (Ideal.add_mem _ (aux_sym_5952 (neg_mem (h_step_13020 i hi)))
          (aux_sym_5952 (Ideal.mul_mem_left _ _ (h_step_13020 i₂ h12.symm)))) (Ideal.mem_sup_left
            (Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)))))
          (Ideal.mem_sup_right (Ideal.mul_mem_right _ _ (Ideal.mul_mem_left _ _ h_step_25659)))
  · rw [h_step_1785]; linarith [hxn i₁]
  · rw [h_step_32461]; exact h_step_30236
  · intro i hi
    by_cases hi1 : i = i₁
    · rw [hi1, h_step_1785]; linarith [hxn i₁]
    · exact h_step_17352 i hi1 hi

end aux_sym_5167.aux_sym_10058

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs1055
open NumberField Module MvPolynomial Finset

variable {r k : ℕ}

abbrev aux_decl_698 (j : Fin (r * k)) : Fin r := (finProdFinEquiv.symm j).1

def auxDef_153 (J : Finset (Fin (r * k))) : Fin r →₀ ℕ := ∑ j ∈ J, Finsupp.single (aux_decl_698 j) 1

def finsetDef_252 (μ : Fin r →₀ ℕ) : Finset (Fin (r * k)) :=
  univ.filter fun j => ((finProdFinEquiv.symm j).2 : ℕ) < μ (finProdFinEquiv.symm j).1

theorem card_eq_of_finset_lem_10 (J : Finset (Fin (r * k))) (i : Fin r) :
    auxDef_153 J i = (J.filter fun j => aux_decl_698 j = i).card := by
  simp [auxDef_153, Finsupp.finsetSum_apply, Finsupp.single_apply, Finset.sum_boole]

theorem card_eq_of_finset_lem_12 (J : Finset (Fin (r * k))) : (auxDef_153 J).degree = J.card := by
  simp [auxDef_153, map_sum]

theorem prod_eq_of_finset_lem_16 {M : Type} [CommMonoid M] (J : Finset (Fin (r * k))) (f : Fin r → M) :
    (auxDef_153 J).prod (fun i n => f i ^ n) = ∏ j ∈ J, f (aux_decl_698 j) := by
  rw [auxDef_153, ← Finsupp.prod_finsetSum_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp [Finsupp.prod_single_index]

theorem aux_eq_lem_8718 {μ : Fin r →₀ ℕ} (hμ : ∀ i, μ i ≤ k) :
    auxDef_153 (finsetDef_252 (k := k) μ) = μ := by
  ext i
  rw [card_eq_of_finset_lem_10]
  have : ((finsetDef_252 (k := k) μ).filter fun j => aux_decl_698 j = i) =
      (univ.filter fun t : Fin k => (t : ℕ) < μ i).map
        ⟨fun t => finProdFinEquiv (i, t), fun a b h => by simpa using h⟩ := by
    ext j
    simp only [finsetDef_252, mem_filter, mem_univ, true_and, mem_map]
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

theorem aux_iff_lem_274 {m : ℕ} {μ : Fin r →₀ ℕ} :
    μ ∈ aux_decl_961 r m ↔ 1 ≤ μ.degree ∧ μ.degree < m := by
  simp only [aux_decl_961, mem_biUnion, mem_Ico, mem_finsuppAntidiag, subset_univ, and_true,
    Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨n, hn, rfl⟩
    exact hn
  · intro h
    exact ⟨_, h, rfl⟩

theorem aux_mem_lem_1335 {m : ℕ} (I : finsetCardDef_41 m (r * k)) : auxDef_153 I.1 ∈ aux_decl_961 r m := by
  rw [aux_iff_lem_274, card_eq_of_finset_lem_12]
  exact I.2

def AuxNs3930 {R : Type} [CommRing R] (d : ℕ) (p : MvPolynomial (Fin r) R) : Prop :=
  ∀ μ : Fin r →₀ ℕ, μ.degree < d → p.coeff μ = 0

theorem AuxNs3930.mul {R : Type} [CommRing R] {a b : ℕ} {p q : MvPolynomial (Fin r) R}
    (hp : AuxNs3930 a p) (hq : AuxNs3930 b q) : AuxNs3930 (a + b) (p * q) := by
  classical
  intro μ hμ
  rw [coeff_mul]
  refine sum_eq_zero fun x hx => ?_
  rw [HasAntidiagonal.mem_antidiagonal] at hx
  have h : x.1.degree + x.2.degree = μ.degree := by rw [← map_add, hx]
  by_cases h1 : x.1.degree < a
  · rw [hp _ h1, zero_mul]
  · rw [hq _ (by omega), mul_zero]

theorem of_mvpoly_lem_425 {R : Type} [CommRing R] (p : MvPolynomial (Fin r) R) : AuxNs3930 0 p :=
  fun _ h => absurd h (Nat.not_lt_zero _)

theorem of_mvpoly_lem_296 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : constantCoeff p = 0) : AuxNs3930 1 p := by
  intro μ hμ
  have : μ = 0 := (Finsupp.degree_eq_zero_iff μ).1 (by omega)
  subst this
  rwa [← constantCoeff_eq]

theorem of_mvpoly_lem_32 {R : Type} [CommRing R] {p : MvPolynomial (Fin r) R}
    (hp : AuxNs3930 1 p) (n : ℕ) : AuxNs3930 n (p ^ n) := by
  induction n with
  | zero => exact of_mvpoly_lem_425 _
  | succ n ih => rw [pow_succ]; exact ih.mul hp

def mvpolyCoeffAevalDef_6 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) : R :=
  (aeval Φ (monomial ν (1 : R))).coeff μ

theorem aeval_of_mvpoly_lem_35 {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) (ν : Fin r →₀ ℕ) :
    AuxNs3930 ν.degree (aeval Φ (monomial ν (1 : R))) := by
  rw [aeval_monomial, map_one, one_mul, Finsupp.prod, Finsupp.degree_apply]
  generalize ν.support = S
  induction S using Finset.induction_on with
  | empty =>
    rw [prod_empty, sum_empty]
    exact of_mvpoly_lem_425 _
  | insert i S hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (of_mvpoly_lem_32 (of_mvpoly_lem_296 (hΦ i)) _).mul ih

theorem eq_zero_of_mvpoly_lem_44 {R : Type} [CommRing R] {Φ : Fin r → MvPolynomial (Fin r) R}
    (hΦ : ∀ i, constantCoeff (Φ i) = 0) {μ ν : Fin r →₀ ℕ} (h : μ.degree < ν.degree) :
    mvpolyCoeffAevalDef_6 Φ μ ν = 0 :=
  aeval_of_mvpoly_lem_35 hΦ ν μ h

theorem aux_eq_lem_4381 {R : Type} [CommRing R] (ν : Fin r →₀ ℕ) (a : R) :
    monomial ν a = C a * monomial ν 1 := by
  rw [C_mul_monomial, mul_one]

theorem coeff_aeval_eq_of_mvpoly_lem_23 {R : Type} [CommRing R] (Φ : Fin r → MvPolynomial (Fin r) R)
    (μ ν : Fin r →₀ ℕ) (a : R) :
    (aeval Φ (monomial ν a)).coeff μ = a * mvpolyCoeffAevalDef_6 Φ μ ν := by
  rw [aux_eq_lem_4381, map_mul, aeval_C, algebraMap_eq, coeff_C_mul, mvpolyCoeffAevalDef_6]

theorem coeff_aeval_eq_of_mvpoly_lem_25 {R : Type} [CommRing R] {m : ℕ}
    {Φ : Fin r → MvPolynomial (Fin r) R} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    {T : MvPolynomial (Fin r) R} (hT : constantCoeff T = 0) {μ : Fin r →₀ ℕ}
    (hμ : μ.degree < m) :
    (aeval Φ T).coeff μ = ∑ ν ∈ aux_decl_961 r m, T.coeff ν * mvpolyCoeffAevalDef_6 Φ μ ν := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff T]
  rw [map_sum, coeff_sum]
  simp_rw [coeff_aeval_eq_of_mvpoly_lem_23]
  refine (sum_subset subset_union_left fun ν _ hν => ?_).trans
    (sum_subset subset_union_right fun ν _ hν => ?_).symm
  · rw [notMem_support_iff.1 hν, zero_mul]
  · rw [aux_iff_lem_274, not_and_or, not_le, not_lt] at hν
    rcases hν with h | h
    · have : ν = 0 := (Finsupp.degree_eq_zero_iff ν).1 (by omega)
      rw [this, ← constantCoeff_eq, hT, zero_mul]
    · rw [eq_zero_of_mvpoly_lem_44 hΦ (by omega), mul_zero]

section AuxNs1114
variable {F : Type} [Field F]

def auxDef_3598 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) (I : Finset (Fin (r * k))) :
    𝓞 F :=
  ∑ J, (c J : 𝓞 F) * auxDef_10582 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) I J

def AuxNs1351 (c : Finset (Fin (r * k)) → ℤ) : MvPolynomial (Fin r) ℤ :=
  ∑ J, monomial (auxDef_153 J) (c J)

theorem sum_prod_mem_of_finset_lem_8 (s : Fin r → 𝓞 F) (J : Finset (Fin (r * k))) (a : ℤ) :
    aux_sym_6628 s (monomial (auxDef_153 J) a) =
      ∑ I ∈ J.powerset, monomial (auxDef_153 I) ((a : 𝓞 F) * ∏ j ∈ J \ I, s (aux_decl_698 j)) := by
  rw [aux_sym_6628, aeval_monomial, prod_eq_of_finset_lem_16]
  have aux_sym_1264 : ∀ j : Fin (r * k),
      (C (s (aux_decl_698 j)) + X (aux_decl_698 j) : MvPolynomial (Fin r) (𝓞 F)) =
        X (aux_decl_698 j) + C (s (aux_decl_698 j)) := fun _ => add_comm _ _
  simp only [aux_sym_1264]
  rw [prod_add, mul_sum]
  refine sum_congr rfl fun I _ => ?_
  have hX :
      ∏ j ∈ I, (X (aux_decl_698 j) : MvPolynomial (Fin r) (𝓞 F)) = monomial (auxDef_153 I) 1 := by
    rw [auxDef_153, monomial_sum_one]
    rfl
  rw [hX, ← map_prod C, eq_intCast,
    ← map_intCast (C : 𝓞 F →+* MvPolynomial (Fin r) (𝓞 F)) a, mul_comm (monomial _ _),
    ← mul_assoc, ← map_mul, C_mul_monomial, mul_one]

theorem sum_eq_of_finset_lem_71 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    aux_sym_6628 s (AuxNs1351 c) = ∑ I, monomial (auxDef_153 I) (auxDef_3598 s c I) := by
  have h1 : aux_sym_6628 s (AuxNs1351 c) = ∑ J, aux_sym_6628 s (monomial (auxDef_153 J) (c J)) :=
    map_sum (aeval _) _ _
  rw [h1]
  simp_rw [sum_prod_mem_of_finset_lem_8, auxDef_3598, map_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun J _ => ?_
  have aux_sym_5406 : J.powerset = univ.filter (· ⊆ J) := by
    ext
    simp
  rw [aux_sym_5406, sum_filter]
  refine sum_congr rfl fun I _ => ?_
  unfold auxDef_10582
  split_ifs
  · rfl
  · simp

theorem aeval_eq_of_finset_lem_4 (s : Fin r → 𝓞 F) (c : Finset (Fin (r * k)) → ℤ) :
    aux_sym_42 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = aeval s (AuxNs1351 c) := by
  rw [aux_sym_42, AuxNs1351, map_sum]
  refine sum_congr rfl fun J _ => ?_
  rw [aeval_monomial, prod_eq_of_finset_lem_16, auxDef_10582, ite_eq_left (empty_subset J), sdiff_empty, eq_intCast]

theorem coeff_aeval_of_mvpoly_lem {m : ℕ} (s : Fin r → 𝓞 F)
    {Φ : Fin r → MvPolynomial (Fin r) (𝓞 F)} (hΦ : ∀ i, constantCoeff (Φ i) = 0)
    (c : Finset (Fin (r * k)) → ℤ)
    (hc : aux_sym_42 (fun j : Fin (r * k) => s (finProdFinEquiv.symm j).1) c = 0)
    {μ : Fin r →₀ ℕ} (hμ : μ.degree < m) :
    (aeval Φ (aux_sym_6628 s (AuxNs1351 c))).coeff μ =
      ∑ I : finsetCardDef_41 m (r * k), mvpolyCoeffAevalDef_6 Φ μ (auxDef_153 I.1) * auxDef_3598 s c I.1 := by
  rw [sum_eq_of_finset_lem_71, map_sum, coeff_sum]
  simp_rw [coeff_aeval_eq_of_mvpoly_lem_23, mul_comm (auxDef_3598 s c _)]
  rw [← Fintype.sum_subtype_add_sum_subtype
    (fun I : Finset (Fin (r * k)) => 1 ≤ I.card ∧ I.card < m), add_eq_left]
  refine sum_eq_zero fun I _ => ?_
  rcases not_and_or.1 I.2 with h | h
  · have hI : I.1 = ∅ := card_eq_zero.1 (by omega)
    rw [hI]
    have : auxDef_3598 s c ∅ = 0 := hc
    rw [this, mul_zero]
  · rw [eq_zero_of_mvpoly_lem_44 hΦ (by rw [card_eq_of_finset_lem_12]; omega), zero_mul]

end AuxNs1114

end aux_sym_5167.aux_sym_10058.AuxNs1055

end
