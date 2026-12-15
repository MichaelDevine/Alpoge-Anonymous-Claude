module
public import Proofs.CoreArithmetic.ExplicitInequalitiesCoreArithmeticNs3072

@[expose] public section

namespace Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities

open AbcStatement Corollaries

open scoped Nat

namespace CoreArithmeticNs338

private lemma core_arithmetic_le_lem_6834 {e n : ℕ} {K S Z r C T F : ℝ} (IsConvexMeasureExistsPred82 : 1 ≤ Z) (hS : 0 ≤ S)
    (hr₀ : 0 ≤ r) (hr : r ≤ S * Z ^ e) (hC : 1 ≤ C) (hT : 0 ≤ T) (hF₀ : 0 ≤ F)
    (hF : C * F ≤ Z ^ (e + 2) + r)
    (hK : Z ^ (e + 2) ≤ K * (Z * r * C * T ^ n) ^ (1 + 1 / ((e + 2 : ℕ) : ℝ))) :
    F ≤ (1 + S) * (K ^ (e + 2) * (S * C) ^ (e + 3)) ^ (e + 2) *
      (T ^ ((e + 3) * (e + 2))) ^ n := by
  have h_le_hyp_14048 : 0 < Z := one_pos.trans_le IsConvexMeasureExistsPred82
  have h_step_hyp_40824 : 0 ≤ Z * r * C * T ^ n := by positivity
  have hK₀ : 0 ≤ K := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h.le
      (Real.rpow_nonneg h_step_hyp_40824 (1 + 1 / ((e + 2 : ℕ) : ℝ)))
    linarith [pow_pos h_le_hyp_14048 (e + 2)]
  have deriv_coeff_nat_deg_le_lem_6 : ((Z * r * C * T ^ n) ^ (1 + 1 / ((e + 2 : ℕ) : ℝ))) ^ (e + 2) =
      (Z * r * C * T ^ n) ^ (e + 3) := by
    rw [← Real.rpow_mul_natCast h_step_hyp_40824, ← Real.rpow_natCast _ (e + 3)]
    congr 1
    push_cast
    field_simp
    ring
  have h₁ := pow_le_pow_left₀ (by positivity) hK (e + 2)
  rw [mul_pow, deriv_coeff_nat_deg_le_lem_6] at h₁
  have h₂ : Z * Z ^ ((e + 1) * (e + 3)) ≤
      K ^ (e + 2) * (S * C) ^ (e + 3) * (T ^ (e + 3)) ^ n * Z ^ ((e + 1) * (e + 3)) :=
    calc Z * Z ^ ((e + 1) * (e + 3)) = (Z ^ (e + 2)) ^ (e + 2) := by ring
      _ ≤ K ^ (e + 2) * (Z * r * C * T ^ n) ^ (e + 3) := h₁
      _ ≤ K ^ (e + 2) * (Z * (S * Z ^ e) * C * T ^ n) ^ (e + 3) := by gcongr
      _ = _ := by ring
  have h₃ := le_of_mul_le_mul_right h₂ (by positivity)
  have h_step_hyp_56416 : Z ^ e ≤ Z ^ (e + 2) := pow_le_pow_right₀ IsConvexMeasureExistsPred82 (by omega)
  calc F ≤ C * F := le_mul_of_one_le_left hF₀ hC
    _ ≤ (1 + S) * Z ^ (e + 2) := by nlinarith
    _ ≤ (1 + S) * (K ^ (e + 2) * (S * C) ^ (e + 3) * (T ^ (e + 3)) ^ n) ^ (e + 2) := by
        gcongr
    _ = _ := by ring

private lemma card_prod_mem_lem_6 (D : Finset ℕ) (k x : ℕ) (σ : ℤ) :
    ∏ d ∈ D, ((k : ℤ) * x + σ + ((k : ℤ) * d - σ)) =
      (k : ℤ) ^ D.card * ((∏ d ∈ D, (x + d) : ℕ) : ℤ) := by
  push_cast
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun d _ => by ring

private lemma sum_eq_zero_of_card_lem_2 {D : Finset ℕ} {k : ℕ} (hk : D.card = k) :
    ∑ d ∈ D, ((k : ℤ) * d - ∑ d ∈ D, (d : ℤ)) = 0 := by
  subst hk
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, sub_self]

private lemma exp_abs_le_of_card_lem {D : Finset ℕ} {m k : ℕ} (hD : D ⊆ Finset.range (m + 1))
    (hk : D.card = k) {d : ℕ} (hd : d ∈ D) :
    |(k : ℤ) * d - ∑ d ∈ D, (d : ℤ)| ≤ (k : ℤ) * m := by
  subst hk
  have hle : ∀ a ∈ D, a ≤ m := fun a ha => Nat.lt_succ_iff.mp (Finset.mem_range.mp (hD ha))
  have hσ : ∑ a ∈ D, a ≤ D.card * m := by
    simpa using Finset.sum_le_card_nsmul D _ m hle
  have hσ' : ∑ a ∈ D, (a : ℤ) ≤ (D.card : ℤ) * m := by
    have := (Nat.cast_le (α := ℤ)).mpr hσ
    push_cast at this
    exact this
  have h_step_hyp_41162 : 0 ≤ ∑ a ∈ D, (a : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
  have hd' : (d : ℤ) ≤ m := by exact_mod_cast hle d hd
  have abs_exists_lem_270 : (D.card : ℤ) * d ≤ (D.card : ℤ) * m := by gcongr
  rw [abs_sub_le_iff]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℤ) D.card, Nat.cast_nonneg (α := ℤ) d]

private lemma abs_le_of_card_prod_lem (h_step_hyp_51396 : IsCardAbsSumLePred) {m e : ℕ} {D : Finset ℕ}
    (hD : D ⊆ Finset.range (m + 1)) (hcard : D.card = e + 2) {x n : ℕ} (hx : 1 ≤ x)
    (mvpoly_poly_tot_deg_le_lem_206 : ∏ d ∈ D, (x + d) = n !) :
    ∃ y : ℤ, 2 ≤ y ∧ |((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) - y ^ (e + 2)| ≤
      (coreArithmeticDef_1924 m (e + 2) : ℤ) * y ^ e := by
  obtain ⟨y, hy⟩ : ∃ y : ℤ, y = ((e + 2 : ℕ) : ℤ) * x + ∑ d ∈ D, (d : ℤ) := ⟨_, rfl⟩
  have h_step_hyp_41162 : 0 ≤ ∑ d ∈ D, (d : ℤ) := Finset.sum_nonneg fun _ _ => by positivity
  have hy₂ : 2 ≤ y := by
    have hx' : (1 : ℤ) ≤ x := by exact_mod_cast hx
    rw [hy]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℤ) e]
  refine ⟨y, hy₂, ?_⟩
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_step_hyp_51396 D (fun d => ((e + 2 : ℕ) : ℤ) * d - ∑ d ∈ D, (d : ℤ)) y
  beta_reduce at polynomial_rings_le_of_mvpoly_poly_lem_152
  have h_step_hyp_43992 : ∏ d ∈ D, (y + (((e + 2 : ℕ) : ℤ) * d - ∑ d ∈ D, (d : ℤ))) =
      ((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) := by
    rw [hy, card_prod_mem_lem_6, hcard, mvpoly_poly_tot_deg_le_lem_206]
  have hle : ∏ d ∈ D, (1 + |((e + 2 : ℕ) : ℤ) * d - ∑ d ∈ D, (d : ℤ)|) ≤
      (coreArithmeticDef_1924 m (e + 2) : ℤ) := by
    calc _ ≤ ∏ _d ∈ D, (1 + ((e + 2 : ℕ) : ℤ) * m) :=
          Finset.prod_le_prod₀ (fun _ _ => by positivity)
            fun d hd => by linarith [exp_abs_le_of_card_lem hD hcard hd]
      _ = _ := by rw [Finset.prod_const, hcard]; simp [coreArithmeticDef_1924]
  rw [h_step_hyp_43992, sum_eq_zero_of_card_lem_2 hcard, zero_mul, sub_zero, hcard, abs_of_pos (a := y) (by omega)] at polynomial_rings_le_of_mvpoly_poly_lem_152
  have h : y ^ 2 * |((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) - y ^ (e + 2)| ≤
      y ^ 2 * ((coreArithmeticDef_1924 m (e + 2) : ℤ) * y ^ e) :=
    calc _ ≤ _ := polynomial_rings_le_of_mvpoly_poly_lem_152
      _ ≤ (coreArithmeticDef_1924 m (e + 2) : ℤ) * y ^ (e + 2) := by gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left h (by positivity)

end CoreArithmeticNs338

open CoreArithmeticNs338 in
theorem core_arithmetic_exists_lem_978 : CoreArithmeticNs338 := by
  intro h_step_hyp_31054 h_step_hyp_51396 hgt K hK m k hk D hD hcard x n hx mvpoly_poly_tot_deg_le_lem_206
  obtain ⟨e, rfl⟩ : ∃ e, k = e + 2 := ⟨k - 2, by omega⟩
  obtain ⟨y, hy, hr⟩ := abs_le_of_card_prod_lem h_step_hyp_51396 hD hcard hx mvpoly_poly_tot_deg_le_lem_206
  have hA : 1 ≤ coreArithmeticDef_838 m (e + 2) (K (e + 2 - 1)) :=
    Nat.one_le_iff_ne_zero.mpr (by unfold coreArithmeticDef_838 coreArithmeticDef_1924; positivity)
  have hB : 1 ≤ coreArithmeticDef_410 (e + 2) := Nat.one_le_pow _ _ (by norm_num)
  have hc : ((e + 2 : ℕ) : ℤ) ^ (e + 2) ≠ 0 := by positivity
  unfold coreArithmeticDef_1722
  by_cases hr₀ : ((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) - y ^ (e + 2) = 0
  · have h := h_step_hyp_31054 _ y (e + 2) n (by omega) hc (by linarith)
    have habs : (((e + 2 : ℕ) : ℤ) ^ (e + 2)).natAbs = (e + 2) ^ (e + 2) := by
      rw [← Nat.cast_pow]
      rfl
    rw [habs] at h
    exact le_of_lt (lt_of_lt_of_le h (Nat.le_add_left _ _))
  by_contra! hlt
  have h_le_hyp_8176 : 4 * coreArithmeticDef_838 m (e + 2) (K (e + 2 - 1)) * coreArithmeticDef_410 (e + 2) ^ 2
      ≤ n := le_of_lt (lt_of_le_of_lt (Nat.le_add_right _ _) hlt)
  have h_lt_hyp_1384 := hgt _ _ n hA hB h_le_hyp_8176
  obtain ⟨r, h_step_hyp_22344⟩ : ∃ r : ℤ, r = ((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) - y ^ (e + 2) :=
    ⟨_, rfl⟩
  rw [← h_step_hyp_22344] at hr hr₀
  have heq : y ^ (e + 2) + r = ((e + 2 : ℕ) : ℤ) ^ (e + 2) * (n ! : ℤ) := by rw [h_step_hyp_22344]; ring
  have h_le_hyp_5046 := hK (e + 2) hk y r _ (e + 2) n (by omega) (by omega) hr₀ hc heq
  have matrix_linear_eq_lem_5150 : ((e + 2 - 1 : ℕ) : ℝ) + 1 = ((e + 2 : ℕ) : ℝ) := by
    rw [show e + 2 - 1 = e + 1 by omega]
    push_cast
    ring
  rw [matrix_linear_eq_lem_5150] at h_le_hyp_5046
  have hyR : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
  have h_abs_hyp_140 : |(y : ℝ)| = y := abs_of_pos (by linarith)
  have hcR : |((((e + 2 : ℕ) : ℤ) ^ (e + 2) : ℤ) : ℝ)| = ((e + 2 : ℕ) : ℝ) ^ (e + 2) := by
    push_cast
    exact abs_of_pos (by positivity)
  have h_step_hyp_10432 : |((e + 2 : ℕ) : ℤ) ^ (e + 2)| * (n ! : ℤ) ≤ |y| ^ (e + 2) + |r| := by
    rw [← Nat.abs_cast (n !), ← abs_mul, ← heq, ← abs_pow]
    exact abs_add_le _ _
  have hn := core_arithmetic_le_lem_6834 (e := e) (n := n) (K := (K (e + 2 - 1) : ℝ))
    (S := (coreArithmeticDef_1924 m (e + 2) : ℝ)) (Z := |(y : ℝ)|) (r := |(r : ℝ)|)
    (C := |((((e + 2 : ℕ) : ℤ) ^ (e + 2) : ℤ) : ℝ)|) (T := 4) (F := (n ! : ℝ))
    (by rw [h_abs_hyp_140]; linarith) (by positivity) (abs_nonneg _) (by rw [h_abs_hyp_140]; exact_mod_cast hr)
    (by exact_mod_cast Int.one_le_abs hc) (by norm_num) (by positivity) (by exact_mod_cast h_step_hyp_10432)
    h_le_hyp_5046
  have hAB : (n ! : ℝ) ≤ (coreArithmeticDef_838 m (e + 2) (K (e + 2 - 1)) : ℝ) *
      (coreArithmeticDef_410 (e + 2) : ℝ) ^ n := by
    calc (n ! : ℝ) ≤ _ := hn
      _ ≤ (1 + (coreArithmeticDef_1924 m (e + 2) : ℝ)) * ((((K (e + 2 - 1) : ℕ) : ℝ) + 1) ^ (e + 2) *
            ((coreArithmeticDef_1924 m (e + 2) : ℝ) *
              |((((e + 2 : ℕ) : ℤ) ^ (e + 2) : ℤ) : ℝ)|) ^ (e + 3)) ^ (e + 2) *
            ((4 : ℝ) ^ ((e + 3) * (e + 2))) ^ n := by
          gcongr
          linarith
      _ = _ := by
          rw [hcR]
          simp only [coreArithmeticDef_838, coreArithmeticDef_410]
          push_cast
          ring
  have hle : n ! ≤ coreArithmeticDef_838 m (e + 2) (K (e + 2 - 1)) *
      coreArithmeticDef_410 (e + 2) ^ n := by exact_mod_cast hAB
  exact absurd h_lt_hyp_1384 (not_lt.mpr hle)

end Arithmetic2.CoreArithmeticNs1844.ExplicitInequalities
