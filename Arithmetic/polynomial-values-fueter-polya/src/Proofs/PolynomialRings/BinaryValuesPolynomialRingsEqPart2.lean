module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section

namespace Arithmetic2.Deduction.BinaryValues

open MvPolynomial
open scoped Polynomial

namespace PolynomialRingsNs2100

theorem polynomial_rings_eq_lem_7094 (f : BinaryPolynomial) (z : ℤ × ℤ) :
    ((val f z : ℚ) : ℝ) = aeval ![(z.1 : ℝ), (z.2 : ℝ)] f := by
  unfold val ev
  rw [← MvPolynomial.aeval_eq_eval]
  change algebraMap ℚ ℝ _ = _
  rw [← MvPolynomial.aeval_algebraMap_apply]
  congr 1; ext i; fin_cases i <;> simp

def slice (f : BinaryPolynomial) (u : ℝ) : ℝ[X] := aeval ![Polynomial.C u, Polynomial.X] f

theorem mvpoly_poly_sum_eq_lem_36 (f : BinaryPolynomial) (u t : ℝ) : (slice f u).eval t = aeval ![u, t] f := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice]

theorem poly_deriv_eq_lem_100 (f : BinaryPolynomial) (u : ℝ) :
    Polynomial.derivative (slice f u) = slice (pderiv 1 f) u := by
  induction f using MvPolynomial.induction_on with
  | C r => simp [slice]
  | add p q hp hq => simp_all [slice]
  | mul_X p i hp => fin_cases i <;> simp_all [slice, Polynomial.derivative_mul, pderiv_X] <;> ring

theorem poly_deriv_eq_lem_6 (f : BinaryPolynomial) (u : ℝ) (k : ℕ) :
    Polynomial.derivative^[k] (slice f u) = slice ((pderiv 1)^[k] f) u := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, poly_deriv_eq_lem_100, ih]

theorem card_le_lem_1174 (T : Finset ℤ) (x y : ℝ) (hxy : x ≤ y)
    (h : ∀ n ∈ T, x ≤ (n : ℝ) ∧ (n : ℝ) ≤ y) : (T.card : ℝ) ≤ y - x + 1 := by
  have hsub : T ⊆ Finset.Icc ⌈x⌉ ⌊y⌋ := by
    intro n hn
    rw [Finset.mem_Icc]
    exact ⟨Int.ceil_le.2 (h n hn).1, Int.le_floor.2 (h n hn).2⟩
  have h1 : (T.card : ℤ) ≤ max (⌊y⌋ + 1 - ⌈x⌉) 0 := by
    rw [← Int.toNat_eq_max, ← Int.card_Icc]
    exact_mod_cast Finset.card_le_card hsub
  have h2 : ((max (⌊y⌋ + 1 - ⌈x⌉) 0 : ℤ) : ℝ) ≤ y - x + 1 := by
    push_cast
    refine max_le ?_ (by linarith)
    have := Int.floor_le y
    have := Int.le_ceil x
    linarith
  calc (T.card : ℝ) = ((T.card : ℤ) : ℝ) := by norm_cast
    _ ≤ _ := by exact_mod_cast h1
    _ ≤ _ := h2

theorem card_le_lem_1012 (T : Finset (ℤ × ℤ)) (x y M : ℝ) (hxy : x ≤ y)
    (hu : ∀ z ∈ T, x ≤ (z.1 : ℝ) ∧ (z.1 : ℝ) ≤ y)
    (hM : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ M) :
    (T.card : ℝ) ≤ (y - x + 1) * M := by
  classical
  have prop_fld_1538 : 0 ≤ M := le_trans (Nat.cast_nonneg _) (hM 0)
  rw [Finset.card_eq_sum_card_image Prod.fst T]
  push_cast
  have h_step_hyp_26934 : ∀ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ) ≤ M := by
    intro u _
    rw [← Finset.card_image_of_injOn (f := Prod.snd)]
    · exact hM u
    · intro p hp q hq h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
      exact Prod.ext (hp.2.trans hq.2.symm) h
  have h_step_hyp_6472 : ((T.image Prod.fst).card : ℝ) ≤ y - x + 1 := by
    refine card_le_lem_1174 _ x y hxy ?_
    intro n hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
    exact hu z hz
  calc ∑ u ∈ T.image Prod.fst, ((T.filter fun z => z.1 = u).card : ℝ)
      ≤ (T.image Prod.fst).card • M := Finset.sum_le_card_nsmul _ _ _ h_step_hyp_26934
    _ = (T.image Prod.fst).card * M := nsmul_eq_mul _ _
    _ ≤ (y - x + 1) * M := mul_le_mul_of_nonneg_right h_step_hyp_6472 prop_fld_1538

theorem abs_iff_lem_172 {a κ l u v : ℝ} :
    |u - a * v ^ l| ≤ κ * v ^ l ↔ (a - κ) * v ^ l ≤ u ∧ u ≤ (a + κ) * v ^ l := by
  rw [abs_sub_le_iff]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem polynomial_rings_le_lem_398 (v C K e ε m F G : ℝ) (k : ℕ) (core_arithmetic_eq_lem_15176 : 1 ≤ v) (hK : 0 ≤ K)
    (he : 0 < e) (polynomial_rings_le_of_mvpoly_poly_lem_152 : e * v ^ m ≤ G) (mvpoly_poly_ideal_exists_lem_42 : G ≤ (C * (K * v) ^ ε) ^ k * (2 * v) ^ k * F) :
    v ^ (m - ε * k - k) ≤ C ^ k * K ^ (ε * k) * 2 ^ k / e * F := by
  have abs_sum_le_lem_246 : 0 < v := by linarith
  have hw : 0 < v ^ (ε * k + k : ℝ) := Real.rpow_pos_of_pos abs_sum_le_lem_246 _
  have key : (C * (K * v) ^ ε) ^ k * (2 * v) ^ k =
      C ^ k * K ^ (ε * k) * 2 ^ k * v ^ (ε * k + k : ℝ) := by
    rw [Real.mul_rpow hK abs_sum_le_lem_246.le, mul_pow, mul_pow, mul_pow, ← Real.rpow_mul_natCast hK,
      ← Real.rpow_mul_natCast abs_sum_le_lem_246.le, Real.rpow_add abs_sum_le_lem_246, Real.rpow_natCast]
    ring
  have hsplit : v ^ m = v ^ (m - ε * k - k) * v ^ (ε * k + k : ℝ) := by
    rw [← Real.rpow_add abs_sum_le_lem_246]
    ring_nf
  have h3 : (e * v ^ (m - ε * k - k)) * v ^ (ε * k + k : ℝ) ≤
      (C ^ k * K ^ (ε * k) * 2 ^ k * F) * v ^ (ε * k + k : ℝ) := by
    have := polynomial_rings_le_of_mvpoly_poly_lem_152.trans (mvpoly_poly_ideal_exists_lem_42.trans_eq (by rw [key]))
    rw [hsplit] at this
    linarith
  have h4 := le_of_mul_le_mul_right h3 hw
  rw [div_mul_eq_mul_div, le_div_iff₀ he]
  linarith


theorem abelian_heights_le_of_log_lem_6 (l μ ρ e LinearRecurrenceNs138 C1 h_step_hyp_50756 B N card : ℝ) (k : ℕ) (hk : 0 < k) (hl : 0 < l)
    (hμ : l + k * (1 + l) < μ) (hρ : l < ρ) (he : 0 < e) (hCs : 0 ≤ LinearRecurrenceNs138) (val_fld_5610 : 0 < C1)
    (hKu : 0 ≤ h_step_hyp_50756) (hB : 1 ≤ B) (hN : 1 ≤ N) (hBN : B ^ ρ ≤ C1 * N)
    (h1 : card ≤ h_step_hyp_50756 * B ^ l * (B + 1))
    (h2 : card ≤ h_step_hyp_50756 * B ^ l * (LinearRecurrenceNs138 * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)))) :
    card ≤ (2 * h_step_hyp_50756 + h_step_hyp_50756 * LinearRecurrenceNs138 * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ)))) *
      N ^ (1 - min (1 - l / ρ) (1 - (1 + l) / μ)) := by
  have h_le_hyp_5810 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_hyp_894 : 0 < ρ := by linarith
  have hμ0 : 0 < μ := by nlinarith
  have hB0 : 0 < B := by linarith
  have val_fld_4070 : 0 < N := by linarith
  set δ := min (1 - l / ρ) (1 - (1 + l) / μ) with hδ
  have hA : N ^ ((1 + l) / μ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_right (1 - l / ρ) (1 - (1 + l) / μ)])
  have hA' : N ^ (l / ρ) ≤ N ^ (1 - δ) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [min_le_left (1 - l / ρ) (1 - (1 + l) / μ)])
  have h_tot_deg_le_hyp_6 : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg val_fld_4070.le _
  have h_coeff_nat_deg_eq_hyp_2 : 1 ≤ B ^ l := Real.one_le_rpow hB hl.le
  have h_le_hyp_14062 : 0 ≤ C1 ^ (l / ρ) := Real.rpow_nonneg val_fld_5610.le _
  have matrix_linear_eq_zero_lem_1192 : 0 ≤ e ^ (-(1 / k : ℝ)) := Real.rpow_nonneg he.le _
  have h_prod_mem_hyp_4 : 0 ≤ h_step_hyp_50756 * LinearRecurrenceNs138 * (C1 ^ (l / ρ) + e ^ (-(1 / k : ℝ))) * N ^ (1 - δ) := by positivity
  by_cases h_mem_hyp_3830 : B ^ μ ≤ N
  · have e1 : B ^ l * B = (B ^ μ) ^ ((1 + l) / μ) := by
      rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ hμ0.ne', Real.rpow_add hB0, Real.rpow_one]
      ring
    have e2 : (B ^ μ) ^ ((1 + l) / μ) ≤ N ^ ((1 + l) / μ) :=
      Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) h_mem_hyp_3830 (by positivity)
    have matrix_linear_eq_lem_9940 : B ^ l * (B + 1) ≤ 2 * N ^ (1 - δ) := by nlinarith
    calc card ≤ h_step_hyp_50756 * B ^ l * (B + 1) := h1
      _ = h_step_hyp_50756 * (B ^ l * (B + 1)) := by ring
      _ ≤ h_step_hyp_50756 * (2 * N ^ (1 - δ)) := mul_le_mul_of_nonneg_left matrix_linear_eq_lem_9940 hKu
      _ ≤ _ := by nlinarith
  · rw [not_le] at h_mem_hyp_3830
    have f1 : B ^ l ≤ C1 ^ (l / ρ) * N ^ (1 - δ) := by
      have : B ^ l = (B ^ ρ) ^ (l / ρ) := by
        rw [← Real.rpow_mul hB0.le, mul_div_cancel₀ _ h_lt_hyp_894.ne']
      rw [this]
      calc (B ^ ρ) ^ (l / ρ) ≤ (C1 * N) ^ (l / ρ) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hB0.le _) hBN (by positivity)
        _ = C1 ^ (l / ρ) * N ^ (l / ρ) := Real.mul_rpow val_fld_5610.le val_fld_4070.le
        _ ≤ _ := mul_le_mul_of_nonneg_left hA' h_le_hyp_14062
    have f2 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) ≤ e ^ (-(1 / k : ℝ)) * N ^ (1 - δ) := by
      have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
      set β : ℝ := l - (μ - k) * (1 / k) with hβ
      have h_ne_zero_hyp_1696 : β ≤ 0 := by
        rw [hβ]
        have : (μ - k) * (1 / k) = (μ - k) / k := by ring
        rw [this, sub_nonpos, le_div_iff₀ core_arithmetic_exists_lem_758]
        nlinarith
      have g1 : B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) =
          e ^ (-(1 / k : ℝ)) * (N ^ (1 / k : ℝ) * B ^ β) := by
        rw [Real.div_rpow val_fld_4070.le (by positivity), Real.mul_rpow he.le (by positivity),
          ← Real.rpow_mul hB0.le, Real.rpow_neg he.le, hβ, Real.rpow_sub hB0]
        field_simp
      have h_step_hyp_38880 : N ^ (1 / μ) ≤ B := by
        calc N ^ (1 / μ) ≤ (B ^ μ) ^ (1 / μ) :=
              Real.rpow_le_rpow val_fld_4070.le h_mem_hyp_3830.le (by positivity)
          _ = B := by rw [← Real.rpow_mul hB0.le, mul_one_div_cancel hμ0.ne', Real.rpow_one]
      have g2 : B ^ β ≤ (N ^ (1 / μ)) ^ β :=
        Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos val_fld_4070 _) h_step_hyp_38880 h_ne_zero_hyp_1696
      have coreArithmeticDef_2204 : N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β = N ^ ((1 + l) / μ) := by
        rw [← Real.rpow_mul val_fld_4070.le, ← Real.rpow_add val_fld_4070, hβ]
        congr 1
        field_simp
        ring
      rw [g1]
      refine mul_le_mul_of_nonneg_left ?_ matrix_linear_eq_zero_lem_1192
      calc N ^ (1 / k : ℝ) * B ^ β ≤ N ^ (1 / k : ℝ) * (N ^ (1 / μ)) ^ β :=
            mul_le_mul_of_nonneg_left g2 (Real.rpow_nonneg val_fld_4070.le _)
        _ = _ := coreArithmeticDef_2204
        _ ≤ _ := hA
    have hX : 0 ≤ (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ) := Real.rpow_nonneg (by positivity) _
    calc card ≤ h_step_hyp_50756 * B ^ l * (LinearRecurrenceNs138 * (1 + (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ))) := h2
      _ = h_step_hyp_50756 * LinearRecurrenceNs138 * (B ^ l + B ^ l * (N / (e * B ^ (μ - k))) ^ (1 / k : ℝ)) := by ring
      _ ≤ h_step_hyp_50756 * LinearRecurrenceNs138 * (C1 ^ (l / ρ) * N ^ (1 - δ) + e ^ (-(1 / k : ℝ)) * N ^ (1 - δ)) := by
        gcongr
      _ ≤ _ := by nlinarith


theorem polynomial_rings_le_lem (f : BinaryPolynomial) (lam μ : ℚ) (a κ c e C ε : ℝ) (k : ℕ)
    (val_fld_1682 : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (h_step_hyp_23748 : κ < a) (hc : 1 ≤ c) (he : 0 < e) (hC : 1 ≤ C)
    (hε : 0 < ε)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k * lam) ≤ |aeval ![u, v] ((pderiv 0)^[k] f)|)
    (z : ℤ × ℤ) (hz : ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsMatrixLinearExistsPred266 lam a κ c)
    (mvpoly_poly_ideal_exists_lem_42 : |(val ((pderiv 0)^[k] f) z : ℝ)| ≤
      (C * matrix_linear_le_lem_4 z ^ ε) ^ k * (1 + |(z.2 : ℝ)|) ^ k * |(val f z : ℝ)|) :
    (z.2 : ℝ) ^ ((μ : ℝ) - k * lam - ε * k - k) ≤
      C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e * |(val f z : ℝ)| := by
  simp only [IsMatrixLinearExistsPred266, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
  obtain ⟨matrix_linear_eq_lem_13028, hz2⟩ := hz
  have core_arithmetic_eq_lem_15176 : 1 ≤ (z.2 : ℝ) := by linarith
  have abs_sum_le_lem_246 : 0 < (z.2 : ℝ) := by linarith
  have h_step_hyp_914 : (z.2 : ℝ) ^ (lam : ℝ) ≤ z.2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le core_arithmetic_eq_lem_15176 val_fld_1682
  have h_val_ne_zero_hyp : 0 < (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_pos_of_pos abs_sum_le_lem_246 _
  obtain ⟨hu1, hu2⟩ := abs_iff_lem_172.1 matrix_linear_eq_lem_13028
  have hu0 : 0 < (z.1 : ℝ) := lt_of_lt_of_le (mul_pos (by linarith) h_val_ne_zero_hyp) hu1
  have h_step_hyp_51544 : 0 ≤ matrix_linear_le_lem_4 z := by unfold matrix_linear_le_lem_4; positivity
  have log_height_finrank_log_le_lem_8 : matrix_linear_le_lem_4 z ≤ (2 + a + κ) * z.2 := by
    unfold matrix_linear_le_lem_4
    rw [abs_of_pos hu0, abs_of_pos abs_sum_le_lem_246]
    nlinarith
  refine polynomial_rings_le_lem_398 (z.2 : ℝ) C (2 + a + κ) e ε _ _ _ k core_arithmetic_eq_lem_15176 (by linarith) he
    (polynomial_rings_le_of_mvpoly_poly_lem_152 _ _ matrix_linear_eq_lem_13028 hz2) ?_
  rw [← polynomial_rings_eq_lem_7094]
  refine mvpoly_poly_ideal_exists_lem_42.trans ?_
  have val_fld_5594 : 0 ≤ C := by linarith
  have h2 : 1 + |(z.2 : ℝ)| ≤ 2 * z.2 := by rw [abs_of_pos abs_sum_le_lem_246]; linarith
  have h3 : matrix_linear_le_lem_4 z ^ ε ≤ ((2 + a + κ) * z.2) ^ ε := Real.rpow_le_rpow h_step_hyp_51544 log_height_finrank_log_le_lem_8 hε.le
  have h4 : 0 ≤ ((2 + a + κ) * (z.2 : ℝ)) ^ ε := Real.rpow_nonneg (by nlinarith) _
  have h5 : 0 ≤ (C * ((2 + a + κ) * (z.2 : ℝ)) ^ ε) ^ k := pow_nonneg (mul_nonneg val_fld_5594 h4) k
  gcongr


theorem deriv_abs_ne_zero_lem_2 (f : BinaryPolynomial) (lam μ : ℚ) (a κ c e LinearRecurrenceNs138 B N : ℝ) (k : ℕ) (u : ℤ)
    (hl : 0 < (lam : ℝ)) (hκ : 0 < κ) (h_step_hyp_23748 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (h_le_hyp_13728 : (k : ℝ) < μ)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ LinearRecurrenceNs138 * (1 + (N / L) ^ (1 / k : ℝ)))
    (V : Finset ℤ)
    (hV : ∀ v ∈ V, |(u : ℝ) - a * (v : ℝ) ^ (lam : ℝ)| ≤ κ * (v : ℝ) ^ (lam : ℝ) ∧ c < v ∧
      B ≤ v ∧ |aeval ![(u : ℝ), (v : ℝ)] f| ≤ N) :
    (V.card : ℝ) ≤ LinearRecurrenceNs138 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
  have hL : 0 < e * B ^ ((μ : ℝ) - k) := mul_pos he (Real.rpow_pos_of_pos (by linarith) _)
  rcases V.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · have := hCs 0 1 0 (e * B ^ ((μ : ℝ) - k)) N ∅ hL hN
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    simpa using this
  · refine hCs (slice f u) (V.min' coeff_ne_zero_of_val_lem) (V.max' coeff_ne_zero_of_val_lem) _ N V hL hN ?_ ?_
    · intro t ht
      rw [poly_deriv_eq_lem_6, mvpoly_poly_sum_eq_lem_36]
      obtain ⟨h1, h2⟩ := ht
      obtain ⟨h_eq_hyp_8824, h_step_hyp_49944, h_step_hyp_45350, -⟩ := hV _ (V.min'_mem coeff_ne_zero_of_val_lem)
      obtain ⟨h_le_hyp_6090, -, -, -⟩ := hV _ (V.max'_mem coeff_ne_zero_of_val_lem)
      have h_step_hyp_23630 : B ≤ t := le_trans h_step_hyp_45350 h1
      have matrix_linear_exists_lem_1318 : 0 < t := by linarith
      have hm0 : (0 : ℝ) ≤ (V.min' coeff_ne_zero_of_val_lem : ℝ) := by linarith
      have h_step_hyp_14344 : |(u : ℝ) - a * t ^ (lam : ℝ)| ≤ κ * t ^ (lam : ℝ) := by
        rw [abs_iff_lem_172] at h_eq_hyp_8824 h_le_hyp_6090 ⊢
        have m1 : ((V.min' coeff_ne_zero_of_val_lem : ℤ) : ℝ) ^ (lam : ℝ) ≤ t ^ (lam : ℝ) :=
          Real.rpow_le_rpow hm0 h1 hl.le
        have log_sum_prod_exists_lem : t ^ (lam : ℝ) ≤ ((V.max' coeff_ne_zero_of_val_lem : ℤ) : ℝ) ^ (lam : ℝ) :=
          Real.rpow_le_rpow matrix_linear_exists_lem_1318.le h2 hl.le
        have abelian_heights_eq_lem_2914 := mul_le_mul_of_nonneg_left m1 (by linarith : (0 : ℝ) ≤ a + κ)
        have val_fld_1812 := mul_le_mul_of_nonneg_left log_sum_prod_exists_lem (by linarith : (0 : ℝ) ≤ a - κ)
        constructor <;> linarith [h_eq_hyp_8824.2, h_le_hyp_6090.1]
      calc e * B ^ ((μ : ℝ) - k) ≤ e * t ^ ((μ : ℝ) - k) := by
            gcongr
        _ ≤ _ := polynomial_rings_le_of_mvpoly_poly_lem_152 _ _ h_step_hyp_14344 (by linarith)
    · intro n hn
      refine ⟨⟨by exact_mod_cast V.min'_le n hn, by exact_mod_cast V.le_max' n hn⟩, ?_⟩
      rw [mvpoly_poly_sum_eq_lem_36]
      exact (hV n hn).2.2.2


theorem matrix_linear_prop_of_poly_inj_lem (f : BinaryPolynomial) (lam μ : ℚ) (a κ c e LinearRecurrenceNs138 B N : ℝ) (k : ℕ) (hl : 0 < (lam : ℝ))
    (val_fld_1682 : (lam : ℝ) ≤ 1) (hκ : 0 < κ) (h_step_hyp_23748 : κ < a) (he : 0 < e) (hB : 1 ≤ B) (hN : 0 ≤ N)
    (h_le_hyp_13728 : (k : ℝ) < μ)
    (polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ u v : ℝ, |u - a * v ^ (lam : ℝ)| ≤ κ * v ^ (lam : ℝ) → c < v →
      e * v ^ ((μ : ℝ) - k) ≤ |aeval ![u, v] ((pderiv 1)^[k] f)|)
    (hCs : ∀ (g : ℝ[X]) (a b L N : ℝ) (T : Finset ℤ), 0 < L → 0 ≤ N →
      (∀ t ∈ Set.Icc a b, L ≤ |(Polynomial.derivative^[k] g).eval t|) →
      (∀ n ∈ T, (n : ℝ) ∈ Set.Icc a b ∧ |g.eval (n : ℝ)| ≤ N) →
        (T.card : ℝ) ≤ LinearRecurrenceNs138 * (1 + (N / L) ^ (1 / k : ℝ)))
    (T : Finset (ℤ × ℤ))
    (hT : ∀ z ∈ T, |(z.1 : ℝ) - a * (z.2 : ℝ) ^ (lam : ℝ)| ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧
      c < z.2 ∧ B ≤ z.2 ∧ (z.2 : ℝ) ≤ 2 * B ∧ |aeval ![(z.1 : ℝ), (z.2 : ℝ)] f| ≤ N) :
    (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) * (B + 1) ∧
      (T.card : ℝ) ≤ (a + 3 * κ + 1) * B ^ (lam : ℝ) *
        (LinearRecurrenceNs138 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ))) := by
  have hB0 : 0 < B := by linarith
  have h_coeff_nat_deg_eq_hyp_2 : 1 ≤ B ^ (lam : ℝ) := Real.one_le_rpow hB hl.le
  have h_ne_zero_hyp_236 : (2 * B) ^ (lam : ℝ) ≤ 2 * B ^ (lam : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hB0.le]
    have : (2 : ℝ) ^ (lam : ℝ) ≤ 2 := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) val_fld_1682
    nlinarith [Real.rpow_pos_of_pos hB0 (lam : ℝ)]
  have hxy : (a - κ) * B ^ (lam : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by nlinarith
  have hu : ∀ z ∈ T, (a - κ) * B ^ (lam : ℝ) ≤ (z.1 : ℝ) ∧
      (z.1 : ℝ) ≤ (a + κ) * (2 * B ^ (lam : ℝ)) := by
    intro z hz
    obtain ⟨h1, -, h3, h4, -⟩ := hT z hz
    obtain ⟨l1, sqrtNormIntegralDef⟩ := abs_iff_lem_172.1 h1
    have p1 : B ^ (lam : ℝ) ≤ (z.2 : ℝ) ^ (lam : ℝ) := Real.rpow_le_rpow hB0.le h3 hl.le
    have p2 : (z.2 : ℝ) ^ (lam : ℝ) ≤ (2 * B) ^ (lam : ℝ) :=
      Real.rpow_le_rpow (by linarith) h4 hl.le
    have witt_subspace_eq_lem_336 := mul_le_mul_of_nonneg_left p1 (by linarith : (0 : ℝ) ≤ a - κ)
    have core_arithmetic_exists_lem_182 := mul_le_mul_of_nonneg_left (p2.trans h_ne_zero_hyp_236) (by linarith : (0 : ℝ) ≤ a + κ)
    constructor <;> linarith
  have hlen : (a + κ) * (2 * B ^ (lam : ℝ)) - (a - κ) * B ^ (lam : ℝ) + 1 ≤
      (a + 3 * κ + 1) * B ^ (lam : ℝ) := by nlinarith
  have hM1 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤ B + 1 := by
    intro u
    have := card_le_lem_1174 ((T.filter fun z => z.1 = u).image Prod.snd) B (2 * B)
      (by linarith) (by
        intro n hn
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hn
        have := hT z (Finset.mem_filter.1 hz).1
        exact ⟨this.2.2.1, this.2.2.2.1⟩)
    linarith
  have hM2 : ∀ u : ℤ, (((T.filter fun z => z.1 = u).image Prod.snd).card : ℝ) ≤
      LinearRecurrenceNs138 * (1 + (N / (e * B ^ ((μ : ℝ) - k))) ^ (1 / k : ℝ)) := by
    intro u
    refine deriv_abs_ne_zero_lem_2 f lam μ a κ c e LinearRecurrenceNs138 B N k u hl hκ h_step_hyp_23748 he hB hN h_le_hyp_13728 polynomial_rings_le_of_mvpoly_poly_lem_152 hCs _ ?_
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
    obtain ⟨h_eq_hyp_6356, hzu⟩ := Finset.mem_filter.1 hz
    obtain ⟨h1, h2, h3, -, h5⟩ := hT z h_eq_hyp_6356
    subst hzu
    exact ⟨h1, h2, h3, h5⟩
  have h_le_hyp_13224 := card_le_lem_1012 T _ _ _ hxy hu hM1
  have h_le_hyp_5892 := card_le_lem_1012 T _ _ _ hxy hu hM2
  constructor
  · exact h_le_hyp_13224.trans (mul_le_mul_of_nonneg_right hlen (by linarith))
  · exact h_le_hyp_5892.trans (mul_le_mul_of_nonneg_right hlen (le_trans (Nat.cast_nonneg _) (hM2 0)))

end PolynomialRingsNs2100

open PolynomialRingsNs2100 in
theorem artin_galois_eq_lem_9820 : IsCoreArithmeticEqPred184 := by
  intro h_card_hyp_78 h_step_hyp_13630 hSub val_fld_256 f lam μ a hTop val_fld_4140 h_le_hyp_9244 ha hk hμ
  obtain ⟨κ, c, e, hκ, h_step_hyp_23748, hc, he, hT⟩ := val_fld_256 f lam μ a hTop val_fld_4140 ha
  set k := sumDef_10 f lam μ a with h_step_hyp_5224
  have core_arithmetic_exists_lem_758 : 0 < k := hk
  have hl : (0 : ℝ) < lam := by exact_mod_cast val_fld_4140
  have val_fld_1682 : (lam : ℝ) ≤ 1 := by exact_mod_cast h_le_hyp_9244
  have h_step_hyp_37794 : (lam : ℝ) + k * (1 + lam) < μ := by exact_mod_cast hμ
  have h_le_hyp_5810 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h_lt_hyp_1522 : κ < a := by linarith
  have h_le_hyp_13728 : (k : ℝ) < μ := by nlinarith
  set ε : ℝ := (μ - k * (1 + lam) - lam) / (2 * k) with h_step_hyp_16728
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨H, C, hH, hC, h_le_hyp_13494⟩ := h_card_hyp_78 f ε hε
  obtain ⟨LinearRecurrenceNs138, hCs⟩ := hSub k core_arithmetic_exists_lem_758
  have h_le_hyp_10382 : 0 ≤ LinearRecurrenceNs138 := by
    have := hCs 0 1 0 1 0 ∅ one_pos le_rfl
      (by intro t ht; simp only [Set.mem_Icc] at ht; linarith [ht.1, ht.2]) (by simp)
    rw [zero_div, Real.zero_rpow (by positivity), add_zero, mul_one, Finset.card_empty,
      Nat.cast_zero] at this
    exact this
  set ρ : ℝ := (μ : ℝ) - k * lam - ε * k - k with h_step_hyp_49854
  have hρ : (lam : ℝ) < ρ := by
    have : ε * k = (μ - k * (1 + lam) - lam) / 2 := by
      rw [h_step_hyp_16728]
      field_simp
    rw [h_step_hyp_49854, this]
    linarith
  have h_lt_hyp_894 : 0 < ρ := by linarith
  set C1 : ℝ := C ^ k * (2 + a + κ) ^ (ε * k) * 2 ^ k / e with h_step_hyp_42976
  have val_fld_5610 : 0 < C1 := by
    have : 0 < 2 + a + κ := by linarith
    positivity
  have h_le_hyp_3772 : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ IsMatrixLinearExistsPred266 lam a κ c → val H z ≠ 0 →
      (z.2 : ℝ) ^ ρ ≤ C1 * |(val f z : ℝ)| := by
    intro z hz h_step_hyp_24646
    have mvpoly_poly_ideal_exists_lem_42 := h_le_hyp_13494 z h_step_hyp_24646 k 0
    simp only [Function.iterate_zero_apply, add_zero, pow_zero, mul_one] at mvpoly_poly_ideal_exists_lem_42
    exact polynomial_rings_le_lem f lam μ a κ c e C ε k val_fld_1682 hκ h_lt_hyp_1522 hc he hC hε
      (fun u v h1 h2 => (hT u v h1 h2).1) z hz mvpoly_poly_ideal_exists_lem_42
  set δ : ℝ := min (1 - lam / ρ) (1 - (1 + lam) / μ) with h_step_hyp_59250
  have hδ : 0 < δ := lt_min (by rw [sub_pos, div_lt_one h_lt_hyp_894]; exact hρ)
    (by rw [sub_pos, div_lt_one (by linarith)]; nlinarith)
  set h_step_hyp_50756 : ℝ := a + 3 * κ + 1 with hKu
  set K2 : ℝ := 2 * h_step_hyp_50756 + h_step_hyp_50756 * LinearRecurrenceNs138 * (C1 ^ ((lam : ℝ) / ρ) + e ^ (-(1 / k : ℝ))) with hK2
  refine ⟨κ, c, hκ, by linarith, ?_⟩
  refine h_step_hyp_13630 f H (IsMatrixLinearExistsPred266 lam a κ c) δ (max K2 (C1 ^ (1 / ρ))) (1 / ρ) hH hδ ?_ ?_ ?_
  · intro z hz
    simp only [IsMatrixLinearExistsPred266, Set.mem_ofPred_eq] at hz
    have : (1 : ℝ) < z.2 := by linarith [hz.2]
    exact_mod_cast this.le
  · intro z hz h_step_hyp_24646
    have h1 := h_le_hyp_3772 z hz h_step_hyp_24646
    simp only [IsMatrixLinearExistsPred266, Set.mem_ofPred_eq, Rat.cast_intCast] at hz
    have abs_sum_le_lem_246 : 0 < (z.2 : ℝ) := by linarith [hz.2]
    have hF : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ ρ) ^ (1 / ρ) := by
          rw [← Real.rpow_mul abs_sum_le_lem_246.le, mul_one_div_cancel h_lt_hyp_894.ne', Real.rpow_one]
      _ ≤ (C1 * (1 + |(val f z : ℝ)|)) ^ (1 / ρ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg abs_sum_le_lem_246.le _) (h1.trans (by nlinarith)) (by positivity)
      _ = C1 ^ (1 / ρ) * (1 + |(val f z : ℝ)|) ^ (1 / ρ) := Real.mul_rpow val_fld_5610.le (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)
  · intro N B hN hB T hTm
    have h_step_hyp_51620 := matrix_linear_prop_of_poly_inj_lem f lam μ a κ c e LinearRecurrenceNs138 B N k hl val_fld_1682 hκ h_lt_hyp_1522 he hB (by linarith) h_le_hyp_13728
      (fun u v h1 h2 => (hT u v h1 h2).2) hCs T (by
        intro z hz
        obtain ⟨h_step_hyp_3496, -, h_le_hyp_13008, h_step_hyp_4544, h_step_hyp_45914⟩ := hTm z hz
        simp only [IsMatrixLinearExistsPred266, Set.mem_ofPred_eq, Rat.cast_intCast] at h_step_hyp_3496
        rw [polynomial_rings_eq_lem_7094] at h_le_hyp_13008
        exact ⟨h_step_hyp_3496.1, h_step_hyp_3496.2, h_step_hyp_4544, h_step_hyp_45914, h_le_hyp_13008⟩)
    have h_tot_deg_le_hyp_6 : 0 ≤ N ^ (1 - δ) := Real.rpow_nonneg (by linarith) _
    rcases T.eq_empty_or_nonempty with h_step_hyp_45116 | ⟨z, hz⟩
    · rw [h_step_hyp_45116, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (le_max_of_le_right (Real.rpow_nonneg val_fld_5610.le _)) h_tot_deg_le_hyp_6
    · obtain ⟨h_step_hyp_3496, h_mem_hyp_3410, h_le_hyp_13008, h_step_hyp_35344, -⟩ := hTm z hz
      have hBN : B ^ ρ ≤ C1 * N := by
        calc B ^ ρ ≤ (z.2 : ℝ) ^ ρ := Real.rpow_le_rpow (by linarith) h_step_hyp_35344 h_lt_hyp_894.le
          _ ≤ C1 * |(val f z : ℝ)| := h_le_hyp_3772 z h_step_hyp_3496 h_mem_hyp_3410
          _ ≤ C1 * N := mul_le_mul_of_nonneg_left h_le_hyp_13008 val_fld_5610.le
      have := abelian_heights_le_of_log_lem_6 lam μ ρ e LinearRecurrenceNs138 C1 h_step_hyp_50756 B N T.card k core_arithmetic_exists_lem_758 hl h_step_hyp_37794 hρ he h_le_hyp_10382 val_fld_5610
        (by linarith) hB hN hBN h_step_hyp_51620.1 h_step_hyp_51620.2
      exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h_tot_deg_le_hyp_6)

end Arithmetic2.Deduction.BinaryValues
