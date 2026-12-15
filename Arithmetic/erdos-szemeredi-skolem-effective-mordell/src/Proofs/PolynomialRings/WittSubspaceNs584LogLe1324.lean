module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyPred106
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

public section
noncomputable section
namespace Arithmetic2.CurveReduction.EffectiveForm.WittSubspaceNs584
open Arithmetic2.V.EffectiveForm

theorem log_le_lem_1324 (m : ℤ) : 0 ≤ artinGaloisDef m :=
  Real.log_nonneg (le_max_left _ _)

theorem log_abs_le_lem_58 {m : ℤ} (hm : m ≠ 0) : artinGaloisDef m = Real.log |(m : ℝ)| := by
  rw [artinGaloisDef, max_eq_right]
  exact_mod_cast Int.one_le_abs hm

theorem polynomial_rings_eq_lem_2614 {m n : ℤ} (hm : m ≠ 0) (hn : n ≠ 0) (a e : ℕ) :
    artinGaloisDef (m ^ a * n ^ e) = a * artinGaloisDef m + e * artinGaloisDef n := by
  have hm' : |(m : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hm)
  have hn' : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (by exact_mod_cast hn)
  rw [log_abs_le_lem_58 (mul_ne_zero (pow_ne_zero _ hm) (pow_ne_zero _ hn)), log_abs_le_lem_58 hm,
    log_abs_le_lem_58 hn]
  push_cast
  rw [abs_mul, abs_pow, abs_pow, Real.log_mul (pow_ne_zero _ hm') (pow_ne_zero _ hn'),
    Real.log_pow, Real.log_pow]

theorem abs_le_lem_2358 {m : ℤ} (hm : m ≠ 0) (n : ℕ) : artinGaloisDef (m ^ n) = n * artinGaloisDef m := by
  simpa using polynomial_rings_eq_lem_2614 hm one_ne_zero n 0

theorem log_coeff_le_of_mvpoly_poly_lem_2 {σ : Type} {b : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 b P) (m : σ →₀ ℕ) :
    artinGaloisDef (P.coeff m) ≤ b := by
  have habs : (P.coeff m).natAbs ≤ 2 ^ b := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _)
        hm).trans hP.2
    · rw [MvPolynomial.notMem_support_iff.mp hm, Int.natAbs_zero]
      positivity
  have hle : max 1 |((P.coeff m : ℤ) : ℝ)| ≤ 2 ^ b := by
    refine max_le (one_le_pow₀ one_le_two) ?_
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast habs
  calc artinGaloisDef (P.coeff m) ≤ Real.log (2 ^ b) := Real.log_le_log (by positivity) hle
    _ = b * Real.log 2 := Real.log_pow _ _
    _ ≤ b * 1 := by
      gcongr
      linarith [Real.log_le_sub_one_of_pos (zero_lt_two (α := ℝ))]
    _ = b := mul_one _

theorem polynomial_rings_le_lem_1066 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g d t a e k subsetLogPrice bs B core_arithmetic_exists_lem_766 N : ℕ} (hg : 1 ≤ g)
    (hd : d ≤ g) (ht : t ≤ G g) (ha : a = g * (d * t * g + 1)) (h_le_hyp_12408 : e + k ≤ G (g + a))
    (hgs : subsetLogPrice = d + a + e + k + g) (hbs : bs = G g + g + a + e + 2) (hB : B = d * (G g * g))
    (h_eq_hyp_678 : core_arithmetic_exists_lem_766 = G subsetLogPrice + g + 2 + bs + 2 * B + a * g + e * B)
    (hN : N ≤ d + (g + 3) + (g + 2) + 2 + 1 + core_arithmetic_exists_lem_766) : G N * bs ≤ G^[99] g := by
  obtain ⟨-, -, -, hmono, core_arithmetic_exists_lem_630, -⟩ := core_arithmetic_eq_lem_4820 G hG
  have up : ∀ {x i j : ℕ}, x ≤ G^[i] g → i ≤ j → x ≤ G^[j] g :=
    fun hx hij => hx.trans (hmono _ _ _ _ hij le_rfl)
  have add : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x + y ≤ G^[i + 1] g :=
    fun hx hy => (core_arithmetic_exists_lem_630 _ _ _ _ hx hy).1
  have mul : ∀ {x y i : ℕ}, x ≤ G^[i] g → y ≤ G^[i] g → x * y ≤ G^[i + 1] g :=
    fun hx hy => (core_arithmetic_exists_lem_630 _ _ _ _ hx hy).2.1
  have app : ∀ {x i : ℕ}, x ≤ G^[i] g → G x ≤ G^[i + 1] g :=
    fun hx => (core_arithmetic_exists_lem_630 _ _ _ _ hx hx).2.2.2.2.2
  have h0 : g ≤ G^[0] g := le_rfl
  have core_arithmetic_exists_lem_828 : d ≤ G^[0] g := hd
  have one : 1 ≤ G^[0] g := hg
  have two : 2 ≤ G^[1] g := add one one
  have h_le_hyp_724 : G g ≤ G^[1] g := app h0
  have hdt : d * t ≤ G^[2] g := mul (up core_arithmetic_exists_lem_828 zero_le_one) (ht.trans h_le_hyp_724)
  have h_le_hyp_10366 : d * t * g + 1 ≤ G^[4] g :=
    add (mul hdt (up h0 (by norm_num))) (up one (by norm_num))
  have h_le_hyp_13106 : a ≤ G^[5] g := ha ▸ mul (up h0 (by norm_num)) h_le_hyp_10366
  have h7 : G (g + a) ≤ G^[7] g := app (add (up h0 (by norm_num)) h_le_hyp_13106)
  have he : e ≤ G^[7] g := ((Nat.le_add_right e k).trans h_le_hyp_12408).trans h7
  have hk : k ≤ G^[7] g := ((Nat.le_add_left k e).trans h_le_hyp_12408).trans h7
  have hda : d + a ≤ G^[8] g := add (up core_arithmetic_exists_lem_828 (by norm_num)) (up h_le_hyp_13106 (by norm_num))
  have h_le_hyp_990 : d + a + e ≤ G^[9] g := add hda (up he (by norm_num))
  have h_le_hyp_15432 : d + a + e + k ≤ G^[10] g := add h_le_hyp_990 (up hk (by norm_num))
  have hgs' : G subsetLogPrice ≤ G^[12] g := hgs ▸ app (add h_le_hyp_15432 (up h0 (by norm_num)))
  have h_le_hyp_3430 : G g + g + a ≤ G^[6] g :=
    add (up (add h_le_hyp_724 (up h0 (by norm_num))) (by norm_num)) (up h_le_hyp_13106 (by norm_num))
  have h_step_hyp_30472 : bs ≤ G^[9] g :=
    hbs ▸ add (add (up h_le_hyp_3430 (by norm_num)) (up he (by norm_num))) (up two (by norm_num))
  have hB' : B ≤ G^[3] g := hB ▸ mul (up core_arithmetic_exists_lem_828 (by norm_num)) (mul h_le_hyp_724 (up h0 (by norm_num)))
  have h_step_hyp_43398 : G subsetLogPrice + g ≤ G^[13] g := add hgs' (up h0 (by norm_num))
  have h_step_hyp_25034 : G subsetLogPrice + g + 2 ≤ G^[14] g := add (up h_step_hyp_43398 le_rfl) (up two (by norm_num))
  have h_finrank_hyp_30 : G subsetLogPrice + g + 2 + bs ≤ G^[15] g := add h_step_hyp_25034 (up h_step_hyp_30472 (by norm_num))
  have h_eq_hyp_5182 : G subsetLogPrice + g + 2 + bs + 2 * B ≤ G^[16] g :=
    add h_finrank_hyp_30 (up (mul (up two (by norm_num)) hB') (by norm_num))
  have h_le_hyp_10116 : G subsetLogPrice + g + 2 + bs + 2 * B + a * g ≤ G^[17] g :=
    add h_eq_hyp_5182 (up (mul h_le_hyp_13106 (up h0 (by norm_num))) (by norm_num))
  have h_le_hyp_6174 : core_arithmetic_exists_lem_766 ≤ G^[18] g := h_eq_hyp_678 ▸ add h_le_hyp_10116 (up (mul he (up hB' (by norm_num))) (by norm_num))
  have three : 3 ≤ G^[2] g := add two (up one (by norm_num))
  have convexMeasureDef_106 : g + 3 ≤ G^[3] g := add (up h0 (by norm_num)) three
  have polynomial_rings_not_lem_24 : g + 2 ≤ G^[2] g := add (up h0 (by norm_num)) two
  have polynomial_rings_le_lem_1608 : d + (g + 3) ≤ G^[4] g := add (up core_arithmetic_exists_lem_828 (by norm_num)) convexMeasureDef_106
  have polynomial_rings_le_lem_1756 : d + (g + 3) + (g + 2) ≤ G^[5] g := add polynomial_rings_le_lem_1608 (up polynomial_rings_not_lem_24 (by norm_num))
  have polynomial_rings_le_lem_1080 : d + (g + 3) + (g + 2) + 2 ≤ G^[6] g := add polynomial_rings_le_lem_1756 (up two (by norm_num))
  have val_fld_6070 : d + (g + 3) + (g + 2) + 2 + 1 ≤ G^[7] g := add polynomial_rings_le_lem_1080 (up one (by norm_num))
  have hN' : N ≤ G^[19] g := hN.trans (add (up val_fld_6070 (by norm_num)) h_le_hyp_6174)
  exact (mul (app hN') (up h_step_hyp_30472 (by norm_num))).trans (hmono _ _ _ _ (by norm_num) le_rfl)

theorem polynomial_rings_le_lem_722 {a d t g e core_arithmetic_exists_lem_766 : ℕ} {J γ MatrixLinearNs618 CombinatoricsGraphNs392 : ℝ} (ha : a = g * (d * t * g + 1))
    (hg : 0 < g) (h_eq_hyp_678 : 1 ≤ core_arithmetic_exists_lem_766) (matrix_eq_zero_lem_168 : 0 < J) (hx : (d * γ + 1 / g) * J ≤ MatrixLinearNs618) :
    (d * (a * γ + t * g + e * (CombinatoricsGraphNs392 / J)) + 1 / core_arithmetic_exists_lem_766) * J ≤ a * MatrixLinearNs618 + e * (d * CombinatoricsGraphNs392) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have h_le_hyp_6174 : (1 : ℝ) ≤ core_arithmetic_exists_lem_766 := by exact_mod_cast h_eq_hyp_678
  have h_le_hyp_8424 : (a : ℝ) * (1 / g) = d * t * g + 1 := by
    rw [ha]
    push_cast
    field_simp
  have h_eq_hyp_9294 : (d : ℝ) * (e * (CombinatoricsGraphNs392 / J)) * J = e * (d * CombinatoricsGraphNs392) := by
    field_simp
  have hW : 1 / (core_arithmetic_exists_lem_766 : ℝ) * J ≤ J := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have hax := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α := ℝ) a)
  nlinarith

theorem core_arithmetic_le_lem_1650 {MatrixLinearNs1840 bs G' ρ J discrLogAbsDef_6 : ℝ} (hρ : 1 ≤ MatrixLinearNs1840 * ρ) (h_log_le_hyp_542 : 1 ≤ MatrixLinearNs1840) (hbs : 1 ≤ bs)
    (h : MatrixLinearNs1840 * bs ≤ G') (h_le_hyp_15032 : 1 ≤ discrLogAbsDef_6) (matrix_eq_zero_lem_168 : G' * discrLogAbsDef_6 ≤ J) :
    0 < ρ ∧ 1 ≤ J ∧ discrLogAbsDef_6 ≤ ρ * J ∧ bs ≤ ρ * J := by
  have h_lt_hyp_894 : 0 < ρ := by
    by_contra hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans h_log_le_hyp_542) (not_lt.mp hn)]
  have h_step_hyp_14326 : MatrixLinearNs1840 ≤ G' := (le_mul_of_one_le_right (zero_le_one.trans h_log_le_hyp_542) hbs).trans h
  have hG' : 1 ≤ G' := h_log_le_hyp_542.trans h_step_hyp_14326
  refine ⟨h_lt_hyp_894, (one_le_mul_of_one_le_of_one_le hG' h_le_hyp_15032).trans matrix_eq_zero_lem_168, ?_, ?_⟩
  · calc discrLogAbsDef_6 ≤ discrLogAbsDef_6 * (MatrixLinearNs1840 * ρ) := le_mul_of_one_le_right (zero_le_one.trans h_le_hyp_15032) hρ
      _ = MatrixLinearNs1840 * discrLogAbsDef_6 * ρ := by ring
      _ ≤ G' * discrLogAbsDef_6 * ρ := by gcongr
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _
  · calc bs ≤ bs * (MatrixLinearNs1840 * ρ) := le_mul_of_one_le_right (zero_le_one.trans hbs) hρ
      _ = MatrixLinearNs1840 * bs * ρ := by ring
      _ ≤ G' * ρ := by gcongr
      _ ≤ G' * discrLogAbsDef_6 * ρ := by gcongr; exact le_mul_of_one_le_right (zero_le_one.trans hG') h_le_hyp_15032
      _ ≤ J * ρ := by gcongr
      _ = ρ * J := mul_comm _ _

end Arithmetic2.CurveReduction.EffectiveForm.WittSubspaceNs584
