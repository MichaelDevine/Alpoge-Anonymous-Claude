module
public import Proofs.PolynomialRings.BinaryValuesBinaryPolynomial

@[expose] public section

noncomputable section
namespace Arithmetic2.Deduction.BinaryValues
open MvPolynomial

namespace PolynomialRingsNs2166

theorem polynomial_rings_eq_lem_4004 {lam : ℚ} {m m' : Fin 2 →₀ ℕ} (h : wt lam m = wt lam m') (h0 : m 0 = m' 0) :
    m = m' := by
  have h1 : (m 1 : ℚ) = m' 1 := by
    simp only [wt, h0] at h
    linarith
  have h_eq_hyp_8490 : m 1 = m' 1 := by exact_mod_cast h1
  ext i
  fin_cases i
  · exact h0
  · exact h_eq_hyp_8490

theorem coeff_eq_of_supp_lem_2 {f : BinaryPolynomial} {lam μ : ℚ} {m : Fin 2 →₀ ℕ} (hm : m ∈ f.support)
    (hw : wt lam m = μ) : (core_arithmetic_eq_lem_258 f lam μ).coeff (m 0) = f.coeff m := by
  rw [core_arithmetic_eq_lem_258, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro b hb artin_galois_exists_lem_376
    rw [Polynomial.coeff_monomial, ite_eq_right_iff]
    intro h
    rw [Finset.mem_filter] at hb
    exfalso
    exact artin_galois_exists_lem_376 (polynomial_rings_eq_lem_4004 (hb.2.trans hw.symm) h)
  · intro h
    exact absurd (Finset.mem_filter.2 ⟨hm, hw⟩) h

theorem supp_exists_of_coeff_lem_2 {f : BinaryPolynomial} {lam μ : ℚ} {n : ℕ}
    (h : (core_arithmetic_eq_lem_258 f lam μ).coeff n ≠ 0) : ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = n := by
  rw [core_arithmetic_eq_lem_258, Polynomial.finsetSum_coeff] at h
  obtain ⟨m, hm, coeff_ne_zero_of_val_lem⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mem_filter] at hm
  refine ⟨m, hm.1, hm.2, ?_⟩
  by_contra hn
  rw [Polynomial.coeff_monomial] at coeff_ne_zero_of_val_lem
  exact coeff_ne_zero_of_val_lem (by simp [hn])

theorem supp_exists_lem_12 {f : BinaryPolynomial} {lam μ : ℚ} (h : CoreArithmeticNs54 f lam μ) :
    ∃ m ∈ f.support, wt lam m = μ ∧ m 0 = (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree ∧
      ∀ m' ∈ f.support, wt lam m' = μ → m 0 ≤ m' 0 := by
  obtain ⟨m₀, hm₀, hw₀⟩ := h.2
  have hE : core_arithmetic_eq_lem_258 f lam μ ≠ 0 := by
    intro hE
    have h0 := coeff_eq_of_supp_lem_2 hm₀ hw₀
    rw [hE, Polynomial.coeff_zero] at h0
    exact (mem_support_iff.1 hm₀) h0.symm
  have hc : (core_arithmetic_eq_lem_258 f lam μ).coeff (core_arithmetic_eq_lem_258 f lam μ).natTrailingDegree ≠ 0 :=
    Polynomial.trailingCoeff_nonzero_iff_nonzero.2 hE
  obtain ⟨m, hm, hw, ht⟩ := supp_exists_of_coeff_lem_2 hc
  refine ⟨m, hm, hw, ht, fun m' hm' hw' => ?_⟩
  rw [ht]
  apply Polynomial.natTrailingDegree_le_of_ne_zero
  rw [coeff_eq_of_supp_lem_2 hm' hw']
  exact mem_support_iff.1 hm'

theorem polynomial_rings_eq_lem_630 (f : BinaryPolynomial) (z : ℚ × ℚ) :
    ((ev f z : ℚ) : ℝ) =
      ∑ m ∈ f.support, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := by
  rw [ev, eval_eq']
  push_cast
  simp [Fin.prod_univ_two]

theorem matrix_linear_eq_lem_150 {u v κ : ℝ} {lam : ℚ} {i j t s : ℕ} (hu : 0 < u) (core_arithmetic_eq_lem_15176 : 1 ≤ v) (h_le_hyp_5262 : 0 ≤ κ)
    (h_le_hyp_2576 : κ ≤ 1) (h_mem_hyp_3272 : u ≤ κ * v ^ (lam : ℝ)) (core_arithmetic_le_of_exp_norm_lem : t < i)
    (hw : (i : ℚ) * lam + j ≤ t * lam + s) : u ^ i * v ^ j ≤ κ * (u ^ t * v ^ s) := by
  have abs_sum_le_lem_246 : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, i = t + (n + 1) := ⟨i - t - 1, by omega⟩
  have h1 : u ^ (n + 1) ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hu.le h_mem_hyp_3272 _
  have h2 : κ ^ (n + 1) ≤ κ := pow_le_of_le_one h_le_hyp_5262 h_le_hyp_2576 (by omega)
  have h3 : (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j ≤ v ^ s := by
    rw [← Real.rpow_mul_natCast abs_sum_le_lem_246.le, ← Real.rpow_natCast v j, ← Real.rpow_add abs_sum_le_lem_246,
      ← Real.rpow_natCast v s]
    apply Real.rpow_le_rpow_of_exponent_le core_arithmetic_eq_lem_15176
    have h4 : lam * ((n + 1 : ℕ) : ℚ) + j ≤ s := by
      push_cast at hw ⊢
      linarith
    exact_mod_cast h4
  have h_eq_zero_hyp_56 : 0 ≤ v ^ j := pow_nonneg abs_sum_le_lem_246.le _
  have h_step_hyp_914 : 0 ≤ (v ^ (lam : ℝ)) ^ (n + 1) := pow_nonneg (Real.rpow_nonneg abs_sum_le_lem_246.le _) _
  have h5 : u ^ (n + 1) * v ^ j ≤ κ * v ^ s :=
    calc u ^ (n + 1) * v ^ j ≤ κ ^ (n + 1) * (v ^ (lam : ℝ)) ^ (n + 1) * v ^ j :=
          mul_le_mul_of_nonneg_right h1 h_eq_zero_hyp_56
      _ = κ ^ (n + 1) * ((v ^ (lam : ℝ)) ^ (n + 1) * v ^ j) := by ring
      _ ≤ κ ^ (n + 1) * v ^ s := mul_le_mul_of_nonneg_left h3 (pow_nonneg h_le_hyp_5262 _)
      _ ≤ κ * v ^ s := mul_le_mul_of_nonneg_right h2 (pow_nonneg abs_sum_le_lem_246.le _)
  calc u ^ (t + (n + 1)) * v ^ j = u ^ t * (u ^ (n + 1) * v ^ j) := by ring
    _ ≤ u ^ t * (κ * v ^ s) := mul_le_mul_of_nonneg_left h5 (pow_nonneg hu.le _)
    _ = κ * (u ^ t * v ^ s) := by ring

theorem polynomial_rings_le_lem_430 {u v δ : ℝ} {t j s : ℕ} (hu : 0 ≤ u) (core_arithmetic_eq_lem_15176 : 1 ≤ v) (hδ : 0 ≤ δ)
    (h_le_hyp_8316 : 1 ≤ δ * v) (hjs : j < s) : u ^ t * v ^ j ≤ δ * (u ^ t * v ^ s) := by
  have h_eq_zero_hyp_56 : 0 ≤ v ^ j := pow_nonneg (by linarith) _
  have h1 : v ^ j ≤ δ * v ^ s :=
    calc v ^ j ≤ (δ * v) * v ^ j := le_mul_of_one_le_left h_eq_zero_hyp_56 h_le_hyp_8316
      _ = δ * v ^ (j + 1) := by ring
      _ ≤ δ * v ^ s := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ core_arithmetic_eq_lem_15176 hjs) hδ
  calc u ^ t * v ^ j ≤ u ^ t * (δ * v ^ s) := mul_le_mul_of_nonneg_left h1 (pow_nonneg hu _)
    _ = δ * (u ^ t * v ^ s) := by ring

theorem core_arithmetic_le_lem_80 {u v A : ℝ} {h_step_hyp_60558 : ℚ} {i j t s : ℕ} (hu : 0 < u) (core_arithmetic_eq_lem_15176 : 1 ≤ v) (hA : 1 ≤ A)
    (h_abs_le_hyp_170 : A * v ^ (h_step_hyp_60558 : ℝ) ≤ u) (core_arithmetic_le_of_exp_norm_lem : i < t) (hj : (j : ℚ) ≤ s + h_step_hyp_60558 * (t - i)) :
    A * (u ^ i * v ^ j) ≤ u ^ t * v ^ s := by
  have abs_sum_le_lem_246 : 0 < v := by linarith
  obtain ⟨n, rfl⟩ : ∃ n, t = i + (n + 1) := ⟨t - i - 1, by omega⟩
  have hw : 0 ≤ v ^ (h_step_hyp_60558 : ℝ) := Real.rpow_nonneg abs_sum_le_lem_246.le _
  have h1 : A * (v ^ (h_step_hyp_60558 : ℝ)) ^ (n + 1) ≤ u ^ (n + 1) :=
    calc A * (v ^ (h_step_hyp_60558 : ℝ)) ^ (n + 1) ≤ A ^ (n + 1) * (v ^ (h_step_hyp_60558 : ℝ)) ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hA (by omega)) (pow_nonneg hw _)
      _ = (A * v ^ (h_step_hyp_60558 : ℝ)) ^ (n + 1) := by ring
      _ ≤ u ^ (n + 1) := pow_le_pow_left₀ (mul_nonneg (by linarith) hw) h_abs_le_hyp_170 _
  have h2 : v ^ j ≤ v ^ s * (v ^ (h_step_hyp_60558 : ℝ)) ^ (n + 1) := by
    rw [← Real.rpow_mul_natCast abs_sum_le_lem_246.le, ← Real.rpow_natCast v j, ← Real.rpow_natCast v s,
      ← Real.rpow_add abs_sum_le_lem_246]
    apply Real.rpow_le_rpow_of_exponent_le core_arithmetic_eq_lem_15176
    have h3 : (j : ℚ) ≤ s + h_step_hyp_60558 * ((n + 1 : ℕ) : ℚ) := by
      push_cast at hj ⊢
      linarith
    exact_mod_cast h3
  have hui : 0 ≤ u ^ i := pow_nonneg hu.le _
  have hvs : 0 ≤ v ^ s := pow_nonneg abs_sum_le_lem_246.le _
  calc A * (u ^ i * v ^ j) ≤ A * (u ^ i * (v ^ s * (v ^ (h_step_hyp_60558 : ℝ)) ^ (n + 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hui) (by linarith)
    _ = u ^ i * v ^ s * (A * (v ^ (h_step_hyp_60558 : ℝ)) ^ (n + 1)) := by ring
    _ ≤ u ^ i * v ^ s * u ^ (n + 1) := mul_le_mul_of_nonneg_left h1 (mul_nonneg hui hvs)
    _ = u ^ (i + (n + 1)) * v ^ s := by ring

def zmod_eq_of_measurable_lem_2 (lam h_step_hyp_60558 : ℚ) (κ A c : ℝ) : Set (ℚ × ℚ) :=
  {z | 0 < z.1 ∧ (z.1 : ℝ) ≤ κ * (z.2 : ℝ) ^ (lam : ℝ) ∧ c < (z.2 : ℝ) ∧
    A * (z.2 : ℝ) ^ (h_step_hyp_60558 : ℝ) ≤ z.1}

theorem polynomial_rings_le_of_supp_lem_4 {f : BinaryPolynomial} {lam h_step_hyp_60558 : ℚ} {m₀ : Fin 2 →₀ ℕ} (hm₀ : m₀ ∈ f.support)
    (htop : ∀ m ∈ f.support, wt lam m ≤ wt lam m₀)
    (hleft : ∀ m ∈ f.support, m 0 < m₀ 0 → (m 1 : ℚ) ≤ m₀ 1 + h_step_hyp_60558 * (m₀ 0 - m 0)) :
    ∃ κ C : ℝ, 0 < κ ∧ 1 ≤ C ∧ ∀ A c : ℝ, C ≤ A → C ≤ c → IsIdealLinIndepPrimeExistsPred f (zmod_eq_of_measurable_lem_2 lam h_step_hyp_60558 κ A c) := by
  have hc₀ : f.coeff m₀ ≠ 0 := mem_support_iff.1 hm₀
  set a : ℝ := |(f.coeff m₀ : ℝ)| with h_step_hyp_7092
  have ha : 0 < a := abs_pos.2 (by exact_mod_cast hc₀)
  set M : ℝ := ∑ m ∈ f.support, |(f.coeff m : ℝ)| with h_step_hyp_46418
  have haM : a ≤ M :=
    Finset.single_le_sum (f := fun m => |(f.coeff m : ℝ)|) (fun m _ => abs_nonneg _) hm₀
  have hM : 0 < M := ha.trans_le haM
  set δ : ℝ := a / (2 * M) with h_step_hyp_17576
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [h_step_hyp_17576, div_le_one (by positivity)]
    linarith
  have h_le_hyp_9014 : δ * M = a / 2 := by
    rw [h_step_hyp_17576]
    field_simp
  refine ⟨δ, δ⁻¹, hδ, (one_le_inv₀ hδ).2 hδ1, fun A c hA hc => ?_⟩
  refine ⟨|f.coeff m₀| / 2, by positivity, fun z hz m hm => ?_⟩
  obtain ⟨matrix_linear_eq_lem_13028, h_step_hyp_61178, deriv_card_coeff_prop_lem, h_mem_hyp_1534⟩ := hz
  have val_fld_5610 : 1 ≤ δ⁻¹ := (one_le_inv₀ hδ).2 hδ1
  have hv1 : 1 ≤ (z.2 : ℝ) := by linarith
  have abs_sum_le_lem_246 : 0 < (z.2 : ℝ) := by linarith
  have hu : 0 < (z.1 : ℝ) := by exact_mod_cast matrix_linear_eq_lem_13028
  have h_le_hyp_8316 : 1 ≤ δ * (z.2 : ℝ) := by
    have h := mul_le_mul_of_nonneg_left (hc.trans deriv_card_coeff_prop_lem.le) hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have h_mvpoly_poly_ne_zero_hyp_20 : 1 ≤ δ * A := by
    have h := mul_le_mul_of_nonneg_left hA hδ.le
    rwa [mul_inv_cancel₀ hδ.ne'] at h
  have hA1 : 1 ≤ A := val_fld_5610.trans hA
  set P : ℝ := (z.1 : ℝ) ^ m₀ 0 * (z.2 : ℝ) ^ m₀ 1 with h_step_hyp_30688
  have h_finrank_submodule_eq_hyp_2 : ∀ m : Fin 2 →₀ ℕ, 0 ≤ (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 :=
    fun m => mul_nonneg (pow_nonneg hu.le _) (pow_nonneg abs_sum_le_lem_246.le _)
  have hP : 0 ≤ P := h_finrank_submodule_eq_hyp_2 m₀
  have h_step_hyp_47216 : ∀ m ∈ f.support, m ≠ m₀ → (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ δ * P := by
    intro m hm coeff_ne_zero_of_val_lem
    have hw := htop m hm
    simp only [wt] at hw
    have hmono := h_finrank_submodule_eq_hyp_2 m
    rcases lt_trichotomy (m 0) (m₀ 0) with h | h | h
    · have h1 := core_arithmetic_le_lem_80 hu hv1 hA1 h_mem_hyp_1534 h (hleft m hm h)
      calc (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1
          ≤ (δ * A) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) := le_mul_of_one_le_left hmono h_mvpoly_poly_ne_zero_hyp_20
        _ = δ * (A * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)) := by ring
        _ ≤ δ * P := mul_le_mul_of_nonneg_left h1 hδ.le
    · have h1 : (m 1 : ℚ) ≤ m₀ 1 := by
        rw [h] at hw
        linarith
      have h_eq_hyp_8490 : m 1 ≤ m₀ 1 := by exact_mod_cast h1
      have h2 : m 1 < m₀ 1 := by
        refine lt_of_le_of_ne h_eq_hyp_8490 fun h3 => coeff_ne_zero_of_val_lem ?_
        ext i
        fin_cases i
        · exact h
        · exact h3
      rw [h]
      exact polynomial_rings_le_lem_430 hu.le hv1 hδ.le h_le_hyp_8316 h2
    · exact matrix_linear_eq_lem_150 hu hv1 hδ.le hδ1 h_step_hyp_61178 h hw
  have core_arithmetic_eq_lem_7230 : ∀ m ∈ f.support, (z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1 ≤ P := by
    intro m hm
    by_cases coeff_ne_zero_of_val_lem : m = m₀
    · rw [coeff_ne_zero_of_val_lem]
    · exact (h_step_hyp_47216 m hm coeff_ne_zero_of_val_lem).trans (mul_le_of_le_one_left hP hδ1)
  set R : ℝ := ∑ m ∈ f.support.erase m₀, (f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)
    with h_step_hyp_48382
  have hR : |R| ≤ δ * M * P := by
    calc |R| ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ) * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)| * (δ * P) := by
          apply Finset.sum_le_sum
          intro m hm
          obtain ⟨coeff_ne_zero_of_val_lem, hm'⟩ := Finset.mem_erase.1 hm
          rw [abs_mul, abs_of_nonneg (h_finrank_submodule_eq_hyp_2 m)]
          exact mul_le_mul_of_nonneg_left (h_step_hyp_47216 m hm' coeff_ne_zero_of_val_lem) (abs_nonneg _)
      _ = (∑ m ∈ f.support.erase m₀, |(f.coeff m : ℝ)|) * (δ * P) := by rw [Finset.sum_mul]
      _ ≤ M * (δ * P) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ => abs_nonneg _)
      _ = δ * M * P := by ring
  have hF : ((ev f z : ℚ) : ℝ) = (f.coeff m₀ : ℝ) * P + R := by
    rw [polynomial_rings_eq_lem_630, ← Finset.add_sum_erase _ _ hm₀]
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : a / 2 * P ≤ |((ev f z : ℚ) : ℝ)| := by
    have h1 := abs_add_le ((f.coeff m₀ : ℝ) * P + R) (-R)
    rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_nonneg hP] at h1
    rw [hF]
    have h2 : a * P - δ * M * P = a / 2 * P := by rw [h_le_hyp_9014]; ring
    linarith
  have key :
      |(f.coeff m₀ : ℝ)| / 2 * (|(z.1 : ℝ)| ^ m 0 * |(z.2 : ℝ)| ^ m 1) ≤ |((ev f z : ℚ) : ℝ)| := by
    rw [abs_of_pos hu, abs_of_pos abs_sum_le_lem_246]
    calc |(f.coeff m₀ : ℝ)| / 2 * ((z.1 : ℝ) ^ m 0 * (z.2 : ℝ) ^ m 1) ≤ a / 2 * P :=
          mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_7230 m hm) (by positivity)
      _ ≤ |((ev f z : ℚ) : ℝ)| := polynomial_rings_le_of_mvpoly_poly_lem_152
  exact_mod_cast key

end PolynomialRingsNs2166

end Arithmetic2.Deduction.BinaryValues
