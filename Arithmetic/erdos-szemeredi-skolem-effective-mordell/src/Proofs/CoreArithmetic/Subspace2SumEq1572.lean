module
public import Proofs.MatrixLinear.Subspace2FinrankExpNorm

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

variable {A : ℕ → ℕ → ℕ → ℕ → ℕ}

theorem sum_eq_lem_1572 {F : Type} [Field F] (σ : F →+* ℂ) {n : ℕ} (α : Fin n → F) (x : Fin n → ℤ) :
    σ (∑ i, α i * (x i : F)) = ∑ i, σ (α i) * (x i : ℂ) := by
  simp [map_sum, map_mul, map_intCast]

theorem sum_eq_lem_1080 (hL : FinrankExpNormStruct2) (hB : AbsStruct104) (d t : ℕ) : AbelianHeightsStruct78 1 d t d := by
  intro F _ _ hd σ α x coeff_ne_zero_of_val_lem
  have hsum : ∑ i, σ (α i) * (x i : ℂ) = σ (α 0) * (x 0 : ℂ) := Fin.sum_univ_one _
  rw [hsum] at coeff_ne_zero_of_val_lem ⊢
  have hα : α 0 ≠ 0 := by intro h; apply coeff_ne_zero_of_val_lem; simp [h]
  have hx0 : x 0 ≠ 0 := by intro h; apply coeff_ne_zero_of_val_lem; simp [h]
  have hx : x ≠ 0 := fun h => hx0 (by simp [h])
  have hs1 : 1 ≤ absDef_380 x := hB.2 1 x hx
  obtain ⟨_, h_log_height_hyp_10⟩ := hB.1 F 1 α
  have h_step_hyp_62280 := hL F σ (α 0) hα
  rw [hd] at h_step_hyp_62280
  have abelianHeightsDef_556 : (![α 0] : Fin 1 → F) = α := by ext i; fin_cases i; rfl
  rw [abelianHeightsDef_556] at h_step_hyp_62280
  have h_norm_le_hyp_138 : (1 : ℝ) ≤ ‖((x 0 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hx0
  have he0 : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
  have deriv_coeff_nat_deg_le_lem_6 : absDef_380 x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1))) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by push_cast; linarith)
  have hD : 0 ≤ formHeight α := (hB.1 F 1 α).1
  have hdm : (d : ℝ) * formHeight α ≤ (d : ℝ) * discrLogAbsDef_12 α :=
    mul_le_mul_of_nonneg_left (show formHeight α ≤ discrLogAbsDef_12 α by linarith) (Nat.cast_nonneg d)
  have matrix_linear_eq_lem_5150 : Real.exp (-((d : ℝ) * discrLogAbsDef_12 α)) ≤ Real.exp (-((d : ℝ) * formHeight α)) :=
    Real.exp_le_exp.mpr (by linarith)
  rw [norm_mul]
  calc Real.exp (-((d : ℝ) * discrLogAbsDef_12 α)) * absDef_380 x ^ (-(((1 : ℕ) : ℝ) - 1 + 1 / ((t : ℝ) + 1)))
      ≤ Real.exp (-((d : ℝ) * discrLogAbsDef_12 α)) * 1 := by gcongr
    _ ≤ Real.exp (-((d : ℝ) * formHeight α)) := by rw [mul_one]; exact matrix_linear_eq_lem_5150
    _ ≤ ‖σ (α 0)‖ := h_step_hyp_62280
    _ ≤ ‖σ (α 0)‖ * ‖((x 0 : ℤ) : ℂ)‖ := le_mul_of_one_le_right (norm_nonneg _) h_norm_le_hyp_138

theorem core_arithmetic_prop_lem_3314 (hQ : IsWittSubspaceLePred64 A) (hL : FinrankExpNormStruct2) (hC : LogSumStruct4) (hE : LogSumStruct6)
    (hF : LinIndepNormSumStruct) (hB : AbsStruct104) (m d t : ℕ) (ih : AbelianHeightsStruct78 (m + 1) d t (absDef_328 A (m + 1) d t)) :
    AbelianHeightsStruct78 (m + 2) d t (absDef_328 A (m + 2) d t) := by
  intro F _ _ hd σ α x coeff_ne_zero_of_val_lem
  have h_step_hyp_54040 : absDef_328 A (m + 2) d t =
      max (d * (m + 3 + A (m + 2) (m + 3) d t)) (absDef_328 A (m + 1) d t * (2 + A (m + 2) (m + 3) d t)) := rfl
  set Q : ℕ := A (m + 2) (m + 3) d t with h_step_hyp_55996
  set a' : ℕ := absDef_328 A (m + 1) d t with ha'
  set e : ℝ := 1 / ((t : ℝ) + 1) with he
  have he0 : 0 ≤ e := by positivity
  have hx : x ≠ 0 := by rintro rfl; simp at coeff_ne_zero_of_val_lem
  have hs1 : 1 ≤ absDef_380 x := hB.2 _ x hx
  obtain ⟨hα0, h_log_height_hyp_10⟩ := hB.1 F _ α
  set hh := discrLogAbsDef_12 α with h_step_hyp_32114
  have h_step_hyp_26740 : 1 ≤ hh := by linarith
  obtain ⟨i₀, hi₀⟩ : ∃ i, α i ≠ 0 := by
    by_contra h; push_neg at h; apply coeff_ne_zero_of_val_lem; simp [h]
  obtain ⟨hind, h_step_hyp_54608, mvpoly_poly_tot_deg_le_lem_206⟩ := hF F (m + 2) α i₀ hi₀
  set MatrixLinearNs618 := ‖∑ i, σ (α i) * (x i : ℂ)‖ with h_le_hyp_5122
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h_step_hyp_4904 : 0 ≤ ((m + 2 : ℕ) : ℝ) - 1 + e := by push_cast; linarith
  have hpowle : absDef_380 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hs1 (by linarith)
  have h_le_hyp_10554 : (0 : ℝ) ≤ (absDef_328 A (m + 2) d t : ℝ) * hh := by positivity
  by_cases h_step_hyp_47216 : absDef_380 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ MatrixLinearNs618
  · have h_exp_le_hyp_80 : Real.exp (-((absDef_328 A (m + 2) d t : ℝ) * hh)) ≤ 1 := by
      rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by linarith)
    calc Real.exp (-((absDef_328 A (m + 2) d t : ℝ) * hh)) * absDef_380 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ 1 * absDef_380 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) := by gcongr
      _ ≤ MatrixLinearNs618 := by rw [one_mul]; exact h_step_hyp_47216
  push_neg at h_step_hyp_47216
  have h_le_hyp_14388 : ∏ i : Fin (m + 2), ‖∑ j : Fin (m + 2), σ (matrixLinearDef_740 α (matrixLinearDef_1462 i₀ i) j) * (x j : ℂ)‖ ≤
      absDef_380 x ^ (-e) := by
    calc _ ≤ MatrixLinearNs618 * absDef_380 x ^ (m + 2 - 1) := mvpoly_poly_tot_deg_le_lem_206 σ x
      _ ≤ absDef_380 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) * absDef_380 x ^ (m + 2 - 1) :=
          mul_le_mul_of_nonneg_right h_step_hyp_47216.le (by positivity)
      _ = absDef_380 x ^ (-e) := by
          rw [show m + 2 - 1 = m + 1 from rfl, ← Real.rpow_natCast, ← Real.rpow_add (by linarith)]
          congr 1; push_cast; ring
  by_cases h_eq_hyp_6070 : (Q : ℝ) * discrLogAbsDef_8 (matrixLinearDef_740 α) < Real.log (absDef_380 x)
  · obtain ⟨y, hy0, hyx, h_step_hyp_50376⟩ :=
      hQ (m + 2) (m + 3) d t (by omega) F hd σ (matrixLinearDef_740 α) (matrixLinearDef_1462 i₀) hind x hx h_le_hyp_14388 h_eq_hyp_6070
    rw [h_step_hyp_54608] at h_step_hyp_50376
    obtain ⟨α', x', hsum', h_le_hyp_14334, hα'⟩ := hE F (m + 1) α y x hy0 hyx
    have zmodDef_48 : ∑ i, σ (α' i) * (x' i : ℂ) = ∑ i, σ (α i) * (x i : ℂ) := by
      rw [← sum_eq_lem_1572, ← sum_eq_lem_1572, hsum']
    have hne' : ∑ i, σ (α' i) * (x' i : ℂ) ≠ 0 := zmodDef_48 ▸ coeff_ne_zero_of_val_lem
    have hx' : x' ≠ 0 := by rintro rfl; simp at hne'
    have h_ne_zero_hyp_1010 : 1 ≤ absDef_380 x' := hB.2 _ x' hx'
    have key := ih F hd σ α' x' hne'
    rw [zmodDef_48] at key
    refine le_trans ?_ key
    obtain ⟨_, h_step_hyp_46844⟩ := hB.1 F _ α'
    have hy1 : 1 ≤ absDef_380 y := hB.2 _ y hy0
    have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have h_step_hyp_55360 : Real.log (2 * absDef_380 y) = Real.log 2 + Real.log (absDef_380 y) :=
      Real.log_mul (by norm_num) (by linarith)
    have hhh' : discrLogAbsDef_12 α' ≤ (2 + (Q : ℝ)) * hh := by
      have hdiff : discrLogAbsDef_12 α' = hh + (formHeight α' - formHeight α) := by simp only [h_step_hyp_32114, discrLogAbsDef_12]; ring
      rw [hdiff]
      have h_step_hyp_16638 : (0 : ℝ) ≤ Q * hh := by positivity
      nlinarith
    have hmax : (a' : ℝ) * (2 + Q) ≤ absDef_328 A (m + 2) d t := by
      rw [h_step_hyp_54040]; exact_mod_cast le_max_right _ _
    have matrix_linear_eq_lem_5150 : Real.exp (-((absDef_328 A (m + 2) d t : ℝ) * hh)) ≤ Real.exp (-((a' : ℝ) * discrLogAbsDef_12 α')) := by
      apply Real.exp_le_exp.mpr
      have h1 : (a' : ℝ) * discrLogAbsDef_12 α' ≤ (a' : ℝ) * ((2 + Q) * hh) :=
        mul_le_mul_of_nonneg_left hhh' (by positivity)
      have h2 : (a' : ℝ) * (2 + Q) * hh ≤ (absDef_328 A (m + 2) d t : ℝ) * hh :=
        mul_le_mul_of_nonneg_right hmax (by linarith)
      nlinarith
    have deriv_coeff_nat_deg_le_lem_6 : absDef_380 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ absDef_380 x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) := by
      calc absDef_380 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e)) ≤ absDef_380 x ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_exponent_le hs1 (by push_cast; linarith)
        _ ≤ absDef_380 x' ^ (-(((m + 1 : ℕ) : ℝ) - 1 + e)) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) h_le_hyp_14334 (by push_cast; linarith)
    exact mul_le_mul matrix_linear_eq_lem_5150 deriv_coeff_nat_deg_le_lem_6 (by positivity) (by positivity)
  · push_neg at h_eq_hyp_6070
    rw [h_step_hyp_54608] at h_eq_hyp_6070
    have hβ : (∑ i, α i * (x i : F)) ≠ 0 := by
      intro h; apply coeff_ne_zero_of_val_lem; rw [← sum_eq_lem_1572, h, map_zero]
    have h_step_hyp_62280 := hL F σ _ hβ
    rw [sum_eq_lem_1572, hd] at h_step_hyp_62280
    have h_step_hyp_35444 := hC F (m + 2) α x hx
    have h_card_le_hyp_258 : Real.log (((m + 2 : ℕ) : ℝ) * absDef_380 x) =
        Real.log ((m + 2 : ℕ) : ℝ) + Real.log (absDef_380 x) := Real.log_mul (by positivity) (by linarith)
    rw [h_card_le_hyp_258] at h_step_hyp_35444
    have h_log_le_hyp_546 : Real.log ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) :=
      (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h_le_hyp_5840 : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) * hh := le_mul_of_one_le_right (by positivity) h_step_hyp_26740
    have hmax : ((d * (m + 3 + Q) : ℕ) : ℝ) ≤ absDef_328 A (m + 2) d t := by
      rw [h_step_hyp_54040]; exact_mod_cast le_max_left _ _
    push_cast at hmax h_log_le_hyp_546 h_le_hyp_5840 h_step_hyp_35444
    have h1 : formHeight ![∑ i, α i * (x i : F)] ≤ ((m : ℝ) + 3 + Q) * hh := by nlinarith
    have hb : (d : ℝ) * formHeight ![∑ i, α i * (x i : F)] ≤ (absDef_328 A (m + 2) d t : ℝ) * hh := by
      calc (d : ℝ) * formHeight ![∑ i, α i * (x i : F)] ≤ d * (((m : ℝ) + 3 + Q) * hh) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (d * ((m : ℝ) + 3 + Q)) * hh := by ring
        _ ≤ (absDef_328 A (m + 2) d t : ℝ) * hh := mul_le_mul_of_nonneg_right hmax (by linarith)
    calc Real.exp (-((absDef_328 A (m + 2) d t : ℝ) * hh)) * absDef_380 x ^ (-(((m + 2 : ℕ) : ℝ) - 1 + e))
        ≤ Real.exp (-((absDef_328 A (m + 2) d t : ℝ) * hh)) * 1 := by gcongr
      _ ≤ Real.exp (-((d : ℝ) * formHeight ![∑ i, α i * (x i : F)])) := by
          rw [mul_one]; exact Real.exp_le_exp.mpr (by linarith)
      _ ≤ MatrixLinearNs618 := h_step_hyp_62280

theorem core_arithmetic_prop_lem_642 (hQ : IsWittSubspaceLePred64 A) (hL : FinrankExpNormStruct2) (hC : LogSumStruct4) (hE : LogSumStruct6)
    (hF : LinIndepNormSumStruct) (hB : AbsStruct104) : IsWittSubspaceEqPred998 (absDef_328 A) := by
  intro n d t
  cases n with
  | zero => intro F _ _ _ σ α x coeff_ne_zero_of_val_lem; simp at coeff_ne_zero_of_val_lem
  | succ m =>
    induction m with
    | zero => exact sum_eq_lem_1080 hL hB d t
    | succ m ih => exact core_arithmetic_prop_lem_3314 hQ hL hC hE hF hB m d t ih

end Arithmetic2.Roth.Subspace2
