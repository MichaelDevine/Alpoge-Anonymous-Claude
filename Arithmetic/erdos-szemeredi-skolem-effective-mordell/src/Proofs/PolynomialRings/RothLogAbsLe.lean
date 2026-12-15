module
public import Proofs.PolynomialRings.RothAbsLeMvpoly
public import Proofs.PolynomialRings.RothLogNeZero
public import Proofs.PolynomialRings.RothPolynomialRingsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial

theorem log_abs_le_lem_170 {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hy : 0 < y)
    (hu : wittSubspaceDef_428 a₀ y m * IsProdLePred4 a₀ y m = y.natAbs) (hc : IsProdLePred4 a₀ y m ∣ a₀.natAbs) :
    Real.log y - Real.log |(a₀ : ℝ)| ≤ artinGaloisDef (wittSubspaceDef_428 a₀ y m : ℤ) := by
  have h_lt_hyp_434 : (0 : ℝ) < y := by exact_mod_cast hy
  have log_height_abs_le_lem : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hyR : ((wittSubspaceDef_428 a₀ y m : ℕ) : ℝ) * (IsProdLePred4 a₀ y m : ℕ) = y := by
    rw [← Nat.cast_mul, hu, log_height_abs_le_lem, abs_of_pos h_lt_hyp_434]
  have hc1 : IsProdLePred4 a₀ y m ≤ a₀.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr ha) hc
  have h_abs_le_hyp_30 : ((IsProdLePred4 a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← log_height_abs_le_lem]
    exact_mod_cast hc1
  have hcpos : 0 < ((IsProdLePred4 a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (IsProdLePred4 a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, mul_zero] at hyR
      exact absurd hyR h_lt_hyp_434.ne
    · exact_mod_cast h0
  have h_lt_hyp_156 : 0 < ((wittSubspaceDef_428 a₀ y m : ℕ) : ℝ) := by
    rcases Nat.eq_zero_or_pos (wittSubspaceDef_428 a₀ y m) with h0 | h0
    · rw [h0, Nat.cast_zero, zero_mul] at hyR
      exact absurd hyR h_lt_hyp_434.ne
    · exact_mod_cast h0
  have hu1 : (1 : ℝ) ≤ ((wittSubspaceDef_428 a₀ y m : ℕ) : ℝ) := by
    have : 0 < wittSubspaceDef_428 a₀ y m := by exact_mod_cast h_lt_hyp_156
    exact_mod_cast this
  have hlu : artinGaloisDef (wittSubspaceDef_428 a₀ y m : ℤ) = Real.log ((wittSubspaceDef_428 a₀ y m : ℕ) : ℝ) := by
    rw [artinGaloisDef, Int.cast_natCast, abs_of_pos h_lt_hyp_156, max_eq_right hu1]
  have h_step_hyp_21018 : Real.log y = Real.log ((wittSubspaceDef_428 a₀ y m : ℕ) : ℝ) + Real.log ((IsProdLePred4 a₀ y m : ℕ) : ℝ) := by
    rw [← Real.log_mul h_lt_hyp_156.ne' hcpos.ne', hyR]
  have hlc : Real.log ((IsProdLePred4 a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log hcpos h_abs_le_hyp_30
  rw [hlu]
  linarith

theorem log_abs_le_lem_172 {a₀ y m : ℤ} (ha : a₀ ≠ 0) (hm : m ≠ 0) (hs : prodDef_60 a₀ y m ∣ m.natAbs)
    (hq : m.natAbs / prodDef_60 a₀ y m ∣ a₀.natAbs) :
    Real.log |(m : ℝ)| - Real.log |(a₀ : ℝ)| ≤ Real.log (prodDef_60 a₀ y m) := by
  have log_height_abs_le_lem : ∀ v : ℤ, ((v.natAbs : ℕ) : ℝ) = |(v : ℝ)| := fun v => by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hm0 : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  have ha0 : 0 < a₀.natAbs := Int.natAbs_pos.mpr ha
  have h_lt_hyp_1232 : 0 < prodDef_60 a₀ y m := Nat.pos_of_dvd_of_pos hs hm0
  have h_mem_hyp_2086 : 0 < m.natAbs / prodDef_60 a₀ y m := Nat.pos_of_dvd_of_pos hq ha0
  have h_step_hyp_16228 : ((prodDef_60 a₀ y m : ℕ) : ℝ) * ((m.natAbs / prodDef_60 a₀ y m : ℕ) : ℝ) = |(m : ℝ)| := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hs, log_height_abs_le_lem]
  have h_abs_le_hyp_238 : ((m.natAbs / prodDef_60 a₀ y m : ℕ) : ℝ) ≤ |(a₀ : ℝ)| := by
    rw [← log_height_abs_le_lem]
    exact_mod_cast Nat.le_of_dvd ha0 hq
  have h_lt_hyp_96 : (0 : ℝ) < (prodDef_60 a₀ y m : ℕ) := by exact_mod_cast h_lt_hyp_1232
  have h_lt_hyp_1562 : (0 : ℝ) < ((m.natAbs / prodDef_60 a₀ y m : ℕ) : ℝ) := by exact_mod_cast h_mem_hyp_2086
  have h1 : Real.log |(m : ℝ)| = Real.log ((prodDef_60 a₀ y m : ℕ) : ℝ) + Real.log ((m.natAbs / prodDef_60 a₀ y m : ℕ) : ℝ) := by
    rw [← h_step_hyp_16228, Real.log_mul h_lt_hyp_96.ne' h_lt_hyp_1562.ne']
  have h2 : Real.log ((m.natAbs / prodDef_60 a₀ y m : ℕ) : ℝ) ≤ Real.log |(a₀ : ℝ)| := Real.log_le_log h_lt_hyp_1562 h_abs_le_hyp_238
  linarith

set_option maxHeartbeats 400000 in
theorem polynomial_rings_exists_lem_686 : IsMatrixLinearEqPred860 := by
  intro hM hS hT hE hFG h_step_hyp_60552 n d k r K h e t₀ J₀ Q κ β _ hG hN hC F hF h_step_hyp_35516 x y hx hy hxy hxH h_eq_hyp_1518 hm h_step_hyp_32638
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, polynomial_rings_eq_of_mvpoly_poly_lem_288 F 1 0 = a₀ := ⟨_, rfl⟩
  obtain ⟨m, h_finrank_le_hyp_74⟩ : ∃ m : ℤ, polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y = m := ⟨_, rfl⟩
  have h_ne_zero_hyp_228 : a₀ ≠ 0 := ha₀ ▸ h_step_hyp_35516
  have hm' : m ≠ 0 := h_finrank_le_hyp_74 ▸ hm
  by_contra hcon
  push Not at hcon
  rw [h_finrank_le_hyp_74] at hcon
  have hG' := hG
  obtain ⟨hh, ht₀, witt_subspace_eq_lem_1574, core_arithmetic_le_lem_1142, _, hhk, h_step_hyp_19074, hdk, hrk, h_mem_hyp_4110, hdt, norm_le_lem_480, _, h_step_hyp_50636, h_step_hyp_25318, _⟩ := hG'
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have core_arithmetic_eq_lem_1694 : 2 ≤ k := by omega
  have h_step_hyp_31932 : d ≤ k := by omega
  have h_le_hyp_15350 : r ^ 2 + 1 ≤ k := by linarith
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have h_le_hyp_14672 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  have h_le_hyp_1404 : ((K : ℝ) + e) ≤ k := by exact_mod_cast h_step_hyp_19074
  have h_le_hyp_3282 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast witt_subspace_eq_lem_1574
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact h_step_hyp_35516 (by simp [polynomial_rings_eq_of_mvpoly_poly_lem_288])
  have val_fld_5668 : 1 ≤ PolynomialRingsNs2010 F := supp_le_of_mvpoly_poly_lem_18 hF0
  obtain ⟨polynomialRingsDef_94, h_step_hyp_27672⟩ : ∃ polynomialRingsDef_94 : ℝ, polynomialRingsDef_94 = Real.log (PolynomialRingsNs2010 F) := ⟨_, rfl⟩
  have h_le_hyp_14502 : 0 ≤ polynomialRingsDef_94 := h_step_hyp_27672 ▸ Real.log_nonneg val_fld_5668
  obtain ⟨H, h_step_hyp_52890⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← h_step_hyp_52890] at h_step_hyp_32638 hcon
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
  have hy1 : (1 : ℝ) ≤ y := by exact_mod_cast hy
  have h_step_hyp_45232 : H ≤ x := h_step_hyp_52890 ▸ min_le_left _ _
  have h_matrix_mem_hyp_2 : H ≤ y := h_step_hyp_52890 ▸ min_le_right _ _
  have h_le_hyp_1782 : 1 ≤ H := h_step_hyp_52890 ▸ le_min hx1 hy1
  have h_ne_zero_hyp_280 : 0 < H := by linarith
  have h_le_hyp_8156 : (x : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (x : ℝ) ≤ ((d : ℝ) + 2) * y := by exact_mod_cast hxH
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_step_hyp_52890, h2]
      nlinarith
    · rw [h_step_hyp_52890, h2]
      exact h1
  have h_le_hyp_1300 : (y : ℝ) ≤ ((d : ℝ) + 2) * H := by
    have h1 : (y : ℝ) ≤ ((d : ℝ) + 2) * x := by exact_mod_cast h_eq_hyp_1518
    rcases min_cases (x : ℝ) (y : ℝ) with ⟨h2, _⟩ | ⟨h2, _⟩
    · rw [h_step_hyp_52890, h2]
      exact h1
    · rw [h_step_hyp_52890, h2]
      nlinarith
  obtain ⟨coreArithmeticDef_2504, h_step_hyp_17358⟩ : ∃ coreArithmeticDef_2504 : ℝ, coreArithmeticDef_2504 = Real.log H := ⟨_, rfl⟩
  rw [← h_step_hyp_17358] at h_step_hyp_32638 hcon
  unfold polynomialRingsDef_388 at h_step_hyp_32638
  push_cast at h_step_hyp_32638
  rw [← h_step_hyp_27672] at h_step_hyp_32638
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((k : ℝ) + 1) ^ 2 := ⟨_, rfl⟩
  rw [← hcd] at h_step_hyp_32638
  have hc1 : 1 ≤ c := hcd ▸ one_le_pow₀ (by linarith)
  have hc0 : 0 ≤ c := by linarith
  have hcs : c * polynomialRingsDef_94 = (k : ℝ) * k * polynomialRingsDef_94 + 2 * k * polynomialRingsDef_94 + polynomialRingsDef_94 := by rw [hcd]; ring
  have h_eq_hyp_9468 : c = (k : ℝ) * k + 2 * k + 1 := by rw [hcd]; ring
  have h_ne_hyp_426 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have h_mem_hyp_1720 : (J₀ : ℝ) * 1 ≤ J₀ * c := mul_le_mul_of_nonneg_left hc1 h_ne_hyp_426
  have matrix_linear_eq_lem_12664 : (Q : ℝ) * polynomialRingsDef_94 * 1 ≤ Q * polynomialRingsDef_94 * c := mul_le_mul_of_nonneg_left hc1 (mul_nonneg h_ne_zero_hyp_604 h_le_hyp_14502)
  have hn1 : (0 : ℝ) ≤ Q * c := mul_nonneg h_ne_zero_hyp_604 hc0
  have hn2 : (0 : ℝ) ≤ J₀ * c * polynomialRingsDef_94 := mul_nonneg (mul_nonneg h_ne_hyp_426 hc0) h_le_hyp_14502
  have hn3 : (0 : ℝ) ≤ Q * c * polynomialRingsDef_94 := mul_nonneg (mul_nonneg h_ne_zero_hyp_604 hc0) h_le_hyp_14502
  have h_le_hyp_8176 : (0 : ℝ) ≤ c * polynomialRingsDef_94 := mul_nonneg hc0 h_le_hyp_14502
  have h_le_hyp_11738 : (0 : ℝ) ≤ J₀ * c := mul_nonneg h_ne_hyp_426 hc0
  have h_eq_hyp_6070 : c * (1 + polynomialRingsDef_94) ≤ coreArithmeticDef_2504 := by linarith
  have hJ₀ : (J₀ : ℝ) ≤ coreArithmeticDef_2504 := by linarith
  have hQl : (Q : ℝ) * polynomialRingsDef_94 ≤ coreArithmeticDef_2504 := by linarith
  have h_le_hyp_5126 : 1 ≤ coreArithmeticDef_2504 := by linarith
  have h_lt_hyp_716 : 0 < coreArithmeticDef_2504 := by linarith
  have h_le_hyp_10394 : (0 : ℝ) ≤ (k : ℝ) * k * polynomialRingsDef_94 := by positivity
  have h_le_hyp_3654 : (k : ℝ) * k + 2 * k * polynomialRingsDef_94 ≤ coreArithmeticDef_2504 := by linarith
  have h_le_hyp_8516 : polynomialRingsDef_94 ≤ (k : ℝ) * polynomialRingsDef_94 := le_mul_of_one_le_left h_le_hyp_14502 (by exact_mod_cast schemes_curves_mem_lem_272)
  have h_diff_hyp_84 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have h_log_le_hyp_800 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
  have h_log_hyp_370 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → artinGaloisDef v ≤ Real.log ((d : ℝ) + 2) + coreArithmeticDef_2504 := by
    intro v hv1 h_mem_hyp_70
    have abs_sum_le_lem_246 : (0 : ℝ) < v := by linarith
    have h_ne_zero_hyp_1860 : v ≠ 0 := by exact_mod_cast abs_sum_le_lem_246.ne'
    have has_deriv_eq_lem_62 : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [Liouville.log_abs_le_lem_58 h_ne_zero_hyp_1860, abs_of_pos abs_sum_le_lem_246, h_step_hyp_17358, ← Real.log_mul has_deriv_eq_lem_62 h_ne_zero_hyp_280.ne']
    exact Real.log_le_log abs_sum_le_lem_246 h_mem_hyp_70
  have h_step_hyp_41338 : ∀ v : ℤ, H ≤ (v : ℝ) → coreArithmeticDef_2504 ≤ artinGaloisDef v := by
    intro v core_arithmetic_eq_lem_15176
    have abs_sum_le_lem_246 : (0 : ℝ) < v := by linarith
    have h_ne_zero_hyp_1860 : v ≠ 0 := by exact_mod_cast abs_sum_le_lem_246.ne'
    rw [Liouville.log_abs_le_lem_58 h_ne_zero_hyp_1860, abs_of_pos abs_sum_le_lem_246, h_step_hyp_17358]
    exact Real.log_le_log h_ne_zero_hyp_280 core_arithmetic_eq_lem_15176
  have h_step_hyp_15620 := h_log_hyp_370 x hx1 h_le_hyp_8156
  have h_step_hyp_21018 := h_log_hyp_370 y hy1 h_le_hyp_1300
  have h_step_hyp_51908 := h_step_hyp_41338 x h_step_hyp_45232
  have h_eq_hyp_7718 := h_step_hyp_41338 y h_matrix_mem_hyp_2
  obtain ⟨J, h_disjoint_hyp_26⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * coreArithmeticDef_2504 := ⟨_, rfl⟩
  have h_lt_hyp_1466 : 0 < J := by
    rw [h_disjoint_hyp_26]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this h_lt_hyp_716
  have val_fld_6672 : J / 4 = ((d : ℝ) + 2) * coreArithmeticDef_2504 := by rw [h_disjoint_hyp_26]; ring
  have h_le_hyp_15310 : coreArithmeticDef_2504 ≤ J := by
    have := mul_nonneg core_arithmetic_exists_lem_828 h_lt_hyp_716.le
    rw [h_disjoint_hyp_26]; linarith
  obtain ⟨lam, h_lt_hyp_162⟩ : ∃ lam : ℝ, lam = coreArithmeticDef_2504 / J := ⟨_, rfl⟩
  obtain ⟨s, artin_galois_eq_lem_3870⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [artin_galois_eq_lem_3870]; positivity
  have h_le_hyp_11608 : 0 ≤ lam := by
    rw [h_lt_hyp_162]
    exact div_nonneg h_lt_hyp_716.le h_lt_hyp_1466.le
  obtain ⟨w, h_deriv_hyp_20⟩ : ∃ w : ℝ, w = s * coreArithmeticDef_2504 := ⟨_, rfl⟩
  have h_eq_hyp_950 : ((K : ℝ) + e) * w = coreArithmeticDef_2504 := by
    rw [h_deriv_hyp_20, artin_galois_eq_lem_3870]
    field_simp
  have hw0 : 0 ≤ w := by rw [h_deriv_hyp_20]; positivity
  have hwk : ((k : ℝ) + 2) * (1 + polynomialRingsDef_94) ≤ w := by
    have h1 : (k : ℝ) * (((k : ℝ) + 2) * (1 + polynomialRingsDef_94)) ≤ k * w := by
      have h2 : ((K : ℝ) + e) * w ≤ k * w := mul_le_mul_of_nonneg_right h_le_hyp_1404 hw0
      linarith
    exact le_of_mul_le_mul_left h1 core_arithmetic_exists_lem_758
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by
    have : 3 ≤ d := by assumption
    exact_mod_cast (by omega : 1 ≤ d)
  obtain ⟨lm, h_step_hyp_16292⟩ : ∃ lm : ℝ, lm = Real.log |(m : ℝ)| := ⟨_, rfl⟩
  have h_step_hyp_29872 : artinGaloisDef m = lm := by rw [h_step_hyp_16292]; exact Liouville.log_abs_le_lem_58 hm'
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm'
    exact_mod_cast this
  have h_le_hyp_6712 : 0 ≤ lm := h_step_hyp_16292 ▸ Real.log_nonneg hm1
  have h_log_le_hyp_478 : lm ≤ polynomialRingsDef_94 + d * Real.log ((d : ℝ) + 2) + d * coreArithmeticDef_2504 := by
    have h_step_hyp_61424 : (0 : ℝ) < ((d : ℝ) + 2) * H := by positivity
    have hxa : |(x : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact h_le_hyp_8156
    have hya : |(y : ℝ)| ≤ ((d : ℝ) + 2) * H := by rw [abs_of_pos (by linarith)]; exact h_le_hyp_1300
    have h1 := abs_le_of_mvpoly_poly_lem_16 hF.1 hxa hya
    rw [h_finrank_le_hyp_74] at h1
    have h2 := Real.log_le_log (lt_of_lt_of_le one_pos hm1) h1
    rw [Real.log_mul (lt_of_lt_of_le one_pos val_fld_5668).ne' (pow_pos h_step_hyp_61424 _).ne', Real.log_pow,
      Real.log_mul (by positivity : (0 : ℝ) < (d : ℝ) + 2).ne' h_ne_zero_hyp_280.ne'] at h2
    rw [h_step_hyp_16292, h_step_hyp_27672, h_step_hyp_17358]
    linarith
  have h_le_hyp_4800 : (d : ℝ) * ((d : ℝ) + 1) ≤ k * k := by
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    have h2 : (d : ℝ) ≤ k := by linarith
    exact mul_le_mul h2 this (by positivity) core_arithmetic_exists_lem_758.le
  have h_log_le_hyp_504 : (d : ℝ) * Real.log ((d : ℝ) + 2) ≤ d * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_left h_diff_hyp_84 core_arithmetic_exists_lem_828
  have h_le_hyp_2762 : lm ≤ ((d : ℝ) + 1) * coreArithmeticDef_2504 := by linarith
  have h_le_hyp_3262 : lm ≤ J / 4 := by rw [val_fld_6672]; linarith
  have h_le_hyp_15440 : lm ≤ d * (1 + s) * coreArithmeticDef_2504 := by
    have h1 : (d : ℝ) * (((k : ℝ) + 2) * (1 + polynomialRingsDef_94)) ≤ d * w := mul_le_mul_of_nonneg_left hwk core_arithmetic_exists_lem_828
    have h2 : (d : ℝ) * ((d : ℝ) + 1) ≤ d * ((k : ℝ) + 2) := by
      have : (d : ℝ) + 1 ≤ (k : ℝ) + 2 := by linarith
      exact mul_le_mul_of_nonneg_left this core_arithmetic_exists_lem_828
    have h3 : (0 : ℝ) ≤ (d : ℝ) * k * polynomialRingsDef_94 := by positivity
    have h4 : polynomialRingsDef_94 ≤ d * polynomialRingsDef_94 := le_mul_of_one_le_left h_le_hyp_14502 core_arithmetic_eq_lem_3242
    have h5 : d * (1 + s) * coreArithmeticDef_2504 = d * coreArithmeticDef_2504 + d * w := by rw [h_deriv_hyp_20]; ring
    rw [h5]
    linarith
  have val_fld_4070 : 0 ≤ IsPrimeSpectrumIdealNormIdealLtPred4 (n - 1) m := by
    unfold IsPrimeSpectrumIdealNormIdealLtPred4
    exact Finset.sum_nonneg fun l _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg l)
  have h_le_hyp_7300 : 0 ≤ (d : ℝ) - κ - 2 * β := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg h_lt_hyp_716
    linarith
  have h_eq_hyp_6626 : β ≤ d := by linarith
  have hr0 : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have h_le_hyp_46 : (2 * n * ((d : ℝ) + 1) : ℝ) ≤ β * r := by exact_mod_cast h_step_hyp_50636
  have hnr : n ≤ r := by
    have h1 : (2 * (n : ℝ)) * ((d : ℝ) + 1) < (r : ℝ) * ((d : ℝ) + 1) := by
      have := mul_le_mul_of_nonneg_right h_eq_hyp_6626 hr0.le
      linarith
    have h2 : 2 * (n : ℝ) < r := lt_of_mul_lt_mul_right h1 (by positivity)
    have h3 : 2 * n < r := by exact_mod_cast h2
    omega
  have h_step_hyp_16176 : (n : ℝ) / r * lm ≤ β / 2 * coreArithmeticDef_2504 := by
    have h1 : (n : ℝ) / r * lm ≤ (n : ℝ) / r * (((d : ℝ) + 1) * coreArithmeticDef_2504) :=
      mul_le_mul_of_nonneg_left h_le_hyp_2762 (by positivity)
    have h2 : (n : ℝ) / r * ((d : ℝ) + 1) ≤ β / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hr0]
      linarith
    have h3 : (n : ℝ) / r * (((d : ℝ) + 1) * coreArithmeticDef_2504) = (n : ℝ) / r * ((d : ℝ) + 1) * coreArithmeticDef_2504 := by ring
    have h4 := mul_le_mul_of_nonneg_right h2 h_lt_hyp_716.le
    linarith
  obtain ⟨la, h_step_hyp_35682⟩ : ∃ la : ℝ, la = Real.log |(a₀ : ℝ)| := ⟨_, rfl⟩
  have polynomial_rings_lt_lem_106 : (1 : ℝ) ≤ |(a₀ : ℝ)| := by
    have : (1 : ℤ) ≤ |a₀| := Int.one_le_abs h_ne_zero_hyp_228
    exact_mod_cast this
  have h_lt_hyp_154 : |(a₀ : ℝ)| ≤ PolynomialRingsNs2010 F := by
    have h1 := abs_le_of_mvpoly_poly_lem_16 (X := 1) hF.1 (x := 1) (y := 0) (by simp) (by simp)
    rw [ha₀] at h1
    simpa using h1
  have h_ne_zero_hyp_586 : 0 ≤ la := h_step_hyp_35682 ▸ Real.log_nonneg polynomial_rings_lt_lem_106
  have h_mem_hyp_2472 : la ≤ polynomialRingsDef_94 := by rw [h_step_hyp_35682, h_step_hyp_27672]; exact Real.log_le_log (lt_of_lt_of_le one_pos polynomial_rings_lt_lem_106) h_lt_hyp_154
  have hla : 2 * (k : ℝ) * la ≤ coreArithmeticDef_2504 := by
    have h1 : (k : ℝ) * la ≤ k * polynomialRingsDef_94 := mul_le_mul_of_nonneg_left h_mem_hyp_2472 core_arithmetic_exists_lem_758.le
    have h2 : (0 : ℝ) ≤ (k : ℝ) * k := by positivity
    linarith
  obtain ⟨hu, hcd, h_step_hyp_49028, matrix_linear_iff_lem_194, _⟩ := hS a₀ y m h_ne_zero_hyp_228 hy.ne' hm'
    (fun l j hl h1 h2 => by rw [← ha₀]; exact hM d F x y l j hF.1 hxy hl h1 (by rw [h_finrank_le_hyp_74]; exact h2))
  obtain ⟨IsSubmoduleAbsExistsPred58, h_step_hyp_33130⟩ : ∃ IsSubmoduleAbsExistsPred58 : ℝ, IsSubmoduleAbsExistsPred58 = artinGaloisDef ((wittSubspaceDef_428 a₀ y m : ℕ) : ℤ) := ⟨_, rfl⟩
  have hlu : coreArithmeticDef_2504 - la ≤ IsSubmoduleAbsExistsPred58 := by
    have h1 := log_abs_le_lem_170 h_ne_zero_hyp_228 hy hu hcd
    have h_log_le_hyp_1150 : coreArithmeticDef_2504 ≤ Real.log y := by rw [h_step_hyp_17358]; exact Real.log_le_log h_ne_zero_hyp_280 h_matrix_mem_hyp_2
    rw [h_step_hyp_33130]
    rw [← h_step_hyp_35682] at h1
    linarith
  clear hu
  obtain ⟨G, h_eq_hyp_7670⟩ : ∃ G : ℝ, G = ∑ i ∈ Finset.range (r ^ 2 + 1),
      ((i - (n - 1) : ℕ) : ℝ) * Real.log (mvpolyPolyProdDef_24 r i a₀ y m) := ⟨_, rfl⟩
  have h_log_le_hyp_1160 : lm - la ≤ Real.log (prodDef_60 a₀ y m) := by
    rw [h_step_hyp_16292, h_step_hyp_35682]
    exact log_abs_le_lem_172 h_ne_zero_hyp_228 hm' h_step_hyp_49028 matrix_linear_iff_lem_194
  have h_has_deriv_hyp_10 : lm - la - (d - κ) * coreArithmeticDef_2504 + 3 / 2 * β * coreArithmeticDef_2504 ≤ G := by
    have h1 := hFG hT n r a₀ y m norm_le_lem_480 hnr (by omega) hm'
    rw [← h_step_hyp_16292, ← h_eq_hyp_7670] at h1
    linarith
  obtain ⟨h_le_hyp_8336, h_step_hyp_11028⟩ := polynomial_rings_le_lem_1682 h_step_hyp_60552 hG h_lt_hyp_716 h_disjoint_hyp_26 h_lt_hyp_162 artin_galois_eq_lem_3870 h_ne_zero_hyp_586 hla h_le_hyp_6712 h_le_hyp_15440 hlu h_has_deriv_hyp_10
  obtain ⟨h_coeff_hyp_50, h_step_hyp_19958⟩ := polynomial_rings_le_lem_638 hG h_lt_hyp_716 h_step_hyp_51908 h_eq_hyp_7718 h_disjoint_hyp_26 h_lt_hyp_162 artin_galois_eq_lem_3870
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * coreArithmeticDef_2504 := le_mul_of_one_le_right (by linarith) h_le_hyp_5126
  have hxJ : artinGaloisDef x ≤ J / 4 := by rw [val_fld_6672]; linarith
  have h_step_hyp_6362 : artinGaloisDef y ≤ J / 4 := by rw [val_fld_6672]; linarith
  have h_card_le_hyp_190 : artinGaloisDef (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) ≤ J / 4 := by rw [h_finrank_le_hyp_74, h_step_hyp_29872]; exact h_le_hyp_3262
  have hzJ : ∀ l, artinGaloisDef (mvpolyPolyPrimeDef_20 r F x y l) ≤ J / 4 := polynomial_rings_le_of_mvpoly_poly_lem_196 hM hS hT hE hF.1 h_step_hyp_35516 hy hxy hm norm_le_lem_480 hxJ h_step_hyp_6362 h_card_le_hyp_190
  have h_le_hyp_8858 : artinGaloisDef (1 : ℤ) ≤ J / 4 := by
    rw [Liouville.log_eq_zero_of_abs_lem (by norm_num)]
    linarith
  have h_step_hyp_31102 : ∀ j f, artinGaloisDef (eval (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyDef_512 (r ^ 2 + 1) j f)) ≤ J / 4 := by
    intro j f
    rcases j with _ | j <;> rcases f with f | f
    · fin_cases f
      · simpa [mvpolyPolyDef_512] using hzJ (Sum.inl 3)
      · simpa [mvpolyPolyDef_512] using h_le_hyp_8858
    · simpa [mvpolyPolyDef_512] using hzJ (Sum.inr (f, 0))
    · fin_cases f
      · simpa [mvpolyPolyDef_512] using hzJ (Sum.inl 0)
      · simpa [mvpolyPolyDef_512] using hzJ (Sum.inl 1)
    · simpa [mvpolyPolyDef_512] using h_le_hyp_8858
  obtain ⟨D, hD0, h_discr_eq_hyp_4, h_eq_hyp_3928⟩ := hN F hF h_step_hyp_35516
  have prop_fld_1538 : x * y * m * D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hm') hD0
  have h_le_hyp_6290 : artinGaloisDef m ≤ J / 4 := by rw [h_step_hyp_29872]; exact h_le_hyp_3262
  have h_step_hyp_8770 : artinGaloisDef (x * y * m * D) ≤ k * J := by
    have h1 := Liouville.log_abs_le_lem_98 (x * y * m) D
    have h2 := Liouville.log_abs_le_lem_98 (x * y) m
    have h3 := Liouville.log_abs_le_lem_98 x y
    have h_le_hyp_14470 : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
    have h_le_hyp_916 : (k : ℝ) * 1 ≤ k * k := mul_le_mul_of_nonneg_left h_le_hyp_14470 core_arithmetic_exists_lem_758.le
    have h_le_hyp_11288 : artinGaloisDef D ≤ coreArithmeticDef_2504 := by
      rw [← h_step_hyp_27672] at h_discr_eq_hyp_4
      linarith
    have h4 : (2 : ℝ) * J ≤ k * J := mul_le_mul_of_nonneg_right (by exact_mod_cast core_arithmetic_eq_lem_1694) h_lt_hyp_1466.le
    linarith
  have h_step_hyp_1454 : ∑ f : PolynomialRingsStruct320 (r ^ 2 + 1), ((absDef_68 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 f : ℕ) : ℝ) *
      (artinGaloisDef (eval (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyDef_512 (r ^ 2 + 1) 0 f)) / J) = (K * IsSubmoduleAbsExistsPred58 + ((t₀ : ℝ) - 2) * G) / J := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hinr : ∀ i : Fin (r ^ 2 + 1), ((absDef_68 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 0 (Sum.inr i) : ℕ) : ℝ) *
        (artinGaloisDef (eval (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyDef_512 (r ^ 2 + 1) 0 (Sum.inr i))) / J) =
        ((t₀ : ℝ) - 2) / J * (((i - (n - 1) : ℕ) : ℝ) * Real.log (mvpolyPolyProdDef_24 r i a₀ y m)) := by
      intro i
      have hpos := polynomial_rings_lt_of_mvpoly_poly_lem_10 hM hS hF.1 h_step_hyp_35516 hx hy hxy hm 0 (Sum.inr i)
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : eval (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyDef_512 (r ^ 2 + 1) 0 (Sum.inr i)) =
          (mvpolyPolyProdDef_24 r i a₀ y m : ℤ) := by
        simp [mvpolyPolyDef_512, mvpolyPolyPrimeDef_20, ha₀, h_finrank_le_hyp_74]
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at hpos ⊢
      have h_eq_hyp_7056 : (0 : ℝ) < ((mvpolyPolyProdDef_24 r i a₀ y m : ℕ) : ℝ) := by exact_mod_cast hpos
      rw [Liouville.log_abs_le_lem_58 hpos.ne', Int.cast_natCast, abs_of_pos h_eq_hyp_7056]
      simp only [absDef_68, Sum.elim_inr]
      push_cast [Nat.cast_sub (by omega : 2 ≤ t₀)]
      ring
    rw [Finset.sum_congr rfl (fun i _ => hinr i), ← Finset.mul_sum,
      Fin.sum_univ_eq_sum_range (fun i => ((i - (n - 1) : ℕ) : ℝ) * Real.log (mvpolyPolyProdDef_24 r i a₀ y m)),
      ← h_eq_hyp_7670]
    have h0 : eval (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyDef_512 (r ^ 2 + 1) 0 (Sum.inl 0)) =
        (wittSubspaceDef_428 a₀ y m : ℤ) := by
      simp [mvpolyPolyDef_512, mvpolyPolyPrimeDef_20, ha₀, h_finrank_le_hyp_74]
    rw [h0, ← h_step_hyp_33130]
    simp only [absDef_68, Sum.elim_inl, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_zero,
      zero_mul, add_zero]
    ring
  have h_step_hyp_44948 : ∑ f : PolynomialRingsStruct320 (r ^ 2 + 1), ((absDef_68 (r ^ 2 + 1) (n - 1) K (3 * h) t₀ 1 f : ℕ) : ℝ) *
      (artinGaloisDef (eval (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyDef_512 (r ^ 2 + 1) 1 f)) / J) =
      ((3 * h : ℕ) : ℝ) * (artinGaloisDef x / J) + ((3 * h : ℕ) : ℝ) * (artinGaloisDef y / J) := by
    rw [Fintype.sum_sum_type, Fin.sum_univ_two]
    simp [absDef_68, mvpolyPolyDef_512, mvpolyPolyPrimeDef_20]
  obtain ⟨τ, h_step_hyp_3828⟩ : ∃ τ : PolynomialRingsStruct234 (r ^ 2 + 1) → ℝ, τ = fun l => artinGaloisDef (mvpolyPolyPrimeDef_20 r F x y l) / J := ⟨_, rfl⟩
  have h_step_hyp_53892 : ∀ l, τ l * J = artinGaloisDef (mvpolyPolyPrimeDef_20 r F x y l) := fun l => by rw [h_step_hyp_3828, div_mul_cancel₀ _ h_lt_hyp_1466.ne']
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_step_hyp_3828]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h_lt_hyp_1466.le
  have hgk : ∀ f : Fin (r ^ 2 + 1), ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ k := by
    intro f
    have h1 : (f : ℕ) - (n - 1) ≤ r ^ 2 := (Nat.sub_le _ _).trans (Nat.le_of_lt_succ f.isLt)
    have h2 : t₀ - 2 ≤ K + e := by
      have h3 : t₀ - 1 ≤ d * (t₀ - 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    calc ((f : ℕ) - (n - 1)) * (t₀ - 2) ≤ r ^ 2 * (K + e) := Nat.mul_le_mul h1 h2
      _ ≤ (r ^ 2 + 1) * (K + e) := Nat.mul_le_mul_right _ (Nat.le_succ _)
      _ ≤ k := h_mem_hyp_4110
  obtain ⟨p, hp, h_not_hyp_164, hkp, h_mem_hyp_1406⟩ := hC J (mvpolyPolyPrimeDef_20 r F x y) (mvpolyPolyAbsDef_42 F (r ^ 2 + 1)) (mvpolyPolyDef_512 (r ^ 2 + 1))
    (absDef_68 (r ^ 2 + 1) (n - 1) K (3 * h) t₀) τ
    (IsMvpolyPolyPropPred64 (lam * ((1 + s) * (K + e) - ((t₀ : ℝ) - 1) * ((1 + s) * d - lm / coreArithmeticDef_2504))) (lam * (4 * h * (1 + s))))
    (x * y * m * D) (by linarith)
    (fun l => ⟨(h_step_hyp_53892 l).ge, le_of_mul_le_mul_right (by rw [h_step_hyp_53892 l]; linarith [hzJ l]) h_lt_hyp_1466⟩)
    (fun i => ⟨polynomial_rings_prop_of_mvpoly_poly_lem_760 hF.1 h_step_hyp_31932 h_le_hyp_15350 core_arithmetic_eq_lem_1694 val_fld_5668 (by rw [← h_step_hyp_27672]; linarith) i,
      matrix_linear_eq_zero_of_mvpoly_poly_lem_30 hM hS hT hE hF.1 h_step_hyp_35516 hy hxy hm norm_le_lem_480 i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · refine ⟨fun f => ⟨polynomial_rings_prop_lem_474 schemes_curves_mem_lem_272 h_lt_hyp_1466.le 0 f, ?_, polynomial_rings_lt_of_mvpoly_poly_lem_10 hM hS hF.1 h_step_hyp_35516 hx hy hxy hm 0 f,
          h_step_hyp_31102 0 f⟩, coprime_eq_of_mvpoly_poly_lem hS hT hE hxy hm norm_le_lem_480 0, h_le_hyp_8336, le_of_le_of_eq h_step_hyp_11028 h_step_hyp_1454.symm⟩
        rcases f with f | f
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · exact hgk f
      · refine ⟨fun f => ⟨polynomial_rings_prop_lem_474 schemes_curves_mem_lem_272 h_lt_hyp_1466.le _ f, ?_, polynomial_rings_lt_of_mvpoly_poly_lem_10 hM hS hF.1 h_step_hyp_35516 hx hy hxy hm _ f,
          h_step_hyp_31102 _ f⟩, coprime_eq_of_mvpoly_poly_lem hS hT hE hxy hm norm_le_lem_480 _, h_coeff_hyp_50, le_of_le_of_eq h_step_hyp_19958 h_step_hyp_44948.symm⟩
        rcases f with f | f
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · show 0 ≤ k
          omega
      · omega)
    prop_fld_1538 h_step_hyp_8770
  have h_step_hyp_1286 : ∀ l, τ l = artinGaloisDef (mvpolyPolyPrimeDef_20 r F x y l) / J := fun l => by rw [h_step_hyp_3828]
  have log_height_le_lem_26 : ∀ a c : ℝ, a ≤ c * coreArithmeticDef_2504 → a / J ≤ c * lam := fun a c h => by
    rw [h_lt_hyp_162, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h h_lt_hyp_1466.le
  have polynomial_rings_eq_lem_5442 : Real.log ((d : ℝ) + 2) ≤ s * coreArithmeticDef_2504 := by
    have : (0 : ℝ) ≤ ((k : ℝ) + 2) * polynomialRingsDef_94 := by positivity
    have : (d : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : d + 1 ≤ k)
    rw [← h_deriv_hyp_20]
    linarith
  have h_step_hyp_21172 : mvpolyPolyPrimeDef_20 r F x y (Sum.inl 0) = x := rfl
  have matrix_linear_eq_lem_13028 : mvpolyPolyPrimeDef_20 r F x y (Sum.inl 1) = y := rfl
  have hz2 : mvpolyPolyPrimeDef_20 r F x y (Sum.inl 2) = m := h_finrank_le_hyp_74
  have h_step_hyp_2630 : τ (Sum.inl 0) ≤ (1 + s) * lam := by
    rw [h_step_hyp_1286, h_step_hyp_21172]
    exact log_height_le_lem_26 _ _ (by linarith)
  have h_step_hyp_46440 : τ (Sum.inl 1) ≤ (1 + s) * lam := by
    rw [h_step_hyp_1286, matrix_linear_eq_lem_13028]
    exact log_height_le_lem_26 _ _ (by linarith)
  have h_step_hyp_49116 : τ (Sum.inl 2) ≤ lm / coreArithmeticDef_2504 * lam := by
    have h1 : lm / coreArithmeticDef_2504 * lam = lm / J := by
      rw [h_lt_hyp_162]
      field_simp
    rw [h_step_hyp_1286, hz2, h_step_hyp_29872, h1]
  have h_le_hyp_3988 : lm / coreArithmeticDef_2504 ≤ d * (1 + s) := by
    rw [div_le_iff₀ h_lt_hyp_716]
    linarith
  obtain ⟨P, hP, h_ne_hyp_196⟩ := h_eq_hyp_3928 x y hx hy hxy hm p hp hkp (by rw [h_finrank_le_hyp_74]; exact h_not_hyp_164) lam s (lm / coreArithmeticDef_2504) τ h_le_hyp_11608 hs0 (div_nonneg h_le_hyp_6712 h_lt_hyp_716.le)
    h_le_hyp_3988 h_le_hyp_8702 h_step_hyp_2630 h_step_hyp_46440 h_step_hyp_49116
  exact h_ne_hyp_196 (h_mem_hyp_1406 P hP)

end Arithmetic2.Roth
