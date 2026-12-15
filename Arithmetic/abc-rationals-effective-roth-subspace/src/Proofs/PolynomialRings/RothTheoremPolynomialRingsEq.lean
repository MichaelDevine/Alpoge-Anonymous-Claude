import Proofs.PolynomialRings.RothTheoremPolynomialRingsMvpoly
import Proofs.PolynomialRings.RothTheoremPolynomialRingsLePart2
import Proofs.WittSubspace.PolynomialRingsNs2266LogAbsLe

section

noncomputable section
namespace ExplicitBounds.RothTheorem
open Arithmetic2 Arithmetic2.Roth PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Liouville

theorem polynomial_rings_eq_lem_2258 : IsMvpolyPolyNeZeroPred10 := by
  intro n d k K h e t₀ J₀ Q κ _ hG hN hC F hF h_step_hyp_35516 x y hx hy hxy hxH h_eq_hyp_1518 hm hT
  by_contra hcon
  push_neg at hcon
  have hG' := hG
  obtain ⟨_, hh, witt_subspace_eq_lem_1574, _, _, hhk, h_step_hyp_19074, hdk, hκ, _, _⟩ := hG'
  have schemes_curves_mem_lem_272 : 1 ≤ k := by omega
  have h_step_hyp_31932 : d ≤ k := by omega
  have h_le_hyp_14672 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by linarith
  have h_le_hyp_1404 : ((K : ℝ) + e) ≤ k := by exact_mod_cast h_step_hyp_19074
  have h_le_hyp_3282 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast witt_subspace_eq_lem_1574
  have hF0 : F ≠ 0 := by
    rintro rfl
    exact h_step_hyp_35516 (by simp [polynomial_rings_eq_of_mvpoly_poly_lem_288])
  have val_fld_5668 : 1 ≤ PolynomialRingsNs2010 F := PolynomialRingsNs2266.supp_le_of_mvpoly_poly_lem_18 hF0
  have h_log_le_hyp_264 : 0 ≤ Real.log (PolynomialRingsNs2010 F) := Real.log_nonneg val_fld_5668
  obtain ⟨H, h_step_hyp_52890⟩ : ∃ H : ℝ, H = min (x : ℝ) (y : ℝ) := ⟨_, rfl⟩
  rw [← h_step_hyp_52890] at hT hcon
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
  rw [← h_step_hyp_17358] at hT hcon
  unfold polynomialRingsDef_388 at hT
  push_cast at hT
  have hA1 : (1 : ℝ) ≤ 1 + Real.log (PolynomialRingsNs2010 F) := by linarith
  have h_step_hyp_53510 : ((k : ℝ) + 1) ^ 2 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (J₀ : ℝ) + Q + 1 := by
      have h1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
      have h2 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      linarith
    exact le_mul_of_one_le_left (sq_nonneg _) this
  have h_abs_le_hyp_124 : (J₀ : ℝ) + Q + 1 ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
    exact le_mul_of_one_le_right (by positivity) this
  have val_fld_5594 : (0 : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by positivity
  have hCA : ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 ≤ coreArithmeticDef_2504 := by
    have := mul_le_mul_of_nonneg_left hA1 val_fld_5594
    linarith
  have hJ₀ : (J₀ : ℝ) ≤ coreArithmeticDef_2504 := by
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have hQl : (Q : ℝ) * Real.log (PolynomialRingsNs2010 F) ≤ coreArithmeticDef_2504 := by
    have h1 : (Q : ℝ) * Real.log (PolynomialRingsNs2010 F) ≤ ((J₀ : ℝ) + Q + 1) * (1 + Real.log (PolynomialRingsNs2010 F)) := by
      have h0 : (0 : ℝ) ≤ ((J₀ : ℝ) + 1) * (1 + Real.log (PolynomialRingsNs2010 F)) :=
        mul_nonneg (by positivity) (by linarith)
      have hq : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
      have e : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (PolynomialRingsNs2010 F)) =
          Q * Real.log (PolynomialRingsNs2010 F) + (((J₀ : ℝ) + 1) * (1 + Real.log (PolynomialRingsNs2010 F)) + Q) := by ring
      rw [e]
      linarith
    have h2 : ((J₀ : ℝ) + Q + 1) * (1 + Real.log (PolynomialRingsNs2010 F)) ≤
        ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 * (1 + Real.log (PolynomialRingsNs2010 F)) :=
      mul_le_mul_of_nonneg_right h_abs_le_hyp_124 (by linarith)
    linarith
  have h_lt_hyp_880 : (k : ℝ) * (1 + Real.log (PolynomialRingsNs2010 F)) ≤ coreArithmeticDef_2504 := by
    have h1 : (k : ℝ) ≤ ((J₀ : ℝ) + Q + 1) * ((k : ℝ) + 1) ^ 2 := by linarith [sq_nonneg (k : ℝ)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log (PolynomialRingsNs2010 F))
    linarith
  have h_le_hyp_916 : (k : ℝ) * k ≤ coreArithmeticDef_2504 := by linarith
  have h_le_hyp_5126 : 1 ≤ coreArithmeticDef_2504 := by
    have : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
    linarith
  have h_lt_hyp_716 : 0 < coreArithmeticDef_2504 := by linarith
  have hdl : (d : ℝ) + 1 ≤ ((d : ℝ) + 1) * coreArithmeticDef_2504 := le_mul_of_one_le_right (by linarith) h_le_hyp_5126
  have h_le_hyp_13000 : 0 ≤ (d : ℝ) * coreArithmeticDef_2504 := mul_nonneg core_arithmetic_exists_lem_828 h_lt_hyp_716.le
  have h_le_hyp_1028 : 0 ≤ κ * coreArithmeticDef_2504 := mul_nonneg hκ h_lt_hyp_716.le
  have h_diff_hyp_84 : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 1 := by
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (d : ℝ) + 2)
    linarith
  have h_log_hyp_370 : ∀ v : ℤ, 1 ≤ (v : ℝ) → (v : ℝ) ≤ ((d : ℝ) + 2) * H → artinGaloisDef v ≤ Real.log ((d : ℝ) + 2) +
      coreArithmeticDef_2504 := by
    intro v hv1 h_mem_hyp_70
    have abs_sum_le_lem_246 : (0 : ℝ) < v := by linarith
    have h_ne_zero_hyp_1860 : v ≠ 0 := by exact_mod_cast abs_sum_le_lem_246.ne'
    have has_deriv_eq_lem_62 : ((d : ℝ) + 2) ≠ 0 := by positivity
    rw [PolynomialRingsNs2266.Liouville.log_abs_le_lem_58 h_ne_zero_hyp_1860, abs_of_pos abs_sum_le_lem_246, h_step_hyp_17358, ← Real.log_mul has_deriv_eq_lem_62
        h_ne_zero_hyp_280.ne']
    exact Real.log_le_log abs_sum_le_lem_246 h_mem_hyp_70
  have h_step_hyp_41338 : ∀ v : ℤ, H ≤ (v : ℝ) → coreArithmeticDef_2504 ≤ artinGaloisDef v := by
    intro v core_arithmetic_eq_lem_15176
    have abs_sum_le_lem_246 : (0 : ℝ) < v := by linarith
    have h_ne_zero_hyp_1860 : v ≠ 0 := by exact_mod_cast abs_sum_le_lem_246.ne'
    rw [PolynomialRingsNs2266.Liouville.log_abs_le_lem_58 h_ne_zero_hyp_1860, abs_of_pos abs_sum_le_lem_246, h_step_hyp_17358]
    exact Real.log_le_log h_ne_zero_hyp_280 core_arithmetic_eq_lem_15176
  have h_step_hyp_15620 := h_log_hyp_370 x hx1 h_le_hyp_8156
  have h_step_hyp_21018 := h_log_hyp_370 y hy1 h_le_hyp_1300
  have h_step_hyp_51908 := h_step_hyp_41338 x h_step_hyp_45232
  have h_eq_hyp_7718 := h_step_hyp_41338 y h_matrix_mem_hyp_2
  have h_log_le_hyp_596 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ coreArithmeticDef_2504 := by
    have h1 : Real.log ((d : ℝ) + 2) ≤ k := by linarith
    have h2 : 0 ≤ Real.log ((d : ℝ) + 2) := Real.log_nonneg (by linarith)
    have h3 : ((K : ℝ) + e) * Real.log ((d : ℝ) + 2) ≤ k * Real.log ((d : ℝ) + 2) :=
        mul_le_mul_of_nonneg_right h_le_hyp_1404 h2
    have h4 : (k : ℝ) * Real.log ((d : ℝ) + 2) ≤ k * k := mul_le_mul_of_nonneg_left h1 core_arithmetic_exists_lem_758.le
    linarith
  have hlm : artinGaloisDef (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) = Real.log |(polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y : ℝ)| :=
      PolynomialRingsNs2266.Liouville.log_abs_le_lem_58 hm
  have h_le_hyp_6712 : 0 ≤ artinGaloisDef (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) := Real.log_nonneg (le_max_left _ _)
  rw [← hlm] at hcon
  obtain ⟨J, h_disjoint_hyp_26⟩ : ∃ J : ℝ, J = 4 * ((d : ℝ) + 2) * coreArithmeticDef_2504 := ⟨_, rfl⟩
  have h_lt_hyp_1466 : 0 < J := by
    rw [h_disjoint_hyp_26]
    have : (0 : ℝ) < 4 * ((d : ℝ) + 2) := by positivity
    exact mul_pos this h_lt_hyp_716
  have val_fld_6672 : J / 4 = ((d : ℝ) + 2) * coreArithmeticDef_2504 := by rw [h_disjoint_hyp_26]; ring
  have h_le_hyp_15310 : coreArithmeticDef_2504 ≤ J := by rw [h_disjoint_hyp_26]; linarith
  obtain ⟨lam, h_lt_hyp_162⟩ : ∃ lam : ℝ, lam = coreArithmeticDef_2504 / J := ⟨_, rfl⟩
  obtain ⟨s, artin_galois_eq_lem_3870⟩ : ∃ s : ℝ, s = 1 / ((K : ℝ) + e) := ⟨_, rfl⟩
  have hs0 : 0 ≤ s := by rw [artin_galois_eq_lem_3870]; positivity
  have h_le_hyp_11608 : 0 ≤ lam := by
    rw [h_lt_hyp_162]
    exact div_nonneg h_lt_hyp_716.le h_lt_hyp_1466.le
  obtain ⟨τ, h_step_hyp_3828⟩ : ∃ τ : Fin 3 → ℝ, τ = fun l => artinGaloisDef (matrixMatrixDef_34 F x y l) / J := ⟨_, rfl⟩
  have h_step_hyp_53892 : ∀ l, τ l * J = artinGaloisDef (matrixMatrixDef_34 F x y l) := fun l => by rw [h_step_hyp_3828, div_mul_cancel₀ _ h_lt_hyp_1466.ne']
  have h_le_hyp_8702 : ∀ l, 0 ≤ τ l := fun l => by
    rw [h_step_hyp_3828]
    exact div_nonneg (Real.log_nonneg (le_max_left _ _)) h_lt_hyp_1466.le
  have h_step_hyp_21172 : matrixMatrixDef_34 F x y 0 = x := rfl
  have matrix_linear_eq_lem_13028 : matrixMatrixDef_34 F x y 1 = y := rfl
  have hz2 : matrixMatrixDef_34 F x y 2 = polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y := rfl
  have hzJ : ∀ l, artinGaloisDef (matrixMatrixDef_34 F x y l) ≤ J / 4 := by
    intro l
    rw [val_fld_6672]
    fin_cases l
    · show artinGaloisDef x ≤ _
      linarith
    · show artinGaloisDef y ≤ _
      linarith
    · show artinGaloisDef (polynomial_rings_eq_of_mvpoly_poly_lem_288 F x y) ≤ _
      linarith
  have log_height_le_lem_26 : ∀ a c : ℝ, a ≤ c * coreArithmeticDef_2504 → a / J ≤ c * lam := fun a c h => by
    rw [h_lt_hyp_162, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h h_lt_hyp_1466.le
  have polynomial_rings_eq_lem_5442 : Real.log ((d : ℝ) + 2) ≤ s * coreArithmeticDef_2504 := by
    rw [artin_galois_eq_lem_3870, one_div, inv_mul_eq_div, le_div_iff₀ (show (0 : ℝ) < (K : ℝ) + e by linarith)]
    linarith
  obtain ⟨D, hD0, h_discr_eq_hyp_4, h_eq_hyp_3928⟩ := hN F hF h_step_hyp_35516
  have prop_fld_1538 : x * y * D ≠ 0 := mul_ne_zero (mul_ne_zero hx.ne' hy.ne') hD0
  have h_step_hyp_8770 : artinGaloisDef (x * y * D) ≤ k * J := by
    have h1 := PolynomialRingsNs2266.Liouville.log_abs_le_lem_98 (x * y) D
    have h2 := PolynomialRingsNs2266.Liouville.log_abs_le_lem_98 x y
    have h_le_hyp_14470 : (1 : ℝ) ≤ k := by exact_mod_cast schemes_curves_mem_lem_272
    have h3 : J ≤ (k : ℝ) * J := le_mul_of_one_le_left h_lt_hyp_1466.le h_le_hyp_14470
    linarith
  have h_step_hyp_1286 : ∀ l, τ l = artinGaloisDef (matrixMatrixDef_34 F x y l) / J := fun l => by rw [h_step_hyp_3828]
  obtain ⟨p, hp, h_not_hyp_164, hkp, h_mem_hyp_1406⟩ := hC J (matrixMatrixDef_34 F x y) (mvpolyPolyMvpolyDef_88 F) IsMvpolyPolyPropPred188 (IsMvpolyPolyPropPred134 K (3 * h)) τ
    (IsMvpolyPolyPropPred64 (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))) (x * y * D)
    (by linarith)
    (fun l => ⟨(h_step_hyp_53892 l).ge, le_of_mul_le_mul_right (by rw [h_step_hyp_53892 l]; linarith [hzJ l]) h_lt_hyp_1466⟩)
    (fun i => ⟨polynomial_rings_prop_of_mvpoly_poly_lem_736 hF.1 h_step_hyp_31932 schemes_curves_mem_lem_272 val_fld_5668 (hQl.trans h_le_hyp_15310) i, polynomial_rings_eq_zero_of_mvpoly_poly_lem_230 F x y
        i⟩)
    (by
      intro j hj
      rcases j with _ | _ | j
      · obtain ⟨h_le_hyp_8336, h_step_hyp_11028⟩ := polynomial_rings_le_lem_1892 hG h_lt_hyp_716 h_eq_hyp_7718 h_disjoint_hyp_26 h_lt_hyp_162 artin_galois_eq_lem_3870
        refine ⟨fun f => ⟨polynomial_rings_prop_lem_806 schemes_curves_mem_lem_272 h_lt_hyp_1466.le 0 f, ?_, ?_, ?_⟩, ?_, h_le_hyp_8336, ?_⟩
        · fin_cases f
          · show K ≤ k
            omega
          · show 0 ≤ k
            omega
        · rw [polynomial_rings_eq_of_mvpoly_poly_lem_484]
          fin_cases f
          · exact hy
          · exact one_pos
        · rw [polynomial_rings_eq_of_mvpoly_poly_lem_484]
          fin_cases f
          · exact hzJ 1
          · show artinGaloisDef 1 ≤ J / 4
            rw [PolynomialRingsNs2266.Liouville.log_eq_zero_of_abs_lem (by norm_num)]
            positivity
        · intro f f' hff
          rw [polynomial_rings_eq_of_mvpoly_poly_lem_484, polynomial_rings_eq_of_mvpoly_poly_lem_484]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact isCoprime_one_right |
              exact isCoprime_one_left
        · rw [Fin.sum_univ_two, polynomial_rings_eq_of_mvpoly_poly_lem_484, polynomial_rings_eq_of_mvpoly_poly_lem_484]
          show _ ≤ ((K : ℕ) : ℝ) * (artinGaloisDef y / J) + ((0 : ℕ) : ℝ) * (artinGaloisDef 1 / J)
          rw [Nat.cast_zero, zero_mul, add_zero]
          exact h_step_hyp_11028
      · obtain ⟨h_coeff_hyp_50, h_step_hyp_19958⟩ := polynomial_rings_le_lem_1010 hG h_lt_hyp_716 h_step_hyp_51908 h_eq_hyp_7718 h_disjoint_hyp_26 h_lt_hyp_162 artin_galois_eq_lem_3870
        refine ⟨fun f => ⟨polynomial_rings_prop_lem_806 schemes_curves_mem_lem_272 h_lt_hyp_1466.le (0 + 1) f, ?_, ?_, ?_⟩, ?_, h_coeff_hyp_50, ?_⟩
        · fin_cases f
          · show 3 * h ≤ k
            omega
          · show 3 * h ≤ k
            omega
        · rw [polynomial_rings_eq_of_mvpoly_poly_lem_476]
          fin_cases f
          · exact hx
          · exact hy
        · rw [polynomial_rings_eq_of_mvpoly_poly_lem_476]
          fin_cases f
          · exact hzJ 0
          · exact hzJ 1
        · intro f f' hff
          rw [polynomial_rings_eq_of_mvpoly_poly_lem_476, polynomial_rings_eq_of_mvpoly_poly_lem_476]
          fin_cases f <;> fin_cases f' <;> simp at hff ⊢ <;> first | exact hxy | exact hxy.symm
        · rw [Fin.sum_univ_two, polynomial_rings_eq_of_mvpoly_poly_lem_476, polynomial_rings_eq_of_mvpoly_poly_lem_476]
          exact h_step_hyp_19958
      · omega)
    prop_fld_1538 h_step_hyp_8770
  have h_step_hyp_2630 : τ 0 ≤ (1 + s) * lam := by
    rw [h_step_hyp_1286 0]
    exact log_height_le_lem_26 _ _ (by rw [h_step_hyp_21172]; linarith)
  have h_step_hyp_46440 : τ 1 ≤ (1 + s) * lam := by
    rw [h_step_hyp_1286 1]
    exact log_height_le_lem_26 _ _ (by rw [matrix_linear_eq_lem_13028]; linarith)
  have h_step_hyp_49116 : τ 2 ≤ ((d : ℝ) * (1 + s) - κ) * lam := by
    rw [h_step_hyp_1286 2]
    refine log_height_le_lem_26 _ _ ?_
    rw [hz2]
    have := mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 hs0) h_lt_hyp_716.le
    linarith
  obtain ⟨P, hP, h_ne_hyp_196⟩ := h_eq_hyp_3928 x y hx hy hxy hm p hp hkp h_not_hyp_164 lam s τ h_le_hyp_11608 hs0 (h_le_hyp_8702 0) h_step_hyp_2630 (h_le_hyp_8702 1)
      h_step_hyp_46440 (h_le_hyp_8702 2) h_step_hyp_49116
  exact h_ne_hyp_196 (h_mem_hyp_1406 P hP)

end ExplicitBounds.RothTheorem
