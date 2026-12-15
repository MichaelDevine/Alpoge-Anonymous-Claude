module
public import Proofs.CoreArithmetic.Subspace2DiscrFinrankLog

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField

theorem combinatorics_graph_prop_lem_1276 {A : ℕ → ℕ → ℕ → ℕ} {artinGaloisDef_1328 : ℕ → ℕ} (h_eq_hyp_1778 : DiscrFinrankLogStruct42 A) (h_le_hyp_4390 : FinrankStruct6 artinGaloisDef_1328)
    (h_ne_zero_hyp_1314 : PolyLogCoeffStruct) (h_eq_hyp_8192 : CoreArithmeticStruct22) (h_log_hyp_526 : IsLogLePred88) (hB : AbsStruct104) :
    IsWittSubspaceEqPred1536 (coreArithmeticDef_2168 A artinGaloisDef_1328) := by
  intro n e d K _ _ hd α P hnd IsPolyCoeffNatDegLePred6 k hsum hsome
  obtain ⟨hα0, witt_subspace_prop_of_mvpoly_poly_lem_138⟩ := hnd
  have hc : (fun l => (P l).eval (k : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := hsome; intro h; exact hi (congrFun h i)
  obtain ⟨i, j, hij, _, _, h_eq_hyp_322⟩ := h_eq_hyp_1778 K d hd n (fun l => (P l).eval (k : K)) α k hα0 hc hsum
  have polynomial_rings_eq_lem_1442 : α i / α j ≠ 0 := div_ne_zero (hα0 i) (hα0 j)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := h_le_hyp_4390 K d hd (α i / α j) polynomial_rings_eq_lem_1442 (witt_subspace_prop_of_mvpoly_poly_lem_138 i j hij)
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ |(k : ℝ)| := abs_nonneg _
  have artin_galois_exists_lem_838 : |(k : ℝ)| ≤ (artinGaloisDef_1328 d : ℝ) * (|(k : ℝ)| * formHeight ![α i / α j]) := by
    have := mul_le_mul_of_nonneg_left polynomial_rings_le_of_mvpoly_poly_lem_152 core_arithmetic_exists_lem_758
    linarith
  obtain ⟨h_ne_zero_hyp_1368, hAD⟩ := hB.1 K n α
  have hD0 : 0 ≤ Real.log |(discr K : ℝ)| := by simp only [discrLogAbsDef_12] at hAD; linarith
  have hP0 : ∀ l, 0 ≤ formHeight (fun j : Fin (e + 1) => (P l).coeff j) := fun l => (hB.1 K _ _).1
  set PolynomialRingsNs1332 : ℝ := Real.log (|(k : ℝ)| + 1) with h_eq_hyp_8506
  have h_le_hyp_6592 : 0 ≤ PolynomialRingsNs1332 := Real.log_nonneg (by linarith)
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h_log_le_hyp_534 : Real.log ((e : ℝ) + 1) ≤ e := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (e : ℝ) + 1 by positivity); linarith
  have h_abs_hyp_36 : ∀ l, formHeight ![(P l).eval (k : K)] + formHeight ![α l] ≤
      formHeight (fun j : Fin (e + 1) => (P l).coeff j) + formHeight α + e * PolynomialRingsNs1332 + e := by
    intro l
    have h1 := h_ne_zero_hyp_1314 K e (P l) (IsPolyCoeffNatDegLePred6 l) k
    have h2 := h_eq_hyp_8192 K n α l
    linarith
  have h_sum_hyp_90 : ∑ l, (formHeight ![(P l).eval (k : K)] + formHeight ![α l]) ≤
      coeffSumPolyDef e α P + n * formHeight α + n * e * PolynomialRingsNs1332 + n * e := by
    calc ∑ l, (formHeight ![(P l).eval (k : K)] + formHeight ![α l])
        ≤ ∑ l : Fin n, (formHeight (fun j : Fin (e + 1) => (P l).coeff j) + formHeight α + e * PolynomialRingsNs1332 + e) :=
          Finset.sum_le_sum fun l _ => h_abs_hyp_36 l
      _ = (∑ l : Fin n, formHeight (fun j : Fin (e + 1) => (P l).coeff j)) + n * (formHeight α + e * PolynomialRingsNs1332 + e) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ ≤ coeffSumPolyDef e α P + n * formHeight α + n * e * PolynomialRingsNs1332 + n * e := by simp only [coeffSumPolyDef]; nlinarith
  set X : ℝ := 1 + coeffSumPolyDef e α P + Real.log |(discr K : ℝ)| with hX
  have h_le_hyp_902 : 0 ≤ coeffSumPolyDef e α P := by
    simp only [coeffSumPolyDef]; exact add_nonneg h_ne_zero_hyp_1368 (Finset.sum_nonneg fun l _ => hP0 l)
  have hX1 : 1 ≤ X := by linarith
  set c2 : ℝ := 2 * ((n : ℝ) ^ 2 + 2) with norm_le_lem_26
  have h_step_hyp_37598 : 0 ≤ c2 := by positivity
  set am : ℝ := (wittSubspaceDef_238 A n d : ℝ) with ham
  have h_le_hyp_10640 : 0 ≤ am := Nat.cast_nonneg _
  set C1 : ℝ := c2 * (n + 1 + n * e) + am with val_fld_5610
  set ArtinGaloisNs674 : ℝ := c2 * n * e with val_fld_1540
  have h_le_hyp_9218 : 0 ≤ ArtinGaloisNs674 := by positivity
  have h_le_hyp_6252 : formHeight α ≤ coeffSumPolyDef e α P := by
    simp only [coeffSumPolyDef]; have := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hP0 l; linarith
  have hbound : |(k : ℝ)| * formHeight ![α i / α j] ≤ C1 * X + ArtinGaloisNs674 * PolynomialRingsNs1332 := by
    refine h_eq_hyp_322.trans ?_
    have h1 : c2 * ∑ l, (formHeight ![(P l).eval (k : K)] + formHeight ![α l]) ≤
        c2 * (coeffSumPolyDef e α P + n * formHeight α + n * e * PolynomialRingsNs1332 + n * e) := mul_le_mul_of_nonneg_left h_sum_hyp_90 h_step_hyp_37598
    have h2 : (n : ℝ) * formHeight α ≤ n * X := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_le_lem_1142
    have h3 : (n : ℝ) * e ≤ n * e * X := le_mul_of_one_le_right (by positivity) hX1
    have h4 : coeffSumPolyDef e α P + n * formHeight α + n * e ≤ (1 + n + n * e) * X := by linarith
    have h5 : c2 * (coeffSumPolyDef e α P + n * formHeight α + n * e) ≤ c2 * ((1 + n + n * e) * X) :=
      mul_le_mul_of_nonneg_left h4 h_step_hyp_37598
    have core_arithmetic_eq_lem_23628 : am * (1 + Real.log |(discr K : ℝ)|) ≤ am * X := mul_le_mul_of_nonneg_left (by linarith) h_le_hyp_10640
    have e1 : c2 * (coeffSumPolyDef e α P + n * formHeight α + n * e * PolynomialRingsNs1332 + n * e) =
        c2 * (coeffSumPolyDef e α P + n * formHeight α + n * e) + c2 * n * e * PolynomialRingsNs1332 := by ring
    have e2 : C1 * X + ArtinGaloisNs674 * PolynomialRingsNs1332 = c2 * ((1 + n + n * e) * X) + am * X + c2 * n * e * PolynomialRingsNs1332 := by
      rw [val_fld_5610, val_fld_1540]; ring
    rw [e2]
    linarith
  have h_lt_hyp_850 : (0 : ℝ) ≤ artinGaloisDef_1328 d := Nat.cast_nonneg _
  have hfin : |(k : ℝ)| ≤ (artinGaloisDef_1328 d : ℝ) * C1 * X + ((artinGaloisDef_1328 d : ℝ) * ArtinGaloisNs674) * PolynomialRingsNs1332 := by
    have := mul_le_mul_of_nonneg_left hbound h_lt_hyp_850
    have matrix_linear_eq_lem_9940 : (artinGaloisDef_1328 d : ℝ) * (C1 * X + ArtinGaloisNs674 * PolynomialRingsNs1332) = (artinGaloisDef_1328 d : ℝ) * C1 * X + ((artinGaloisDef_1328 d : ℝ) * ArtinGaloisNs674) * PolynomialRingsNs1332 := by ring
    linarith
  have habs := h_log_hyp_526 |(k : ℝ)| ((artinGaloisDef_1328 d : ℝ) * C1 * X) ((artinGaloisDef_1328 d : ℝ) * ArtinGaloisNs674) core_arithmetic_exists_lem_758 (by positivity) hfin
  have hcast : (coreArithmeticDef_2168 A artinGaloisDef_1328 n e d : ℝ) = 2 * (artinGaloisDef_1328 d : ℝ) * C1 + ((artinGaloisDef_1328 d : ℝ) * ArtinGaloisNs674) ^ 2 := by
    simp only [coreArithmeticDef_2168, val_fld_5610, val_fld_1540, norm_le_lem_26, ham]; push_cast; ring
  rw [hcast]
  have hsq : ((artinGaloisDef_1328 d : ℝ) * ArtinGaloisNs674) ^ 2 ≤ ((artinGaloisDef_1328 d : ℝ) * ArtinGaloisNs674) ^ 2 * X := le_mul_of_one_le_right (by positivity) hX1
  have matrix_linear_eq_lem_662 : (2 * (artinGaloisDef_1328 d : ℝ) * C1 + ((artinGaloisDef_1328 d : ℝ) * ArtinGaloisNs674) ^ 2) * X =
      2 * ((artinGaloisDef_1328 d : ℝ) * C1 * X) + ((artinGaloisDef_1328 d : ℝ) * ArtinGaloisNs674) ^ 2 * X := by ring
  rw [matrix_linear_eq_lem_662]
  linarith

end Arithmetic2.Roth.Subspace2
