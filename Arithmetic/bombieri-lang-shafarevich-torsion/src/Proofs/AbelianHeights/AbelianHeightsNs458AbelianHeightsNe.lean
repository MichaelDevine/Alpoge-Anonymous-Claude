import Proofs.PolynomialRings.CoreArithmeticNs1970PolynomialRingsExists
import Proofs.PolynomialRings.MWittSubspaceNs304Part2
set_option autoImplicit false

attribute [local irreducible] PolynomialRingsNs1172.absDef_436

namespace MatrixLinearNs2554.AbelianHeightsNs458
end MatrixLinearNs2554.AbelianHeightsNs458
namespace CoreArithmeticNs1970.AbelianHeightsNs458
open MatrixLinearNs2554 MatrixLinearNs2554.AbelianHeightsNs458
variable [MatrixLinearNs16]
open MvPolynomial Height Matrix
open PolynomialRingsNs (ArtinGaloisStruct462)
noncomputable section

theorem abelian_heights_ne_zero_lem_374 (a b : PolynomialRingsStruct12) : ((a / b : PolynomialRingsStruct12) : ArtinGaloisStruct462) = (a : ArtinGaloisStruct462) / (b : ArtinGaloisStruct462) := map_div₀ (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462) a b
theorem abelian_heights_ne_zero_lem_392 {a : PolynomialRingsStruct12} (h : a ≠ 0) : (a : ArtinGaloisStruct462) ≠ 0 := (map_ne_zero (algebraMap PolynomialRingsStruct12 ArtinGaloisStruct462)).2 h
theorem finrank_lt_lem_64 (a : PolynomialRingsStruct12) (x : ArtinGaloisStruct462) : a • x = (a : ArtinGaloisStruct462) * x := Algebra.smul_def a x
theorem convex_measure_eq_zero_lem_18 : (0 : ℝ) < Module.finrank ℚ PolynomialRingsStruct12 := Nat.cast_pos.2 Module.finrank_pos

theorem log_height_finrank_eq_lem_62 (x : PolynomialRingsStruct12) : ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, x] = logHeight₁ x / Module.finrank ℚ PolynomialRingsStruct12 := by
  rw [ArtinGaloisNs2890.logHeightFinrankDef_2, logHeight_swap, ← logHeight₁_eq_logHeight]

theorem log_height_abs_le_lem (n : ℕ) : logHeight₁ (n : PolynomialRingsStruct12) ≤ Module.finrank ℚ PolynomialRingsStruct12 * n := by
  have := logHeight₁_sum_le (Finset.range n) fun _ => (1 : PolynomialRingsStruct12)
  rw [Finset.sum_const, Finset.sum_const, Finset.card_range, nsmul_one, logHeight₁_one, smul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  exact this.trans (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg n)) convex_measure_eq_zero_lem_18.le)

theorem hint (k : ℤ) : logHeight₁ (k : PolynomialRingsStruct12) ≤ Module.finrank ℚ PolynomialRingsStruct12 * k.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := k.eq_nat_or_neg
  · rw [Int.cast_natCast, Int.natAbs_natCast]; exact log_height_abs_le_lem n
  · rw [Int.cast_neg, logHeight₁_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]; exact log_height_abs_le_lem n

theorem log_height_le_lem_26 {κ : Type} [Fintype κ] (r : κ → PolynomialRingsStruct12) (i j : κ) : ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, r i / r j] ≤ ArtinGaloisNs2890.logHeightFinrankDef_2 r := by
  rw [log_height_finrank_eq_lem_62, logHeight₁_div_eq_logHeight, ArtinGaloisNs2890.logHeightFinrankDef_2]
  refine div_le_div_of_nonneg_right ?_ convex_measure_eq_zero_lem_18.le
  calc logHeight ![r i, r j] = logHeight (r ∘ ![i, j]) := by
        congr 1; funext l; fin_cases l <;> rfl
    _ ≤ logHeight r := logHeight_comp_le _ _

theorem abelian_heights_le_lem_96 (g : ℕ) : (2 + g * g) * 2 ^ g ≤ PolynomialRingsNs1172.T 6 g := by
  have a0 : PolynomialRingsNs1172.Le 0 (PolynomialRingsNs1172.T 0 g) g := PolynomialRingsNs1172.Le.coreArithmeticDef_56 (PolynomialRingsNs1172.core_arithmetic_le_lem_3080 0 g)
  have h2 : PolynomialRingsNs1172.Le 2 (PolynomialRingsNs1172.T 0 g) (2 + g * g) := (PolynomialRingsNs1172.Le.abelian_heights_le_lem_14 (j := 1) (a := 2)).add (a0.mul a0)
  have h3 : PolynomialRingsNs1172.Le 2 (PolynomialRingsNs1172.T 0 g) (2 ^ g) := (PolynomialRingsNs1172.Le.abelian_heights_le_lem_14 (j := 0) (a := 2)).pow a0
  exact PolynomialRingsNs1172.tensorLiouvilleDef_134 3 0 (h2.mul h3)

theorem abelian_heights_le_lem_38 (n : ℕ) : 2 * n * n ≤ PolynomialRingsNs1172.T 10 n := by
  have a0 : PolynomialRingsNs1172.Le 0 (PolynomialRingsNs1172.T 0 n) n := PolynomialRingsNs1172.Le.coreArithmeticDef_56 (PolynomialRingsNs1172.core_arithmetic_le_lem_3080 0 n)
  have h1 : PolynomialRingsNs1172.Le 1 (PolynomialRingsNs1172.T 0 n) (2 * n) := (PolynomialRingsNs1172.Le.abelian_heights_le_lem_14 (j := 0) (a := 2)).mul a0
  exact PolynomialRingsNs1172.tensorLiouvilleDef_134 2 0 (h1.mul (a0.mono (k := 1)))

theorem log_height_sum_le_lem_24 {κ : Type} [Fintype κ] (x : κ → PolynomialRingsStruct12) : logHeight x ≤ ∑ l, logHeight₁ (x l) := by
  classical
  let t : κ → Fin 2 → PolynomialRingsStruct12 := fun l => ![1, x l]
  have t0 : ∀ l, t l ≠ 0 := fun l h => one_ne_zero (congrFun h 0)
  have e := logHeight_fun_prod_eq (K := PolynomialRingsStruct12) (x := t) t0
  let f : κ → κ → Fin 2 := fun l l' => if l' = l then 1 else 0
  have hx : x = (fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f := by
    funext l
    simp only [Function.comp, f, t]
    rw [Finset.prod_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  calc logHeight x = logHeight ((fun I : κ → Fin 2 => ∏ a, t a (I a)) ∘ f) := congrArg logHeight hx
    _ ≤ _ := logHeight_comp_le _ _
    _ = ∑ l, logHeight (t l) := e
    _ = ∑ l, logHeight₁ (x l) := Finset.sum_congr rfl fun l _ => by
        rw [logHeight₁_eq_logHeight, logHeight_swap]

theorem matrix_linear_prop_of_mvpoly_poly_lem_276 (γ : Type) [Fintype γ] (g : ℕ) (R : MvPolynomial γ ℤ) (c : γ → PolynomialRingsStruct12) (U : ℝ)
    (hγ : Fintype.card γ ≤ g) (hR : Arithmetic2.V.EffectiveForm.Bounded2 g R) (hU : 1 ≤ U) (hc : CoreArithmeticNs1970.M.CoreArithmeticNs3500 U c) :
    ArtinGaloisNs2890.logHeightFinrankDef_2 ![1, aeval c R] ≤ (PolynomialRingsNs1172.T 6 g : ℕ) * U := by
  classical
  obtain ⟨IsPolyCoeffNatDegLePred6, hsum⟩ := hR
  rw [log_height_finrank_eq_lem_62, div_le_iff₀ convex_measure_eq_zero_lem_18, mul_assoc]
  have hc' : ∀ i, logHeight₁ (c i) ≤ U * Module.finrank ℚ PolynomialRingsStruct12 := fun i => (div_le_iff₀ convex_measure_eq_zero_lem_18).1 (log_height_finrank_eq_lem_62 (c i) ▸ hc i)
  have hd : (Module.finrank ℚ PolynomialRingsStruct12 : ℝ) ≤ U * Module.finrank ℚ PolynomialRingsStruct12 := le_mul_of_one_le_left convex_measure_eq_zero_lem_18.le hU
  clear hc hU
  generalize U * Module.finrank ℚ PolynomialRingsStruct12 = U at hc' hd ⊢
  have h_le_hyp_6554 : (0 : ℝ) ≤ U := convex_measure_eq_zero_lem_18.le.trans hd
  have hcard : R.support.card ≤ 2 ^ g := by
    refine le_trans ?_ hsum
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun a ha =>
      Nat.one_le_iff_ne_zero.2 (Int.natAbs_ne_zero.2 (MvPolynomial.mem_support_iff.1 ha))
  have h_abs_hyp_36 : ∀ a ∈ R.support, logHeight₁ ((R.coeff a : PolynomialRingsStruct12) * ∏ i, c i ^ a i) ≤
      U * (R.coeff a).natAbs + (g * g * U : ℝ) := by
    intro a ha
    refine (logHeight₁_mul_le _ _).trans (add_le_add ((hint _).trans (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg _))) ?_)
    calc logHeight₁ (∏ i, c i ^ a i) ≤ ∑ i, logHeight₁ (c i ^ a i) := logHeight₁_prod_le _ _
      _ = ∑ i, (a i : ℝ) * logHeight₁ (c i) := Finset.sum_congr rfl fun i _ => logHeight₁_pow _ _
      _ ≤ ∑ _i : γ, (g : ℝ) * U := Finset.sum_le_sum fun i _ => mul_le_mul
          (by exact_mod_cast ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree R i)).trans IsPolyCoeffNatDegLePred6)
          (hc' i) (zero_le_logHeight₁ _) (Nat.cast_nonneg _)
      _ = Fintype.card γ * ((g : ℝ) * U) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((g : ℝ) * U) := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ)
          (mul_nonneg (Nat.cast_nonneg _) h_le_hyp_6554)
      _ = g * g * U := by ring
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  simp only [eq_intCast]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [NumberField.totalWeight_eq_finrank]
  have hs := Finset.sum_le_sum h_abs_hyp_36
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hs
  have hS1 : (∑ a ∈ R.support, ((R.coeff a).natAbs : ℝ)) ≤ 2 ^ g := by exact_mod_cast hsum
  have hA : (R.support.card : ℝ) ≤ 2 ^ g := by exact_mod_cast hcard
  have diff_on_diff_exists_lem_8 : Real.log (R.support.card : ℝ) ≤ R.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have hB : (0 : ℝ) ≤ g * g * U := mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h_le_hyp_6554
  have hT : (((2 + g * g) * 2 ^ g : ℕ) : ℝ) ≤ (PolynomialRingsNs1172.T 6 g : ℕ) := by exact_mod_cast abelian_heights_le_lem_96 g
  push_cast at hT
  have hAB : (R.support.card : ℝ) * (g * g * U) ≤ 2 ^ g * (g * g * U) := mul_le_mul_of_nonneg_right hA hB
  have h1 := mul_le_mul hd (diff_on_diff_exists_lem_8.trans hA) (Real.log_natCast_nonneg _) h_le_hyp_6554
  have h2 := mul_le_mul_of_nonneg_left hS1 h_le_hyp_6554
  have hTU := mul_le_mul_of_nonneg_right hT h_le_hyp_6554
  linarith

theorem ev : CoreArithmeticNs1970.M.MvpolyPolyStruct214 := by
  refine ⟨fun γ _ g R c U hγ hR hU hc => matrix_linear_prop_of_mvpoly_poly_lem_276 γ g R c U hγ hR hU hc, fun a b => ?_, fun n => ?_⟩
  · rw [log_height_finrank_eq_lem_62, log_height_finrank_eq_lem_62, log_height_finrank_eq_lem_62, ← add_div, div_eq_mul_inv a]
    exact div_le_div_of_nonneg_right ((logHeight₁_mul_le _ _).trans_eq (by rw [logHeight₁_inv])) convex_measure_eq_zero_lem_18.le
  · rw [log_height_finrank_eq_lem_62, div_le_iff₀' convex_measure_eq_zero_lem_18]; exact log_height_abs_le_lem n

end
end CoreArithmeticNs1970.AbelianHeightsNs458

