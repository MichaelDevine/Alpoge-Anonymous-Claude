import Mathlib
import Proofs.MatrixLinear.CoreArithmeticNs484SumExists6

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace CoreArithmeticNs1418.CoreArithmeticNs484
open Finset MatrixLinearNs2726 MatrixLinearNs2726.A Real
variable {g : ℕ}

theorem core_arithmetic_exists_of_abs_lem_2 {ν Y : Fin g → Fin g → ℝ} {d : Fin g → ℝ} {η : ℝ} (X : CoreArithmeticNs1322 g → ℝ) (hX : ∀ p, |X p| < 1)
    (n1 : ∀ i, ν i i = 1) (polynomial_rings_not_lem_24 : ∀ i j, i < j → |ν i j| ≤ 3 / 4) (d0 : ∀ i, 0 < d i)
    (d1 : ∀ i j : Fin g, (i : ℕ) + 1 = j → d i ≤ 3 * d j) (d2 : ∀ i : Fin g, (i : ℕ) = 0 → 1 / 3 ≤ d i)
    (hη : ∀ i, 16 * η ≤ d i) (h : ∀ i j, i ≤ j → |IsSumLtPred Y i j - d i * ν i j| ≤ η) :
    ∃ t, (∀ p, matrixDef_400 p t = X p) ∧ (∀ i, mvpoly_poly_det_exists_lem_2 i t = IsSumLtPred Y i i) ∧ ∀ i j, i ≤ j → absDef_186 i j t = Y i j := by
  have w : ∀ i, d i - η ≤ IsSumLtPred Y i i ∧ IsSumLtPred Y i i ≤ d i + η := fun i => by
    have := abs_le.1 (h i i le_rfl)
    rw [n1] at this
    constructor <;> linarith [this.1, this.2]
  have polynomial_rings_lt_lem_158 : ∀ i, 0 < IsSumLtPred Y i i := fun i => by linarith [(w i).1, hη i, d0 i]
  let D : ℕ → ℝ := fun k => k.casesOn 1 fun k => if h : k < g then IsSumLtPred Y ⟨k, h⟩ ⟨k, h⟩ else 1
  have D1 : ∀ i : Fin g, D (i + 1) = IsSumLtPred Y i i := fun i => dif_pos i.2
  have D2 : ∀ i : Fin g, 0 < D i ∧ D i < 4 * IsSumLtPred Y i i := by
    rintro ⟨_ | k, hk⟩
    · exact ⟨one_pos, show (1 : ℝ) < _ by linarith [(w ⟨0, hk⟩).1, hη ⟨0, hk⟩, d2 ⟨0, hk⟩ rfl]⟩
    · have hk' := Nat.lt_of_succ_lt hk
      rw [show D (⟨k + 1, hk⟩ : Fin g) = _ from D1 ⟨k, hk'⟩]
      exact ⟨polynomial_rings_lt_lem_158 _, by linarith [(w ⟨k, hk'⟩).2, (w ⟨k + 1, hk⟩).1, hη ⟨k + 1, hk⟩, d1 ⟨k, hk'⟩ ⟨k + 1, hk⟩ rfl, d0 ⟨k + 1, hk⟩]⟩
  let t : CoreArithmeticNs2664 g → ℝ := fun l => tan (π / 2 * l.elim X fun p =>
    if p.1.1 = p.1.2 then D p.1.1 / IsSumLtPred Y p.1.1 p.1.1 / 2 - 1 else IsSumLtPred Y p.1.1 p.1.2 / IsSumLtPred Y p.1.1 p.1.1)
  have r : ∀ i : Fin g, core_arithmetic_le_lem_14 i t = D i / IsSumLtPred Y i i := fun i => by
    have a := div_pos (D2 i).1 (polynomial_rings_lt_lem_158 i)
    have b := (div_lt_iff₀ (polynomial_rings_lt_lem_158 i)).2 (D2 i).2
    rw [core_arithmetic_le_lem_14, dif_pos i.2]
    simp only [t, Sum.elim_inr, if_true, Fin.eta]
    rw [matrix_linear_eq_of_abs_lem_20 (abs_lt.2 ⟨by linarith, by linarith⟩)]
    ring
  have e : ∀ k ≤ g, complexAnalyticDef_42 k t = (D k)⁻¹ := fun k hk => by
    induction k with
    | zero => exact inv_one.symm
    | succ k ih =>
      rw [matrix_linear_le_lem_274, ih (Nat.le_of_succ_le hk), r ⟨k, hk⟩, D1 ⟨k, hk⟩, div_eq_mul_inv, inv_mul_cancel_left₀ (D2 ⟨k, hk⟩).1.ne']
  have e1 : ∀ i, mvpoly_poly_det_exists_lem_2 i t = IsSumLtPred Y i i := fun i => by rw [mvpoly_poly_det_exists_lem_2, e _ i.2, inv_inv, D1]
  have e2 : ∀ i j, i ≤ j → nu_2 i j t = IsSumLtPred Y i j / IsSumLtPred Y i i := fun i j hij => by
    rcases hij.eq_or_lt with rfl | l
    · rw [div_self (polynomial_rings_lt_lem_158 i).ne']; exact (threeSiteGhzOrWittVar t).one i
    · rw [nu_2, dif_pos l]
      simp only [t, Sum.elim_inr, if_neg l.ne]
      refine matrix_linear_eq_of_abs_lem_20 ?_
      have a := abs_sub_abs_le_abs_sub (IsSumLtPred Y i j) (d i * ν i j)
      rw [abs_mul, abs_of_pos (d0 i)] at a
      rw [abs_div, abs_of_pos (polynomial_rings_lt_lem_158 i), div_lt_one (polynomial_rings_lt_lem_158 i)]
      linarith [h i j hij, (w i).1, hη i, d0 i, mul_le_mul_of_nonneg_left (polynomial_rings_not_lem_24 i j l) (d0 i).le]
  refine ⟨t, fun p => matrix_linear_eq_of_abs_lem_20 (hX p), e1, fun i j hij => ?_⟩
  rw [absDef_186, abs_sum_le_lem_76 (threeSiteGhzOrWittVar t), e1, e2 i j hij, mul_div_cancel₀ _ (polynomial_rings_lt_lem_158 i).ne', sum_mem_lem_712, sub_add_eq_add_sub, sub_eq_iff_eq_add, add_right_inj]
  refine sum_congr rfl fun k hk => ?_
  have hk := (mem_Iio.1 hk).le
  rw [e1, e2 k i hk, e2 k j (hk.trans hij), mul_div_cancel₀ _ (polynomial_rings_lt_lem_158 k).ne', mul_div_assoc]

theorem core_arithmetic_eq_zero_of_has_deriv_lem_6 {a b : ℝ} (h : HasDerivAt (fun s : ℝ => mvpolyPolyDef_720 (a + s * b)) 0 0) : b = 0 := by
  have k := ((((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a).arctan.const_mul (2 / π)).unique h
  have p : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) ≠ 0 := by positivity
  exact (mul_eq_zero.1 (by linarith : (2 / π) * (1 / (1 + (a + id 0 * b) ^ 2)) * b = 0)).resolve_left p

def PolynomialRingsNs1146 (t ξ : CoreArithmeticNs2664 g → ℝ) (f : CoreArithmeticNs2252 (CoreArithmeticNs2664 g)) : Prop := HasDerivAt (fun s : ℝ => f (t + s • ξ)) 0 0

theorem core_arithmetic_eq_zero_of_has_deriv_lem_4 {t ξ : CoreArithmeticNs2664 g → ℝ} (h : ∀ p, HasDerivAt (fun s : ℝ => sumDef_8 (t + s • ξ) p) 0 0) : ξ = 0 := by
  have mul : ∀ {f f'}, PolynomialRingsNs1146 t ξ f → PolynomialRingsNs1146 t ξ f' → PolynomialRingsNs1146 t ξ fun x => f x * f' x := fun a b => (HasDerivAt.mul a b).congr_deriv (by simp)
  have inv : ∀ {f}, PolynomialRingsNs1146 t ξ f → (∀ x, f x ≠ 0) → PolynomialRingsNs1146 t ξ fun x => (f x)⁻¹ := fun a b => (HasDerivAt.inv a (b _)).congr_deriv (by simp)
  have y : ∀ i j, i ≤ j → PolynomialRingsNs1146 t ξ (absDef_186 i j) := fun i j l => by
    simpa [PolynomialRingsNs1146, sumDef_8, Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 (h ⟨(i, j), l⟩)
  have k : ∀ i, PolynomialRingsNs1146 t ξ (mvpoly_poly_det_exists_lem_2 i) ∧ ∀ j, i ≤ j → PolynomialRingsNs1146 t ξ (nu_2 i j) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
    have a : ∀ j, i ≤ j → PolynomialRingsNs1146 t ξ fun x => mvpoly_poly_det_exists_lem_2 i x * nu_2 i j x := fun j l => by
      have e : (fun x => mvpoly_poly_det_exists_lem_2 i x * nu_2 i j x) = fun x => absDef_186 i j x - ∑ k ∈ Iio i, mvpoly_poly_det_exists_lem_2 k x * nu_2 k i x * nu_2 k j x :=
        funext fun x => by rw [absDef_186, abs_sum_le_lem_76 (threeSiteGhzOrWittVar x), add_sub_cancel_right]
      rw [e]
      have m : ∀ k ∈ Iio i, PolynomialRingsNs1146 t ξ fun x => mvpoly_poly_det_exists_lem_2 k x * nu_2 k i x * nu_2 k j x := fun k hk =>
        have hk := mem_Iio.1 hk
        mul (mul (ih k hk).1 ((ih k hk).2 i hk.le)) ((ih k hk).2 j (hk.le.trans l))
      exact (HasDerivAt.fun_sub (y i j l) (HasDerivAt.fun_sum m)).congr_deriv (by simp)
    have b : PolynomialRingsNs1146 t ξ (mvpoly_poly_det_exists_lem_2 i) := by simpa only [(threeSiteGhzOrWittVar _).one, mul_one] using a i le_rfl
    exact ⟨b, fun j l => by
      simpa only [inv_mul_cancel_left₀ ((core_arithmetic_eq_lem_25148 _).pos i).ne'] using mul (inv b fun x => ((core_arithmetic_eq_lem_25148 x).pos i).ne') (a j l)⟩
  have e : ∀ n ≤ g, PolynomialRingsNs1146 t ξ (complexAnalyticDef_42 n) := fun n hn => by
    cases n with
    | zero => exact hasDerivAt_const _ (1 : ℝ)
    | succ n => simpa only [mvpoly_poly_det_exists_lem_2, inv_inv] using inv (k ⟨n, hn⟩).1 fun x => ((core_arithmetic_eq_lem_25148 x).pos _).ne'
  funext l
  rcases l with p | ⟨⟨i, j⟩, hij⟩
  · exact core_arithmetic_eq_zero_of_has_deriv_lem_6 (a := t (.inl p)) (by
      simpa [sumDef_8, matrixDef_400, Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 (h p))
  rcases hij.eq_or_lt with q | l
  · obtain rfl : i = j := q
    have r := mul (inv (e i i.2.le) fun x => (abs_le_lem_782 _ x).ne') (e (i + 1) i.2)
    simp only [matrix_linear_le_lem_274, inv_mul_cancel_left₀ (abs_le_lem_782 _ _).ne', core_arithmetic_le_lem_14, dif_pos i.2] at r
    exact core_arithmetic_eq_zero_of_has_deriv_lem_6 (a := t (.inr ⟨(i, i), hij⟩)) (by simpa using (HasDerivAt.sub_const 2 r).const_mul (1 / 2 : ℝ))
  · have r := (k i).2 j hij
    rw [nu_2, dif_pos (show i < j from l)] at r
    exact core_arithmetic_eq_zero_of_has_deriv_lem_6 r

end CoreArithmeticNs1418.CoreArithmeticNs484
