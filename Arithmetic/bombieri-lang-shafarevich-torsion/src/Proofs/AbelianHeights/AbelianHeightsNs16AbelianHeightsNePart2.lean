import Proofs.CoreArithmetic.MatrixLinearNs184CoreArithmetic3606
import Proofs.AbelianHeights.MatrixLinearNs184FinrankCardExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184.AbelianHeightsNs16
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace MatrixLinearNs510

theorem abelian_heights_ne_zero_lem_256 {K : Type} [Field K] {de : ℕ} (f : AbelianHeightsNs180 K de) (x : Option K) (n : ℕ) :
    ∃ c : K, c ≠ 0 ∧ f.arithmeticAction^[n] (mvpolyPolyMatrixDef_112 x) = c • mvpolyPolyMatrixDef_112 ((IsAbsExistsPred156 f)^[n] x) := by
  obtain ⟨-, -, -, -, -, -, -, ne, matrix_linear_le_lem_2338⟩ := M.coeff_eq_lem_802 K de f
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨a, ha, e'⟩ := ArtinGaloisNs1088.artin_galois_ne_zero_lem_280 (ne _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 ((IsAbsExistsPred156 f)^[n] x)))
    refine ⟨c ^ de * a⁻¹, mul_ne_zero (pow_ne_zero _ hc) (inv_ne_zero ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, matrix_linear_le_lem_2338, IsAbsExistsPred156.eq_1 f ((IsAbsExistsPred156 f)^[n] x), e', smul_smul,
      inv_mul_cancel_right₀ ha]

theorem abelian_heights_prop_lem_264 {K : Type} [Field K] {de : ℕ} (f : AbelianHeightsNs180 K de) (x : Option K) {m n : ℕ} (h : m ≠ n)
    (e : (IsAbsExistsPred156 f)^[m] x = (IsAbsExistsPred156 f)^[n] x) : IsCoreArithmeticExistsPred306 f x := by
  wlog hmn : m < n generalizing m n
  · exact this h.symm e.symm (by omega)
  obtain ⟨a, ha, e₁⟩ := abelian_heights_ne_zero_lem_256 f x m
  obtain ⟨b, hb, e₂⟩ := abelian_heights_ne_zero_lem_256 f x n
  exact ⟨m, n, hmn, b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), by rw [e₁, e₂, e, smul_smul, inv_mul_cancel_right₀ ha]⟩

theorem abelian_heights_eq_lem_20 (de : ℕ) : IsFinrankExistsPred184 de := by
  intro hde matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨c, hc, h⟩ := card_le_lem_1152 de hde matrix_linear_mem_of_mvpoly_poly_lem_134
  have t := core_arithmetic_prop_lem_3606
  have h_le_hyp_7724 := t.abelian_heights_eq_lem_2914 t.m0 (t.log_sum_prod_exists_lem core_arithmetic_prop_lem_616.combinatoricsGraphDef_634 t.m0)
  obtain ⟨C, -, abelian_heights_eq_lem_2914⟩ := h_le_hyp_7724 de hde
  refine ⟨2 * c, fun K _ _ f x hx => ?_⟩
  have s0 : 0 ≤ size f := (Nat.cast_nonneg _).trans (t.abelian_heights_eq_lem_1660 h_le_hyp_7724 (t.val_fld_1812 t.m0 h_le_hyp_7724) de hde K f ∅).1
  have h := h K f
  rw [← Nat.cast_pow, ← Nat.cast_mul] at h
  have MatrixLinearNs996 : 0 < c * finrank ℚ K ^ 1080 := Nat.mul_pos hc (pow_pos finrank_pos _)
  rw [mul_assoc]
  generalize c * finrank ℚ K ^ 1080 = N at h MatrixLinearNs996 ⊢
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  have ht : ∀ n, logHeightDef_4 f ((IsAbsExistsPred156 f)^[n] x) = (de : ℝ) ^ n * logHeightDef_4 f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', abelian_heights_eq_lem_1628, IsAbsExistsPred156.eq_1 f ((IsAbsExistsPred156 f)^[n] x),
        (abelian_heights_eq_lem_2914 K f _ ((t.m0 K de f).2.2.2.2.2.2.2.1 _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 _))).2.2.2.2.2, (abelian_heights_eq_lem_2914 K f _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 _)).2.2.2.1,
        ← abelian_heights_eq_lem_1628, ih, pow_succ', mul_assoc]
  by_contra hn
  have := h ((range (N + 1)).image fun n => (IsAbsExistsPred156 f)^[n] x) fun y hy => by
    obtain ⟨n, hn', rfl⟩ := mem_image.1 hy
    have p : (0 : ℝ) < (de : ℝ) ^ N := by positivity
    rw [ht]
    calc _ ≤ (de : ℝ) ^ N * (size f / de ^ (2 * N)) := mul_le_mul (pow_le_pow_right₀ D1 (Nat.lt_succ_iff.1
          (mem_range.1 hn'))) (not_le.1 hn).le (abelian_heights_eq_lem_2914 K f _ (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_360 x)).2.1 p.le
      _ = size f / de ^ N := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
      _ ≤ _ := div_le_div_of_nonneg_left s0 (Nat.cast_pos.2 MatrixLinearNs996)
          (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < de)).le)
  rw [card_image_of_injective _ fun m n e => by_contra fun hmn => hx (abelian_heights_prop_lem_264 f x hmn e), card_range,
    Nat.cast_le] at this
  omega

open MvPolynomial in
def sum_exists_lem_278 {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] : AbelianHeightsNs180 K 4 where
  F := M.sum_eq_lem_32 4 ![-W.b₈, -2 * W.b₆, -W.b₄, 0, 1]
  G := M.sum_eq_lem_32 4 ![W.b₆, 2 * W.b₄, W.b₂, 4, 0]
  val_fld_2882 := M.mvpoly_poly_eq_lem_1394 _ _
  val_fld_970 := M.mvpoly_poly_eq_lem_1394 _ _
  matrix_linear_eq_zero_lem_812 v core_arithmetic_eq_lem_15176 := by
    by_contra hn
    push Not at hn
    rw [M.polynomial_rings_prop_of_mvpoly_poly_lem_116, M.polynomial_rings_prop_of_mvpoly_poly_lem_116] at hn
    refine (W.map (algebraMap K (AlgebraicClosure K))).addSubMap_ne_zero (x := ![v 0 ^ 2, 2 * v 0 * v 1, v 1 ^ 2])
      (fun h => core_arithmetic_eq_lem_15176 (funext fun i => ?_)) (funext fun i => ?_)
    · fin_cases i
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 0)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 2)
    · obtain ⟨h₁, h₂⟩ := hn
      simp [Fin.sum_univ_five, map_ofNat] at h₁ h₂
      fin_cases i <;> simp [WeierstrassCurve.addSubMap]
      · linear_combination h₁
      · linear_combination h₂
      · ring

theorem abelian_heights_eq_lem_1936 {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] (x z : K) : (sum_exists_lem_278 W).arithmeticAction ![x, z] =
    ![x ^ 4 - W.b₄ * x ^ 2 * z ^ 2 - 2 * W.b₆ * x * z ^ 3 - W.b₈ * z ^ 4,
      4 * x ^ 3 * z + W.b₂ * x ^ 2 * z ^ 2 + 2 * W.b₄ * x * z ^ 3 + W.b₆ * z ^ 4] := by
  rw [AbelianHeightsNs180.arithmeticAction, sum_exists_lem_278]
  simp only [M.polynomial_rings_prop_of_mvpoly_poly_lem_26]
  congr 1
  · simp [Fin.sum_univ_five]; ring
  · congr 1; simp [Fin.sum_univ_five]; ring

open WeierstrassCurve.Affine in
theorem abelian_heights_eq_lem_990 {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    IsAbsExistsPred156 (sum_exists_lem_278 W) (IsAbelianHeightsExistsPred68 P.xRep) = IsAbelianHeightsExistsPred68 (P + P).xRep := by
  cases P with
  | zero =>
    change IsAbsExistsPred156 (sum_exists_lem_278 W) (IsAbelianHeightsExistsPred68 (mvpolyPolyMatrixDef_112 none)) = IsAbelianHeightsExistsPred68 ((0 : W.toAffine.Point) + 0).xRep
    rw [ArtinGaloisNs1088.abelian_heights_ne_zero_lem_34, add_zero, IsAbsExistsPred156, mvpolyPolyMatrixDef_112, abelian_heights_eq_lem_1936, Point.xRep_zero]
    simp [IsAbelianHeightsExistsPred68]
  | some x y h =>
    have e := (equation_iff x y).1 h.1
    have g : 4 * x ^ 3 * 1 + W.b₂ * x ^ 2 * 1 ^ 2 + 2 * W.b₄ * x * 1 ^ 3 + W.b₆ * 1 ^ 4 =
        (y - W.toAffine.negY x y) ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination -4 * e
    rw [Point.xRep_some, show ![x, 1] = mvpolyPolyMatrixDef_112 (some x) from rfl, ArtinGaloisNs1088.abelian_heights_ne_zero_lem_34, IsAbsExistsPred156, mvpolyPolyMatrixDef_112, abelian_heights_eq_lem_1936, g]
    by_cases hy : y = W.toAffine.negY x y
    · rw [Point.add_self_of_Y_eq hy, Point.xRep_zero, ← hy]
      simp [IsAbelianHeightsExistsPred68]
    · have hy' := sub_ne_zero.2 hy
      rw [Point.add_self_of_Y_ne hy, Point.xRep_some, slope_of_Y_ne rfl hy]
      simp only [IsAbelianHeightsExistsPred68, Matrix.cons_val_one, Matrix.cons_val_zero, pow_ne_zero 2 hy', one_ne_zero, if_false, div_one,
        Option.some.injEq, addX]
      field_simp
      simp only [WeierstrassCurve.b₈, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * e

theorem core_arithmetic_eq_lem_118 : IsFinrankCardExistsPred8 := by
  intro matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨c, -, h⟩ := core_arithmetic_eq_lem_15834 4 (by norm_num) matrix_linear_mem_of_mvpoly_poly_lem_134
  refine ⟨2 * c, fun K _ _ _ W _ T hT => ?_⟩
  have it : ∀ (P : W.toAffine.Point) n, (IsAbsExistsPred156 (sum_exists_lem_278 W))^[n] (IsAbelianHeightsExistsPred68 P.xRep) = IsAbelianHeightsExistsPred68 (2 ^ n • P).xRep := fun P n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, abelian_heights_eq_lem_990, pow_succ', mul_smul, two_smul]
  have a := h K (sum_exists_lem_278 W) (T.image fun P => IsAbelianHeightsExistsPred68 P.xRep) fun x hx => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => 2 ^ n • P)
      (t := (AddSubmonoid.multiples P : Set W.toAffine.Point)) (fun n _ => ⟨2 ^ n, rfl⟩) (hT P hP).finite_multiples
    exact abelian_heights_prop_lem_264 _ _ hmn (by rw [it, it, e])
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at a
  have back : ∀ P : W.toAffine.Point, mvpolyPolyMatrixDef_112 (IsAbelianHeightsExistsPred68 P.xRep) = P.xRep := fun P => by
    cases P with
    | zero => exact congrArg mvpolyPolyMatrixDef_112 (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_34 none)
    | some x y h => exact congrArg mvpolyPolyMatrixDef_112 (ArtinGaloisNs1088.abelian_heights_ne_zero_lem_34 (some x))
  have b := card_le_mul_card_image (f := fun P : W.toAffine.Point => IsAbelianHeightsExistsPred68 P.xRep) T 2 fun x hx => by
    obtain ⟨P, -, rfl⟩ := mem_image.1 hx
    refine (card_le_card (t := {P, -P}) fun Q hQ => ?_).trans card_le_two
    have := congrArg mvpolyPolyMatrixDef_112 (mem_filter.1 hQ).2
    rw [back, back] at this
    simpa using WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this
  rw [mul_assoc]
  exact b.trans (Nat.mul_le_mul_left _ a)

end MatrixLinearNs510

end MatrixLinearNs184.AbelianHeightsNs16

theorem MatrixLinearNs184.abelian_heights_eq_lem_1554 : MatrixLinearNs184.IsFinrankCardExistsPred8 := MatrixLinearNs184.AbelianHeightsNs16.MatrixLinearNs510.core_arithmetic_eq_lem_118

theorem MatrixLinearNs184.abelian_heights_eq_lem_2566 (de : ℕ) : MatrixLinearNs184.IsFinrankExistsPred184 de := MatrixLinearNs184.AbelianHeightsNs16.MatrixLinearNs510.abelian_heights_eq_lem_20 de
