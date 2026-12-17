import Proofs.General.AuxLemmas80
import Proofs.Weierstrass.WeierstrassNumberFieldFinrank3

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604.AuxStruct23
open Polynomial NumberField Finset Module Height
open Polynomial.Bivariate (swap)
open scoped Classical

namespace AuxNs1361

theorem ne_zero_of_option_lem_7 {K : Type} [Field K] {de : ℕ} (f : AuxNs2124 K de) (x : Option K) (n : ℕ) :
    ∃ c : K, c ≠ 0 ∧ f.aux_sym_47^[n] (aux_sym_8458 x) = c • aux_sym_8458 ((aux_sym_4418 f)^[n] x) := by
  obtain ⟨-, -, -, -, -, -, -, ne, aux_sym_10448⟩ := M.aux_lem_26207 K de f
  induction n with
  | zero => exact ⟨1, one_ne_zero, (one_smul _ _).symm⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih
    obtain ⟨a, ha, e'⟩ := aux_sym_3628.aux_lem_11091 (ne _ (aux_sym_3628.aux_ne_zero_lem_1108 ((aux_sym_4418 f)^[n] x)))
    refine ⟨c ^ de * a⁻¹, mul_ne_zero (pow_ne_zero _ hc) (inv_ne_zero ha), ?_⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', e, aux_sym_10448, aux_sym_4418.eq_1 f ((aux_sym_4418 f)^[n] x), e', smul_smul,
      inv_mul_cancel_right₀ ha]

theorem of_option_lem_22 {K : Type} [Field K] {de : ℕ} (f : AuxNs2124 K de) (x : Option K) {m n : ℕ} (h : m ≠ n)
    (e : (aux_sym_4418 f)^[m] x = (aux_sym_4418 f)^[n] x) : optionDef_91 f x := by
  wlog hmn : m < n generalizing m n
  · exact this h.symm e.symm (by omega)
  obtain ⟨a, ha, e₁⟩ := ne_zero_of_option_lem_7 f x m
  obtain ⟨b, hb, e₂⟩ := ne_zero_of_option_lem_7 f x n
  exact ⟨m, n, hmn, b * a⁻¹, mul_ne_zero hb (inv_ne_zero ha), by rw [e₁, e₂, e, smul_smul, inv_mul_cancel_right₀ ha]⟩

theorem aux_lem_338 (de : ℕ) : numberFieldFinrankOptionDef_2 de := by
  intro hde aux_sym_7269
  obtain ⟨c, hc, h⟩ := aux_sym_10209 de hde aux_sym_7269
  have t := aux_lem_30598
  have h_step_27639 := t.aux_sym_9946 t.m0 (t.aux_sym_1112 aux_lem_5093.aux_sym_10046 t.m0)
  obtain ⟨C, -, aux_sym_9946⟩ := h_step_27639 de hde
  refine ⟨2 * c, fun K _ _ f x hx => ?_⟩
  have s0 : 0 ≤ size f := (Nat.cast_nonneg _).trans (t.aux_sym_5754 h_step_27639 (t.aux_sym_3185 t.m0 h_step_27639) de hde K f ∅).1
  have h := h K f
  rw [← Nat.cast_pow, ← Nat.cast_mul] at h
  have aux_sym_3759 : 0 < c * finrank ℚ K ^ 1080 := Nat.mul_pos hc (pow_pos finrank_pos _)
  rw [mul_assoc]
  generalize c * finrank ℚ K ^ 1080 = N at h aux_sym_3759 ⊢
  have D1 : (1 : ℝ) ≤ de := by exact_mod_cast (by omega : 1 ≤ de)
  have ht : ∀ n, filterDef_7 f ((aux_sym_4418 f)^[n] x) = (de : ℝ) ^ n * filterDef_7 f x := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', eq_of_option_lem_40, aux_sym_4418.eq_1 f ((aux_sym_4418 f)^[n] x),
        (aux_sym_9946 K f _ ((t.m0 K de f).2.2.2.2.2.2.2.1 _ (aux_sym_3628.aux_ne_zero_lem_1108 _))).2.2.2.2.2, (aux_sym_9946 K f _ (aux_sym_3628.aux_ne_zero_lem_1108 _)).2.2.2.1,
        ← eq_of_option_lem_40, ih, pow_succ', mul_assoc]
  by_contra hn
  have := h ((range (N + 1)).image fun n => (aux_sym_4418 f)^[n] x) fun y hy => by
    obtain ⟨n, hn', rfl⟩ := mem_image.1 hy
    have p : (0 : ℝ) < (de : ℝ) ^ N := by positivity
    rw [ht]
    calc _ ≤ (de : ℝ) ^ N * (size f / de ^ (2 * N)) := mul_le_mul (pow_le_pow_right₀ D1 (Nat.lt_succ_iff.1
          (mem_range.1 hn'))) (not_le.1 hn).le (aux_sym_9946 K f _ (aux_sym_3628.aux_ne_zero_lem_1108 x)).2.1 p.le
      _ = size f / de ^ N := by rw [two_mul, pow_add, ← mul_div_assoc, mul_div_mul_left _ _ p.ne']
      _ ≤ _ := div_le_div_of_nonneg_left s0 (Nat.cast_pos.2 aux_sym_3759)
          (by exact_mod_cast (Nat.lt_pow_self (by omega : 1 < de)).le)
  rw [card_image_of_injective _ fun m n e => by_contra fun hmn => hx (of_option_lem_22 f x hmn e), card_range,
    Nat.cast_le] at this
  omega

open MvPolynomial in
def aux_decl_908 {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] : AuxNs2124 K 4 where
  F := M.aux_sym_198 4 ![-W.b₈, -2 * W.b₆, -W.b₄, 0, 1]
  G := M.aux_sym_198 4 ![W.b₆, 2 * W.b₄, W.b₂, 4, 0]
  fld_1286 := M.aux_lem_17386 _ _
  fld_449 := M.aux_lem_17386 _ _
  aux_sym_5360 v aux_sym_6589 := by
    by_contra hn
    push Not at hn
    rw [M.aeval_lem_9, M.aeval_lem_9] at hn
    refine (W.map (algebraMap K (AlgebraicClosure K))).addSubMap_ne_zero (x := ![v 0 ^ 2, 2 * v 0 * v 1, v 1 ^ 2])
      (fun h => aux_sym_6589 (funext fun i => ?_)) (funext fun i => ?_)
    · fin_cases i
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 0)
      · exact pow_eq_zero_iff two_ne_zero |>.1 (congrFun h 2)
    · obtain ⟨h₁, h₂⟩ := hn
      simp [Fin.sum_univ_five, map_ofNat] at h₁ h₂
      fin_cases i <;> simp [WeierstrassCurve.addSubMap]
      · linear_combination h₁
      · linear_combination h₂
      · ring

theorem of_weierstrass_lem_42 {K : Type} [Field K] (W : WeierstrassCurve K) [W.IsElliptic] (x z : K) : (aux_decl_908 W).aux_sym_47 ![x, z] =
    ![x ^ 4 - W.b₄ * x ^ 2 * z ^ 2 - 2 * W.b₆ * x * z ^ 3 - W.b₈ * z ^ 4,
      4 * x ^ 3 * z + W.b₂ * x ^ 2 * z ^ 2 + 2 * W.b₄ * x * z ^ 3 + W.b₆ * z ^ 4] := by
  rw [AuxNs2124.aux_sym_47, aux_decl_908]
  simp only [M.eval_lem_4]
  congr 1
  · simp [Fin.sum_univ_five]; ring
  · congr 1; simp [Fin.sum_univ_five]; ring

open WeierstrassCurve.Affine in
theorem eq_of_weierstrass_lem_27 {K : Type} [Field K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic] (P : W.toAffine.Point) :
    aux_sym_4418 (aux_decl_908 W) (auxDef_3596 P.xRep) = auxDef_3596 (P + P).xRep := by
  cases P with
  | zero =>
    change aux_sym_4418 (aux_decl_908 W) (auxDef_3596 (aux_sym_8458 none)) = auxDef_3596 ((0 : W.toAffine.Point) + 0).xRep
    rw [aux_sym_3628.eq_of_option_lem_8, add_zero, aux_sym_4418, aux_sym_8458, of_weierstrass_lem_42, Point.xRep_zero]
    simp [auxDef_3596]
  | some x y h =>
    have e := (equation_iff x y).1 h.1
    have g : 4 * x ^ 3 * 1 + W.b₂ * x ^ 2 * 1 ^ 2 + 2 * W.b₄ * x * 1 ^ 3 + W.b₆ * 1 ^ 4 =
        (y - W.toAffine.negY x y) ^ 2 := by
      simp only [WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination -4 * e
    rw [Point.xRep_some, show ![x, 1] = aux_sym_8458 (some x) from rfl, aux_sym_3628.eq_of_option_lem_8, aux_sym_4418, aux_sym_8458, of_weierstrass_lem_42, g]
    by_cases hy : y = W.toAffine.negY x y
    · rw [Point.add_self_of_Y_eq hy, Point.xRep_zero, ← hy]
      simp [auxDef_3596]
    · have hy' := sub_ne_zero.2 hy
      rw [Point.add_self_of_Y_ne hy, Point.xRep_some, slope_of_Y_ne rfl hy]
      simp only [auxDef_3596, Matrix.cons_val_one, Matrix.cons_val_zero, pow_ne_zero 2 hy', one_ne_zero, if_false, div_one,
        Option.some.injEq, addX]
      field_simp
      simp only [WeierstrassCurve.b₈, WeierstrassCurve.b₄, WeierstrassCurve.b₆, negY]
      linear_combination (W.a₁ ^ 2 + 4 * W.a₂ + 8 * x) * e

theorem aux_decl_185 : weierstrassNumberFieldFinrankDef_16 := by
  intro aux_sym_7269
  obtain ⟨c, -, h⟩ := aux_lem_20458 4 (by norm_num) aux_sym_7269
  refine ⟨2 * c, fun K _ _ _ W _ T hT => ?_⟩
  have it : ∀ (P : W.toAffine.Point) n, (aux_sym_4418 (aux_decl_908 W))^[n] (auxDef_3596 P.xRep) = auxDef_3596 (2 ^ n • P).xRep := fun P n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, eq_of_weierstrass_lem_27, pow_succ', mul_smul, two_smul]
  have a := h K (aux_decl_908 W) (T.image fun P => auxDef_3596 P.xRep) fun x hx => by
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hx
    obtain ⟨m, -, n, -, hmn, e⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := fun n : ℕ => 2 ^ n • P)
      (t := (AddSubmonoid.multiples P : Set W.toAffine.Point)) (fun n _ => ⟨2 ^ n, rfl⟩) (hT P hP).finite_multiples
    exact of_option_lem_22 _ _ hmn (by rw [it, it, e])
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le] at a
  have back : ∀ P : W.toAffine.Point, aux_sym_8458 (auxDef_3596 P.xRep) = P.xRep := fun P => by
    cases P with
    | zero => exact congrArg aux_sym_8458 (aux_sym_3628.eq_of_option_lem_8 none)
    | some x y h => exact congrArg aux_sym_8458 (aux_sym_3628.eq_of_option_lem_8 (some x))
  have b := card_le_mul_card_image (f := fun P : W.toAffine.Point => auxDef_3596 P.xRep) T 2 fun x hx => by
    obtain ⟨P, -, rfl⟩ := mem_image.1 hx
    refine (card_le_card (t := {P, -P}) fun Q hQ => ?_).trans card_le_two
    have := congrArg aux_sym_8458 (mem_filter.1 hQ).2
    rw [back, back] at this
    simpa using WeierstrassCurve.Affine.Point.eq_or_eq_neg_of_xRep_eq_xRep this
  rw [mul_assoc]
  exact b.trans (Nat.mul_le_mul_left _ a)

end AuxNs1361

end AuxNs604.AuxStruct23

theorem AuxNs604.aux_lem_15863 : AuxNs604.weierstrassNumberFieldFinrankDef_16 := AuxNs604.AuxStruct23.AuxNs1361.aux_decl_185

theorem AuxNs604.aux_lem_26780 (de : ℕ) : AuxNs604.numberFieldFinrankOptionDef_2 de := AuxNs604.AuxStruct23.AuxNs1361.aux_lem_338 de
