module

public import Proofs.AbelianHeights.CorollariesAbelianHeights486
public import Proofs.AbelianHeights.AbelianHeightsReductionNReductionAbelianHeightsReduc

@[expose] public section

namespace Corollaries

open PowerSeries WeierstrassCurve
open scoped Classical
open AbelianHeightsReductionNs

section Family

variable {K : Type} [Field K] [CharZero K]

private structure AbelianHeightsFamilyNs (W : WeierstrassCurve (LaurentSeries K))
    (W₀ : WeierstrassCurve K) : Prop where
  short : W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0
  val_fld_1938 : W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 0
  val_fld_5092 : AbelianHeightsReductionNs4 W.a₄ W₀.a₄
  val_fld_6428 : AbelianHeightsReductionNs4 W.a₆ W₀.a₆
  separable : ∀ x : K, x ^ 3 + W₀.a₄ * x + W₀.a₆ = 0 → 3 * x ^ 2 + W₀.a₄ ≠ 0

variable {W : WeierstrassCurve (LaurentSeries K)} {W₀ : WeierstrassCurve K}

private lemma abelian_heights_eq_lem_2270 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x y : R} (hxy : V.toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + V.a₄ * x + V.a₆ := by
  have := (Affine.equation_iff x y).1 hxy
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, h3] at this
  linear_combination this

omit [CharZero K] in
private lemma AbelianHeightsFamilyNs.mvpoly_poly_eq_lem_26 (hg : AbelianHeightsFamilyNs W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : AbelianHeightsReductionNs4 x a) (hy : AbelianHeightsReductionNs4 y b) :
    b ^ 2 = a ^ 3 + W₀.a₄ * a + W₀.a₆ :=
  (hy.pow 2).convex_measure_mem_lem_14 (by
    rw [abelian_heights_eq_lem_2270 hg.short h]
    exact ((hx.pow 3).add (hg.val_fld_5092.mul hx)).add hg.val_fld_6428)

private lemma AbelianHeightsFamilyNs.abelian_heights_prop_lem (hg : AbelianHeightsFamilyNs W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : AbelianHeightsReductionNs4 x a) (hy : AbelianHeightsReductionNs4 y b) :
    W₀.toAffine.Nonsingular a b := by
  have e₀ := hg.mvpoly_poly_eq_lem_26 h hx hy
  obtain ⟨h1, h2, h3⟩ := hg.val_fld_1938
  rw [Affine.nonsingular_iff']
  refine ⟨(Affine.equation_iff a b).2 (by rw [h1, h2, h3]; linear_combination e₀), ?_⟩
  rw [h1, h2, h3]
  by_cases hb : b = 0
  · left
    have hs := hg.separable a (by rw [hb] at e₀; linear_combination -e₀)
    intro h0
    apply hs
    linear_combination -h0
  · right
    intro h0
    apply hb
    have h2b : (2 : K) * b = 0 := by linear_combination h0
    simpa using h2b

omit [CharZero K] in
private lemma AbelianHeightsFamilyNs.abelian_heights_prop_lem_82 (hg : AbelianHeightsFamilyNs W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Equation x y) (hx : AbelianHeightsReductionNs2 0 x) : AbelianHeightsReductionNs2 0 y := by
  by_contra hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (by simp [AbelianHeightsReductionNs2])
  obtain ⟨o, ho⟩ := abelian_heights_eq_lem_3044 hy0
  have hrhs : AbelianHeightsReductionNs2 0 (y ^ 2) := by
    rw [abelian_heights_eq_lem_2270 hg.short h]
    have hxr := coeff_prop_lem_2 hx
    exact (((hxr.pow 3).add (hg.val_fld_5092.mul hxr)).add hg.val_fld_6428).abelian_heights_prop_lem_162
  unfold AbelianHeightsReductionNs2 at hy hrhs
  rw [ho, not_le, WithTop.coe_lt_coe] at hy
  rw [sq, HahnSeries.orderTop_mul, ho, ← WithTop.coe_add, WithTop.coe_le_coe] at hrhs
  omega

private noncomputable def coeffAbsDef_2 (hg : AbelianHeightsFamilyNs W W₀) :
    W.toAffine.Point → W₀.toAffine.Point
  | .zero => 0
  | .some x y h =>
    if hx : AbelianHeightsReductionNs2 0 x then
      .some (x.coeff 0) (y.coeff 0) (hg.abelian_heights_prop_lem h.1 (coeff_prop_lem_2 hx)
        (coeff_prop_lem_2 (hg.abelian_heights_prop_lem_82 h.1 hx)))
    else 0

private lemma abelian_heights_eq_lem_1046 (hg : AbelianHeightsFamilyNs W W₀) {x y : LaurentSeries K} {a b : K}
    (h : W.toAffine.Nonsingular x y) (h₀ : W₀.toAffine.Nonsingular a b) (hx : AbelianHeightsReductionNs4 x a)
    (hy : AbelianHeightsReductionNs4 y b) : coeffAbsDef_2 hg (.some x y h) = .some a b h₀ := by
  obtain rfl := hx.coeff
  obtain rfl := hy.coeff
  simp only [coeffAbsDef_2, hx.abelian_heights_prop_lem_162, ↓reduceDIte]

private lemma abelian_heights_eq_zero_lem_222 (hg : AbelianHeightsFamilyNs W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Nonsingular x y) (hx : ¬ AbelianHeightsReductionNs2 0 x) :
    coeffAbsDef_2 hg (.some x y h) = 0 := by
  simp only [coeffAbsDef_2, hx, ↓reduceDIte]

private lemma abelian_heights_eq_lem_1990 (hg : AbelianHeightsFamilyNs W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₁ b₁ a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h₁₀ : W₀.toAffine.Nonsingular a₁ b₁)
    (h_step_hyp_24180 : W₀.toAffine.Nonsingular a₂ b₂) (h_step_hyp_4816 : AbelianHeightsReductionNs4 x₁ a₁) (h_step_hyp_5204 : AbelianHeightsReductionNs4 y₁ b₁)
    (h_step_hyp_49016 : AbelianHeightsReductionNs4 x₂ a₂) (h_step_hyp_530 : AbelianHeightsReductionNs4 y₂ b₂) :
    coeffAbsDef_2 hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₁ b₁ h₁₀ + .some a₂ b₂ h_step_hyp_24180 := by
  have e₁ := abelian_heights_eq_lem_2270 hg.short h₁.1
  have e₂ := abelian_heights_eq_lem_2270 hg.short h₂.1
  have h_eq_hyp_4620 := hg.mvpoly_poly_eq_lem_26 h₁.1 h_step_hyp_4816 h_step_hyp_5204
  have h_eq_hyp_9664 := hg.mvpoly_poly_eq_lem_26 h₂.1 h_step_hyp_49016 h_step_hyp_530
  have r2 : AbelianHeightsReductionNs4 (2 : LaurentSeries K) 2 := by simpa using abelian_heights_eq_lem_3068 (K := K) 2
  have matrix_linear_le_lem_238 : AbelianHeightsReductionNs4 (3 : LaurentSeries K) 3 := by simpa using abelian_heights_eq_lem_3068 (K := K) 3
  by_cases H₀ : a₁ = a₂ ∧ b₁ = -b₂
  · rw [Affine.Point.add_of_Y_eq H₀.1 (by rw [abelian_heights_eq_lem_3230 hg.val_fld_1938]; exact H₀.2)]
    by_cases H : x₁ = x₂ ∧ y₁ = -y₂
    · rw [Affine.Point.add_of_Y_eq H.1 (by rw [abelian_heights_eq_lem_3230 hg.short]; exact H.2)]
      rfl
    rw [Affine.Point.add_some (by rwa [abelian_heights_eq_lem_3230 hg.short])]
    apply abelian_heights_eq_zero_lem_222
    rw [abelian_heights_eq_lem_224 hg.short, sub_sub]
    obtain ⟨n, d, c, hs, combinatoricsGraphDef_88, hc, matrix_linear_exists_lem_470, hd⟩ : ∃ (n d : LaurentSeries K) (c : K),
        W.toAffine.slope x₁ x₂ y₁ y₂ = n / d ∧ AbelianHeightsReductionNs4 n c ∧ c ≠ 0 ∧ AbelianHeightsReductionNs4 d 0 ∧
          d ≠ 0 := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ -y₂ := fun hy => H ⟨hx, hy⟩
        have h_step_hyp_19990 : y₁ = y₂ := by
          have hm : (y₁ - y₂) * (y₁ + y₂) = 0 := by
            rw [hx] at e₁
            linear_combination e₁ - e₂
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hy
        have h_ne_zero_hyp_1932 : b₁ = b₂ := h_step_hyp_5204.convex_measure_mem_lem_14 (by rw [h_step_hyp_19990]; exact h_step_hyp_530)
        have hb : b₁ = 0 := by
          have h2b : (2 : K) * b₁ = 0 := by linear_combination h_ne_zero_hyp_1932 + H₀.2
          simpa using h2b
        refine ⟨3 * x₁ ^ 2 + W.a₄, 2 * y₁, 3 * a₁ ^ 2 + W₀.a₄, abelian_heights_eq_lem_1388 hg.short hx hy,
          (matrix_linear_le_lem_238.mul (h_step_hyp_4816.pow 2)).add hg.val_fld_5092,
          hg.separable a₁ (by rw [hb] at h_eq_hyp_4620; linear_combination -h_eq_hyp_4620),
          by simpa [hb] using r2.mul h_step_hyp_5204, ?_⟩
        intro h0
        have hy0 : y₁ = 0 := (mul_eq_zero.1 h0).resolve_left (r2.matrix_linear_ne_zero_lem_18 two_ne_zero)
        exact hy (by rw [← h_step_hyp_19990, hy0]; simp)
      · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
        have matrix_linear_exists_lem_470 : AbelianHeightsReductionNs4 (x₁ - x₂) 0 := by simpa [H₀.1] using h_step_hyp_4816.core_arithmetic_prop_lem_12 h_step_hyp_49016
        rw [Affine.slope_of_X_ne hx]
        by_cases hb : b₁ = 0
        · have hb₂ : b₂ = 0 := by
            have h' := H₀.2
            rw [hb] at h'
            linear_combination h'
          have matrixLinearDef_1332 : AbelianHeightsReductionNs4 (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((h_step_hyp_4816.pow 2).add (h_step_hyp_4816.mul h_step_hyp_49016)).add (h_step_hyp_49016.pow 2)).add hg.val_fld_5092
            rw [← H₀.1] at h'
            convert h' using 1
            ring
          have hc := hg.separable a₁ (by rw [hb] at h_eq_hyp_4620; linear_combination -h_eq_hyp_4620)
          have hD : y₁ + y₂ ≠ 0 := by
            intro h0
            have hm : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) = 0 := by
              linear_combination e₂ - e₁ + (y₁ - y₂) * h0
            rcases mul_eq_zero.1 hm with h | h
            · exact hd h
            · exact hc (matrixLinearDef_1332.convex_measure_mem_lem_14 (by rw [h]; exact abelian_heights_eq_lem_1740))
          refine ⟨x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄, y₁ + y₂, _, ?_, matrixLinearDef_1332, hc,
            by simpa [hb, hb₂] using h_step_hyp_5204.add h_step_hyp_530, hD⟩
          rw [div_eq_div_iff hd hD]
          linear_combination e₁ - e₂
        · refine ⟨y₁ - y₂, x₁ - x₂, b₁ - b₂, rfl, h_step_hyp_5204.core_arithmetic_prop_lem_12 h_step_hyp_530, ?_, matrix_linear_exists_lem_470, hd⟩
          intro h
          apply hb
          linear_combination (h + H₀.2) / 2
    rw [hs]
    exact abelian_heights_not_lem combinatoricsGraphDef_88 hc matrix_linear_exists_lem_470 hd (h_step_hyp_4816.add h_step_hyp_49016)
  · have h_not_hyp_108 : ¬(a₁ = a₂ ∧ b₁ = W₀.toAffine.negY a₂ b₂) := by rwa [abelian_heights_eq_lem_3230 hg.val_fld_1938]
    have H : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
      rw [abelian_heights_eq_lem_3230 hg.short]
      rintro ⟨hx, hy⟩
      exact H₀ ⟨h_step_hyp_4816.convex_measure_mem_lem_14 (by rw [hx]; exact h_step_hyp_49016), h_step_hyp_5204.convex_measure_mem_lem_14 (by rw [hy]; exact h_step_hyp_530.mvpoly_poly_eq_lem_14)⟩
    rw [Affine.Point.add_some H, Affine.Point.add_some h_not_hyp_108]
    have matrixLinearDef_666 : AbelianHeightsReductionNs4 (W.toAffine.slope x₁ x₂ y₁ y₂) (W₀.toAffine.slope a₁ a₂ b₁ b₂) := by
      by_cases ha : a₁ = a₂
      · have hb : b₁ ≠ -b₂ := fun hb => H₀ ⟨ha, hb⟩
        have h_ne_zero_hyp_1932 : b₁ = b₂ := by
          have hm : (b₁ - b₂) * (b₁ + b₂) = 0 := by
            rw [ha] at h_eq_hyp_4620
            linear_combination h_eq_hyp_4620 - h_eq_hyp_9664
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hb
        have polynomial_rings_eq_lem_496 : (2 : K) * b₁ ≠ 0 := by
          intro h
          apply hb
          have hb' : b₁ = 0 := by simpa using h
          rw [← h_ne_zero_hyp_1932, hb', neg_zero]
        rw [abelian_heights_eq_lem_1388 hg.val_fld_1938 ha hb]
        by_cases hx : x₁ = x₂
        · have hy : y₁ ≠ -y₂ := fun hy => hb (h_step_hyp_5204.convex_measure_mem_lem_14 (by rw [hy]; exact h_step_hyp_530.mvpoly_poly_eq_lem_14))
          rw [abelian_heights_eq_lem_1388 hg.short hx hy]
          exact ((matrix_linear_le_lem_238.mul (h_step_hyp_4816.pow 2)).add hg.val_fld_5092).core_arithmetic_eq_lem_300 (r2.mul h_step_hyp_5204) polynomial_rings_eq_lem_496
        · have hD : AbelianHeightsReductionNs4 (y₁ + y₂) (2 * b₁) := by
            have h' := h_step_hyp_5204.add h_step_hyp_530
            rw [← h_ne_zero_hyp_1932] at h'
            convert h' using 1
            ring
          have hD0 : y₁ + y₂ ≠ 0 := hD.matrix_linear_ne_zero_lem_18 polynomial_rings_eq_lem_496
          have hN : (y₁ - y₂) / (x₁ - x₂) = (x₁ ^ 2 + x₁ * x₂ +    x₂ ^ 2 + W.a₄) / (y₁ + y₂) := by
            rw [div_eq_div_iff (sub_ne_zero.2 hx) hD0]
            linear_combination e₁ - e₂
          rw [Affine.slope_of_X_ne hx, hN]
          have matrixLinearDef_1332 : AbelianHeightsReductionNs4 (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((h_step_hyp_4816.pow 2).add (h_step_hyp_4816.mul h_step_hyp_49016)).add (h_step_hyp_49016.pow 2)).add hg.val_fld_5092
            rw [← ha] at h'
            convert h' using 1
            ring
          exact matrixLinearDef_1332.core_arithmetic_eq_lem_300 hD polynomial_rings_eq_lem_496
      · have hx : x₁ ≠ x₂ := fun hx => ha (h_step_hyp_4816.convex_measure_mem_lem_14 (by rw [hx]; exact h_step_hyp_49016))
        rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne ha]
        exact (h_step_hyp_5204.core_arithmetic_prop_lem_12 h_step_hyp_530).core_arithmetic_eq_lem_300 (h_step_hyp_4816.core_arithmetic_prop_lem_12 h_step_hyp_49016) (sub_ne_zero.2 ha)
    apply abelian_heights_eq_lem_1046
    · rw [abelian_heights_eq_lem_224 hg.short, abelian_heights_eq_lem_224 hg.val_fld_1938]
      exact ((matrixLinearDef_666.pow 2).core_arithmetic_prop_lem_12 h_step_hyp_4816).core_arithmetic_prop_lem_12 h_step_hyp_49016
    · rw [abelian_heights_eq_lem_504 hg.short, abelian_heights_eq_lem_504 hg.val_fld_1938]
      exact ((matrixLinearDef_666.mul ((((matrixLinearDef_666.pow 2).core_arithmetic_prop_lem_12 h_step_hyp_4816).core_arithmetic_prop_lem_12 h_step_hyp_49016).core_arithmetic_prop_lem_12 h_step_hyp_4816)).add h_step_hyp_5204).mvpoly_poly_eq_lem_14

private lemma abelian_heights_eq_lem_568 (hg : AbelianHeightsFamilyNs W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h_step_hyp_24180 : W₀.toAffine.Nonsingular a₂ b₂)
    (hx₁ : ¬ AbelianHeightsReductionNs2 0 x₁) (h_step_hyp_49016 : AbelianHeightsReductionNs4 x₂ a₂) (h_step_hyp_530 : AbelianHeightsReductionNs4 y₂ b₂) :
    coeffAbsDef_2 hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₂ b₂ h_step_hyp_24180 := by
  have e₁ := abelian_heights_eq_lem_2270 hg.short h₁.1
  have r2 : AbelianHeightsReductionNs4 (2 : LaurentSeries K) 2 := by simpa using abelian_heights_eq_lem_3068 (K := K) 2
  have matrix_linear_le_lem_238 : AbelianHeightsReductionNs4 (3 : LaurentSeries K) 3 := by simpa using abelian_heights_eq_lem_3068 (K := K) 3
  have hx0 : x₁ ≠ 0 := by
    rintro rfl
    exact hx₁ (by simp [AbelianHeightsReductionNs2])
  obtain ⟨o, ho⟩ := abelian_heights_eq_lem_3044 hx0
  have h_le_hyp_1724 : o < 0 := by
    unfold AbelianHeightsReductionNs2 at hx₁
    rw [ho, not_le] at hx₁
    exact_mod_cast hx₁
  have h_step_hyp_12684 : AbelianHeightsReductionNs2 o x₁ := ho.ge
  have h_step_hyp_30412 : AbelianHeightsReductionNs2 o x₂ := h_step_hyp_49016.abelian_heights_prop_lem_162.mono h_le_hyp_1724.le
  have dA := hg.val_fld_5092.abelian_heights_prop_lem_162
  have h_le_hyp_2858 := hg.val_fld_6428.abelian_heights_prop_lem_162
  have h_eq_hyp_6900 := h_step_hyp_530.abelian_heights_prop_lem_162
  have d2 := r2.abelian_heights_prop_lem_162
  have d3 := matrix_linear_le_lem_238.abelian_heights_prop_lem_162
  obtain ⟨q, hq, h_step_hyp_56282⟩ : ∃ q : ℤ, y₁.orderTop = q ∧ 2 * q = 3 * o := by
    have h_prod_mem_hyp_4 : AbelianHeightsReductionNs2 o (W.a₄ * x₁ + W.a₆) :=
      ((dA.mul h_step_hyp_12684).mono (by omega)).add (h_le_hyp_2858.mono h_le_hyp_1724.le)
    have h_step_hyp_36490 : (x₁ ^ 3).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [pow_succ, sq, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ho,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
      ring
    have hsq : (y₁ ^ 2).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [e₁, add_assoc]
      refine abelian_heights_eq_of_coeff_lem_2 ((show AbelianHeightsReductionNs2 (3 * o) (x₁ ^ 3) from h_step_hyp_36490.ge).add
        (h_prod_mem_hyp_4.mono (by omega))) ?_
      rw [HahnSeries.coeff_add, h_prod_mem_hyp_4.witt_subspace_eq_zero_lem_10 (by omega), add_zero]
      exact HahnSeries.coeff_orderTop_ne h_step_hyp_36490
    have hy0 : y₁ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, HahnSeries.orderTop_zero] at hsq
      exact WithTop.top_ne_coe hsq
    obtain ⟨q, hq⟩ := abelian_heights_eq_lem_3044 hy0
    refine ⟨q, hq, ?_⟩
    rw [sq, HahnSeries.orderTop_mul, hq, ← WithTop.coe_add, WithTop.coe_inj] at hsq
    omega
  have polynomial_rings_eq_lem_1442 : q < o := by omega
  have h_step_hyp_36156 : AbelianHeightsReductionNs2 q y₁ := hq.ge
  have hx : x₁ ≠ x₂ := by
    intro h
    rw [h] at hx₁
    exact hx₁ h_step_hyp_49016.abelian_heights_prop_lem_162
  have hD : (x₁ - x₂).orderTop = (o : WithTop ℤ) := by
    refine abelian_heights_eq_of_coeff_lem_2 (h_step_hyp_12684.core_arithmetic_prop_lem_12 h_step_hyp_30412) ?_
    rw [HahnSeries.coeff_sub, h_step_hyp_49016.abelian_heights_prop_lem_162.witt_subspace_eq_zero_lem_10 h_le_hyp_1724, sub_zero]
    exact HahnSeries.coeff_orderTop_ne ho
  obtain ⟨i, exp_lt_lem_32⟩ : ∃ i, i = (x₁ - x₂)⁻¹ := ⟨_, rfl⟩
  have matrixDetMatrixDef_20 : AbelianHeightsReductionNs2 (-o) i := by
    rw [exp_lt_lem_32]
    exact (abelian_heights_eq_lem_2494 hD).ge
  have hi : (x₁ - x₂) * i = 1 := by
    rw [exp_lt_lem_32]
    exact mul_inv_cancel₀ (sub_ne_zero.2 hx)
  rw [Affine.Point.add_of_X_ne hx]
  apply abelian_heights_eq_lem_1046
  · rw [Affine.slope_of_X_ne hx, abelian_heights_eq_lem_224 hg.short, div_eq_mul_inv, ← exp_lt_lem_32]
    have hx3 : ((y₁ - y₂) * i) ^ 2 - x₁ - x₂ = x₂ + (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) * i * i := by
      linear_combination i ^ 2 * e₁ + (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1) * hi
    rw [hx3]
    have convexMeasureDef_96 : AbelianHeightsReductionNs2 q (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul h_step_hyp_12684).mono (by omega)).add (h_le_hyp_2858.mono (by omega))).core_arithmetic_prop_lem_12
        (((d2.mul h_step_hyp_36156).mul h_eq_hyp_6900).mono (by omega))).add ((h_step_hyp_530.pow 2).abelian_heights_prop_lem_162.mono
          (by omega))).add (((d3.mul h_step_hyp_12684).mul (h_step_hyp_49016.pow 2).abelian_heights_prop_lem_162).mono (by omega))
        |>.core_arithmetic_prop_lem_12 ((r2.mul (h_step_hyp_49016.pow 3)).abelian_heights_prop_lem_162.mono (by omega))
    simpa only [add_zero] using
      h_step_hyp_49016.add (abelian_heights_prop_lem_136 (((convexMeasureDef_96.mul matrixDetMatrixDef_20).mul matrixDetMatrixDef_20).mono (by omega)))
  · rw [Affine.slope_of_X_ne hx, abelian_heights_eq_lem_504 hg.short, div_eq_mul_inv, ← exp_lt_lem_32]
    have h_eq_hyp_7082 : -((y₁ - y₂) * i * (((y₁ - y₂) * i) ^ 2 - x₁ - x₂ - x₁) + y₁) =
        y₂ + 2 * y₂ * ((W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 + x₂ ^ 3) *
          (i * i * i)) - ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 -
            2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) * (i * i * i) := by
      linear_combination (2 * y₂ * i ^ 3 - (y₁ - y₂) * i * i ^ 2) * e₁ +
        ((y₁ - y₂) + 2 * y₂ * ((x₁ - x₂) ^ 2 * i ^ 2 + (x₁ - x₂) * i + 1) -
          (y₁ - y₂) * i * (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1)) * hi
    rw [h_eq_hyp_7082]
    have h_step_hyp_33118 : AbelianHeightsReductionNs2 (-o + -o + -o) (i * i * i) := (matrixDetMatrixDef_20.mul matrixDetMatrixDef_20).mul matrixDetMatrixDef_20
    have IsZmodEqPred32 : AbelianHeightsReductionNs2 (2 * o) (W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 +
        x₂ ^ 3) :=
      (((((dA.mul h_step_hyp_12684).mono (by omega)).add (h_le_hyp_2858.mono (by omega))).add
        ((((d3.mul h_step_hyp_12684).mul h_step_hyp_12684).mul h_step_hyp_49016.abelian_heights_prop_lem_162).mono (by omega))).core_arithmetic_prop_lem_12
          (((d3.mul h_step_hyp_12684).mul (h_step_hyp_49016.pow 2).abelian_heights_prop_lem_162).mono (by omega))).add
        ((h_step_hyp_49016.pow 3).abelian_heights_prop_lem_162.mono (by omega))
    have derivDef_48 : AbelianHeightsReductionNs2 o (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul h_step_hyp_12684).mono (by omega)).add (h_le_hyp_2858.mono (by omega))).add
        ((h_step_hyp_530.pow 2).abelian_heights_prop_lem_162.mono (by omega))).add
          (((d3.mul h_step_hyp_12684).mul (h_step_hyp_49016.pow 2).abelian_heights_prop_lem_162).mono (by omega))).core_arithmetic_prop_lem_12
        ((r2.mul (h_step_hyp_49016.pow 3)).abelian_heights_prop_lem_162.mono (by omega))
    have deriv_coeff_nat_deg_le_lem_2 : AbelianHeightsReductionNs2 (q + o) ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) :=
      ((h_step_hyp_36156.core_arithmetic_prop_lem_12 (h_eq_hyp_6900.mono (by omega))).mul derivDef_48).add
        (((d2.mul (h_step_hyp_530.pow 2).abelian_heights_prop_lem_162).mul h_step_hyp_36156).mono (by omega))
    have r₁ := abelian_heights_prop_lem_136 ((IsZmodEqPred32.mul h_step_hyp_33118).mono (by omega))
    have r₂ := abelian_heights_prop_lem_136 ((deriv_coeff_nat_deg_le_lem_2.mul h_step_hyp_33118).mono (by omega))
    simpa only [mul_zero, add_zero, sub_zero] using (h_step_hyp_530.add ((r2.mul h_step_hyp_530).mul r₁)).core_arithmetic_prop_lem_12 r₂

private lemma abelian_heights_eq_lem_792 (hg : AbelianHeightsFamilyNs W W₀) (P : W.toAffine.Point)
    {x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (h_step_hyp_49016 : AbelianHeightsReductionNs4 x₂ a₂) (h_step_hyp_530 : AbelianHeightsReductionNs4 y₂ b₂) :
    coeffAbsDef_2 hg (P + .some x₂ y₂ h₂) = coeffAbsDef_2 hg P + coeffAbsDef_2 hg (.some x₂ y₂ h₂) := by
  have h_step_hyp_24180 := hg.abelian_heights_prop_lem h₂.1 h_step_hyp_49016 h_step_hyp_530
  rw [abelian_heights_eq_lem_1046 hg h₂ h_step_hyp_24180 h_step_hyp_49016 h_step_hyp_530]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change coeffAbsDef_2 hg (0 + .some x₂ y₂ h₂) = 0 + _
    rw [zero_add, zero_add]
    exact abelian_heights_eq_lem_1046 hg h₂ h_step_hyp_24180 h_step_hyp_49016 h_step_hyp_530
  · by_cases hx : AbelianHeightsReductionNs2 0 x₁
    · have h_step_hyp_4816 := coeff_prop_lem_2 hx
      have h_step_hyp_5204 := coeff_prop_lem_2 (hg.abelian_heights_prop_lem_82 h₁.1 hx)
      have h₁₀ := hg.abelian_heights_prop_lem h₁.1 h_step_hyp_4816 h_step_hyp_5204
      rw [abelian_heights_eq_lem_1046 hg h₁ h₁₀ h_step_hyp_4816 h_step_hyp_5204]
      exact abelian_heights_eq_lem_1990 hg h₁ h₂ h₁₀ h_step_hyp_24180 h_step_hyp_4816 h_step_hyp_5204 h_step_hyp_49016 h_step_hyp_530
    · rw [abelian_heights_eq_zero_lem_222 hg h₁ hx, zero_add]
      exact abelian_heights_eq_lem_568 hg h₁ h₂ h_step_hyp_24180 hx h_step_hyp_49016 h_step_hyp_530

private lemma abelian_heights_prop_lem_122 (j₀ : ℤ) :
    AbelianHeightsFamilyNs (abelianHeightsDef_486 K j₀) (abelianHeightsDef_358 j₀ (0 : K)) := by
  have matrix_linear_eq_lem_2478 : AbelianHeightsReductionNs4 (HahnSeries.single 1 1 : LaurentSeries K) 0 :=
    ⟨X, HahnSeries.ofPowerSeries_X, constantCoeff_X⟩
  have h_step_hyp_27938 : AbelianHeightsReductionNs4 (-27 : LaurentSeries K) (-27) := by
    simpa using (abelian_heights_eq_lem_3068 (K := K) 27).mvpoly_poly_eq_lem_14
  have h_step_hyp_37676 : AbelianHeightsReductionNs4 (-54 : LaurentSeries K) (-54) := by
    simpa using (abelian_heights_eq_lem_3068 (K := K) 54).mvpoly_poly_eq_lem_14
  by_cases h : j₀ = 1728
  · refine ⟨by simp [abelianHeightsDef_486, abelianHeightsDef_358, h], by simp [abelianHeightsDef_358, h], ?_, ?_, ?_⟩ <;>
      simp only [abelianHeightsDef_486, abelianHeightsDef_358, h, ↓reduceIte]
    · exact h_step_hyp_27938
    · exact h_step_hyp_37676.mul matrix_linear_eq_lem_2478
    · intro x h1 h2
      have hx2 : x ^ 2 = 9 := by linear_combination h2 / 3
      have h_step_hyp_41014 : x * 18 = 0 := by linear_combination -h1 + x * hx2
      have hx0 : x = 0 := by simpa using h_step_hyp_41014
      rw [hx0] at hx2
      norm_num at hx2
  · refine ⟨by simp [abelianHeightsDef_486, abelianHeightsDef_358, h], by simp [abelianHeightsDef_358, h], ?_, ?_, ?_⟩ <;>
      simp only [abelianHeightsDef_486, abelianHeightsDef_358, h, ↓reduceIte]
    · exact h_step_hyp_27938.mul matrix_linear_eq_lem_2478
    · exact h_step_hyp_37676
    · intro x h1 h2
      have hx2 : x ^ 2 = 0 := by linear_combination h2 / 3
      have hx0 : x = 0 := by simpa using hx2
      rw [hx0] at h1
      norm_num at h1

end Family

theorem abelian_heights_eq_lem_1188 : PrimeStruct72 := by
  intro K _ _ j₀ p T x₁ hp prop_fld_1748 hT hx
  have := Fact.mk hp
  have hg := abelian_heights_prop_lem_122 (K := K) j₀
  rcases T with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, addOrderOf_zero] at hT
    exact absurd hT hp.one_lt.ne
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  have convexMeasureDef_866 : AbelianHeightsReductionNs4 x (constantCoeff x₁) := ⟨x₁, hx.symm, rfl⟩
  have ry := coeff_prop_lem_2 (hg.abelian_heights_prop_lem_82 h.1 convexMeasureDef_866.abelian_heights_prop_lem_162)
  have hmul : ∀ k : ℕ, coeffAbsDef_2 hg (k • Affine.Point.some x y h) =
      k • coeffAbsDef_2 hg (Affine.Point.some x y h) := by
    intro k
    induction k with
    | zero => rw [zero_nsmul, zero_nsmul]; rfl
    | succ k ih => rw [succ_nsmul, succ_nsmul, abelian_heights_eq_lem_792 hg _ h convexMeasureDef_866 ry, ih]
  have hpT : p • coeffAbsDef_2 hg (Affine.Point.some x y h) = 0 := by
    rw [← hmul, ← hT, addOrderOf_nsmul_eq_zero]
    rfl
  have coeff_ne_zero_of_val_lem : coeffAbsDef_2 hg (Affine.Point.some x y h) ≠ 0 := by
    rw [abelian_heights_eq_lem_1046 hg h (hg.abelian_heights_prop_lem h.1 convexMeasureDef_866 ry) convexMeasureDef_866 ry]
    exact Affine.Point.some_ne_zero _
  have h_step_hyp_30152 : addOrderOf (coeffAbsDef_2 hg (Affine.Point.some x y h)) = p :=
    addOrderOf_eq_prime hpT coeff_ne_zero_of_val_lem
  refine ⟨coeffAbsDef_2 hg (.some x y h), h_step_hyp_30152, fun k core_arithmetic_exists_lem_758 hkp => ?_⟩
  have hk : k • coeffAbsDef_2 hg (.some x y h) ≠ 0 := by
    intro h0
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [h_step_hyp_30152] at hdvd
    exact absurd (Nat.le_of_dvd core_arithmetic_exists_lem_758 hdvd) (not_le.2 hkp)
  rw [← hmul] at hk ⊢
  generalize hQ : k • Affine.Point.some x y h = Q at hk ⊢
  rcases Q with _ | ⟨u, v, huv⟩
  · exact absurd rfl hk
  by_cases hu : AbelianHeightsReductionNs2 0 u
  · obtain ⟨F, hF, hF0⟩ := coeff_prop_lem_2 hu
    have finrank_exists_lem_34 := coeff_prop_lem_2 hu
    have IsMatrixDetNeZeroPred8 := coeff_prop_lem_2 (hg.abelian_heights_prop_lem_82 huv.1 hu)
    refine ⟨F, by simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]; exact hF.symm, ?_⟩
    rw [abelian_heights_eq_lem_1046 hg huv (hg.abelian_heights_prop_lem huv.1 finrank_exists_lem_34 IsMatrixDetNeZeroPred8) finrank_exists_lem_34 IsMatrixDetNeZeroPred8]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    exact hF0
  · exact absurd (abelian_heights_eq_zero_lem_222 hg huv hu) hk

end Corollaries
