module

public import Proofs.Weierstrass.WeierstrassPolyPowerSeries
public import Proofs.Weierstrass.WeierstrassValuationPowerSeries

@[expose] public section

namespace AuxNs3019

open PowerSeries WeierstrassCurve
open scoped Classical
open WeierstrassValuationNs

section Family

variable {K : Type} [Field K] [CharZero K]

private structure AuxNs6416 (W : WeierstrassCurve (LaurentSeries K))
    (W₀ : WeierstrassCurve K) : Prop where
  short : W.a₁ = 0 ∧ W.a₂ = 0 ∧ W.a₃ = 0
  fld_862 : W₀.a₁ = 0 ∧ W₀.a₂ = 0 ∧ W₀.a₃ = 0
  fld_2247 : AuxNs3656 W.a₄ W₀.a₄
  fld_2849 : AuxNs3656 W.a₆ W₀.a₆
  separable : ∀ x : K, x ^ 3 + W₀.a₄ * x + W₀.a₆ = 0 → 3 * x ^ 2 + W₀.a₄ ≠ 0

variable {W : WeierstrassCurve (LaurentSeries K)} {W₀ : WeierstrassCurve K}

private lemma eq_of_weierstrass_lem_76 {R : Type} [CommRing R] {V : WeierstrassCurve R}
    (h : V.a₁ = 0 ∧ V.a₂ = 0 ∧ V.a₃ = 0) {x y : R} (hxy : V.toAffine.Equation x y) :
    y ^ 2 = x ^ 3 + V.a₄ * x + V.a₆ := by
  have := (Affine.equation_iff x y).1 hxy
  obtain ⟨h1, h2, h3⟩ := h
  rw [h1, h2, h3] at this
  linear_combination this

omit [CharZero K] in
private lemma AuxNs6416.aux_lem_549 (hg : AuxNs6416 W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : AuxNs3656 x a) (hy : AuxNs3656 y b) :
    b ^ 2 = a ^ 3 + W₀.a₄ * a + W₀.a₆ :=
  (hy.pow 2).aux_lem_392 (by
    rw [eq_of_weierstrass_lem_76 hg.short h]
    exact ((hx.pow 3).add (hg.fld_2247.mul hx)).add hg.fld_2849)

private lemma AuxNs6416.of_laurent_lem (hg : AuxNs6416 W W₀) {x y : LaurentSeries K}
    {a b : K} (h : W.toAffine.Equation x y) (hx : AuxNs3656 x a) (hy : AuxNs3656 y b) :
    W₀.toAffine.Nonsingular a b := by
  have e₀ := hg.aux_lem_549 h hx hy
  obtain ⟨h1, h2, h3⟩ := hg.fld_862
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
private lemma AuxNs6416.of_laurent_lem_5 (hg : AuxNs6416 W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Equation x y) (hx : AuxNs3366 0 x) : AuxNs3366 0 y := by
  by_contra hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact hy (by simp [AuxNs3366])
  obtain ⟨o, ho⟩ := eq_of_laurent_lem_25 hy0
  have hrhs : AuxNs3366 0 (y ^ 2) := by
    rw [eq_of_weierstrass_lem_76 hg.short h]
    have hxr := coeff_of_laurent_lem hx
    exact (((hxr.pow 3).add (hg.fld_2247.mul hxr)).add hg.fld_2849).of_laurent_lem_8
  unfold AuxNs3366 at hy hrhs
  rw [ho, not_le, WithTop.coe_lt_coe] at hy
  rw [sq, HahnSeries.orderTop_mul, ho, ← WithTop.coe_add, WithTop.coe_le_coe] at hrhs
  omega

private noncomputable def coeffDef_17 (hg : AuxNs6416 W W₀) :
    W.toAffine.Point → W₀.toAffine.Point
  | .zero => 0
  | .some x y h =>
    if hx : AuxNs3366 0 x then
      .some (x.coeff 0) (y.coeff 0) (hg.of_laurent_lem h.1 (coeff_of_laurent_lem hx)
        (coeff_of_laurent_lem (hg.of_laurent_lem_5 h.1 hx)))
    else 0

private lemma eq_of_laurent_lem_13 (hg : AuxNs6416 W W₀) {x y : LaurentSeries K} {a b : K}
    (h : W.toAffine.Nonsingular x y) (h₀ : W₀.toAffine.Nonsingular a b) (hx : AuxNs3656 x a)
    (hy : AuxNs3656 y b) : coeffDef_17 hg (.some x y h) = .some a b h₀ := by
  obtain rfl := hx.coeff
  obtain rfl := hy.coeff
  simp only [coeffDef_17, hx.of_laurent_lem_8, ↓reduceDIte]

private lemma eq_zero_of_laurent_lem_3 (hg : AuxNs6416 W W₀) {x y : LaurentSeries K}
    (h : W.toAffine.Nonsingular x y) (hx : ¬ AuxNs3366 0 x) :
    coeffDef_17 hg (.some x y h) = 0 := by
  simp only [coeffDef_17, hx, ↓reduceDIte]

private lemma eq_of_laurent_lem_17 (hg : AuxNs6416 W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₁ b₁ a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h₁₀ : W₀.toAffine.Nonsingular a₁ b₁)
    (h_step_21424 : W₀.toAffine.Nonsingular a₂ b₂) (h_step_4228 : AuxNs3656 x₁ a₁) (h_step_4575 : AuxNs3656 y₁ b₁)
    (h_step_43367 : AuxNs3656 x₂ a₂) (h_step_423 : AuxNs3656 y₂ b₂) :
    coeffDef_17 hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₁ b₁ h₁₀ + .some a₂ b₂ h_step_21424 := by
  have e₁ := eq_of_weierstrass_lem_76 hg.short h₁.1
  have e₂ := eq_of_weierstrass_lem_76 hg.short h₂.1
  have h_step_26782 := hg.aux_lem_549 h₁.1 h_step_4228 h_step_4575
  have h_step_55201 := hg.aux_lem_549 h₂.1 h_step_43367 h_step_423
  have r2 : AuxNs3656 (2 : LaurentSeries K) 2 := by simpa using laurent_lem_20 (K := K) 2
  have aux_sym_1252 : AuxNs3656 (3 : LaurentSeries K) 3 := by simpa using laurent_lem_20 (K := K) 3
  by_cases H₀ : a₁ = a₂ ∧ b₁ = -b₂
  · rw [Affine.Point.add_of_Y_eq H₀.1 (by rw [eq_of_weierstrass_lem_100 hg.fld_862]; exact H₀.2)]
    by_cases H : x₁ = x₂ ∧ y₁ = -y₂
    · rw [Affine.Point.add_of_Y_eq H.1 (by rw [eq_of_weierstrass_lem_100 hg.short]; exact H.2)]
      rfl
    rw [Affine.Point.add_some (by rwa [eq_of_weierstrass_lem_100 hg.short])]
    apply eq_zero_of_laurent_lem_3
    rw [eq_of_weierstrass_lem_8 hg.short, sub_sub]
    obtain ⟨n, d, c, hs, aux_sym_1009, hc, aux_sym_3555, hd⟩ : ∃ (n d : LaurentSeries K) (c : K),
        W.toAffine.slope x₁ x₂ y₁ y₂ = n / d ∧ AuxNs3656 n c ∧ c ≠ 0 ∧ AuxNs3656 d 0 ∧
          d ≠ 0 := by
      by_cases hx : x₁ = x₂
      · have hy : y₁ ≠ -y₂ := fun hy => H ⟨hx, hy⟩
        have h_step_17688 : y₁ = y₂ := by
          have hm : (y₁ - y₂) * (y₁ + y₂) = 0 := by
            rw [hx] at e₁
            linear_combination e₁ - e₂
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hy
        have h_step_51704 : b₁ = b₂ := h_step_4575.aux_lem_392 (by rw [h_step_17688]; exact h_step_423)
        have hb : b₁ = 0 := by
          have h2b : (2 : K) * b₁ = 0 := by linear_combination h_step_51704 + H₀.2
          simpa using h2b
        refine ⟨3 * x₁ ^ 2 + W.a₄, 2 * y₁, 3 * a₁ ^ 2 + W₀.a₄, eq_of_weierstrass_lem_45 hg.short hx hy,
          (aux_sym_1252.mul (h_step_4228.pow 2)).add hg.fld_2247,
          hg.separable a₁ (by rw [hb] at h_step_26782; linear_combination -h_step_26782),
          by simpa [hb] using r2.mul h_step_4575, ?_⟩
        intro h0
        have hy0 : y₁ = 0 := (mul_eq_zero.1 h0).resolve_left (r2.aux_sym_356 two_ne_zero)
        exact hy (by rw [← h_step_17688, hy0]; simp)
      · have hd : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
        have aux_sym_3555 : AuxNs3656 (x₁ - x₂) 0 := by simpa [H₀.1] using h_step_4228.aux_sym_60 h_step_43367
        rw [Affine.slope_of_X_ne hx]
        by_cases hb : b₁ = 0
        · have hb₂ : b₂ = 0 := by
            have h' := H₀.2
            rw [hb] at h'
            linear_combination h'
          have aux_sym_9056 : AuxNs3656 (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((h_step_4228.pow 2).add (h_step_4228.mul h_step_43367)).add (h_step_43367.pow 2)).add hg.fld_2247
            rw [← H₀.1] at h'
            convert h' using 1
            ring
          have hc := hg.separable a₁ (by rw [hb] at h_step_26782; linear_combination -h_step_26782)
          have hD : y₁ + y₂ ≠ 0 := by
            intro h0
            have hm : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) = 0 := by
              linear_combination e₂ - e₁ + (y₁ - y₂) * h0
            rcases mul_eq_zero.1 hm with h | h
            · exact hd h
            · exact hc (aux_sym_9056.aux_lem_392 (by rw [h]; exact laurent_lem_13))
          refine ⟨x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄, y₁ + y₂, _, ?_, aux_sym_9056, hc,
            by simpa [hb, hb₂] using h_step_4575.add h_step_423, hD⟩
          rw [div_eq_div_iff hd hD]
          linear_combination e₁ - e₂
        · refine ⟨y₁ - y₂, x₁ - x₂, b₁ - b₂, rfl, h_step_4575.aux_sym_60 h_step_423, ?_, aux_sym_3555, hd⟩
          intro h
          apply hb
          linear_combination (h + H₀.2) / 2
    rw [hs]
    exact of_laurent_lem_4 aux_sym_1009 hc aux_sym_3555 hd (h_step_4228.add h_step_43367)
  · have h_step_23032 : ¬(a₁ = a₂ ∧ b₁ = W₀.toAffine.negY a₂ b₂) := by rwa [eq_of_weierstrass_lem_100 hg.fld_862]
    have H : ¬(x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂) := by
      rw [eq_of_weierstrass_lem_100 hg.short]
      rintro ⟨hx, hy⟩
      exact H₀ ⟨h_step_4228.aux_lem_392 (by rw [hx]; exact h_step_43367), h_step_4575.aux_lem_392 (by rw [hy]; exact h_step_423.aux_sym_191)⟩
    rw [Affine.Point.add_some H, Affine.Point.add_some h_step_23032]
    have aux_sym_4713 : AuxNs3656 (W.toAffine.slope x₁ x₂ y₁ y₂) (W₀.toAffine.slope a₁ a₂ b₁ b₂) := by
      by_cases ha : a₁ = a₂
      · have hb : b₁ ≠ -b₂ := fun hb => H₀ ⟨ha, hb⟩
        have h_step_51704 : b₁ = b₂ := by
          have hm : (b₁ - b₂) * (b₁ + b₂) = 0 := by
            rw [ha] at h_step_26782
            linear_combination h_step_26782 - h_step_55201
          rcases mul_eq_zero.1 hm with h | h
          · exact sub_eq_zero.1 h
          · exact absurd (eq_neg_of_add_eq_zero_left h) hb
        have aux_sym_989 : (2 : K) * b₁ ≠ 0 := by
          intro h
          apply hb
          have hb' : b₁ = 0 := by simpa using h
          rw [← h_step_51704, hb', neg_zero]
        rw [eq_of_weierstrass_lem_45 hg.fld_862 ha hb]
        by_cases hx : x₁ = x₂
        · have hy : y₁ ≠ -y₂ := fun hy => hb (h_step_4575.aux_lem_392 (by rw [hy]; exact h_step_423.aux_sym_191))
          rw [eq_of_weierstrass_lem_45 hg.short hx hy]
          exact ((aux_sym_1252.mul (h_step_4228.pow 2)).add hg.fld_2247).aux_decl_448 (r2.mul h_step_4575) aux_sym_989
        · have hD : AuxNs3656 (y₁ + y₂) (2 * b₁) := by
            have h' := h_step_4575.add h_step_423
            rw [← h_step_51704] at h'
            convert h' using 1
            ring
          have hD0 : y₁ + y₂ ≠ 0 := hD.aux_sym_356 aux_sym_989
          have hN : (y₁ - y₂) / (x₁ - x₂) = (x₁ ^ 2 + x₁ * x₂ +    x₂ ^ 2 + W.a₄) / (y₁ + y₂) := by
            rw [div_eq_div_iff (sub_ne_zero.2 hx) hD0]
            linear_combination e₁ - e₂
          rw [Affine.slope_of_X_ne hx, hN]
          have aux_sym_9056 : AuxNs3656 (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + W.a₄) (3 * a₁ ^ 2 + W₀.a₄) := by
            have h' := (((h_step_4228.pow 2).add (h_step_4228.mul h_step_43367)).add (h_step_43367.pow 2)).add hg.fld_2247
            rw [← ha] at h'
            convert h' using 1
            ring
          exact aux_sym_9056.aux_decl_448 hD aux_sym_989
      · have hx : x₁ ≠ x₂ := fun hx => ha (h_step_4228.aux_lem_392 (by rw [hx]; exact h_step_43367))
        rw [Affine.slope_of_X_ne hx, Affine.slope_of_X_ne ha]
        exact (h_step_4575.aux_sym_60 h_step_423).aux_decl_448 (h_step_4228.aux_sym_60 h_step_43367) (sub_ne_zero.2 ha)
    apply eq_of_laurent_lem_13
    · rw [eq_of_weierstrass_lem_8 hg.short, eq_of_weierstrass_lem_8 hg.fld_862]
      exact ((aux_sym_4713.pow 2).aux_sym_60 h_step_4228).aux_sym_60 h_step_43367
    · rw [eq_of_weierstrass_lem_13 hg.short, eq_of_weierstrass_lem_13 hg.fld_862]
      exact ((aux_sym_4713.mul ((((aux_sym_4713.pow 2).aux_sym_60 h_step_4228).aux_sym_60 h_step_43367).aux_sym_60 h_step_4228)).add h_step_4575).aux_sym_191

private lemma eq_of_laurent_lem_6 (hg : AuxNs6416 W W₀)
    {x₁ y₁ x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₁ : W.toAffine.Nonsingular x₁ y₁)
    (h₂ : W.toAffine.Nonsingular x₂ y₂) (h_step_21424 : W₀.toAffine.Nonsingular a₂ b₂)
    (hx₁ : ¬ AuxNs3366 0 x₁) (h_step_43367 : AuxNs3656 x₂ a₂) (h_step_423 : AuxNs3656 y₂ b₂) :
    coeffDef_17 hg (.some x₁ y₁ h₁ + .some x₂ y₂ h₂) = .some a₂ b₂ h_step_21424 := by
  have e₁ := eq_of_weierstrass_lem_76 hg.short h₁.1
  have r2 : AuxNs3656 (2 : LaurentSeries K) 2 := by simpa using laurent_lem_20 (K := K) 2
  have aux_sym_1252 : AuxNs3656 (3 : LaurentSeries K) 3 := by simpa using laurent_lem_20 (K := K) 3
  have hx0 : x₁ ≠ 0 := by
    rintro rfl
    exact hx₁ (by simp [AuxNs3366])
  obtain ⟨o, ho⟩ := eq_of_laurent_lem_25 hx0
  have h_step_6475 : o < 0 := by
    unfold AuxNs3366 at hx₁
    rw [ho, not_le] at hx₁
    exact_mod_cast hx₁
  have h_step_11205 : AuxNs3366 o x₁ := ho.ge
  have h_step_26839 : AuxNs3366 o x₂ := h_step_43367.of_laurent_lem_8.mono h_step_6475.le
  have dA := hg.fld_2247.of_laurent_lem_8
  have h_step_10505 := hg.fld_2849.of_laurent_lem_8
  have h_step_39583 := h_step_423.of_laurent_lem_8
  have d2 := r2.of_laurent_lem_8
  have d3 := aux_sym_1252.of_laurent_lem_8
  obtain ⟨q, hq, h_step_49821⟩ : ∃ q : ℤ, y₁.orderTop = q ∧ 2 * q = 3 * o := by
    have h_step_12352 : AuxNs3366 o (W.a₄ * x₁ + W.a₆) :=
      ((dA.mul h_step_11205).mono (by omega)).add (h_step_10505.mono h_step_6475.le)
    have h_step_32201 : (x₁ ^ 3).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [pow_succ, sq, HahnSeries.orderTop_mul, HahnSeries.orderTop_mul, ho,
        ← WithTop.coe_add, ← WithTop.coe_add, WithTop.coe_inj]
      ring
    have hsq : (y₁ ^ 2).orderTop = ((3 * o : ℤ) : WithTop ℤ) := by
      rw [e₁, add_assoc]
      refine eq_of_laurent_coeff_lem_8 ((show AuxNs3366 (3 * o) (x₁ ^ 3) from h_step_32201.ge).add
        (h_step_12352.mono (by omega))) ?_
      rw [HahnSeries.coeff_add, h_step_12352.aux_eq_zero_lem_20 (by omega), add_zero]
      exact HahnSeries.coeff_orderTop_ne h_step_32201
    have hy0 : y₁ ≠ 0 := by
      rintro rfl
      rw [zero_pow two_ne_zero, HahnSeries.orderTop_zero] at hsq
      exact WithTop.top_ne_coe hsq
    obtain ⟨q, hq⟩ := eq_of_laurent_lem_25 hy0
    refine ⟨q, hq, ?_⟩
    rw [sq, HahnSeries.orderTop_mul, hq, ← WithTop.coe_add, WithTop.coe_inj] at hsq
    omega
  have aux_sym_2439 : q < o := by omega
  have h_step_31889 : AuxNs3366 q y₁ := hq.ge
  have hx : x₁ ≠ x₂ := by
    intro h
    rw [h] at hx₁
    exact hx₁ h_step_43367.of_laurent_lem_8
  have hD : (x₁ - x₂).orderTop = (o : WithTop ℤ) := by
    refine eq_of_laurent_coeff_lem_8 (h_step_11205.aux_sym_60 h_step_26839) ?_
    rw [HahnSeries.coeff_sub, h_step_43367.of_laurent_lem_8.aux_eq_zero_lem_20 h_step_6475, sub_zero]
    exact HahnSeries.coeff_orderTop_ne ho
  obtain ⟨i, aux_sym_7786⟩ : ∃ i, i = (x₁ - x₂)⁻¹ := ⟨_, rfl⟩
  have aux_sym_9439 : AuxNs3366 (-o) i := by
    rw [aux_sym_7786]
    exact (eq_of_laurent_lem_22 hD).ge
  have hi : (x₁ - x₂) * i = 1 := by
    rw [aux_sym_7786]
    exact mul_inv_cancel₀ (sub_ne_zero.2 hx)
  rw [Affine.Point.add_of_X_ne hx]
  apply eq_of_laurent_lem_13
  · rw [Affine.slope_of_X_ne hx, eq_of_weierstrass_lem_8 hg.short, div_eq_mul_inv, ← aux_sym_7786]
    have hx3 : ((y₁ - y₂) * i) ^ 2 - x₁ - x₂ = x₂ + (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) * i * i := by
      linear_combination i ^ 2 * e₁ + (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1) * hi
    rw [hx3]
    have aux_sym_1133 : AuxNs3366 q (W.a₄ * x₁ + W.a₆ - 2 * y₁ * y₂ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul h_step_11205).mono (by omega)).add (h_step_10505.mono (by omega))).aux_sym_60
        (((d2.mul h_step_31889).mul h_step_39583).mono (by omega))).add ((h_step_423.pow 2).of_laurent_lem_8.mono
          (by omega))).add (((d3.mul h_step_11205).mul (h_step_43367.pow 2).of_laurent_lem_8).mono (by omega))
        |>.aux_sym_60 ((r2.mul (h_step_43367.pow 3)).of_laurent_lem_8.mono (by omega))
    simpa only [add_zero] using
      h_step_43367.add (of_laurent_lem_7 (((aux_sym_1133.mul aux_sym_9439).mul aux_sym_9439).mono (by omega)))
  · rw [Affine.slope_of_X_ne hx, eq_of_weierstrass_lem_13 hg.short, div_eq_mul_inv, ← aux_sym_7786]
    have h_step_40754 : -((y₁ - y₂) * i * (((y₁ - y₂) * i) ^ 2 - x₁ - x₂ - x₁) + y₁) =
        y₂ + 2 * y₂ * ((W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 + x₂ ^ 3) *
          (i * i * i)) - ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 -
            2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) * (i * i * i) := by
      linear_combination (2 * y₂ * i ^ 3 - (y₁ - y₂) * i * i ^ 2) * e₁ +
        ((y₁ - y₂) + 2 * y₂ * ((x₁ - x₂) ^ 2 * i ^ 2 + (x₁ - x₂) * i + 1) -
          (y₁ - y₂) * i * (x₁ + 2 * x₂) * ((x₁ - x₂) * i + 1)) * hi
    rw [h_step_40754]
    have h_step_29179 : AuxNs3366 (-o + -o + -o) (i * i * i) := (aux_sym_9439.mul aux_sym_9439).mul aux_sym_9439
    have aux_sym_8429 : AuxNs3366 (2 * o) (W.a₄ * x₁ + W.a₆ + 3 * x₁ * x₁ * x₂ - 3 * x₁ * x₂ ^ 2 +
        x₂ ^ 3) :=
      (((((dA.mul h_step_11205).mono (by omega)).add (h_step_10505.mono (by omega))).add
        ((((d3.mul h_step_11205).mul h_step_11205).mul h_step_43367.of_laurent_lem_8).mono (by omega))).aux_sym_60
          (((d3.mul h_step_11205).mul (h_step_43367.pow 2).of_laurent_lem_8).mono (by omega))).add
        ((h_step_43367.pow 3).of_laurent_lem_8.mono (by omega))
    have aux_sym_2682 : AuxNs3366 o (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 + 3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) :=
      (((((dA.mul h_step_11205).mono (by omega)).add (h_step_10505.mono (by omega))).add
        ((h_step_423.pow 2).of_laurent_lem_8.mono (by omega))).add
          (((d3.mul h_step_11205).mul (h_step_43367.pow 2).of_laurent_lem_8).mono (by omega))).aux_sym_60
        ((r2.mul (h_step_43367.pow 3)).of_laurent_lem_8.mono (by omega))
    have aux_sym_3391 : AuxNs3366 (q + o) ((y₁ - y₂) * (W.a₄ * x₁ + W.a₆ + y₂ ^ 2 +
        3 * x₁ * x₂ ^ 2 - 2 * x₂ ^ 3) + 2 * y₂ ^ 2 * y₁) :=
      ((h_step_31889.aux_sym_60 (h_step_39583.mono (by omega))).mul aux_sym_2682).add
        (((d2.mul (h_step_423.pow 2).of_laurent_lem_8).mul h_step_31889).mono (by omega))
    have r₁ := of_laurent_lem_7 ((aux_sym_8429.mul h_step_29179).mono (by omega))
    have r₂ := of_laurent_lem_7 ((aux_sym_3391.mul h_step_29179).mono (by omega))
    simpa only [mul_zero, add_zero, sub_zero] using (h_step_423.add ((r2.mul h_step_423).mul r₁)).aux_sym_60 r₂

private lemma eq_of_laurent_lem_9 (hg : AuxNs6416 W W₀) (P : W.toAffine.Point)
    {x₂ y₂ : LaurentSeries K} {a₂ b₂ : K} (h₂ : W.toAffine.Nonsingular x₂ y₂)
    (h_step_43367 : AuxNs3656 x₂ a₂) (h_step_423 : AuxNs3656 y₂ b₂) :
    coeffDef_17 hg (P + .some x₂ y₂ h₂) = coeffDef_17 hg P + coeffDef_17 hg (.some x₂ y₂ h₂) := by
  have h_step_21424 := hg.of_laurent_lem h₂.1 h_step_43367 h_step_423
  rw [eq_of_laurent_lem_13 hg h₂ h_step_21424 h_step_43367 h_step_423]
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change coeffDef_17 hg (0 + .some x₂ y₂ h₂) = 0 + _
    rw [zero_add, zero_add]
    exact eq_of_laurent_lem_13 hg h₂ h_step_21424 h_step_43367 h_step_423
  · by_cases hx : AuxNs3366 0 x₁
    · have h_step_4228 := coeff_of_laurent_lem hx
      have h_step_4575 := coeff_of_laurent_lem (hg.of_laurent_lem_5 h₁.1 hx)
      have h₁₀ := hg.of_laurent_lem h₁.1 h_step_4228 h_step_4575
      rw [eq_of_laurent_lem_13 hg h₁ h₁₀ h_step_4228 h_step_4575]
      exact eq_of_laurent_lem_17 hg h₁ h₂ h₁₀ h_step_21424 h_step_4228 h_step_4575 h_step_43367 h_step_423
    · rw [eq_zero_of_laurent_lem_3 hg h₁ hx, zero_add]
      exact eq_of_laurent_lem_6 hg h₁ h₂ h_step_21424 hx h_step_43367 h_step_423

private lemma aux_lem_5137 (j₀ : ℤ) :
    AuxNs6416 (weierstrassLaurentDef K j₀) (aux_sym_4300 j₀ (0 : K)) := by
  have aux_sym_2140 : AuxNs3656 (HahnSeries.single 1 1 : LaurentSeries K) 0 :=
    ⟨X, HahnSeries.ofPowerSeries_X, constantCoeff_X⟩
  have h_step_24687 : AuxNs3656 (-27 : LaurentSeries K) (-27) := by
    simpa using (laurent_lem_20 (K := K) 27).aux_sym_191
  have h_step_33274 : AuxNs3656 (-54 : LaurentSeries K) (-54) := by
    simpa using (laurent_lem_20 (K := K) 54).aux_sym_191
  by_cases h : j₀ = 1728
  · refine ⟨by simp [weierstrassLaurentDef, aux_sym_4300, h], by simp [aux_sym_4300, h], ?_, ?_, ?_⟩ <;>
      simp only [weierstrassLaurentDef, aux_sym_4300, h, ↓reduceIte]
    · exact h_step_24687
    · exact h_step_33274.mul aux_sym_2140
    · intro x h1 h2
      have hx2 : x ^ 2 = 9 := by linear_combination h2 / 3
      have h_step_36220 : x * 18 = 0 := by linear_combination -h1 + x * hx2
      have hx0 : x = 0 := by simpa using h_step_36220
      rw [hx0] at hx2
      norm_num at hx2
  · refine ⟨by simp [weierstrassLaurentDef, aux_sym_4300, h], by simp [aux_sym_4300, h], ?_, ?_, ?_⟩ <;>
      simp only [weierstrassLaurentDef, aux_sym_4300, h, ↓reduceIte]
    · exact h_step_24687.mul aux_sym_2140
    · exact h_step_33274
    · intro x h1 h2
      have hx2 : x ^ 2 = 0 := by linear_combination h2 / 3
      have hx0 : x = 0 := by simpa using hx2
      rw [hx0] at h1
      norm_num at h1

end Family

theorem aux_lem_12076 : powerSeriesLaurentPrimeDef_3 := by
  intro K _ _ j₀ p T x₁ hp aux_sym_8215 hT hx
  have := Fact.mk hp
  have hg := aux_lem_5137 (K := K) j₀
  rcases T with _ | ⟨x, y, h⟩
  · rw [← Affine.Point.zero_def, addOrderOf_zero] at hT
    exact absurd hT hp.one_lt.ne
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero] at hx
  have aux_sym_10513 : AuxNs3656 x (constantCoeff x₁) := ⟨x₁, hx.symm, rfl⟩
  have ry := coeff_of_laurent_lem (hg.of_laurent_lem_5 h.1 aux_sym_10513.of_laurent_lem_8)
  have hmul : ∀ k : ℕ, coeffDef_17 hg (k • Affine.Point.some x y h) =
      k • coeffDef_17 hg (Affine.Point.some x y h) := by
    intro k
    induction k with
    | zero => rw [zero_nsmul, zero_nsmul]; rfl
    | succ k ih => rw [succ_nsmul, succ_nsmul, eq_of_laurent_lem_9 hg _ h aux_sym_10513 ry, ih]
  have hpT : p • coeffDef_17 hg (Affine.Point.some x y h) = 0 := by
    rw [← hmul, ← hT, addOrderOf_nsmul_eq_zero]
    rfl
  have aux_sym_8036 : coeffDef_17 hg (Affine.Point.some x y h) ≠ 0 := by
    rw [eq_of_laurent_lem_13 hg h (hg.of_laurent_lem h.1 aux_sym_10513 ry) aux_sym_10513 ry]
    exact Affine.Point.some_ne_zero _
  have h_step_26621 : addOrderOf (coeffDef_17 hg (Affine.Point.some x y h)) = p :=
    addOrderOf_eq_prime hpT aux_sym_8036
  refine ⟨coeffDef_17 hg (.some x y h), h_step_26621, fun k aux_sym_6142 hkp => ?_⟩
  have hk : k • coeffDef_17 hg (.some x y h) ≠ 0 := by
    intro h0
    have hdvd := addOrderOf_dvd_of_nsmul_eq_zero h0
    rw [h_step_26621] at hdvd
    exact absurd (Nat.le_of_dvd aux_sym_6142 hdvd) (not_le.2 hkp)
  rw [← hmul] at hk ⊢
  generalize hQ : k • Affine.Point.some x y h = Q at hk ⊢
  rcases Q with _ | ⟨u, v, huv⟩
  · exact absurd rfl hk
  by_cases hu : AuxNs3366 0 u
  · obtain ⟨F, hF, hF0⟩ := coeff_of_laurent_lem hu
    have aux_sym_5652 := coeff_of_laurent_lem hu
    have aux_sym_9299 := coeff_of_laurent_lem (hg.of_laurent_lem_5 huv.1 hu)
    refine ⟨F, by simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]; exact hF.symm, ?_⟩
    rw [eq_of_laurent_lem_13 hg huv (hg.of_laurent_lem huv.1 aux_sym_5652 aux_sym_9299) aux_sym_5652 aux_sym_9299]
    simp only [Affine.Point.xRep_some, Matrix.cons_val_zero]
    exact hF0
  · exact absurd (eq_zero_of_laurent_lem_3 hg huv hu) hk

end AuxNs3019
