module
public import Proofs.AbelianHeights.CorollariesCoreArithmeticNs1998

@[expose] public section

namespace Corollaries
namespace AbelianHeightsNodeNs2
open IsDedekindDomain NumberField WeierstrassCurve Module
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

private lemma abelian_heights_eq_lem_2278 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    {a b : K} (h : v b < v a) : v (a + b) = v a := by
  apply le_antisymm
  · exact (core_arithmetic_eq_lem_15176 a b).trans (max_le le_rfl h.le)
  · by_contra! h'
    have : v a ≤ max (v (a + b)) (v (-b)) := by simpa using core_arithmetic_eq_lem_15176 (a + b) (-b)
    rw [AbsoluteValue.map_neg] at this
    exact absurd this (not_le.mpr (max_lt h' h))

private lemma abelian_heights_le_lem_1170 {K : Type} [Field K] {v : AbsoluteValue K ℝ} (core_arithmetic_eq_lem_15176 : IsNonarchimedean v)
    (n : ℕ) : v n ≤ 1 :=
  core_arithmetic_eq_lem_15176.apply_natCast_le_one (by simp) (by simp)

section Node

variable {K : Type} [Field K]

private noncomputable def abelianHeightsDef_40 (j : K) : WeierstrassCurve K :=
  ⟨1, 0, 0, -36 / (j - 1728), -1 / (j - 1728)⟩

private lemma abelian_heights_eq_lem_684 (j : K) : (abelianHeightsDef_40 j).b₂ = 1 := by
  simp [abelianHeightsDef_40, WeierstrassCurve.b₂]

private lemma abelian_heights_eq_lem_3182 (j : K) : (abelianHeightsDef_40 j).b₄ = -72 / (j - 1728) := by
  simp [abelianHeightsDef_40, WeierstrassCurve.b₄]; ring

private lemma abelian_heights_ne_zero_lem_296 (j : K) : (abelianHeightsDef_40 j).b₆ = -4 / (j - 1728) := by
  simp [abelianHeightsDef_40, WeierstrassCurve.b₆]; ring

private lemma abelian_heights_eq_lem_2046 (j : K) (hD : j - 1728 ≠ 0) :
    (abelianHeightsDef_40 j).b₈ = -(j - 1728 + 1296) / (j - 1728) ^ 2 := by
  simp [abelianHeightsDef_40, WeierstrassCurve.b₈]; field_simp; ring

private lemma abelian_heights_ne_zero_lem_142 (j : K) (hD : j - 1728 ≠ 0) : (abelianHeightsDef_40 j).c₄ = j / (j - 1728) := by
  simp [abelianHeightsDef_40, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]; field_simp; ring

private lemma abelian_heights_ne_zero_lem_268 (j : K) (hD : j - 1728 ≠ 0) : (abelianHeightsDef_40 j).c₆ = -j / (j - 1728) := by
  simp [abelianHeightsDef_40, WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆]; field_simp; ring

private lemma abelian_heights_ne_zero_lem_196 (j : K) (hD : j - 1728 ≠ 0) : (abelianHeightsDef_40 j).Δ = j ^ 2 / (j - 1728) ^ 3 := by
  simp [abelianHeightsDef_40, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]; field_simp; ring

private lemma abelian_heights_ne_zero_lem_248 (j : K) (hj : j ≠ 0) (hD : j - 1728 ≠ 0) : (abelianHeightsDef_40 j).c₄ ^ 3 / (abelianHeightsDef_40 j).Δ = j := by
  rw [abelian_heights_ne_zero_lem_142 j hD, abelian_heights_ne_zero_lem_196 j hD]; field_simp

private lemma abelian_heights_eq_lem_3240 (u a b : K) (hu : u ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    u⁻¹ ^ 4 * a * b / (u⁻¹ ^ 6 * b * a) = u ^ 2 := by
  field_simp

private lemma abelian_heights_eq_lem_226 [CharZero K] (u b r : K) (hu : u ≠ 0) :
    (u ^ 2 * (u⁻¹ ^ 2 * (b + 12 * r)) - b) / 12 = r := by
  field_simp; ring

end Node

private lemma abelian_heights_eq_lem_426 (W : WeierstrassCurve F) [(W.baseChange (AlgebraicClosure F)).IsElliptic] :
    (W.baseChange (AlgebraicClosure F)).j = algebraMap F _ (W.c₄ ^ 3 / W.Δ) := by
  simp only [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ',
    WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, WeierstrassCurve.map_c₄, map_div₀, map_pow]
  ring

theorem abelian_heights_exists_lem_34 (h_step_hyp_10878 : AbelianHeightsStruct228) (v : AbsoluteValue (AlgebraicClosure F) ℝ)
    (core_arithmetic_eq_lem_15176 : IsNonarchimedean v) (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0)
    (hj : 1 < v (algebraMap F (AlgebraicClosure F) (jInv W))) :
    ∃ (CoreArithmeticNs2152 : WeierstrassCurve F) (core_arithmetic_eq_lem_20322 r : F), CoreArithmeticNs2152.Δ ≠ 0 ∧ core_arithmetic_eq_lem_20322 ≠ 0 ∧
      IsAbelianHeightsNeZeroPred68 v (CoreArithmeticNs2152.baseChange (AlgebraicClosure F)) ∧
      v (algebraMap F (AlgebraicClosure F) CoreArithmeticNs2152.Δ) * v (algebraMap F (AlgebraicClosure F) (jInv W)) = 1 ∧
      ∃ e : SchemesCurvesStruct92 CoreArithmeticNs2152 ≃+ SchemesCurvesStruct92 W, ∀ P, P ≠ 0 →
        (e P).xRep 0 = algebraMap F _ core_arithmetic_eq_lem_20322 * P.xRep 0 + algebraMap F _ r := by
  set K := AlgebraicClosure F
  set j := jInv W with h_step_hyp_56164
  set φ := algebraMap F K with hφ
  set x := v (φ j) with hx
  have hx0 : 0 < x := by linarith
  have hj0 : j ≠ 0 := by intro h; rw [hx, h, map_zero, map_zero] at hj; linarith
  have h_step_hyp_47216 : ∀ n : ℕ, v (φ n) < x := fun n => by
    rw [map_natCast]; exact (abelian_heights_le_lem_1170 core_arithmetic_eq_lem_15176 n).trans_lt hj
  have hD : v (φ (j - 1728)) = x := by
    rw [map_sub, sub_eq_add_neg]
    refine abelian_heights_eq_lem_2278 core_arithmetic_eq_lem_15176 ?_
    rw [AbsoluteValue.map_neg]; simpa using h_step_hyp_47216 1728
  have hD0 : j - 1728 ≠ 0 := by intro h; rw [h, map_zero, map_zero] at hD; linarith
  have hD' : v (φ (j - 1728 + 1296)) = x := by
    rw [map_add, ← hD]
    refine abelian_heights_eq_lem_2278 core_arithmetic_eq_lem_15176 ?_
    rw [hD]; simpa using h_step_hyp_47216 1296
  set CoreArithmeticNs2152 := abelianHeightsDef_40 j with h_prod_ne_zero_hyp_6
  have h_le_hyp_10234 : CoreArithmeticNs2152.Δ ≠ 0 := by rw [h_prod_ne_zero_hyp_6, abelian_heights_ne_zero_lem_196 j hD0]; exact div_ne_zero (pow_ne_zero _ hj0) (pow_ne_zero _ hD0)
  have h_eq_hyp_462 : v (φ CoreArithmeticNs2152.b₈) = x⁻¹ := by
    rw [h_prod_ne_zero_hyp_6, abelian_heights_eq_lem_2046 j hD0, map_div₀, map_neg, map_pow, map_div₀, AbsoluteValue.map_neg,
      map_pow, hD', hD]; field_simp
  have h_step_hyp_38566 : v (φ CoreArithmeticNs2152.b₄) ≤ x⁻¹ := by
    rw [h_prod_ne_zero_hyp_6, abelian_heights_eq_lem_3182 j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-72)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using abelian_heights_le_lem_1170 core_arithmetic_eq_lem_15176 72
    nlinarith [inv_pos.mpr hx0]
  have h_step_hyp_34224 : v (φ CoreArithmeticNs2152.b₆) ≤ x⁻¹ := by
    rw [h_prod_ne_zero_hyp_6, abelian_heights_ne_zero_lem_296 j, map_div₀, map_div₀, hD, div_eq_mul_inv]
    have : v (φ (-4)) ≤ 1 := by
      rw [map_neg, AbsoluteValue.map_neg, hφ, map_ofNat]; simpa using abelian_heights_le_lem_1170 core_arithmetic_eq_lem_15176 4
    nlinarith [inv_pos.mpr hx0]
  have coreArithmeticDef_2740 : IsAbelianHeightsNeZeroPred68 v (CoreArithmeticNs2152.baseChange K) := by
    simp only [IsAbelianHeightsNeZeroPred68, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂, WeierstrassCurve.map_b₄,
      WeierstrassCurve.map_b₆, WeierstrassCurve.map_b₈]
    refine ⟨by rw [h_prod_ne_zero_hyp_6, abelian_heights_eq_lem_684, map_one, AbsoluteValue.map_one], by rw [h_eq_hyp_462]; exact h_step_hyp_38566,
      by rw [h_eq_hyp_462]; exact h_step_hyp_34224, by rw [h_eq_hyp_462]; exact inv_lt_one_of_one_lt₀ hj, ?_⟩
    intro h; rw [h, AbsoluteValue.map_zero] at h_eq_hyp_462; exact (inv_pos.mpr hx0).ne' h_eq_hyp_462.symm
  have h_val_hyp_224 : v (φ CoreArithmeticNs2152.Δ) * x = 1 := by
    rw [h_prod_ne_zero_hyp_6, abelian_heights_ne_zero_lem_196 j hD0, map_div₀, map_pow, map_pow, map_div₀, map_pow,
      map_pow, hD]; field_simp; rfl
  set E := W.baseChange K with hE
  set E' := CoreArithmeticNs2152.baseChange K with h_exp_le_hyp_114
  have h_step_hyp_38948 : E.IsElliptic := ⟨by
    rw [hE, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr hΔ)⟩
  have h_step_hyp_51142 : E'.IsElliptic := ⟨by
    rw [h_exp_le_hyp_114, WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ]
    exact isUnit_iff_ne_zero.mpr ((map_ne_zero φ).mpr h_le_hyp_10234)⟩
  have h_step_hyp_38906 : E.j = E'.j := by
    rw [@abelian_heights_eq_lem_426 F _ _ W h_step_hyp_38948, @abelian_heights_eq_lem_426 F _ _ CoreArithmeticNs2152 h_step_hyp_51142, h_prod_ne_zero_hyp_6, abelian_heights_ne_zero_lem_248 j hj0 hD0]; rfl
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq E E' h_step_hyp_38906
  have h_eq_hyp_1426 : φ CoreArithmeticNs2152.c₄ = (C.u⁻¹ : Kˣ) ^ 4 * φ W.c₄ := by
    have := congrArg WeierstrassCurve.c₄ hC
    rw [WeierstrassCurve.variableChange_c₄] at this
    simpa [hE, h_exp_le_hyp_114, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄] using this.symm
  have h_step_hyp_53056 : φ CoreArithmeticNs2152.c₆ = (C.u⁻¹ : Kˣ) ^ 6 * φ W.c₆ := by
    have := congrArg WeierstrassCurve.c₆ hC
    rw [WeierstrassCurve.variableChange_c₆] at this
    simpa [hE, h_exp_le_hyp_114, WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆] using this.symm
  have hb2 : φ CoreArithmeticNs2152.b₂ = (C.u⁻¹ : Kˣ) ^ 2 * (φ W.b₂ + 12 * C.r) := by
    have := congrArg WeierstrassCurve.b₂ hC
    rw [WeierstrassCurve.variableChange_b₂] at this
    simpa [hE, h_exp_le_hyp_114, WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂] using this.symm
  have h_step_hyp_9444 : W.c₄ ≠ 0 := by
    intro h; apply hj0; rw [h_step_hyp_56164, jInv, h]; simp
  have h_ne_zero_hyp_1518 : CoreArithmeticNs2152.c₆ ≠ 0 := by
    rw [h_prod_ne_zero_hyp_6, abelian_heights_ne_zero_lem_268 j hD0]; exact div_ne_zero (neg_ne_zero.mpr hj0) hD0
  have hu0 : (C.u : K) ≠ 0 := C.u.ne_zero
  set core_arithmetic_eq_lem_20322 := CoreArithmeticNs2152.c₄ * W.c₆ / (CoreArithmeticNs2152.c₆ * W.c₄) with hu2
  have h_step_hyp_57308 : φ W.c₆ ≠ 0 := by
    intro h; apply (map_ne_zero φ).mpr h_ne_zero_hyp_1518; rw [h_step_hyp_53056, h, mul_zero]
  have h_step_hyp_52918 : φ core_arithmetic_eq_lem_20322 = (C.u : K) ^ 2 := by
    rw [hu2, map_div₀, map_mul, map_mul, h_eq_hyp_1426, h_step_hyp_53056]
    have : φ W.c₄ ≠ 0 := (map_ne_zero φ).mpr h_step_hyp_9444
    simp only [Units.val_inv_eq_inv_val]
    exact abelian_heights_eq_lem_3240 _ _ _ hu0 this h_step_hyp_57308
  set r := (core_arithmetic_eq_lem_20322 * CoreArithmeticNs2152.b₂ - W.b₂) / 12 with hr
  have h_step_hyp_18436 : φ r = C.r := by
    rw [hr, map_div₀, map_sub, map_mul, h_step_hyp_52918, hb2]
    simp only [Units.val_inv_eq_inv_val]
    rw [map_ofNat]
    exact abelian_heights_eq_lem_226 _ _ _ hu0
  have h_ne_zero_hyp_1394 : core_arithmetic_eq_lem_20322 ≠ 0 := by
    intro h; apply pow_ne_zero 2 hu0; rw [← h_step_hyp_52918, h, map_zero]
  refine ⟨CoreArithmeticNs2152, core_arithmetic_eq_lem_20322, r, h_le_hyp_10234, h_ne_zero_hyp_1394, coreArithmeticDef_2740, by rw [hx] at h_val_hyp_224; exact h_val_hyp_224, ?_⟩
  have h := h_step_hyp_10878 K E C
  rw [hC] at h
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun P hP => ?_⟩
  rw [he P hP, h_step_hyp_52918, h_step_hyp_18436]

end AbelianHeightsNodeNs2
end Corollaries
