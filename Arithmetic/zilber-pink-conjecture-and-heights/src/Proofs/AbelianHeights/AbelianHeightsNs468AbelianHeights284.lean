import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs468SumsSurjIff10

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

noncomputable section

section CoreArithmeticNs3364

variable (L : PeriodPair) (β : ℂ) (hβ : β ≠ 0)

def abelianHeightsDef_284 : PeriodPair where
  ω₁ := β⁻¹ * L.ω₁
  ω₂ := β⁻¹ * L.ω₂
  indep := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h' : s • L.ω₁ + t • L.ω₂ = 0 := by
      have := congrArg (fun x => β * x) h
      simp only [Complex.real_smul, mul_zero] at this ⊢
      rw [← this]; field_simp
    exact LinearIndependent.pair_iff.mp L.indep s t h'

theorem abelian_heights_iff_lem_6 (z : ℂ) : z ∈ (abelianHeightsDef_284 L β hβ).lattice ↔ β * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, abelianHeightsDef_284]
  constructor
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by rw [← h]; field_simp⟩
  · rintro ⟨m, n, h⟩; exact ⟨m, n, by
      have : z = β⁻¹ * (β * z) := by field_simp
      rw [this, ← h]; ring⟩

def abelianHeightsDef_812 : L.lattice ≃ (abelianHeightsDef_284 L β hβ).lattice where
  toFun u := ⟨β⁻¹ * u, (abelian_heights_iff_lem_6 L β hβ _).mpr (by rw [← mul_assoc, mul_inv_cancel₀ hβ, one_mul]; exact u.2)⟩
  invFun w := ⟨β * w, (abelian_heights_iff_lem_6 L β hβ _).mp w.2⟩
  left_inv u := by ext; simp only; field_simp
  right_inv w := by ext; simp only; field_simp

theorem abelian_heights_eq_lem_2170 (z : ℂ) :
    PeriodPair.weierstrassP L (β * z) = β⁻¹ ^ 2 * PeriodPair.weierstrassP (abelianHeightsDef_284 L β hβ) z := by
  unfold PeriodPair.weierstrassP
  rw [← tsum_mul_left, ← (abelianHeightsDef_812 L β hβ).tsum_eq]
  congr 1
  funext u
  simp only [abelianHeightsDef_812, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  simp only [one_div, mul_pow, mul_inv, inv_pow, inv_inv]
  have hb : β ^ 2 * (β ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hβ)
  linear_combination ((↑u : ℂ) ^ 2)⁻¹ * hb

theorem deriv_eq_lem_342 (z : ℂ) :
    PeriodPair.derivWeierstrassP L (β * z) =
      β⁻¹ ^ 3 * PeriodPair.derivWeierstrassP (abelianHeightsDef_284 L β hβ) z := by
  unfold PeriodPair.derivWeierstrassP
  rw [mul_neg, ← tsum_mul_left, ← (abelianHeightsDef_812 L β hβ).tsum_eq]
  congr 2
  funext u
  simp only [abelianHeightsDef_812, Equiv.coe_fn_mk]
  have e : β * z - u = β * (z - β⁻¹ * u) := by field_simp
  rw [e]
  generalize z - β⁻¹ * ↑u = w
  ring

theorem poly_le_lem_22 (h : ∀ z ∈ L.lattice, β * z ∈ L.lattice) : L.lattice ≤ (abelianHeightsDef_284 L β hβ).lattice :=
  fun z hz => (abelian_heights_iff_lem_6 L β hβ z).mpr (h z hz)

end CoreArithmeticNs3364

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

namespace AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

noncomputable section

section CombinatoricsGraphNs366

variable (l : ℂ) (L : PeriodPair) (hf : polyDef_8 L (polynomial_rings_le_lem_2 l) = f l) (β : ℂ)

def IsAbelianHeightsMemPred6 (P : (CoreArithmeticNs2748 l).toAffine.Point) : (CoreArithmeticNs2748 l).toAffine.Point :=
  abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (β * ((surj_iff_lem_10 l L hf).2.2 P).choose)

theorem abelian_heights_eq_lem_2438 (h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    IsAbelianHeightsMemPred6 l L hf β (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z) = abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (β * z) := by
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, hsurj⟩ := surj_iff_lem_10 l L hf
  have hc := (hsurj (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z)).choose_spec
  unfold IsAbelianHeightsMemPred6
  rw [abelian_heights_iff_lem_36 l L matrix_linear_le_lem_250 det_exists_lem_30] at hc ⊢
  rw [← mul_sub]
  exact h_step_hyp_54732 _ hc

def val_exists_lem (h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) :
    (CoreArithmeticNs2748 l).toAffine.Point →+ (CoreArithmeticNs2748 l).toAffine.Point :=
  AddMonoidHom.mk' (IsAbelianHeightsMemPred6 l L hf β) (by
    intro P Q
    obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, hsurj⟩ := surj_iff_lem_10 l L hf
    obtain ⟨p, rfl⟩ := hsurj P
    obtain ⟨q, rfl⟩ := hsurj Q
    rw [← matrix_linear_le_lem_250, abelian_heights_eq_lem_2438 l L hf β h_step_hyp_54732, abelian_heights_eq_lem_2438 l L hf β h_step_hyp_54732, abelian_heights_eq_lem_2438 l L hf β h_step_hyp_54732, mul_add,
      matrix_linear_le_lem_250])

theorem abelian_heights_eq_lem_1132 (h_step_hyp_54732 : ∀ z ∈ L.lattice, β * z ∈ L.lattice) (z : ℂ) :
    val_exists_lem l L hf β h_step_hyp_54732 (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z) = abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) (β * z) :=
  abelian_heights_eq_lem_2438 l L hf β h_step_hyp_54732 z

end CombinatoricsGraphNs366

end

end AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468

namespace AbelianHeightsNs446.MatrixLinearNs1640

open Polynomial WeierstrassCurve.Affine AbelianHeightsNs446.MatrixLinearNs1640.U AbelianHeightsNs446.MatrixLinearNs1640.AbelianHeightsNs468 AbelianHeightsNs446.V.AbelianHeightsLogDerivNs2

theorem abelian_heights_eq_lem_344 : AbelianHeightsNs446.MatrixLinearNs1640.U.IsAbelianHeightsExistsPred250 := by
  intro l L hf β hβ h_step_hyp_54732
  obtain ⟨matrix_linear_le_lem_250, det_exists_lem_30, hsurj⟩ := surj_iff_lem_10 l L hf
  obtain ⟨h_ne_zero_hyp_608, val_fld_1682⟩ := abelian_heights_ne_zero_lem_288 l L matrix_linear_le_lem_250 det_exists_lem_30
  set L' := abelianHeightsDef_284 L β hβ with hL'
  have h_finrank_le_hyp_46 := poly_le_lem_22 L β hβ h_step_hyp_54732
  have hfin := abelian_heights_finite_lem_2 l L L' matrix_linear_le_lem_250 det_exists_lem_30 h_finrank_le_hyp_46
  set MatrixLinearNs774 := abelianHeightsDef_624 L L' (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) with h_mem_hyp_1704
  refine ⟨val_exists_lem l L hf β h_step_hyp_54732, abelian_heights_eq_lem_1132 l L hf β h_step_hyp_54732, ?_⟩
  set R : RatFunc ℂ := algebraMap ℂ (RatFunc ℂ) (β⁻¹ ^ 2) *
      (AbelianHeightsNs446.V.zmodDef_102 l MatrixLinearNs774 + algebraMap ℂ (RatFunc ℂ) (polynomial_rings_le_lem_2 l / 3)) - algebraMap ℂ (RatFunc ℂ) (polynomial_rings_le_lem_2 l / 3) with hR
  set D : ℂ[X] := ∏ T ∈ (abelian_heights_finite_lem_8 l MatrixLinearNs774).toFinset, (X - C (wittSubspaceDef_1026 T)) with hD
  have hD0 : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun T _ => X_sub_C_ne_zero _)
  refine ⟨R.num * D, R.denom * D, mul_ne_zero (RatFunc.denom_ne_zero R) hD0, ?_⟩
  intro x y h hb
  rw [eval_mul] at hb
  obtain ⟨hdx, h_coeff_ne_zero_hyp_14⟩ := mul_ne_zero_iff.mp hb
  obtain ⟨z, hz⟩ := hsurj (.some x y h)
  have h_mem_hyp_3538 : z ∉ L.lattice := by
    intro hm
    rw [(det_exists_lem_30 z).mpr hm] at hz
    cases hz
  obtain ⟨h1, e1⟩ := abelian_heights_eq_lem_126 l L det_exists_lem_30 z h_mem_hyp_3538
  rw [e1] at hz
  simp only [Point.some.injEq] at hz
  obtain ⟨rfl, rfl⟩ := hz
  have h_step_hyp_50928 : z ∉ L'.lattice := by
    intro hm
    apply h_coeff_ne_zero_hyp_14
    rw [hD, eval_prod]
    apply Finset.prod_eq_zero (i := abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z)
    · rw [abelian_heights_iff_lem_188]
      refine ⟨(abelian_heights_iff_lem_44 l L L' matrix_linear_le_lem_250 _).mpr ⟨z, hm, rfl⟩, ?_⟩
      intro h0; exact h_mem_hyp_3538 ((det_exists_lem_30 z).mp h0)
    · rw [e1]; simp only [eval_sub, eval_X, eval_C]; exact sub_self _
  have h_step_hyp_26708 : β * z ∉ L.lattice := fun hm => h_step_hyp_50928 ((abelian_heights_iff_lem_6 L β hβ z).mpr hm)
  obtain ⟨h2, e2⟩ := abelian_heights_eq_lem_126 l L det_exists_lem_30 (β * z) h_step_hyp_26708
  have hSC : ∀ T ∈ MatrixLinearNs774, abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z ≠ AbelianHeightsNs446.V.complexAnalyticDef_134 l ℂ T := by
    intro T hT he
    rw [abs_lt_lem_554] at he
    obtain ⟨w, hw, rfl⟩ := (abelian_heights_iff_lem_44 l L L' matrix_linear_le_lem_250 T).mp hT
    have := (abelian_heights_iff_lem_36 l L matrix_linear_le_lem_250 det_exists_lem_30 z w).mp he
    exact h_step_hyp_50928 (by have h3 := L'.lattice.add_mem (h_finrank_le_hyp_46 this) hw; rwa [sub_add_cancel] at h3)
  obtain ⟨-, h_eq_hyp_322⟩ := matrixLinearDef_604 l MatrixLinearNs774 (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z) hSC
  have hrep := deriv_sum_mem_lem_10 l MatrixLinearNs774 (wittSubspaceDef_1026 (abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z)) (fun T hT => (h_eq_hyp_322 T hT).1)
  simp only [Algebra.algebraMap_self] at hrep
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := hrep.abelian_heights_eq_lem_30.1
  obtain ⟨p, q, hq, h_step_hyp_14060, core_arithmetic_eq_lem_15176, -⟩ := hrep
  rw [e1] at hq core_arithmetic_eq_lem_15176 matrix_linear_eq_of_mvpoly_poly_lem_12
  simp only [wittSubspaceDef_1026] at hq core_arithmetic_eq_lem_15176 matrix_linear_eq_of_mvpoly_poly_lem_12
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; simp at hq
  have h_step_hyp_36754 : R = algebraMap ℂ[X] (RatFunc ℂ)
      (C (β⁻¹ ^ 2) * (p + C (polynomial_rings_le_lem_2 l / 3) * q) - C (polynomial_rings_le_lem_2 l / 3) * q) / algebraMap ℂ[X] (RatFunc ℂ) q := by
    rw [hR, h_step_hyp_14060]
    have := abelian_heights_ne_zero_lem_356 polynomial_rings_eq_lem_1442
    simp only [map_sub, map_mul, map_add, RatFunc.algebraMap_C]
    field_simp
    simp only [RatFunc.algebraMap_eq_C]
    try ring
  have h_eq_hyp_6288 := abelian_heights_eq_lem_3124 (RingHom.id ℂ) (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z)
    (C (β⁻¹ ^ 2) * (p + C (polynomial_rings_le_lem_2 l / 3) * q) - C (polynomial_rings_le_lem_2 l / 3) * q) q hq
  rw [← h_step_hyp_36754] at h_eq_hyp_6288
  have ha := (abelian_heights_eq_lem_3048 l L L' hf h_finrank_le_hyp_46).2 z h_step_hyp_50928
  have mvpoly_poly_coeff_ne_zero_lem_22 : abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) (β * z) =
      (R.num * D).eval (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z) / (R.denom * D).eval (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z) := by
    rw [eval_mul, eval_mul, mul_div_mul_right _ _ h_coeff_ne_zero_hyp_14]
    have matrix_linear_eq_lem_9940 : RatFunc.eval (RingHom.id ℂ) (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z) R =
        R.num.eval (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z) / R.denom.eval (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z) := rfl
    rw [← matrix_linear_eq_lem_9940, h_eq_hyp_6288]
    rw [← h_mem_hyp_1704, matrix_linear_eq_of_mvpoly_poly_lem_12, core_arithmetic_eq_lem_15176] at ha
    simp only [Polynomial.eval₂_id, eval_sub, eval_mul, eval_add, eval_C] at ha hq ⊢
    rw [show abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) (β * z) = PeriodPair.weierstrassP L (β * z) - polynomial_rings_le_lem_2 l / 3 from rfl,
      abelian_heights_eq_lem_2170 L β hβ z, ← hL']
    generalize eval (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z) p = P0 at *
    generalize eval (abelianHeightsDef_238 L (polynomial_rings_le_lem_2 l) z) q = CoreArithmeticNs3418 at *
    generalize PeriodPair.weierstrassP L' z = W at *
    have hW : W = P0 / CoreArithmeticNs3418 + polynomial_rings_le_lem_2 l / 3 := by rw [← ha]; ring
    rw [hW]
    field_simp
  refine ⟨derivDef_122 L (β * z), mvpoly_poly_coeff_ne_zero_lem_22 ▸ h2, ?_⟩
  have h_step_hyp_50370 : abelianHeightsDef_532 L (polynomial_rings_le_lem_2 l) (CoreArithmeticNs2748 l) z = Point.some _ _ h := e1
  rw [← h_step_hyp_50370, abelian_heights_eq_lem_1132 l L hf β h_step_hyp_54732, e2]
  simp only [Point.some.injEq, and_true]
  exact mvpoly_poly_coeff_ne_zero_lem_22

end AbelianHeightsNs446.MatrixLinearNs1640
