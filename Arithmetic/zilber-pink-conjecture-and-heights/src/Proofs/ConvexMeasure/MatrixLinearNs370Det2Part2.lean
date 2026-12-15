module

public import Mathlib

@[expose] public section


open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open Matrix
section
variable {A : Type} [CommRing A]
def detDef_2 (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
def detDef_8 (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
def detDef_24 (t : Aˣ) : SpecialLinearGroup (Fin 2) A :=
  ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩
private theorem convex_measure_eq_lem_6828 (g : SpecialLinearGroup (Fin 2) A) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2
private theorem convex_measure_eq_lem_3926 {g k : SpecialLinearGroup (Fin 2) A} (h_step_hyp_49946 : g 0 0 = k 0 0)
    (matrix_linear_le_lem_662 : g 0 1 = k 0 1) (h_step_hyp_48100 : g 1 0 = k 1 0) (h_step_hyp_13094 : g 1 1 = k 1 1) : g = k :=
  Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> assumption)
private theorem convex_measure_eq_lem_1312 (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] private theorem convex_measure_eq_zero_lem_140 (α : A) : detDef_2 α 0 0 = 1 := rfl
@[simp] private theorem convex_measure_eq_zero_lem_68 (α : A) : detDef_2 α 0 1 = 0 := rfl
@[simp] private theorem convex_measure_eq_lem_7452 (α : A) : detDef_2 α 1 0 = α := rfl
@[simp] private theorem convex_measure_eq_lem_1922 (α : A) : detDef_2 α 1 1 = 1 := rfl
@[simp] private theorem convex_measure_eq_lem_6628 (β : A) : detDef_8 β 0 0 = 1 := rfl
@[simp] private theorem convex_measure_eq_zero_lem_1120 (β : A) : detDef_8 β 0 1 = β := rfl
@[simp] private theorem convex_measure_eq_zero_lem_256 (β : A) : detDef_8 β 1 0 = 0 := rfl
@[simp] private theorem convex_measure_eq_lem_1830 (β : A) : detDef_8 β 1 1 = 1 := rfl
@[simp] private theorem convex_measure_eq_zero_lem_764 (t : Aˣ) : detDef_24 t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem convex_measure_eq_zero_lem_874 (t : Aˣ) : detDef_24 t 0 1 = 0 := rfl
@[simp] private theorem convex_measure_eq_zero_lem_162 (t : Aˣ) : detDef_24 t 1 0 = 0 := rfl
@[simp] private theorem convex_measure_eq_lem_186 (t : Aˣ) : detDef_24 t 1 1 = t := rfl
private theorem convex_measure_eq_lem_3436 (g : SpecialLinearGroup (Fin 2) A) (c' : A)
    (hc : g 1 0 * c' = 1) :
    g = detDef_8 ((g 0 0 - 1) * c') * detDef_2 (g 1 0) * detDef_8 ((g 1 1 - 1) * c') := by
  have hd := convex_measure_eq_lem_6828 g
  apply convex_measure_eq_lem_3926 <;> simp [convex_measure_eq_lem_1312]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-g 0 1 + c' * (g 0 0 + g 1 1 - g 0 0 * g 1 1 - 1)) * hc - c' * hd
  · linear_combination (1 - g 1 1) * hc
theorem convex_measure_prop_lem_494 [IsLocalRing A] :
    Subgroup.closure (Set.range (detDef_2 (A := A)) ∪ Set.range detDef_8) = ⊤ := by
  set S := Set.range (detDef_2 (A := A)) ∪ Set.range detDef_8
  have hL (a : A) : detDef_2 a ∈ Subgroup.closure S := Subgroup.subset_closure (.inl ⟨a, rfl⟩)
  have hU (b : A) : detDef_8 b ∈ Subgroup.closure S := Subgroup.subset_closure (.inr ⟨b, rfl⟩)
  have key (k : SpecialLinearGroup (Fin 2) A) (hk : IsUnit (k 1 0)) : k ∈ Subgroup.closure S := by
    obtain ⟨c, hc⟩ := hk
    rw [convex_measure_eq_lem_3436 k ↑c⁻¹ (by rw [← hc, Units.mul_inv])]
    exact mul_mem (mul_mem (hU _) (hL _)) (hU _)
  refine eq_top_iff.2 fun g _ => ?_
  by_cases hc : IsUnit (g 1 0)
  · exact key g hc
  rw [show g = detDef_2 (-1) * (detDef_2 1 * g) by apply convex_measure_eq_lem_3926 <;> simp [convex_measure_eq_lem_1312]]
  refine mul_mem (hL _) (key _ ?_)
  have m (x : A) : x ∈ IsLocalRing.maximalIdeal A ↔ ¬IsUnit x := IsLocalRing.mem_maximalIdeal x
  simp only [convex_measure_eq_lem_1312, convex_measure_eq_lem_7452, convex_measure_eq_lem_1922, one_mul]
  by_contra h
  have h0 : g 0 0 ∈ IsLocalRing.maximalIdeal A := by
    simpa using Ideal.sub_mem _ ((m _).2 h) ((m _).2 hc)
  refine (m 1).1 ?_ isUnit_one
  rw [← convex_measure_eq_lem_6828 g]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h0) (Ideal.mul_mem_left _ _ ((m _).2 hc))
theorem convex_measure_exists_lem_400 (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = detDef_24 t * detDef_8 β := by
  have hd : g 1 1 * g 0 0 = 1 := by simpa [h, mul_comm] using convex_measure_eq_lem_6828 g
  have hi : (↑(Units.mkOfMulEqOne _ _ hd)⁻¹ : A) = g 0 0 := rfl
  refine ⟨Units.mkOfMulEqOne _ _ hd, g 1 1 * g 0 1, convex_measure_eq_lem_3926 ?_ ?_ ?_ ?_⟩ <;>
    simp [convex_measure_eq_lem_1312, h, hi]
  all_goals first | rfl | linear_combination -g 0 1 * hd

end
def convexMeasureDef_324 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]
private theorem convex_measure_prop_lem_468 {t : F} (ht : t ≠ 0) :
    convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 t 0 0 = 0 ∧ convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 t 0 1 = -t⁻¹ ∧
      convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 t 1 0 = t ∧ convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 t 1 1 = 0 := by
  simp [convexMeasureDef_324, convex_measure_eq_lem_1312, ht]
theorem convex_measure_prop_lem_1498 (t : Fˣ) :
    convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 t * (convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 1)⁻¹ = detDef_24 t := by
  obtain ⟨a0, a1, a2, a3⟩ := convex_measure_prop_lem_468 t.ne_zero
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := convex_measure_prop_lem_468 (F := F) one_ne_zero
  rw [mul_inv_eq_iff_eq_mul]
  apply convex_measure_eq_lem_3926 <;> simp [convex_measure_eq_lem_1312, *]
private theorem convex_measure_prop_lem_450 (a : F) :
    convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 1 * detDef_8 (-a) = detDef_2 a * convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 1 := by
  obtain ⟨matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := convex_measure_prop_lem_468 (F := F) one_ne_zero
  apply convex_measure_eq_lem_3926 <;> simp [convex_measure_eq_lem_1312, *]

end

private structure CoreArithmeticNs58 {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  witt_subspace_eq_lem_1476 : ∀ a b, u (a + b) = u a * u b
  prop_fld_730 : ∀ a b, v (a + b) = v a * v b
  prop_fld_216 : ∀ t ≠ 0, ∀ a, convexMeasureDef_324 u v t * u a = v (-a / t ^ 2) * convexMeasureDef_324 u v t
  prop_fld_872 : ∀ t ≠ 0, ∀ b, convexMeasureDef_324 u v t * v b = u (-(t ^ 2 * b)) * convexMeasureDef_324 u v t
  prop_fld_532 : ∀ s ≠ 0, ∀ t ≠ 0, convexMeasureDef_324 u v s * (convexMeasureDef_324 u v 1)⁻¹ * (convexMeasureDef_324 u v t * (convexMeasureDef_324 u v 1)⁻¹) =
    convexMeasureDef_324 u v (s * t) * (convexMeasureDef_324 u v 1)⁻¹
private def convexMeasureDef_208 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G :=
  convexMeasureDef_324 u v t * (convexMeasureDef_324 u v 1)⁻¹
private def convexMeasureDef_246 {F G : Type} [Field F] [Group G] (u v : F → G)
    (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then convexMeasureDef_208 u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * convexMeasureDef_324 u v (g 1 0) * v (g 1 1 / g 1 0)

namespace CoreArithmeticNs58
variable {F G : Type} [Field F] [Group G] {u v : F → G}
private theorem convex_measure_eq_lem_6856 (R : CoreArithmeticNs58 u v) : u 0 = 1 := by simpa using R.witt_subspace_eq_lem_1476 0 0
private theorem convex_measure_eq_lem_3428 (R : CoreArithmeticNs58 u v) : v 0 = 1 := by simpa using R.prop_fld_730 0 0
private theorem convex_measure_eq_lem_54 (R : CoreArithmeticNs58 u v) (a : F) : u (-a) = (u a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.witt_subspace_eq_lem_1476, neg_add_cancel, R.convex_measure_eq_lem_6856])
private theorem convex_measure_eq_lem_2694 (R : CoreArithmeticNs58 u v) (a : F) : v (-a) = (v a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.prop_fld_730, neg_add_cancel, R.convex_measure_eq_lem_3428])
private theorem convex_measure_ne_zero_lem_212 (R : CoreArithmeticNs58 u v) (t : F) : convexMeasureDef_324 u v (-t) = (convexMeasureDef_324 u v t)⁻¹ := by
  simp only [convexMeasureDef_324, inv_neg, neg_neg, R.convex_measure_eq_lem_54, R.convex_measure_eq_lem_2694]
  group
private theorem convex_measure_eq_lem_7688 (R : CoreArithmeticNs58 u v) {t : F} (ht : t ≠ 0) :
    convexMeasureDef_324 u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.prop_fld_216 t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp] at h
  rw [eq_mul_inv_of_mul_eq h, convexMeasureDef_324]
  group
private theorem convex_measure_eq_lem_28 (R : CoreArithmeticNs58 u v) {t : F} (ht : t ≠ 0) :
    u t = v t⁻¹ * convexMeasureDef_324 u v t * v t⁻¹ := by
  rw [R.convex_measure_eq_lem_7688 ht, R.convex_measure_eq_lem_2694]
  group
private theorem convex_measure_eq_lem_6130 (R : CoreArithmeticNs58 u v) (a : F) :
    convexMeasureDef_324 u v 1 * u a = v (-a) * convexMeasureDef_324 u v 1 := by
  simpa using R.prop_fld_216 1 one_ne_zero a
private theorem convex_measure_ne_zero_lem_8 (R : CoreArithmeticNs58 u v) (b : F) :
    convexMeasureDef_324 u v 1 * v b = u (-b) * convexMeasureDef_324 u v 1 := by
  simpa using R.prop_fld_872 1 one_ne_zero b
private theorem convex_measure_eq_lem_5046 (R : CoreArithmeticNs58 u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * convexMeasureDef_208 u v t = convexMeasureDef_208 u v t * v (β * t ^ 2) := by
  have h1 := R.convex_measure_eq_lem_6130 (-(β * t ^ 2))
  have h2 := R.prop_fld_216 t ht (-(β * t ^ 2))
  rw [neg_neg] at h1 h2
  rw [show β * t ^ 2 / t ^ 2 = β by field_simp] at h2
  rw [convexMeasureDef_208, eq_mul_inv_of_mul_eq h1.symm, eq_mul_inv_of_mul_eq h2.symm]
  group
private theorem convex_measure_eq_lem_5020 (R : CoreArithmeticNs58 u v) {t : F} (ht : t ≠ 0) :
    convexMeasureDef_324 u v 1 * convexMeasureDef_208 u v t = convexMeasureDef_324 u v t⁻¹ := by
  have matrix_linear_eq_lem_2250 (a : F) : convexMeasureDef_324 u v 1 * u a * (convexMeasureDef_324 u v 1)⁻¹ = v (-a) := by
    rw [R.convex_measure_eq_lem_6130, mul_inv_cancel_right]
  have IsNormLePred22 (b : F) : convexMeasureDef_324 u v 1 * v (-b) * (convexMeasureDef_324 u v 1)⁻¹ = u b := by
    rw [R.convex_measure_ne_zero_lem_8, neg_neg, mul_inv_cancel_right]
  have hn : convexMeasureDef_324 u v t = u t * v (-t⁻¹) * u t := rfl
  rw [R.convex_measure_eq_lem_7688 (inv_ne_zero ht), inv_inv, ← IsNormLePred22 t⁻¹, ← matrix_linear_eq_lem_2250 t, convexMeasureDef_208, hn]
  group
private theorem convex_measure_eq_lem_1452 (R : CoreArithmeticNs58 u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    convexMeasureDef_324 u v s * convexMeasureDef_208 u v t = convexMeasureDef_324 u v (s * t⁻¹) := by
  have e := R.prop_fld_532 s hs t⁻¹ (inv_ne_zero ht)
  rw [← mul_assoc] at e
  calc convexMeasureDef_324 u v s * convexMeasureDef_208 u v t
      = convexMeasureDef_324 u v s * (convexMeasureDef_324 u v 1)⁻¹ * (convexMeasureDef_324 u v 1 * convexMeasureDef_208 u v t) := by group
    _ = _ := by rw [R.convex_measure_eq_lem_5020 ht]; exact mul_right_cancel e
private theorem convex_measure_eq_lem_3664 (R : CoreArithmeticNs58 u v) {t : F} (ht : t ≠ 0) :
    convexMeasureDef_324 u v 1 * convexMeasureDef_324 u v t = convexMeasureDef_208 u v (-t⁻¹) := by
  have h4 := R.prop_fld_532 (-1) (by simp) (-1) (by simp)
  simp only [mul_neg, mul_one, neg_neg, R.convex_measure_ne_zero_lem_212, mul_inv_cancel] at h4
  have e := R.convex_measure_eq_lem_1452 (inv_ne_zero ht) (neg_ne_zero.2 (one_ne_zero (α := F)))
  simp only [convexMeasureDef_208, R.convex_measure_ne_zero_lem_212, inv_neg, inv_one, mul_neg, mul_one] at e
  have o := R.convex_measure_eq_lem_5020 ht
  simp only [convexMeasureDef_208] at o
  rw [convexMeasureDef_208, R.convex_measure_ne_zero_lem_212, ← e, ← o, ← mul_one (convexMeasureDef_324 u v 1 * convexMeasureDef_324 u v t), ← h4]
  group

private theorem convex_measure_eq_lem_498 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    convexMeasureDef_246 u v g = convexMeasureDef_208 u v (g 1 1) * v (g 0 1 * g 1 1) := by
  simp [convexMeasureDef_246, h]
private theorem convex_measure_eq_lem_5696 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    convexMeasureDef_246 u v g = v (g 0 0 / g 1 0) * convexMeasureDef_324 u v (g 1 0) * v (g 1 1 / g 1 0) := by
  simp [convexMeasureDef_246, h]
private theorem convex_measure_eq_lem_1070 (b : F) : convexMeasureDef_246 u v (detDef_8 b) = v b := by
  rw [convex_measure_eq_lem_498 rfl]; simp [convexMeasureDef_208]
private theorem convex_measure_eq_lem_3292 (R : CoreArithmeticNs58 u v) : convexMeasureDef_246 u v 1 = 1 := by
  rw [convex_measure_eq_lem_498 (by simp)]; simp [convexMeasureDef_208, R.convex_measure_eq_lem_3428]
private theorem convex_measure_eq_lem_6898 (R : CoreArithmeticNs58 u v) :
    convexMeasureDef_246 u v (convexMeasureDef_324 detDef_2 detDef_8 1) = convexMeasureDef_324 u v 1 := by
  obtain ⟨h0, -, h1, h2⟩ := convex_measure_prop_lem_468 (F := F) one_ne_zero
  rw [convex_measure_eq_lem_5696 (by rw [h1]; exact one_ne_zero), h0, h1, h2]
  simp [R.convex_measure_eq_lem_3428]
private theorem convex_measure_eq_lem_1482 (R : CoreArithmeticNs58 u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    convexMeasureDef_246 u v (detDef_8 β * g) = v β * convexMeasureDef_246 u v g := by
  rcases eq_or_ne (g 1 0) 0 with h | h
  · have hd := convex_measure_eq_lem_6828 g
    rw [h, mul_zero, sub_zero] at hd
    rw [convex_measure_eq_lem_498 (by simp [convex_measure_eq_lem_1312, h]), convex_measure_eq_lem_498 h, ← mul_assoc,
      R.convex_measure_eq_lem_5046 (right_ne_zero_of_mul_eq_one hd), mul_assoc, ← R.prop_fld_730]
    congr 2 <;> simp [convex_measure_eq_lem_1312]; ring
  · rw [convex_measure_eq_lem_5696 (by simpa [convex_measure_eq_lem_1312] using h), convex_measure_eq_lem_5696 h, ← mul_assoc, ← mul_assoc,
      ← R.prop_fld_730]
    congr 3
    all_goals simp [convex_measure_eq_lem_1312]
    field_simp
    ring
private theorem convex_measure_eq_lem_2840 (R : CoreArithmeticNs58 u v) (g : SpecialLinearGroup (Fin 2) F) :
    convexMeasureDef_246 u v (convexMeasureDef_324 detDef_2 detDef_8 1 * g) = convexMeasureDef_324 u v 1 * convexMeasureDef_246 u v g := by
  obtain ⟨polynomial_rings_lt_lem_158, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ := convex_measure_prop_lem_468 (F := F) one_ne_zero
  have e0 (j) : (convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 1 * g) 0 j = -g 1 j := by simp [convex_measure_eq_lem_1312, polynomial_rings_lt_lem_158, abelianHeightsDef_260]
  have e1 (j) : (convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 1 * g) 1 j = g 0 j := by simp [convex_measure_eq_lem_1312, complexAnalyticDef_38, complexAnalyticDef_128]
  have diff_det_eq_of_matrix_lem_6 := convex_measure_eq_lem_6828 g
  rcases eq_or_ne (g 1 0) 0 with hc | hc
  · rw [hc, mul_zero, sub_zero] at diff_det_eq_of_matrix_lem_6
    have hd := right_ne_zero_of_mul_eq_one diff_det_eq_of_matrix_lem_6
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left diff_det_eq_of_matrix_lem_6
    rw [convex_measure_eq_lem_5696 (by rw [e1, ha]; exact inv_ne_zero hd), convex_measure_eq_lem_498 hc, ← mul_assoc,
      R.convex_measure_eq_lem_5020 hd, e0, e1, e1, ha, hc]
    simp [R.convex_measure_eq_lem_3428]
  rcases eq_or_ne (g 0 0) 0 with ha | ha
  · have hb : g 0 1 = -(g 1 0)⁻¹ := by
      rw [ha, zero_mul, zero_sub] at diff_det_eq_of_matrix_lem_6
      field_simp
      linear_combination -diff_det_eq_of_matrix_lem_6
    rw [convex_measure_eq_lem_498 (by rw [e1, ha]), convex_measure_eq_lem_5696 hc, ha, zero_div, R.convex_measure_eq_lem_3428, one_mul,
      ← mul_assoc, R.convex_measure_eq_lem_3664 hc, e0, e1, hb]
    simp [div_eq_mul_inv]
  have hx : -(g 0 0 / g 1 0) ≠ 0 := by simp [ha, hc]
  have hc' : -(g 1 0)⁻¹ ≠ 0 := by simp [hc]
  rw [convex_measure_eq_lem_5696 (by rwa [e1]), convex_measure_eq_lem_5696 hc, ← mul_assoc, ← mul_assoc, R.convex_measure_ne_zero_lem_8,
    R.convex_measure_eq_lem_28 hx, mul_assoc _ (convexMeasureDef_324 u v 1), R.convex_measure_eq_lem_3664 hc, mul_assoc (_ * _) (v _),
    R.convex_measure_eq_lem_5046 hc', ← mul_assoc, mul_assoc (v _) (convexMeasureDef_324 u v (-(g 0 0 / g 1 0))),
    R.convex_measure_eq_lem_1452 hx hc', mul_assoc _ (v _), ← R.prop_fld_730, e0, e1, e1]
  congr 3 <;> field_simp
  all_goals linear_combination -diff_det_eq_of_matrix_lem_6
private def convexMeasureDef_76 (R : CoreArithmeticNs58 u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, convexMeasureDef_246 u v (x * g) = convexMeasureDef_246 u v x * convexMeasureDef_246 u v g}
  one_mem' g := by rw [one_mul, R.convex_measure_eq_lem_3292, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.convex_measure_eq_lem_3292] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]
private theorem convex_measure_eq_lem_5158 (R : CoreArithmeticNs58 u v) (x g : SpecialLinearGroup (Fin 2) F) :
    convexMeasureDef_246 u v (x * g) = convexMeasureDef_246 u v x * convexMeasureDef_246 u v g := by
  have hU (b : F) : detDef_8 b ∈ R.convexMeasureDef_76 := fun g => by
    rw [R.convex_measure_eq_lem_1482, convex_measure_eq_lem_1070]
  have hW : convexMeasureDef_324 detDef_2 detDef_8 1 ∈ R.convexMeasureDef_76 := fun g => by
    rw [R.convex_measure_eq_lem_2840, R.convex_measure_eq_lem_6898]
  have : ⊤ ≤ R.convexMeasureDef_76 := by
    rw [← convex_measure_prop_lem_494 (A := F), Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · rw [eq_mul_inv_of_mul_eq (convex_measure_prop_lem_450 a).symm]
      exact mul_mem (mul_mem hW (hU _)) (inv_mem hW)
    · exact hU b
  exact this (Subgroup.mem_top x) g
private theorem convex_measure_eq_lem_7680 (R : CoreArithmeticNs58 u v) (a : F) : convexMeasureDef_246 u v (detDef_2 a) = u a := by
  have h := R.convex_measure_eq_lem_5158 (detDef_2 a) (convexMeasureDef_324 detDef_2 detDef_8 1)
  rw [← convex_measure_prop_lem_450, R.convex_measure_eq_lem_5158, R.convex_measure_eq_lem_6898, convex_measure_eq_lem_1070, R.convex_measure_ne_zero_lem_8,
    neg_neg] at h
  exact (mul_right_cancel h).symm

end CoreArithmeticNs58
theorem convex_measure_prop_lem_1228 {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (core_arithmetic_eq_lem_15176 : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, convexMeasureDef_324 u v t * u a = v (-a / t ^ 2) * convexMeasureDef_324 u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, convexMeasureDef_324 u v t * v b = u (-(t ^ 2 * b)) * convexMeasureDef_324 u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, convexMeasureDef_324 u v s * (convexMeasureDef_324 u v 1)⁻¹ * (convexMeasureDef_324 u v t * (convexMeasureDef_324 u v 1)⁻¹) =
      convexMeasureDef_324 u v (s * t) * (convexMeasureDef_324 u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G,
      (∀ a, ρ (detDef_2 a) = u a) ∧ ∀ b, ρ (detDef_8 b) = v b := by
  have R : CoreArithmeticNs58 u v := ⟨hu, core_arithmetic_eq_lem_15176, h₁, h₂, h₃⟩
  exact ⟨⟨⟨convexMeasureDef_246 u v, R.convex_measure_eq_lem_3292⟩, R.convex_measure_eq_lem_5158⟩, R.convex_measure_eq_lem_7680,
    fun b => CoreArithmeticNs58.convex_measure_eq_lem_1070 b⟩

end PlacedTensorLiouville.MatrixLinearNs370
