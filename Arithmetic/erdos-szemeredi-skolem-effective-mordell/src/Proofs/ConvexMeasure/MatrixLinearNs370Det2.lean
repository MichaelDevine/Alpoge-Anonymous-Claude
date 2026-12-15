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
def detDef_24 (t : Aˣ) : SpecialLinearGroup (Fin 2) A := ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩

private theorem convex_measure_eq_lem_6828 (g : SpecialLinearGroup (Fin 2) A) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h

private theorem convex_measure_eq_lem_3926 {g k : SpecialLinearGroup (Fin 2) A} (h_step_hyp_49946 : g 0 0 = k 0 0) (matrix_linear_le_lem_662 : g 0 1 = k 0 1)
    (h_step_hyp_48100 : g 1 0 = k 1 0) (h_step_hyp_13094 : g 1 1 = k 1 1) : g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem convex_measure_eq_lem_1312 (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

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

private theorem convex_measure_eq_lem_3436 (g : SpecialLinearGroup (Fin 2) A) (c' : A) (hc : g 1 0 * c' = 1) :
    g = detDef_8 ((g 0 0 - 1) * c') * detDef_2 (g 1 0) * detDef_8 ((g 1 1 - 1) * c') := by
  have hd := convex_measure_eq_lem_6828 g
  apply convex_measure_eq_lem_3926 <;> simp only [convex_measure_eq_lem_1312, convex_measure_eq_zero_lem_140, convex_measure_eq_zero_lem_68, convex_measure_eq_lem_7452, convex_measure_eq_lem_1922, convex_measure_eq_lem_6628, convex_measure_eq_zero_lem_1120,
    convex_measure_eq_zero_lem_256, convex_measure_eq_lem_1830]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-c') * hd - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * c') * hc
  · ring
  · linear_combination (1 - g 1 1) * hc

theorem convex_measure_prop_lem_494 [IsLocalRing A] :
    Subgroup.closure (Set.range (detDef_2 (A := A)) ∪ Set.range detDef_8) = ⊤ := by
  set H := Subgroup.closure (Set.range (detDef_2 (A := A)) ∪ Set.range detDef_8)
  have hl : ∀ α : A, detDef_2 α ∈ H := fun α => Subgroup.subset_closure (Or.inl ⟨α, rfl⟩)
  have hu : ∀ β : A, detDef_8 β ∈ H := fun β => Subgroup.subset_closure (Or.inr ⟨β, rfl⟩)
  have hunit : ∀ g : SpecialLinearGroup (Fin 2) A, IsUnit (g 1 0) → g ∈ H := by
    intro g hg
    obtain ⟨c', hc⟩ := hg.exists_right_inv
    rw [convex_measure_eq_lem_3436 g c' hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  have hsum : IsUnit (g 0 0 * g 1 1 + g 1 0 * -g 0 1) := by
    rw [show g 0 0 * g 1 1 + g 1 0 * -g 0 1 = 1 by linear_combination convex_measure_eq_lem_6828 g]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with ha | hc
  · obtain ⟨a', ha'⟩ := (isUnit_of_mul_isUnit_left ha).exists_right_inv
    have hmem : detDef_2 ((1 - g 1 0) * a') * g ∈ H := by
      apply hunit
      rw [show (detDef_2 ((1 - g 1 0) * a') * g) 1 0 = 1 by
        rw [convex_measure_eq_lem_1312, convex_measure_eq_lem_7452, convex_measure_eq_lem_1922]
        linear_combination (1 - g 1 0) * ha']
      exact isUnit_one
    exact (H.mul_mem_cancel_left (hl _)).1 hmem
  · exact hunit g (isUnit_of_mul_isUnit_left hc)

theorem convex_measure_exists_lem_400 (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = detDef_24 t * detDef_8 β := by
  have hd : g 0 0 * g 1 1 = 1 := by linear_combination convex_measure_eq_lem_6828 g + g 0 1 * h
  refine ⟨⟨g 1 1, g 0 0, by rw [mul_comm, hd], hd⟩, g 0 1 * g 1 1, ?_⟩
  apply convex_measure_eq_lem_3926 <;> simp only [convex_measure_eq_lem_1312, convex_measure_eq_zero_lem_764, convex_measure_eq_zero_lem_874, convex_measure_eq_zero_lem_162, convex_measure_eq_lem_186, convex_measure_eq_lem_6628, convex_measure_eq_zero_lem_1120,
    convex_measure_eq_zero_lem_256, convex_measure_eq_lem_1830, Units.inv_mk]
  · ring
  · linear_combination (-g 0 1) * hd
  · rw [h]; ring
  · ring
end
def convexMeasureDef_324 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]

private theorem convex_measure_prop_lem_468 {t : F} (ht : t ≠ 0) :
    convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 t 0 0 = 0 ∧ convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 t 0 1 = -t⁻¹ ∧
      convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 t 1 0 = t ∧ convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 t 1 1 = 0 := by
  simp only [convexMeasureDef_324, convex_measure_eq_lem_1312, convex_measure_eq_zero_lem_140, convex_measure_eq_zero_lem_68, convex_measure_eq_lem_7452, convex_measure_eq_lem_1922, convex_measure_eq_lem_6628, convex_measure_eq_zero_lem_1120,
    convex_measure_eq_zero_lem_256, convex_measure_eq_lem_1830]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem convex_measure_prop_lem_1498 (t : Fˣ) :
    convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 t * (convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 1)⁻¹ = detDef_24 t := by
  obtain ⟨h_ne_zero_hyp_580, h_step_hyp_33304, t10, t11⟩ := convex_measure_prop_lem_468 t.ne_zero
  obtain ⟨h_step_hyp_42138, h_step_hyp_7078, h_step_hyp_57548, h_step_hyp_36948⟩ := convex_measure_prop_lem_468 (one_ne_zero (α := F))
  rw [mul_inv_eq_iff_eq_mul]
  apply convex_measure_eq_lem_3926 <;> simp [convex_measure_eq_lem_1312, h_ne_zero_hyp_580, h_step_hyp_33304, t10, t11, h_step_hyp_42138, h_step_hyp_7078, h_step_hyp_57548, h_step_hyp_36948]

private theorem convex_measure_prop_lem_450 (a : F) :
    convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 1 * detDef_8 (-a) = detDef_2 a * convexMeasureDef_324 (detDef_2 (A := F)) detDef_8 1 := by
  obtain ⟨h_step_hyp_42138, h_step_hyp_7078, h_step_hyp_57548, h_step_hyp_36948⟩ := convex_measure_prop_lem_468 (one_ne_zero (α := F))
  apply convex_measure_eq_lem_3926 <;> simp [convex_measure_eq_lem_1312, h_step_hyp_42138, h_step_hyp_7078, h_step_hyp_57548, h_step_hyp_36948]
end

private structure CoreArithmeticNs58 {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  witt_subspace_eq_lem_1476 : ∀ a b, u (a + b) = u a * u b
  prop_fld_730 : ∀ a b, v (a + b) = v a * v b
  prop_fld_216 : ∀ t ≠ 0, ∀ a, convexMeasureDef_324 u v t * u a = v (-a / t ^ 2) * convexMeasureDef_324 u v t
  prop_fld_872 : ∀ t ≠ 0, ∀ b, convexMeasureDef_324 u v t * v b = u (-(t ^ 2 * b)) * convexMeasureDef_324 u v t
  prop_fld_532 : ∀ s ≠ 0, ∀ t ≠ 0, convexMeasureDef_324 u v s * (convexMeasureDef_324 u v 1)⁻¹ * (convexMeasureDef_324 u v t * (convexMeasureDef_324 u v 1)⁻¹) =
    convexMeasureDef_324 u v (s * t) * (convexMeasureDef_324 u v 1)⁻¹

private def convexMeasureDef_208 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := convexMeasureDef_324 u v t * (convexMeasureDef_324 u v 1)⁻¹

private def convexMeasureDef_246 {F G : Type} [Field F] [Group G] (u v : F → G) (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then convexMeasureDef_208 u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * convexMeasureDef_324 u v (g 1 0) * v (g 1 1 / g 1 0)

namespace CoreArithmeticNs58
variable {F G : Type} [Field F] [Group G] {u v : F → G}

private theorem convex_measure_eq_lem_6856 (R : CoreArithmeticNs58 u v) : u 0 = 1 := by
  have h := R.witt_subspace_eq_lem_1476 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem convex_measure_eq_lem_3428 (R : CoreArithmeticNs58 u v) : v 0 = 1 := by
  have h := R.prop_fld_730 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem convex_measure_eq_lem_54 (R : CoreArithmeticNs58 u v) (a : F) : u (-a) = (u a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.witt_subspace_eq_lem_1476, neg_add_cancel, R.convex_measure_eq_lem_6856]

private theorem convex_measure_eq_lem_2694 (R : CoreArithmeticNs58 u v) (a : F) : v (-a) = (v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.prop_fld_730, neg_add_cancel, R.convex_measure_eq_lem_3428]

private theorem convex_measure_ne_zero_lem_212 (R : CoreArithmeticNs58 u v) (t : F) : convexMeasureDef_324 u v (-t) = (convexMeasureDef_324 u v t)⁻¹ := by
  simp only [convexMeasureDef_324, inv_neg, R.convex_measure_eq_lem_54, R.convex_measure_eq_lem_2694, _root_.mul_inv_rev, mul_assoc]

private theorem convex_measure_eq_lem_7688 (R : CoreArithmeticNs58 u v) {t : F} (ht : t ≠ 0) : convexMeasureDef_324 u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.prop_fld_216 t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp, mul_inv_eq_iff_eq_mul.symm] at h
  calc convexMeasureDef_324 u v t = convexMeasureDef_324 u v t * u t * (u t)⁻¹ := by group
    _ = v (-t⁻¹) * convexMeasureDef_324 u v t * (u t)⁻¹ := by rw [← h];  group
    _ = v (-t⁻¹) * u t * v (-t⁻¹) := by rw [convexMeasureDef_324]; group

private theorem convex_measure_eq_lem_28 (R : CoreArithmeticNs58 u v) {t : F} (ht : t ≠ 0) : u t = v t⁻¹ * convexMeasureDef_324 u v t * v t⁻¹ := by
  rw [R.convex_measure_eq_lem_7688 ht, R.convex_measure_eq_lem_2694]
  group

private theorem convex_measure_eq_lem_6130 (R : CoreArithmeticNs58 u v) (a : F) : convexMeasureDef_324 u v 1 * u a = v (-a) * convexMeasureDef_324 u v 1 := by
  simpa using R.prop_fld_216 1 one_ne_zero a

private theorem convex_measure_ne_zero_lem_8 (R : CoreArithmeticNs58 u v) (b : F) : convexMeasureDef_324 u v 1 * v b = u (-b) * convexMeasureDef_324 u v 1 := by
  simpa using R.prop_fld_872 1 one_ne_zero b

private theorem convex_measure_eq_lem_5046 (R : CoreArithmeticNs58 u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * convexMeasureDef_208 u v t = convexMeasureDef_208 u v t * v (β * t ^ 2) := by
  have h₁ := R.prop_fld_216 t ht (-(β * t ^ 2))
  have h₂ := R.convex_measure_eq_lem_6130 (-(β * t ^ 2))
  rw [show - -(β * t ^ 2) / t ^ 2 = β by field_simp] at h₁
  rw [neg_neg] at h₂
  calc v β * convexMeasureDef_208 u v t = convexMeasureDef_324 u v t * u (-(β * t ^ 2)) * (convexMeasureDef_324 u v 1)⁻¹ := by rw [h₁, convexMeasureDef_208, mul_assoc]
    _ = convexMeasureDef_208 u v t * (convexMeasureDef_324 u v 1 * u (-(β * t ^ 2))) * (convexMeasureDef_324 u v 1)⁻¹ := by rw [convexMeasureDef_208]; group
    _ = convexMeasureDef_208 u v t * v (β * t ^ 2) := by rw [h₂]; group

private theorem convex_measure_eq_lem_5020 (R : CoreArithmeticNs58 u v) {t : F} (ht : t ≠ 0) :
    convexMeasureDef_324 u v 1 * convexMeasureDef_208 u v t = convexMeasureDef_324 u v t⁻¹ := by
  have hu := R.convex_measure_eq_lem_6130 t
  have core_arithmetic_eq_lem_15176 := R.convex_measure_ne_zero_lem_8 (-t⁻¹)
  rw [neg_neg] at core_arithmetic_eq_lem_15176
  rw [R.convex_measure_eq_lem_7688 (inv_ne_zero ht), inv_inv, convexMeasureDef_208, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  calc convexMeasureDef_324 u v 1 * convexMeasureDef_324 u v t = convexMeasureDef_324 u v 1 * u t * v (-t⁻¹) * u t := by simp only [convexMeasureDef_324, mul_assoc]
    _ = v (-t) * (convexMeasureDef_324 u v 1 * v (-t⁻¹)) * u t := by rw [hu]; group
    _ = v (-t) * u t⁻¹ * (convexMeasureDef_324 u v 1 * u t) := by rw [core_arithmetic_eq_lem_15176]; group
    _ = v (-t) * u t⁻¹ * v (-t) * convexMeasureDef_324 u v 1 := by rw [hu]; group

private theorem convex_measure_eq_lem_1452 (R : CoreArithmeticNs58 u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    convexMeasureDef_324 u v s * convexMeasureDef_208 u v t = convexMeasureDef_324 u v (s * t⁻¹) := by
  have h := R.prop_fld_532 s hs t⁻¹ (inv_ne_zero ht)
  calc convexMeasureDef_324 u v s * convexMeasureDef_208 u v t = convexMeasureDef_324 u v s * (convexMeasureDef_324 u v 1)⁻¹ * (convexMeasureDef_324 u v 1 * convexMeasureDef_208 u v t) := by group
    _ = convexMeasureDef_324 u v s * (convexMeasureDef_324 u v 1)⁻¹ * (convexMeasureDef_324 u v t⁻¹ * (convexMeasureDef_324 u v 1)⁻¹) * convexMeasureDef_324 u v 1 := by
      rw [R.convex_measure_eq_lem_5020 ht]; group
    _ = convexMeasureDef_324 u v (s * t⁻¹) := by rw [h]; group

private theorem convex_measure_eq_lem_3664 (R : CoreArithmeticNs58 u v) {t : F} (ht : t ≠ 0) :
    convexMeasureDef_324 u v 1 * convexMeasureDef_324 u v t = convexMeasureDef_208 u v (-t⁻¹) := by
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h_step_hyp_18906 : convexMeasureDef_324 u v (-1) = (convexMeasureDef_324 u v 1)⁻¹ := R.convex_measure_ne_zero_lem_212 1
  have h_eq_hyp_914 := R.prop_fld_532 (-1) hneg (-1) hneg
  rw [h_step_hyp_18906, neg_mul_neg, one_mul, mul_inv_cancel] at h_eq_hyp_914
  have mvpoly_poly_tot_deg_le_lem_206 := R.prop_fld_532 t⁻¹ (inv_ne_zero ht) (-1) hneg
  rw [h_step_hyp_18906, mul_neg_one] at mvpoly_poly_tot_deg_le_lem_206
  calc convexMeasureDef_324 u v 1 * convexMeasureDef_324 u v t = convexMeasureDef_324 u v 1 * convexMeasureDef_208 u v t * convexMeasureDef_324 u v 1 * 1 := by rw [convexMeasureDef_208]; group
    _ = convexMeasureDef_324 u v t⁻¹ * convexMeasureDef_324 u v 1 *
        ((convexMeasureDef_324 u v 1)⁻¹ * (convexMeasureDef_324 u v 1)⁻¹ * ((convexMeasureDef_324 u v 1)⁻¹ * (convexMeasureDef_324 u v 1)⁻¹)) := by
      rw [R.convex_measure_eq_lem_5020 ht, h_eq_hyp_914]
    _ = convexMeasureDef_208 u v (-t⁻¹) := by rw [convexMeasureDef_208, ← mvpoly_poly_tot_deg_le_lem_206]; group

private theorem convex_measure_eq_lem_498 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    convexMeasureDef_246 u v g = convexMeasureDef_208 u v (g 1 1) * v (g 0 1 * g 1 1) := ite_eq_left h

private theorem convex_measure_eq_lem_5696 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    convexMeasureDef_246 u v g = v (g 0 0 / g 1 0) * convexMeasureDef_324 u v (g 1 0) * v (g 1 1 / g 1 0) := ite_eq_right h

private theorem convex_measure_eq_lem_1070 (b : F) : convexMeasureDef_246 u v (detDef_8 b) = v b := by
  rw [convex_measure_eq_lem_498 (convex_measure_eq_zero_lem_256 b)]
  simp [convexMeasureDef_208]

private theorem convex_measure_eq_lem_3292 (R : CoreArithmeticNs58 u v) : convexMeasureDef_246 u v 1 = 1 := by
  have h : (1 : SpecialLinearGroup (Fin 2) F) = detDef_8 0 := by apply convex_measure_eq_lem_3926 <;> simp
  rw [h, convex_measure_eq_lem_1070, R.convex_measure_eq_lem_3428]

private theorem convex_measure_eq_lem_6898 (R : CoreArithmeticNs58 u v) : convexMeasureDef_246 u v (convexMeasureDef_324 detDef_2 detDef_8 1) = convexMeasureDef_324 u v 1 := by
  obtain ⟨h_step_hyp_42138, -, h_step_hyp_57548, h_step_hyp_36948⟩ := convex_measure_prop_lem_468 (one_ne_zero (α := F))
  rw [convex_measure_eq_lem_5696 (by rw [h_step_hyp_57548]; exact one_ne_zero), h_step_hyp_42138, h_step_hyp_57548, h_step_hyp_36948]
  simp [R.convex_measure_eq_lem_3428]

private theorem convex_measure_eq_lem_1482 (R : CoreArithmeticNs58 u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    convexMeasureDef_246 u v (detDef_8 β * g) = v β * convexMeasureDef_246 u v g := by
  have matrix_linear_eq_lem_8896 : (detDef_8 β * g) 0 0 = g 0 0 + β * g 1 0 := by simp [convex_measure_eq_lem_1312]
  have h_eq_hyp_6922 : (detDef_8 β * g) 0 1 = g 0 1 + β * g 1 1 := by simp [convex_measure_eq_lem_1312]
  have artin_galois_ne_zero_lem_828 : (detDef_8 β * g) 1 0 = g 1 0 := by simp [convex_measure_eq_lem_1312]
  have h_eq_hyp_3380 : (detDef_8 β * g) 1 1 = g 1 1 := by simp [convex_measure_eq_lem_1312]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      simpa [hc, hd] using convex_measure_eq_lem_6828 g
    rw [convex_measure_eq_lem_498 hc, convex_measure_eq_lem_498 (artin_galois_ne_zero_lem_828.trans hc), h_eq_hyp_6922, h_eq_hyp_3380, ← mul_assoc, R.convex_measure_eq_lem_5046 hd, mul_assoc,
      ← R.prop_fld_730]
    congr 2
    ring
  · rw [convex_measure_eq_lem_5696 hc, convex_measure_eq_lem_5696 (artin_galois_ne_zero_lem_828 ▸ hc), matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828, h_eq_hyp_3380, ← mul_assoc, ← mul_assoc, ← R.prop_fld_730]
    congr 3
    field_simp
    ring

private theorem convex_measure_eq_lem_2840 (R : CoreArithmeticNs58 u v) (g : SpecialLinearGroup (Fin 2) F) :
    convexMeasureDef_246 u v (convexMeasureDef_324 detDef_2 detDef_8 1 * g) = convexMeasureDef_324 u v 1 * convexMeasureDef_246 u v g := by
  obtain ⟨h_step_hyp_42138, h_step_hyp_7078, h_step_hyp_57548, h_step_hyp_36948⟩ := convex_measure_prop_lem_468 (one_ne_zero (α := F))
  set W : SpecialLinearGroup (Fin 2) F := convexMeasureDef_324 detDef_2 detDef_8 1
  have matrix_linear_eq_lem_8896 : (W * g) 0 0 = -g 1 0 := by simp [convex_measure_eq_lem_1312, h_step_hyp_42138, h_step_hyp_7078]
  have h_eq_hyp_6922 : (W * g) 0 1 = -g 1 1 := by simp [convex_measure_eq_lem_1312, h_step_hyp_42138, h_step_hyp_7078]
  have artin_galois_ne_zero_lem_828 : (W * g) 1 0 = g 0 0 := by simp [convex_measure_eq_lem_1312, h_step_hyp_57548, h_step_hyp_36948]
  have h_eq_hyp_3380 : (W * g) 1 1 = g 0 1 := by simp [convex_measure_eq_lem_1312, h_step_hyp_57548, h_step_hyp_36948]
  have diff_det_eq_of_matrix_lem_6 := convex_measure_eq_lem_6828 g
  by_cases hc : g 1 0 = 0
  ·
    have matrix_det_le_of_cont_lem : g 0 0 * g 1 1 = 1 := by linear_combination diff_det_eq_of_matrix_lem_6 + g 0 1 * hc
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one matrix_det_le_of_cont_lem
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left matrix_det_le_of_cont_lem
    rw [convex_measure_eq_lem_498 hc, convex_measure_eq_lem_5696 (artin_galois_ne_zero_lem_828 ▸ left_ne_zero_of_mul_eq_one matrix_det_le_of_cont_lem), matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828, h_eq_hyp_3380, hc, neg_zero,
      zero_div, R.convex_measure_eq_lem_3428, one_mul, ← mul_assoc, R.convex_measure_eq_lem_5020 hd, ha, div_inv_eq_mul]
  by_cases ha : g 0 0 = 0
  ·
    have hb : g 0 1 = -(g 1 0)⁻¹ := by
      field_simp
      linear_combination -diff_det_eq_of_matrix_lem_6 + g 1 1 * ha
    rw [convex_measure_eq_lem_5696 hc, convex_measure_eq_lem_498 (artin_galois_ne_zero_lem_828.trans ha), h_eq_hyp_6922, h_eq_hyp_3380, ha, zero_div, R.convex_measure_eq_lem_3428, one_mul, ← mul_assoc,
      R.convex_measure_eq_lem_3664 hc, hb, neg_mul_neg, div_eq_mul_inv]
  ·
    have hs : -(g 0 0 / g 1 0) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hc)
    have ht : -(g 1 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
    have hleft : (-(g 0 0 / g 1 0))⁻¹ = -g 1 0 / g 0 0 := by field_simp
    have hmid : -(g 0 0 / g 1 0) * (-(g 1 0)⁻¹)⁻¹ = g 0 0 := by field_simp
    have hright : -g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2 + g 1 1 / g 1 0 = g 0 1 / g 0 0 := by
      field_simp
      linear_combination diff_det_eq_of_matrix_lem_6
    rw [convex_measure_eq_lem_5696 hc, convex_measure_eq_lem_5696 (artin_galois_ne_zero_lem_828 ▸ ha), matrix_linear_eq_lem_8896, artin_galois_ne_zero_lem_828, h_eq_hyp_3380]
    symm
    calc convexMeasureDef_324 u v 1 * (v (g 0 0 / g 1 0) * convexMeasureDef_324 u v (g 1 0) * v (g 1 1 / g 1 0))
        = convexMeasureDef_324 u v 1 * v (g 0 0 / g 1 0) * convexMeasureDef_324 u v (g 1 0) * v (g 1 1 / g 1 0) := by group
      _ = u (-(g 0 0 / g 1 0)) * (convexMeasureDef_324 u v 1 * convexMeasureDef_324 u v (g 1 0)) * v (g 1 1 / g 1 0) := by
        rw [R.convex_measure_ne_zero_lem_8]; group
      _ = v (-g 1 0 / g 0 0) * convexMeasureDef_324 u v (-(g 0 0 / g 1 0)) * (v (-g 1 0 / g 0 0) * convexMeasureDef_208 u v (-(g 1 0)⁻¹)) *
          v (g 1 1 / g 1 0) := by
        rw [R.convex_measure_eq_lem_28 hs, R.convex_measure_eq_lem_3664 hc, hleft]; group
      _ = v (-g 1 0 / g 0 0) * (convexMeasureDef_324 u v (-(g 0 0 / g 1 0)) * convexMeasureDef_208 u v (-(g 1 0)⁻¹)) *
          (v (-g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2) * v (g 1 1 / g 1 0)) := by
        rw [R.convex_measure_eq_lem_5046 ht]; group
      _ = v (-g 1 0 / g 0 0) * convexMeasureDef_324 u v (g 0 0) * v (g 0 1 / g 0 0) := by
        rw [R.convex_measure_eq_lem_1452 hs ht, hmid, ← R.prop_fld_730, hright]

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
  have h_step_hyp_19300 : ∀ β : F, detDef_8 β ∈ R.convexMeasureDef_76 := fun β g => by
    rw [R.convex_measure_eq_lem_1482, convex_measure_eq_lem_1070]
  have h_step_hyp_44344 : convexMeasureDef_324 detDef_2 detDef_8 (1 : F) ∈ R.convexMeasureDef_76 := fun g => by
    rw [R.convex_measure_eq_lem_2840, R.convex_measure_eq_lem_6898]
  have h_step_hyp_51396 : ∀ a : F, detDef_2 a ∈ R.convexMeasureDef_76 := fun a => by
    rw [← R.convexMeasureDef_76.mul_mem_cancel_right h_step_hyp_44344, ← convex_measure_prop_lem_450]
    exact R.convexMeasureDef_76.mul_mem h_step_hyp_44344 (h_step_hyp_19300 _)
  have htop : ⊤ ≤ R.convexMeasureDef_76 := by
    rw [← convex_measure_prop_lem_494, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [h_step_hyp_51396 a, h_step_hyp_19300 b]
  exact htop (Subgroup.mem_top x) g

private theorem convex_measure_eq_lem_7680 (R : CoreArithmeticNs58 u v) (a : F) : convexMeasureDef_246 u v (detDef_2 a) = u a := by
  have h := congrArg (convexMeasureDef_246 u v) (convex_measure_prop_lem_450 a)
  rw [R.convex_measure_eq_lem_5158, R.convex_measure_eq_lem_5158, R.convex_measure_eq_lem_6898, convex_measure_eq_lem_1070, R.convex_measure_ne_zero_lem_8, neg_neg] at h
  exact (mul_right_cancel h).symm
end CoreArithmeticNs58

theorem convex_measure_prop_lem_1228 {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (core_arithmetic_eq_lem_15176 : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, convexMeasureDef_324 u v t * u a = v (-a / t ^ 2) * convexMeasureDef_324 u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, convexMeasureDef_324 u v t * v b = u (-(t ^ 2 * b)) * convexMeasureDef_324 u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, convexMeasureDef_324 u v s * (convexMeasureDef_324 u v 1)⁻¹ * (convexMeasureDef_324 u v t * (convexMeasureDef_324 u v 1)⁻¹) =
      convexMeasureDef_324 u v (s * t) * (convexMeasureDef_324 u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G, (∀ a, ρ (detDef_2 a) = u a) ∧ ∀ b, ρ (detDef_8 b) = v b :=
  have R : CoreArithmeticNs58 u v := ⟨hu, core_arithmetic_eq_lem_15176, h₁, h₂, h₃⟩
  ⟨MonoidHom.mk' (convexMeasureDef_246 u v) R.convex_measure_eq_lem_5158, R.convex_measure_eq_lem_7680, CoreArithmeticNs58.convex_measure_eq_lem_1070⟩
end PlacedTensorLiouville.MatrixLinearNs370
