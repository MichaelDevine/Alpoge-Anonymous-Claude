module

public import Mathlib

@[expose] public section


open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open Matrix
section
variable {A : Type} [CommRing A]
def auxDef_1167 (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
def auxDef_6312 (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
def auxDef_11672 (t : Aˣ) : SpecialLinearGroup (Fin 2) A :=
  ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩
private theorem aux_eq_lem_14775 (g : SpecialLinearGroup (Fin 2) A) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2
private theorem aux_eq_lem_8709 {g k : SpecialLinearGroup (Fin 2) A} (h_step_44196 : g 0 0 = k 0 0)
    (aux_sym_3145 : g 0 1 = k 0 1) (h_step_42554 : g 1 0 = k 1 0) (h_step_11541 : g 1 1 = k 1 1) : g = k :=
  Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> assumption)
private theorem aux_eq_lem_2896 (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] private theorem aux_eq_lem_2028 (α : A) : auxDef_1167 α 0 0 = 1 := rfl
@[simp] private theorem aux_eq_zero_lem_140 (α : A) : auxDef_1167 α 0 1 = 0 := rfl
@[simp] private theorem aux_eq_lem_16064 (α : A) : auxDef_1167 α 1 0 = α := rfl
@[simp] private theorem aux_eq_lem_4152 (α : A) : auxDef_1167 α 1 1 = 1 := rfl
@[simp] private theorem aux_eq_lem_14371 (β : A) : auxDef_6312 β 0 0 = 1 := rfl
@[simp] private theorem aux_eq_lem_16356 (β : A) : auxDef_6312 β 0 1 = β := rfl
@[simp] private theorem aux_eq_zero_lem_474 (β : A) : auxDef_6312 β 1 0 = 0 := rfl
@[simp] private theorem aux_eq_lem_3920 (β : A) : auxDef_6312 β 1 1 = 1 := rfl
@[simp] private theorem aux_eq_lem_10923 (t : Aˣ) : auxDef_11672 t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem aux_eq_zero_lem_1682 (t : Aˣ) : auxDef_11672 t 0 1 = 0 := rfl
@[simp] private theorem aux_eq_zero_lem_285 (t : Aˣ) : auxDef_11672 t 1 0 = 0 := rfl
@[simp] private theorem aux_eq_lem_393 (t : Aˣ) : auxDef_11672 t 1 1 = t := rfl
private theorem aux_eq_lem_7555 (g : SpecialLinearGroup (Fin 2) A) (c' : A)
    (hc : g 1 0 * c' = 1) :
    g = auxDef_6312 ((g 0 0 - 1) * c') * auxDef_1167 (g 1 0) * auxDef_6312 ((g 1 1 - 1) * c') := by
  have hd := aux_eq_lem_14775 g
  apply aux_eq_lem_8709 <;> simp [aux_eq_lem_2896]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-g 0 1 + c' * (g 0 0 + g 1 1 - g 0 0 * g 1 1 - 1)) * hc - c' * hd
  · linear_combination (1 - g 1 1) * hc
theorem subgroup_eq_of_local_ring_lem [IsLocalRing A] :
    Subgroup.closure (Set.range (auxDef_1167 (A := A)) ∪ Set.range auxDef_6312) = ⊤ := by
  set S := Set.range (auxDef_1167 (A := A)) ∪ Set.range auxDef_6312
  have hL (a : A) : auxDef_1167 a ∈ Subgroup.closure S := Subgroup.subset_closure (.inl ⟨a, rfl⟩)
  have hU (b : A) : auxDef_6312 b ∈ Subgroup.closure S := Subgroup.subset_closure (.inr ⟨b, rfl⟩)
  have key (k : SpecialLinearGroup (Fin 2) A) (hk : IsUnit (k 1 0)) : k ∈ Subgroup.closure S := by
    obtain ⟨c, hc⟩ := hk
    rw [aux_eq_lem_7555 k ↑c⁻¹ (by rw [← hc, Units.mul_inv])]
    exact mul_mem (mul_mem (hU _) (hL _)) (hU _)
  refine eq_top_iff.2 fun g _ => ?_
  by_cases hc : IsUnit (g 1 0)
  · exact key g hc
  rw [show g = auxDef_1167 (-1) * (auxDef_1167 1 * g) by apply aux_eq_lem_8709 <;> simp [aux_eq_lem_2896]]
  refine mul_mem (hL _) (key _ ?_)
  have m (x : A) : x ∈ IsLocalRing.maximalIdeal A ↔ ¬IsUnit x := IsLocalRing.mem_maximalIdeal x
  simp only [aux_eq_lem_2896, aux_eq_lem_16064, aux_eq_lem_4152, one_mul]
  by_contra h
  have h0 : g 0 0 ∈ IsLocalRing.maximalIdeal A := by
    simpa using Ideal.sub_mem _ ((m _).2 h) ((m _).2 hc)
  refine (m 1).1 ?_ isUnit_one
  rw [← aux_eq_lem_14775 g]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h0) (Ideal.mul_mem_left _ _ ((m _).2 hc))
theorem aux_eq_lem_11508 (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = auxDef_11672 t * auxDef_6312 β := by
  have hd : g 1 1 * g 0 0 = 1 := by simpa [h, mul_comm] using aux_eq_lem_14775 g
  have hi : (↑(Units.mkOfMulEqOne _ _ hd)⁻¹ : A) = g 0 0 := rfl
  refine ⟨Units.mkOfMulEqOne _ _ hd, g 1 1 * g 0 1, aux_eq_lem_8709 ?_ ?_ ?_ ?_⟩ <;>
    simp [aux_eq_lem_2896, h, hi]
  all_goals first | rfl | linear_combination -g 0 1 * hd

end
def aux_sym_4088 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]
private theorem aux_eq_zero_lem_600 {t : F} (ht : t ≠ 0) :
    aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 t 0 0 = 0 ∧ aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 t 0 1 = -t⁻¹ ∧
      aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 t 1 0 = t ∧ aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 t 1 1 = 0 := by
  simp [aux_sym_4088, aux_eq_lem_2896, ht]
theorem aux_eq_lem_13867 (t : Fˣ) :
    aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 t * (aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 1)⁻¹ = auxDef_11672 t := by
  obtain ⟨a0, a1, a2, a3⟩ := aux_eq_zero_lem_600 t.ne_zero
  obtain ⟨aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_eq_zero_lem_600 (F := F) one_ne_zero
  rw [mul_inv_eq_iff_eq_mul]
  apply aux_eq_lem_8709 <;> simp [aux_eq_lem_2896, *]
private theorem aux_eq_lem_4438 (a : F) :
    aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 1 * auxDef_6312 (-a) = auxDef_1167 a * aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 1 := by
  obtain ⟨aux_sym_3389, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_eq_zero_lem_600 (F := F) one_ne_zero
  apply aux_eq_lem_8709 <;> simp [aux_eq_lem_2896, *]

end

private structure AuxNs110 {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  aux_sym_4792 : ∀ a b, u (a + b) = u a * u b
  fld_991 : ∀ a b, v (a + b) = v a * v b
  fld_270 : ∀ t ≠ 0, ∀ a, aux_sym_4088 u v t * u a = v (-a / t ^ 2) * aux_sym_4088 u v t
  fld_1138 : ∀ t ≠ 0, ∀ b, aux_sym_4088 u v t * v b = u (-(t ^ 2 * b)) * aux_sym_4088 u v t
  fld_726 : ∀ s ≠ 0, ∀ t ≠ 0, aux_sym_4088 u v s * (aux_sym_4088 u v 1)⁻¹ * (aux_sym_4088 u v t * (aux_sym_4088 u v 1)⁻¹) =
    aux_sym_4088 u v (s * t) * (aux_sym_4088 u v 1)⁻¹
private def aux_sym_2624 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G :=
  aux_sym_4088 u v t * (aux_sym_4088 u v 1)⁻¹
private def auxDef_3842 {F G : Type} [Field F] [Group G] (u v : F → G)
    (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then aux_sym_2624 u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * aux_sym_4088 u v (g 1 0) * v (g 1 1 / g 1 0)

namespace AuxNs110
variable {F G : Type} [Field F] [Group G] {u v : F → G}
private theorem aux_lem_29722 (R : AuxNs110 u v) : u 0 = 1 := by simpa using R.aux_sym_4792 0 0
private theorem aux_eq_lem_7539 (R : AuxNs110 u v) : v 0 = 1 := by simpa using R.fld_991 0 0
private theorem aux_eq_lem_101 (R : AuxNs110 u v) (a : F) : u (-a) = (u a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.aux_sym_4792, neg_add_cancel, R.aux_lem_29722])
private theorem aux_eq_lem_5836 (R : AuxNs110 u v) (a : F) : v (-a) = (v a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.fld_991, neg_add_cancel, R.aux_eq_lem_7539])
private theorem aux_eq_lem_16398 (R : AuxNs110 u v) (t : F) : aux_sym_4088 u v (-t) = (aux_sym_4088 u v t)⁻¹ := by
  simp only [aux_sym_4088, inv_neg, neg_neg, R.aux_eq_lem_101, R.aux_eq_lem_5836]
  group
private theorem aux_eq_lem_16616 (R : AuxNs110 u v) {t : F} (ht : t ≠ 0) :
    aux_sym_4088 u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.fld_270 t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp] at h
  rw [eq_mul_inv_of_mul_eq h, aux_sym_4088]
  group
private theorem aux_lem_68 (R : AuxNs110 u v) {t : F} (ht : t ≠ 0) :
    u t = v t⁻¹ * aux_sym_4088 u v t * v t⁻¹ := by
  rw [R.aux_eq_lem_16616 ht, R.aux_eq_lem_5836]
  group
private theorem aux_eq_lem_13349 (R : AuxNs110 u v) (a : F) :
    aux_sym_4088 u v 1 * u a = v (-a) * aux_sym_4088 u v 1 := by
  simpa using R.fld_270 1 one_ne_zero a
private theorem aux_eq_lem_970 (R : AuxNs110 u v) (b : F) :
    aux_sym_4088 u v 1 * v b = u (-b) * aux_sym_4088 u v 1 := by
  simpa using R.fld_1138 1 one_ne_zero b
private theorem aux_eq_lem_11141 (R : AuxNs110 u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * aux_sym_2624 u v t = aux_sym_2624 u v t * v (β * t ^ 2) := by
  have h1 := R.aux_eq_lem_13349 (-(β * t ^ 2))
  have h2 := R.fld_270 t ht (-(β * t ^ 2))
  rw [neg_neg] at h1 h2
  rw [show β * t ^ 2 / t ^ 2 = β by field_simp] at h2
  rw [aux_sym_2624, eq_mul_inv_of_mul_eq h1.symm, eq_mul_inv_of_mul_eq h2.symm]
  group
private theorem aux_eq_lem_11090 (R : AuxNs110 u v) {t : F} (ht : t ≠ 0) :
    aux_sym_4088 u v 1 * aux_sym_2624 u v t = aux_sym_4088 u v t⁻¹ := by
  have aux_sym_1945 (a : F) : aux_sym_4088 u v 1 * u a * (aux_sym_4088 u v 1)⁻¹ = v (-a) := by
    rw [R.aux_eq_lem_13349, mul_inv_cancel_right]
  have aux_sym_3836 (b : F) : aux_sym_4088 u v 1 * v (-b) * (aux_sym_4088 u v 1)⁻¹ = u b := by
    rw [R.aux_eq_lem_970, neg_neg, mul_inv_cancel_right]
  have hn : aux_sym_4088 u v t = u t * v (-t⁻¹) * u t := rfl
  rw [R.aux_eq_lem_16616 (inv_ne_zero ht), inv_inv, ← aux_sym_3836 t⁻¹, ← aux_sym_1945 t, aux_sym_2624, hn]
  group
private theorem aux_eq_lem_3152 (R : AuxNs110 u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    aux_sym_4088 u v s * aux_sym_2624 u v t = aux_sym_4088 u v (s * t⁻¹) := by
  have e := R.fld_726 s hs t⁻¹ (inv_ne_zero ht)
  rw [← mul_assoc] at e
  calc aux_sym_4088 u v s * aux_sym_2624 u v t
      = aux_sym_4088 u v s * (aux_sym_4088 u v 1)⁻¹ * (aux_sym_4088 u v 1 * aux_sym_2624 u v t) := by group
    _ = _ := by rw [R.aux_eq_lem_11090 ht]; exact mul_right_cancel e
private theorem aux_eq_lem_8130 (R : AuxNs110 u v) {t : F} (ht : t ≠ 0) :
    aux_sym_4088 u v 1 * aux_sym_4088 u v t = aux_sym_2624 u v (-t⁻¹) := by
  have h4 := R.fld_726 (-1) (by simp) (-1) (by simp)
  simp only [mul_neg, mul_one, neg_neg, R.aux_eq_lem_16398, mul_inv_cancel] at h4
  have e := R.aux_eq_lem_3152 (inv_ne_zero ht) (neg_ne_zero.2 (one_ne_zero (α := F)))
  simp only [aux_sym_2624, R.aux_eq_lem_16398, inv_neg, inv_one, mul_neg, mul_one] at e
  have o := R.aux_eq_lem_11090 ht
  simp only [aux_sym_2624] at o
  rw [aux_sym_2624, R.aux_eq_lem_16398, ← e, ← o, ← mul_one (aux_sym_4088 u v 1 * aux_sym_4088 u v t), ← h4]
  group

private theorem aux_eq_lem_1036 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    auxDef_3842 u v g = aux_sym_2624 u v (g 1 1) * v (g 0 1 * g 1 1) := by
  simp [auxDef_3842, h]
private theorem aux_eq_lem_12508 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    auxDef_3842 u v g = v (g 0 0 / g 1 0) * aux_sym_4088 u v (g 1 0) * v (g 1 1 / g 1 0) := by
  simp [auxDef_3842, h]
private theorem aux_eq_lem_2305 (b : F) : auxDef_3842 u v (auxDef_6312 b) = v b := by
  rw [aux_eq_lem_1036 rfl]; simp [aux_sym_2624]
private theorem aux_eq_lem_7205 (R : AuxNs110 u v) : auxDef_3842 u v 1 = 1 := by
  rw [aux_eq_lem_1036 (by simp)]; simp [aux_sym_2624, R.aux_eq_lem_7539]
private theorem aux_eq_lem_14899 (R : AuxNs110 u v) :
    auxDef_3842 u v (aux_sym_4088 auxDef_1167 auxDef_6312 1) = aux_sym_4088 u v 1 := by
  obtain ⟨h0, -, h1, h2⟩ := aux_eq_zero_lem_600 (F := F) one_ne_zero
  rw [aux_eq_lem_12508 (by rw [h1]; exact one_ne_zero), h0, h1, h2]
  simp [R.aux_eq_lem_7539]
private theorem aux_eq_lem_3214 (R : AuxNs110 u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    auxDef_3842 u v (auxDef_6312 β * g) = v β * auxDef_3842 u v g := by
  rcases eq_or_ne (g 1 0) 0 with h | h
  · have hd := aux_eq_lem_14775 g
    rw [h, mul_zero, sub_zero] at hd
    rw [aux_eq_lem_1036 (by simp [aux_eq_lem_2896, h]), aux_eq_lem_1036 h, ← mul_assoc,
      R.aux_eq_lem_11141 (right_ne_zero_of_mul_eq_one hd), mul_assoc, ← R.fld_991]
    congr 2 <;> simp [aux_eq_lem_2896]; ring
  · rw [aux_eq_lem_12508 (by simpa [aux_eq_lem_2896] using h), aux_eq_lem_12508 h, ← mul_assoc, ← mul_assoc,
      ← R.fld_991]
    congr 3
    all_goals simp [aux_eq_lem_2896]
    field_simp
    ring
private theorem aux_eq_lem_6183 (R : AuxNs110 u v) (g : SpecialLinearGroup (Fin 2) F) :
    auxDef_3842 u v (aux_sym_4088 auxDef_1167 auxDef_6312 1 * g) = aux_sym_4088 u v 1 * auxDef_3842 u v g := by
  obtain ⟨aux_sym_6643, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_eq_zero_lem_600 (F := F) one_ne_zero
  have e0 (j) : (aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 1 * g) 0 j = -g 1 j := by simp [aux_eq_lem_2896, aux_sym_6643, aux_sym_3055]
  have e1 (j) : (aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 1 * g) 1 j = g 0 j := by simp [aux_eq_lem_2896, aux_sym_2416, aux_sym_9490]
  have aux_sym_6395 := aux_eq_lem_14775 g
  rcases eq_or_ne (g 1 0) 0 with hc | hc
  · rw [hc, mul_zero, sub_zero] at aux_sym_6395
    have hd := right_ne_zero_of_mul_eq_one aux_sym_6395
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left aux_sym_6395
    rw [aux_eq_lem_12508 (by rw [e1, ha]; exact inv_ne_zero hd), aux_eq_lem_1036 hc, ← mul_assoc,
      R.aux_eq_lem_11090 hd, e0, e1, e1, ha, hc]
    simp [R.aux_eq_lem_7539]
  rcases eq_or_ne (g 0 0) 0 with ha | ha
  · have hb : g 0 1 = -(g 1 0)⁻¹ := by
      rw [ha, zero_mul, zero_sub] at aux_sym_6395
      field_simp
      linear_combination -aux_sym_6395
    rw [aux_eq_lem_1036 (by rw [e1, ha]), aux_eq_lem_12508 hc, ha, zero_div, R.aux_eq_lem_7539, one_mul,
      ← mul_assoc, R.aux_eq_lem_8130 hc, e0, e1, hb]
    simp [div_eq_mul_inv]
  have hx : -(g 0 0 / g 1 0) ≠ 0 := by simp [ha, hc]
  have hc' : -(g 1 0)⁻¹ ≠ 0 := by simp [hc]
  rw [aux_eq_lem_12508 (by rwa [e1]), aux_eq_lem_12508 hc, ← mul_assoc, ← mul_assoc, R.aux_eq_lem_970,
    R.aux_lem_68 hx, mul_assoc _ (aux_sym_4088 u v 1), R.aux_eq_lem_8130 hc, mul_assoc (_ * _) (v _),
    R.aux_eq_lem_11141 hc', ← mul_assoc, mul_assoc (v _) (aux_sym_4088 u v (-(g 0 0 / g 1 0))),
    R.aux_eq_lem_3152 hx hc', mul_assoc _ (v _), ← R.fld_991, e0, e1, e1]
  congr 3 <;> field_simp
  all_goals linear_combination -aux_sym_6395
private def aux_decl_480 (R : AuxNs110 u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, auxDef_3842 u v (x * g) = auxDef_3842 u v x * auxDef_3842 u v g}
  one_mem' g := by rw [one_mul, R.aux_eq_lem_7205, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.aux_eq_lem_7205] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]
private theorem aux_eq_lem_11380 (R : AuxNs110 u v) (x g : SpecialLinearGroup (Fin 2) F) :
    auxDef_3842 u v (x * g) = auxDef_3842 u v x * auxDef_3842 u v g := by
  have hU (b : F) : auxDef_6312 b ∈ R.aux_decl_480 := fun g => by
    rw [R.aux_eq_lem_3214, aux_eq_lem_2305]
  have hW : aux_sym_4088 auxDef_1167 auxDef_6312 1 ∈ R.aux_decl_480 := fun g => by
    rw [R.aux_eq_lem_6183, R.aux_eq_lem_14899]
  have : ⊤ ≤ R.aux_decl_480 := by
    rw [← subgroup_eq_of_local_ring_lem (A := F), Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · rw [eq_mul_inv_of_mul_eq (aux_eq_lem_4438 a).symm]
      exact mul_mem (mul_mem hW (hU _)) (inv_mem hW)
    · exact hU b
  exact this (Subgroup.mem_top x) g
private theorem aux_eq_lem_16598 (R : AuxNs110 u v) (a : F) : auxDef_3842 u v (auxDef_1167 a) = u a := by
  have h := R.aux_eq_lem_11380 (auxDef_1167 a) (aux_sym_4088 auxDef_1167 auxDef_6312 1)
  rw [← aux_eq_lem_4438, R.aux_eq_lem_11380, R.aux_eq_lem_14899, aux_eq_lem_2305, R.aux_eq_lem_970,
    neg_neg] at h
  exact (mul_right_cancel h).symm

end AuxNs110
theorem aux_eq_lem_11601 {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (aux_sym_6589 : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, aux_sym_4088 u v t * u a = v (-a / t ^ 2) * aux_sym_4088 u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, aux_sym_4088 u v t * v b = u (-(t ^ 2 * b)) * aux_sym_4088 u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, aux_sym_4088 u v s * (aux_sym_4088 u v 1)⁻¹ * (aux_sym_4088 u v t * (aux_sym_4088 u v 1)⁻¹) =
      aux_sym_4088 u v (s * t) * (aux_sym_4088 u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G,
      (∀ a, ρ (auxDef_1167 a) = u a) ∧ ∀ b, ρ (auxDef_6312 b) = v b := by
  have R : AuxNs110 u v := ⟨hu, aux_sym_6589, h₁, h₂, h₃⟩
  exact ⟨⟨⟨auxDef_3842 u v, R.aux_eq_lem_7205⟩, R.aux_eq_lem_11380⟩, R.aux_eq_lem_16598,
    fun b => AuxNs110.aux_eq_lem_2305 b⟩

end aux_sym_4249.aux_sym_1256
