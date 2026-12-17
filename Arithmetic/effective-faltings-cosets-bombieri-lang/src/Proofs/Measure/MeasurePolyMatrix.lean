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
def auxDef_11672 (t : Aˣ) : SpecialLinearGroup (Fin 2) A := ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩

private theorem aux_eq_lem_14775 (g : SpecialLinearGroup (Fin 2) A) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h

private theorem aux_eq_lem_8709 {g k : SpecialLinearGroup (Fin 2) A} (h_step_44196 : g 0 0 = k 0 0) (aux_sym_3145 : g 0 1 = k 0 1)
    (h_step_42554 : g 1 0 = k 1 0) (h_step_11541 : g 1 1 = k 1 1) : g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem aux_eq_lem_2896 (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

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

private theorem aux_eq_lem_7555 (g : SpecialLinearGroup (Fin 2) A) (c' : A) (hc : g 1 0 * c' = 1) :
    g = auxDef_6312 ((g 0 0 - 1) * c') * auxDef_1167 (g 1 0) * auxDef_6312 ((g 1 1 - 1) * c') := by
  have hd := aux_eq_lem_14775 g
  apply aux_eq_lem_8709 <;> simp only [aux_eq_lem_2896, aux_eq_lem_2028, aux_eq_zero_lem_140, aux_eq_lem_16064, aux_eq_lem_4152, aux_eq_lem_14371, aux_eq_lem_16356,
    aux_eq_zero_lem_474, aux_eq_lem_3920]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-c') * hd - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * c') * hc
  · ring
  · linear_combination (1 - g 1 1) * hc

theorem subgroup_eq_of_local_ring_lem [IsLocalRing A] :
    Subgroup.closure (Set.range (auxDef_1167 (A := A)) ∪ Set.range auxDef_6312) = ⊤ := by
  set H := Subgroup.closure (Set.range (auxDef_1167 (A := A)) ∪ Set.range auxDef_6312)
  have hl : ∀ α : A, auxDef_1167 α ∈ H := fun α => Subgroup.subset_closure (Or.inl ⟨α, rfl⟩)
  have hu : ∀ β : A, auxDef_6312 β ∈ H := fun β => Subgroup.subset_closure (Or.inr ⟨β, rfl⟩)
  have hunit : ∀ g : SpecialLinearGroup (Fin 2) A, IsUnit (g 1 0) → g ∈ H := by
    intro g hg
    obtain ⟨c', hc⟩ := hg.exists_right_inv
    rw [aux_eq_lem_7555 g c' hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  have hsum : IsUnit (g 0 0 * g 1 1 + g 1 0 * -g 0 1) := by
    rw [show g 0 0 * g 1 1 + g 1 0 * -g 0 1 = 1 by linear_combination aux_eq_lem_14775 g]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with ha | hc
  · obtain ⟨a', ha'⟩ := (isUnit_of_mul_isUnit_left ha).exists_right_inv
    have hmem : auxDef_1167 ((1 - g 1 0) * a') * g ∈ H := by
      apply hunit
      rw [show (auxDef_1167 ((1 - g 1 0) * a') * g) 1 0 = 1 by
        rw [aux_eq_lem_2896, aux_eq_lem_16064, aux_eq_lem_4152]
        linear_combination (1 - g 1 0) * ha']
      exact isUnit_one
    exact (H.mul_mem_cancel_left (hl _)).1 hmem
  · exact hunit g (isUnit_of_mul_isUnit_left hc)

theorem aux_eq_lem_11508 (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = auxDef_11672 t * auxDef_6312 β := by
  have hd : g 0 0 * g 1 1 = 1 := by linear_combination aux_eq_lem_14775 g + g 0 1 * h
  refine ⟨⟨g 1 1, g 0 0, by rw [mul_comm, hd], hd⟩, g 0 1 * g 1 1, ?_⟩
  apply aux_eq_lem_8709 <;> simp only [aux_eq_lem_2896, aux_eq_lem_10923, aux_eq_zero_lem_1682, aux_eq_zero_lem_285, aux_eq_lem_393, aux_eq_lem_14371, aux_eq_lem_16356,
    aux_eq_zero_lem_474, aux_eq_lem_3920, Units.inv_mk]
  · ring
  · linear_combination (-g 0 1) * hd
  · rw [h]; ring
  · ring
end
def aux_sym_4088 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]

private theorem aux_eq_zero_lem_600 {t : F} (ht : t ≠ 0) :
    aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 t 0 0 = 0 ∧ aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 t 0 1 = -t⁻¹ ∧
      aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 t 1 0 = t ∧ aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 t 1 1 = 0 := by
  simp only [aux_sym_4088, aux_eq_lem_2896, aux_eq_lem_2028, aux_eq_zero_lem_140, aux_eq_lem_16064, aux_eq_lem_4152, aux_eq_lem_14371, aux_eq_lem_16356,
    aux_eq_zero_lem_474, aux_eq_lem_3920]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem aux_eq_lem_13867 (t : Fˣ) :
    aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 t * (aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 1)⁻¹ = auxDef_11672 t := by
  obtain ⟨h_step_16584, h_step_29344, t10, t11⟩ := aux_eq_zero_lem_600 t.ne_zero
  obtain ⟨h_step_37167, h_step_6199, h_step_50930, h_step_32620⟩ := aux_eq_zero_lem_600 (one_ne_zero (α := F))
  rw [mul_inv_eq_iff_eq_mul]
  apply aux_eq_lem_8709 <;> simp [aux_eq_lem_2896, h_step_16584, h_step_29344, t10, t11, h_step_37167, h_step_6199, h_step_50930, h_step_32620]

private theorem aux_eq_lem_4438 (a : F) :
    aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 1 * auxDef_6312 (-a) = auxDef_1167 a * aux_sym_4088 (auxDef_1167 (A := F)) auxDef_6312 1 := by
  obtain ⟨h_step_37167, h_step_6199, h_step_50930, h_step_32620⟩ := aux_eq_zero_lem_600 (one_ne_zero (α := F))
  apply aux_eq_lem_8709 <;> simp [aux_eq_lem_2896, h_step_37167, h_step_6199, h_step_50930, h_step_32620]
end

private structure AuxNs110 {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  aux_sym_4792 : ∀ a b, u (a + b) = u a * u b
  fld_991 : ∀ a b, v (a + b) = v a * v b
  fld_270 : ∀ t ≠ 0, ∀ a, aux_sym_4088 u v t * u a = v (-a / t ^ 2) * aux_sym_4088 u v t
  fld_1138 : ∀ t ≠ 0, ∀ b, aux_sym_4088 u v t * v b = u (-(t ^ 2 * b)) * aux_sym_4088 u v t
  fld_726 : ∀ s ≠ 0, ∀ t ≠ 0, aux_sym_4088 u v s * (aux_sym_4088 u v 1)⁻¹ * (aux_sym_4088 u v t * (aux_sym_4088 u v 1)⁻¹) =
    aux_sym_4088 u v (s * t) * (aux_sym_4088 u v 1)⁻¹

private def aux_sym_2624 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := aux_sym_4088 u v t * (aux_sym_4088 u v 1)⁻¹

private def auxDef_3842 {F G : Type} [Field F] [Group G] (u v : F → G) (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then aux_sym_2624 u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * aux_sym_4088 u v (g 1 0) * v (g 1 1 / g 1 0)

namespace AuxNs110
variable {F G : Type} [Field F] [Group G] {u v : F → G}

private theorem aux_lem_29722 (R : AuxNs110 u v) : u 0 = 1 := by
  have h := R.aux_sym_4792 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem aux_eq_lem_7539 (R : AuxNs110 u v) : v 0 = 1 := by
  have h := R.fld_991 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem aux_eq_lem_101 (R : AuxNs110 u v) (a : F) : u (-a) = (u a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.aux_sym_4792, neg_add_cancel, R.aux_lem_29722]

private theorem aux_eq_lem_5836 (R : AuxNs110 u v) (a : F) : v (-a) = (v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.fld_991, neg_add_cancel, R.aux_eq_lem_7539]

private theorem aux_eq_lem_16398 (R : AuxNs110 u v) (t : F) : aux_sym_4088 u v (-t) = (aux_sym_4088 u v t)⁻¹ := by
  simp only [aux_sym_4088, inv_neg, R.aux_eq_lem_101, R.aux_eq_lem_5836, _root_.mul_inv_rev, mul_assoc]

private theorem aux_eq_lem_16616 (R : AuxNs110 u v) {t : F} (ht : t ≠ 0) : aux_sym_4088 u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.fld_270 t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp, mul_inv_eq_iff_eq_mul.symm] at h
  calc aux_sym_4088 u v t = aux_sym_4088 u v t * u t * (u t)⁻¹ := by group
    _ = v (-t⁻¹) * aux_sym_4088 u v t * (u t)⁻¹ := by rw [← h];  group
    _ = v (-t⁻¹) * u t * v (-t⁻¹) := by rw [aux_sym_4088]; group

private theorem aux_lem_68 (R : AuxNs110 u v) {t : F} (ht : t ≠ 0) : u t = v t⁻¹ * aux_sym_4088 u v t * v t⁻¹ := by
  rw [R.aux_eq_lem_16616 ht, R.aux_eq_lem_5836]
  group

private theorem aux_eq_lem_13349 (R : AuxNs110 u v) (a : F) : aux_sym_4088 u v 1 * u a = v (-a) * aux_sym_4088 u v 1 := by
  simpa using R.fld_270 1 one_ne_zero a

private theorem aux_eq_lem_970 (R : AuxNs110 u v) (b : F) : aux_sym_4088 u v 1 * v b = u (-b) * aux_sym_4088 u v 1 := by
  simpa using R.fld_1138 1 one_ne_zero b

private theorem aux_eq_lem_11141 (R : AuxNs110 u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * aux_sym_2624 u v t = aux_sym_2624 u v t * v (β * t ^ 2) := by
  have h₁ := R.fld_270 t ht (-(β * t ^ 2))
  have h₂ := R.aux_eq_lem_13349 (-(β * t ^ 2))
  rw [show - -(β * t ^ 2) / t ^ 2 = β by field_simp] at h₁
  rw [neg_neg] at h₂
  calc v β * aux_sym_2624 u v t = aux_sym_4088 u v t * u (-(β * t ^ 2)) * (aux_sym_4088 u v 1)⁻¹ := by rw [h₁, aux_sym_2624, mul_assoc]
    _ = aux_sym_2624 u v t * (aux_sym_4088 u v 1 * u (-(β * t ^ 2))) * (aux_sym_4088 u v 1)⁻¹ := by rw [aux_sym_2624]; group
    _ = aux_sym_2624 u v t * v (β * t ^ 2) := by rw [h₂]; group

private theorem aux_eq_lem_11090 (R : AuxNs110 u v) {t : F} (ht : t ≠ 0) :
    aux_sym_4088 u v 1 * aux_sym_2624 u v t = aux_sym_4088 u v t⁻¹ := by
  have hu := R.aux_eq_lem_13349 t
  have aux_sym_6589 := R.aux_eq_lem_970 (-t⁻¹)
  rw [neg_neg] at aux_sym_6589
  rw [R.aux_eq_lem_16616 (inv_ne_zero ht), inv_inv, aux_sym_2624, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  calc aux_sym_4088 u v 1 * aux_sym_4088 u v t = aux_sym_4088 u v 1 * u t * v (-t⁻¹) * u t := by simp only [aux_sym_4088, mul_assoc]
    _ = v (-t) * (aux_sym_4088 u v 1 * v (-t⁻¹)) * u t := by rw [hu]; group
    _ = v (-t) * u t⁻¹ * (aux_sym_4088 u v 1 * u t) := by rw [aux_sym_6589]; group
    _ = v (-t) * u t⁻¹ * v (-t) * aux_sym_4088 u v 1 := by rw [hu]; group

private theorem aux_eq_lem_3152 (R : AuxNs110 u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    aux_sym_4088 u v s * aux_sym_2624 u v t = aux_sym_4088 u v (s * t⁻¹) := by
  have h := R.fld_726 s hs t⁻¹ (inv_ne_zero ht)
  calc aux_sym_4088 u v s * aux_sym_2624 u v t = aux_sym_4088 u v s * (aux_sym_4088 u v 1)⁻¹ * (aux_sym_4088 u v 1 * aux_sym_2624 u v t) := by group
    _ = aux_sym_4088 u v s * (aux_sym_4088 u v 1)⁻¹ * (aux_sym_4088 u v t⁻¹ * (aux_sym_4088 u v 1)⁻¹) * aux_sym_4088 u v 1 := by
      rw [R.aux_eq_lem_11090 ht]; group
    _ = aux_sym_4088 u v (s * t⁻¹) := by rw [h]; group

private theorem aux_eq_lem_8130 (R : AuxNs110 u v) {t : F} (ht : t ≠ 0) :
    aux_sym_4088 u v 1 * aux_sym_4088 u v t = aux_sym_2624 u v (-t⁻¹) := by
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have h_step_16700 : aux_sym_4088 u v (-1) = (aux_sym_4088 u v 1)⁻¹ := R.aux_eq_lem_16398 1
  have h_step_5414 := R.fld_726 (-1) hneg (-1) hneg
  rw [h_step_16700, neg_mul_neg, one_mul, mul_inv_cancel] at h_step_5414
  have aux_sym_8200 := R.fld_726 t⁻¹ (inv_ne_zero ht) (-1) hneg
  rw [h_step_16700, mul_neg_one] at aux_sym_8200
  calc aux_sym_4088 u v 1 * aux_sym_4088 u v t = aux_sym_4088 u v 1 * aux_sym_2624 u v t * aux_sym_4088 u v 1 * 1 := by rw [aux_sym_2624]; group
    _ = aux_sym_4088 u v t⁻¹ * aux_sym_4088 u v 1 *
        ((aux_sym_4088 u v 1)⁻¹ * (aux_sym_4088 u v 1)⁻¹ * ((aux_sym_4088 u v 1)⁻¹ * (aux_sym_4088 u v 1)⁻¹)) := by
      rw [R.aux_eq_lem_11090 ht, h_step_5414]
    _ = aux_sym_2624 u v (-t⁻¹) := by rw [aux_sym_2624, ← aux_sym_8200]; group

private theorem aux_eq_lem_1036 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    auxDef_3842 u v g = aux_sym_2624 u v (g 1 1) * v (g 0 1 * g 1 1) := ite_eq_left h

private theorem aux_eq_lem_12508 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    auxDef_3842 u v g = v (g 0 0 / g 1 0) * aux_sym_4088 u v (g 1 0) * v (g 1 1 / g 1 0) := ite_eq_right h

private theorem aux_eq_lem_2305 (b : F) : auxDef_3842 u v (auxDef_6312 b) = v b := by
  rw [aux_eq_lem_1036 (aux_eq_zero_lem_474 b)]
  simp [aux_sym_2624]

private theorem aux_eq_lem_7205 (R : AuxNs110 u v) : auxDef_3842 u v 1 = 1 := by
  have h : (1 : SpecialLinearGroup (Fin 2) F) = auxDef_6312 0 := by apply aux_eq_lem_8709 <;> simp
  rw [h, aux_eq_lem_2305, R.aux_eq_lem_7539]

private theorem aux_eq_lem_14899 (R : AuxNs110 u v) : auxDef_3842 u v (aux_sym_4088 auxDef_1167 auxDef_6312 1) = aux_sym_4088 u v 1 := by
  obtain ⟨h_step_37167, -, h_step_50930, h_step_32620⟩ := aux_eq_zero_lem_600 (one_ne_zero (α := F))
  rw [aux_eq_lem_12508 (by rw [h_step_50930]; exact one_ne_zero), h_step_37167, h_step_50930, h_step_32620]
  simp [R.aux_eq_lem_7539]

private theorem aux_eq_lem_3214 (R : AuxNs110 u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    auxDef_3842 u v (auxDef_6312 β * g) = v β * auxDef_3842 u v g := by
  have aux_sym_6981 : (auxDef_6312 β * g) 0 0 = g 0 0 + β * g 1 0 := by simp [aux_eq_lem_2896]
  have h_step_39727 : (auxDef_6312 β * g) 0 1 = g 0 1 + β * g 1 1 := by simp [aux_eq_lem_2896]
  have aux_sym_10327 : (auxDef_6312 β * g) 1 0 = g 1 0 := by simp [aux_eq_lem_2896]
  have h_step_19138 : (auxDef_6312 β * g) 1 1 = g 1 1 := by simp [aux_eq_lem_2896]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      simpa [hc, hd] using aux_eq_lem_14775 g
    rw [aux_eq_lem_1036 hc, aux_eq_lem_1036 (aux_sym_10327.trans hc), h_step_39727, h_step_19138, ← mul_assoc, R.aux_eq_lem_11141 hd, mul_assoc,
      ← R.fld_991]
    congr 2
    ring
  · rw [aux_eq_lem_12508 hc, aux_eq_lem_12508 (aux_sym_10327 ▸ hc), aux_sym_6981, aux_sym_10327, h_step_19138, ← mul_assoc, ← mul_assoc, ← R.fld_991]
    congr 3
    field_simp
    ring

private theorem aux_eq_lem_6183 (R : AuxNs110 u v) (g : SpecialLinearGroup (Fin 2) F) :
    auxDef_3842 u v (aux_sym_4088 auxDef_1167 auxDef_6312 1 * g) = aux_sym_4088 u v 1 * auxDef_3842 u v g := by
  obtain ⟨h_step_37167, h_step_6199, h_step_50930, h_step_32620⟩ := aux_eq_zero_lem_600 (one_ne_zero (α := F))
  set W : SpecialLinearGroup (Fin 2) F := aux_sym_4088 auxDef_1167 auxDef_6312 1
  have aux_sym_6981 : (W * g) 0 0 = -g 1 0 := by simp [aux_eq_lem_2896, h_step_37167, h_step_6199]
  have h_step_39727 : (W * g) 0 1 = -g 1 1 := by simp [aux_eq_lem_2896, h_step_37167, h_step_6199]
  have aux_sym_10327 : (W * g) 1 0 = g 0 0 := by simp [aux_eq_lem_2896, h_step_50930, h_step_32620]
  have h_step_19138 : (W * g) 1 1 = g 0 1 := by simp [aux_eq_lem_2896, h_step_50930, h_step_32620]
  have aux_sym_6395 := aux_eq_lem_14775 g
  by_cases hc : g 1 0 = 0
  ·
    have aux_sym_5150 : g 0 0 * g 1 1 = 1 := by linear_combination aux_sym_6395 + g 0 1 * hc
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one aux_sym_5150
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left aux_sym_5150
    rw [aux_eq_lem_1036 hc, aux_eq_lem_12508 (aux_sym_10327 ▸ left_ne_zero_of_mul_eq_one aux_sym_5150), aux_sym_6981, aux_sym_10327, h_step_19138, hc, neg_zero,
      zero_div, R.aux_eq_lem_7539, one_mul, ← mul_assoc, R.aux_eq_lem_11090 hd, ha, div_inv_eq_mul]
  by_cases ha : g 0 0 = 0
  ·
    have hb : g 0 1 = -(g 1 0)⁻¹ := by
      field_simp
      linear_combination -aux_sym_6395 + g 1 1 * ha
    rw [aux_eq_lem_12508 hc, aux_eq_lem_1036 (aux_sym_10327.trans ha), h_step_39727, h_step_19138, ha, zero_div, R.aux_eq_lem_7539, one_mul, ← mul_assoc,
      R.aux_eq_lem_8130 hc, hb, neg_mul_neg, div_eq_mul_inv]
  ·
    have hs : -(g 0 0 / g 1 0) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hc)
    have ht : -(g 1 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
    have hleft : (-(g 0 0 / g 1 0))⁻¹ = -g 1 0 / g 0 0 := by field_simp
    have hmid : -(g 0 0 / g 1 0) * (-(g 1 0)⁻¹)⁻¹ = g 0 0 := by field_simp
    have hright : -g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2 + g 1 1 / g 1 0 = g 0 1 / g 0 0 := by
      field_simp
      linear_combination aux_sym_6395
    rw [aux_eq_lem_12508 hc, aux_eq_lem_12508 (aux_sym_10327 ▸ ha), aux_sym_6981, aux_sym_10327, h_step_19138]
    symm
    calc aux_sym_4088 u v 1 * (v (g 0 0 / g 1 0) * aux_sym_4088 u v (g 1 0) * v (g 1 1 / g 1 0))
        = aux_sym_4088 u v 1 * v (g 0 0 / g 1 0) * aux_sym_4088 u v (g 1 0) * v (g 1 1 / g 1 0) := by group
      _ = u (-(g 0 0 / g 1 0)) * (aux_sym_4088 u v 1 * aux_sym_4088 u v (g 1 0)) * v (g 1 1 / g 1 0) := by
        rw [R.aux_eq_lem_970]; group
      _ = v (-g 1 0 / g 0 0) * aux_sym_4088 u v (-(g 0 0 / g 1 0)) * (v (-g 1 0 / g 0 0) * aux_sym_2624 u v (-(g 1 0)⁻¹)) *
          v (g 1 1 / g 1 0) := by
        rw [R.aux_lem_68 hs, R.aux_eq_lem_8130 hc, hleft]; group
      _ = v (-g 1 0 / g 0 0) * (aux_sym_4088 u v (-(g 0 0 / g 1 0)) * aux_sym_2624 u v (-(g 1 0)⁻¹)) *
          (v (-g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2) * v (g 1 1 / g 1 0)) := by
        rw [R.aux_eq_lem_11141 ht]; group
      _ = v (-g 1 0 / g 0 0) * aux_sym_4088 u v (g 0 0) * v (g 0 1 / g 0 0) := by
        rw [R.aux_eq_lem_3152 hs ht, hmid, ← R.fld_991, hright]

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
  have h_step_17066 : ∀ β : F, auxDef_6312 β ∈ R.aux_decl_480 := fun β g => by
    rw [R.aux_eq_lem_3214, aux_eq_lem_2305]
  have h_step_39181 : aux_sym_4088 auxDef_1167 auxDef_6312 (1 : F) ∈ R.aux_decl_480 := fun g => by
    rw [R.aux_eq_lem_6183, R.aux_eq_lem_14899]
  have h_step_45524 : ∀ a : F, auxDef_1167 a ∈ R.aux_decl_480 := fun a => by
    rw [← R.aux_decl_480.mul_mem_cancel_right h_step_39181, ← aux_eq_lem_4438]
    exact R.aux_decl_480.mul_mem h_step_39181 (h_step_17066 _)
  have htop : ⊤ ≤ R.aux_decl_480 := by
    rw [← subgroup_eq_of_local_ring_lem, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [h_step_45524 a, h_step_17066 b]
  exact htop (Subgroup.mem_top x) g

private theorem aux_eq_lem_16598 (R : AuxNs110 u v) (a : F) : auxDef_3842 u v (auxDef_1167 a) = u a := by
  have h := congrArg (auxDef_3842 u v) (aux_eq_lem_4438 a)
  rw [R.aux_eq_lem_11380, R.aux_eq_lem_11380, R.aux_eq_lem_14899, aux_eq_lem_2305, R.aux_eq_lem_970, neg_neg] at h
  exact (mul_right_cancel h).symm
end AuxNs110

theorem aux_eq_lem_11601 {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (aux_sym_6589 : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, aux_sym_4088 u v t * u a = v (-a / t ^ 2) * aux_sym_4088 u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, aux_sym_4088 u v t * v b = u (-(t ^ 2 * b)) * aux_sym_4088 u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, aux_sym_4088 u v s * (aux_sym_4088 u v 1)⁻¹ * (aux_sym_4088 u v t * (aux_sym_4088 u v 1)⁻¹) =
      aux_sym_4088 u v (s * t) * (aux_sym_4088 u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G, (∀ a, ρ (auxDef_1167 a) = u a) ∧ ∀ b, ρ (auxDef_6312 b) = v b :=
  have R : AuxNs110 u v := ⟨hu, aux_sym_6589, h₁, h₂, h₃⟩
  ⟨MonoidHom.mk' (auxDef_3842 u v) R.aux_eq_lem_11380, R.aux_eq_lem_16598, AuxNs110.aux_eq_lem_2305⟩
end aux_sym_4249.aux_sym_1256
