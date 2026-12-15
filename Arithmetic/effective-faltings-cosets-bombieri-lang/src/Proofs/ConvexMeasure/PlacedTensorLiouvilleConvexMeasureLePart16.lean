module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleFilteredRingGrading
import Proofs.ConvexMeasure.ConvexMeasureNs1504ConvexMeasureLe
import Proofs.ConvexMeasure.ConvexMeasureNs1504ConvexMeasureLePart2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
universe u

namespace FilteredRingGrading
variable {L : Type*} [CoreArithmeticExtendNs4 L]

theorem convex_measure_le_lem_576 (c : ℝ) : ConvexMeasureRingNs (L := L) fun a => if a ≤ c then ⊤ else ⊥ := ConvexMeasureNs1504.convex_measure_le_lem_576 c
def const (c : ℝ) : FilteredRingGrading L := convexMeasureDef_16 (fun a => if a ≤ c then ⊤ else ⊥) (convex_measure_le_lem_576 c)
theorem convex_measure_le_lem_3736 (S : L) : ConvexMeasureRingNs fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  ConvexMeasureNs1504.convex_measure_le_lem_3736 S
def propIndicator (S : L) : FilteredRingGrading L := convexMeasureDef_16 (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (convex_measure_le_lem_3736 S)
theorem convex_measure_lt_lem_166 (x : FilteredRingGrading L) (c : ℝ) : ConvexMeasureRingNs fun a => x.step (a - c) := ConvexMeasureNs1504.convex_measure_lt_lem_166 x c
def convex_measure_eq_lem_126 (x : FilteredRingGrading L) (c : ℝ) : FilteredRingGrading L := convexMeasureDef_16 (fun a => x.step (a - c)) (convex_measure_lt_lem_166 x c)
theorem convex_measure_eq_zero_lem_902 (t : ℝ≥0) (x : FilteredRingGrading L) :
    ConvexMeasureRingNs fun a => if t = 0 then (const 0 : FilteredRingGrading L).step a else x.step (a / t) := by
  by_cases ht : t = 0
  · simpa only [ht, ite_true] using (const 0 : FilteredRingGrading L).convex_measure_eq_lem_4362
  · simpa only [ht, ite_false] using ConvexMeasureNs1504.convex_measure_lt_lem_78 x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht))
def tensorLiouvilleDef_6 (t : ℝ≥0) (x : FilteredRingGrading L) : FilteredRingGrading L :=
  convexMeasureDef_16 (fun a => if t = 0 then (const 0 : FilteredRingGrading L).step a else x.step (a / t)) (convex_measure_eq_zero_lem_902 t x)
theorem convex_measure_le_lem_170 (A : ℝ≥0) (x : FilteredRingGrading L) :
    ConvexMeasureRingNs fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := ConvexMeasureNs1504.convex_measure_le_lem_170 A x
def convex_measure_le_lem_8 (A : ℝ≥0) (x : FilteredRingGrading L) : FilteredRingGrading L :=
  convexMeasureDef_16 (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (convex_measure_le_lem_170 A x)
theorem convex_measure_eq_lem_7262 (δ θ : ℝ) (hδ : 0 < δ) (x : FilteredRingGrading L) : ConvexMeasureRingNs fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  ConvexMeasureNs1504.convex_measure_eq_lem_7262 θ hδ x
def convex_measure_prop_lem (δ θ : ℝ) (hδ : 0 < δ) (x : FilteredRingGrading L) : FilteredRingGrading L :=
  convexMeasureDef_16 (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (convex_measure_eq_lem_7262 δ θ hδ x)
theorem convex_measure_eq_lem_1270 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : FilteredRingGrading L) : ConvexMeasureRingNs fun a => f (x.step a) :=
  ConvexMeasureNs1504.convex_measure_eq_of_mono_lem_36 f.mono (C := 1) (fun a b _ => by rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, one_mul]) ht
    (CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (by rw [core_arithmetic_eq_lem_15176, CoreArithmeticExtendNs4.val_bot])) x
def convex_measure_prop_lem_10 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤) (x : FilteredRingGrading L) :
    FilteredRingGrading L' := convexMeasureDef_16 (fun a => f (x.step a)) (convex_measure_eq_lem_1270 f core_arithmetic_eq_lem_15176 ht x)
theorem convex_measure_eq_of_mono_lem_36 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (C : ℝ)
    (core_arithmetic_eq_lem_15176 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : FilteredRingGrading L) :
    ConvexMeasureRingNs fun a => f (x.step a) := ConvexMeasureNs1504.convex_measure_eq_of_mono_lem_36 f.mono core_arithmetic_eq_lem_15176 ht hb x
def convexMeasureDef_142 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (C : ℝ)
    (core_arithmetic_eq_lem_15176 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥) (x : FilteredRingGrading L) :
    FilteredRingGrading L' := convexMeasureDef_16 (fun a => f (x.step a)) (convex_measure_eq_of_mono_lem_36 f C core_arithmetic_eq_lem_15176 ht hb x)
theorem convex_measure_mem_lem_416 (x y : FilteredRingGrading L) :
    ConvexMeasureRingNs fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := ConvexMeasureNs1504.convex_measure_mem_lem_416 x y
def core_arithmetic_prop_lem_8 (x y : FilteredRingGrading L) : FilteredRingGrading L := convexMeasureDef_16 (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (convex_measure_mem_lem_416 x y)
structure ConvexMeasureNs412 (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  abelian_heights_le_lem_190 : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem measurable_abs_le_lem_36 {φ : ℝ → ℝ} (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) : ConvexMeasureRingNs fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.abelian_heights_le_lem_190.elim fun _ hC => ConvexMeasureNs1504.measurable_abs_le_lem_36 h.mono hC x
def comp (φ : ℝ → ℝ) (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) : FilteredRingGrading L := convexMeasureDef_16 (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (measurable_abs_le_lem_36 h x)
theorem convex_measure_eq_lem_6104 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    ConvexMeasureRingNs fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := ConvexMeasureNs1504.convex_measure_eq_lem_6104 s S β h
def core_arithmetic_eq_lem_224 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : FilteredRingGrading L :=
  convexMeasureDef_16 (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (convex_measure_eq_lem_6104 s S β h)
theorem convex_measure_eq_lem_1234 (x y : FilteredRingGrading L) : ConvexMeasureRingNs fun a => x.step a ⊔ y.step a := ConvexMeasureNs1504.convex_measure_eq_lem_1234 x y
theorem convex_measure_eq_lem_2276 (x y : FilteredRingGrading L) : ConvexMeasureRingNs fun a => x.step a ⊓ y.step a := ConvexMeasureNs1504.convex_measure_eq_lem_2276 x y
instance : Lattice (FilteredRingGrading L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := FilteredRingGrading.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := convexMeasureDef_16 _ (convex_measure_eq_lem_1234 x y)
  inf x y := convexMeasureDef_16 _ (convex_measure_eq_lem_2276 x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def zmodMatrixDef (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem convex_measure_le_lem_204 (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (zmodMatrixDef b a S) - val (zmodMatrixDef b a T) ≤ 1 * (val S - val T) := by
  have IsSumZmodLePred8 := (ConvexMeasureNs2062.convex_measure_le_lem_3904 (T ⊓ a) (S ⊓ a) b).trans (ConvexMeasureNs2062.mono_le_lem_122 T S a)
  rw [ConvexMeasureNs2062.convex_measure_eq_lem_1834 h, ConvexMeasureNs2062.convex_measure_eq_lem_1834 (sup_le_sup_right (inf_le_inf_right a h) b)] at IsSumZmodLePred8
  change val (S ⊓ a ⊔ b) - val b - (val (T ⊓ a ⊔ b) - val b) ≤ _
  linarith
def tensor_liouville_le_lem_2 (b a : L) [h : Fact (b ≤ a)] (x : FilteredRingGrading L) : FilteredRingGrading (Set.Icc b a) :=
  convexMeasureDef_142 (zmodMatrixDef b a) 1 (convex_measure_le_lem_204 b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem convex_measure_le_lem_3048 (c a : ℝ) : (const c : FilteredRingGrading L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem convex_measure_le_lem_1502 (S : L) (a : ℝ) : (propIndicator S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem convex_measure_eq_zero_lem_412 (x : FilteredRingGrading L) (c a : ℝ) : (x.convex_measure_eq_lem_126 c).step a = x.step (a - c) := rfl
theorem convex_measure_eq_zero_lem_1130 (t : ℝ≥0) (x : FilteredRingGrading L) (a : ℝ) :
    (tensorLiouvilleDef_6 t x).step a = if t = 0 then (const 0 : FilteredRingGrading L).step a else x.step (a / t) := rfl
theorem convex_measure_le_lem_3558 {t : ℝ≥0} (ht : t ≠ 0) (x : FilteredRingGrading L) (a : ℝ) : (tensorLiouvilleDef_6 t x).step a = x.step (a / t) :=
  ite_eq_right ht
theorem convex_measure_le_lem_2954 (A : ℝ≥0) (x : FilteredRingGrading L) (a : ℝ) :
    (convex_measure_le_lem_8 A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem convex_measure_eq_lem_5548 (δ θ : ℝ) (hδ : 0 < δ) (x : FilteredRingGrading L) (a : ℝ) :
    (convex_measure_prop_lem δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem convex_measure_eq_lem_466 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176) (ht) (x : FilteredRingGrading L) (a : ℝ) :
    (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x).step a = f (x.step a) := rfl
theorem convex_measure_lt_lem_302 {c a : ℝ} (h : a ≤ c) : (const c : FilteredRingGrading L).step a = ⊤ := ite_eq_left h
theorem convex_measure_le_lem_886 {c a : ℝ} (h : c < a) : (const c : FilteredRingGrading L).step a = ⊥ := ite_eq_right h.not_ge
theorem convex_measure_le_lem_3596 (S : L) {a : ℝ} (h : a ≤ 0) : (propIndicator S).step a = ⊤ := ite_eq_left h
theorem convex_measure_lt_lem_182 (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (propIndicator S).step a = S := by
  rw [convex_measure_le_lem_1502, ite_eq_right h₀.not_ge, ite_eq_left h₁]
theorem convex_measure_eq_lem_5914 (S : L) {a : ℝ} (h : 1 < a) : (propIndicator S).step a = ⊥ := by
  rw [convex_measure_le_lem_1502, ite_eq_right (by linarith), ite_eq_right h.not_ge]
@[simp] theorem convex_measure_eq_lem_2798 (x : FilteredRingGrading L) : x.convex_measure_eq_lem_126 0 = x := by ext a; simp
theorem convex_measure_eq_lem_364 (x : FilteredRingGrading L) (c d : ℝ) : (x.convex_measure_eq_lem_126 c).convex_measure_eq_lem_126 d = x.convex_measure_eq_lem_126 (c + d) := by
  ext a; simp only [convex_measure_eq_zero_lem_412]; congr 1; ring
@[simp] theorem convex_measure_eq_lem_2960 {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (C core_arithmetic_eq_lem_15176 ht hb) (x : FilteredRingGrading L) (a : ℝ) :
    (convexMeasureDef_142 f C core_arithmetic_eq_lem_15176 ht hb x).step a = f (x.step a) := rfl
theorem core_arithmetic_eq_of_sum_lem_30 (x y : FilteredRingGrading L) (c : ℝ) :
    (core_arithmetic_prop_lem_8 x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem abs_le_lem_2240 (φ : ℝ → ℝ) (h : ConvexMeasureNs412 φ) (x : FilteredRingGrading L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem convex_measure_le_lem_3512 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (core_arithmetic_eq_lem_224 s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem convex_measure_eq_lem_372 (x y : FilteredRingGrading L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem convex_measure_eq_lem_2732 (x y : FilteredRingGrading L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem convex_measure_mem_lem_240 (b a : L) [Fact (b ≤ a)] (x : FilteredRingGrading L) (c : ℝ) : ((tensor_liouville_le_lem_2 b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem convex_measure_le_lem_124 {x y : FilteredRingGrading L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) : x = y :=
  FilteredRingGrading.ext (funext fun a => le_antisymm (ConvexMeasureNs1504.convex_measure_le_lem_1466 hD (fun b hb => (h b hb).le) a)
    (ConvexMeasureNs1504.convex_measure_le_lem_1466 hD (fun b hb => (h b hb).ge) a))
theorem core_arithmetic_le_lem_3214 {x y : FilteredRingGrading L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) : x ≤ y :=
  ConvexMeasureNs1504.convex_measure_le_lem_1466 hD h
theorem convex_measure_le_lem_3354 {x : FilteredRingGrading L} (hx : (Set.range x.step).Finite) : ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  ConvexMeasureNs1504.convex_measure_le_lem_3354 hx
section h_step_hyp_35464
variable {L' : Type*} [CoreArithmeticExtendNs4 L'] (f : L →o L') (core_arithmetic_eq_lem_15176 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include core_arithmetic_eq_lem_15176 in
theorem convex_measure_eq_lem_2476 : f ⊥ = ⊥ := CoreArithmeticExtendNs4.convex_measure_le_lem_4276 (by rw [core_arithmetic_eq_lem_15176, CoreArithmeticExtendNs4.val_bot])
theorem convex_measure_eq_lem_3900 (c : ℝ) : convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (const c) = const c := by
  ext a; simp only [convex_measure_eq_lem_466, convex_measure_le_lem_3048, apply_ite f, ht, convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176]
theorem convex_measure_eq_lem_568 (S : L) : convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (propIndicator S) = propIndicator (f S) := by
  ext a; simp only [convex_measure_eq_lem_466, convex_measure_le_lem_1502, apply_ite f, ht, convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176]
theorem convex_measure_eq_lem_1634 (t : ℝ≥0) (x : FilteredRingGrading L) : convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (tensorLiouvilleDef_6 t x) = tensorLiouvilleDef_6 t (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) := by
  ext a; simp only [convex_measure_eq_lem_466, convex_measure_eq_zero_lem_1130, convex_measure_le_lem_3048, apply_ite f, ht, convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176]
theorem convex_measure_eq_lem_3446 (A : ℝ≥0) (x : FilteredRingGrading L) : convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht (convex_measure_le_lem_8 A x) = convex_measure_le_lem_8 A (convex_measure_prop_lem_10 f core_arithmetic_eq_lem_15176 ht x) := by
  ext a; simp only [convex_measure_eq_lem_466, convex_measure_le_lem_2954, apply_ite f, ht, convex_measure_eq_lem_2476 f core_arithmetic_eq_lem_15176]
end h_step_hyp_35464
end FilteredRingGrading

end PlacedTensorLiouville
