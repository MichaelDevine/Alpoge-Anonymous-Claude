module

public import Proofs.Measure.MeasureIntegrableIntegralDefs13
import Proofs.Measure.MeasureEventuallyFilterLe49
import Proofs.Measure.MeasureFilterNnrealLe14

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace aux_sym_6440
variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_1422 (c : ℝ) : AuxNs639 (L := L) fun a => if a ≤ c then ⊤ else ⊥ :=
  AuxNs4732.aux_le_lem_1422 c
def const (c : ℝ) : aux_sym_6440 L := aux_decl_157 (fun a => if a ≤ c then ⊤ else ⊥) (aux_le_lem_1422 c)
theorem aux_le_lem_9072 (S : L) : AuxNs639 fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ :=
  AuxNs4732.aux_le_lem_9072 S
def aux_sym_294 (S : L) : aux_sym_6440 L := aux_decl_157 (fun a => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥) (aux_le_lem_9072 S)
theorem aux_lem_13640 (x : aux_sym_6440 L) (c : ℝ) : AuxNs639 fun a => x.step (a - c) :=
  AuxNs4732.aux_lem_13640 x c
def aux_sym_366 (x : aux_sym_6440 L) (c : ℝ) : aux_sym_6440 L := aux_decl_157 (fun a => x.step (a - c)) (aux_lem_13640 x c)
theorem eq_zero_of_nnreal_lem_45 (t : ℝ≥0) (x : aux_sym_6440 L) :
    AuxNs639 fun a => if t = 0 then (const 0 : aux_sym_6440 L).step a else x.step (a / t) := by
  by_cases h : t = 0
  · simpa only [if_pos h] using (const 0 : aux_sym_6440 L).aux_sym_6511
  · simpa only [if_neg h] using
      AuxNs4732.aux_lem_6839 x (NNReal.coe_pos.2 (pos_iff_ne_zero.2 h))
def aux_sym_226 (t : ℝ≥0) (x : aux_sym_6440 L) : aux_sym_6440 L :=
  aux_decl_157 (fun a => if t = 0 then (const 0 : aux_sym_6440 L).step a else x.step (a / t)) (eq_zero_of_nnreal_lem_45 t x)
theorem aux_le_lem_399 (A : ℝ≥0) (x : aux_sym_6440 L) :
    AuxNs639 fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ :=
  AuxNs4732.aux_le_lem_399 A x
def aux_decl_133 (A : ℝ≥0) (x : aux_sym_6440 L) : aux_sym_6440 L :=
  aux_decl_157 (fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥) (aux_le_lem_399 A x)
theorem aux_lem_31496 (δ θ : ℝ) (hδ : 0 < δ) (x : aux_sym_6440 L) :
    AuxNs639 fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) :=
  AuxNs4732.aux_lem_31496 θ hδ x
def aux_decl_82 (δ θ : ℝ) (hδ : 0 < δ) (x : aux_sym_6440 L) : aux_sym_6440 L :=
  aux_decl_157 (fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉)) (aux_lem_31496 δ θ hδ x)
private theorem aux_eq_lem_7103 {L' : Type*} [aux_sym_7861 L'] {f : L →o L'} (aux_sym_6589 : ∀ a, val (f a) = val a) :
    f ⊥ = ⊥ :=
  aux_sym_7861.aux_eq_lem_16269 ((aux_sym_6589 ⊥).trans_le aux_sym_7861.val_bot.le)
theorem aux_lem_5357 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a)
    (ht : f ⊤ = ⊤) (x : aux_sym_6440 L) : AuxNs639 fun a => f (x.step a) :=
  AuxNs4732.aux_lem_31309 f.monotone (C := 1) (fun a b _ => by simp [aux_sym_6589]) ht
    (aux_eq_lem_7103 aux_sym_6589) x
def aux_decl_211 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
    (x : aux_sym_6440 L) : aux_sym_6440 L' := aux_decl_157 (fun a => f (x.step a)) (aux_lem_5357 f aux_sym_6589 ht x)
theorem aux_lem_31309 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (C : ℝ)
    (aux_sym_6589 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : aux_sym_6440 L) :
    AuxNs639 fun a => f (x.step a) :=
  AuxNs4732.aux_lem_31309 f.monotone aux_sym_6589 ht hb x
def auxDef_2180 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (C : ℝ)
    (aux_sym_6589 : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤)
    (hb : f ⊥ = ⊥) (x : aux_sym_6440 L) :
    aux_sym_6440 L' := aux_decl_157 (fun a => f (x.step a)) (aux_lem_31309 f C aux_sym_6589 ht hb x)
theorem i_inf_i_sup_mem_lem (x y : aux_sym_6440 L) :
    AuxNs639 fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) :=
  AuxNs4732.i_inf_i_sup_mem_lem x y
def aux_sym_39 (x y : aux_sym_6440 L) : aux_sym_6440 L :=
  aux_decl_157 (fun c => ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a)) (i_inf_i_sup_mem_lem x y)
structure AuxNs1460 (φ : ℝ → ℝ) : Prop where
  mono : Monotone φ
  aux_sym_1741 : ∃ C, ∀ a, |φ a| ≤ C * (1 + |a|)
theorem aux_le_lem_8803 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) :
    AuxNs639 fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b :=
  h.aux_sym_1741.elim fun _ hC => AuxNs4732.aux_le_lem_8803 h.mono hC x
def comp (φ : ℝ → ℝ) (h : AuxNs1460 φ) (x : aux_sym_6440 L) : aux_sym_6440 L :=
  aux_decl_157 (fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b) (aux_le_lem_8803 h x)
theorem aux_lem_26730 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    AuxNs639 fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i :=
  AuxNs4732.aux_lem_26730 s S β h
def aux_decl_351 {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) : aux_sym_6440 L :=
  aux_decl_157 (fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i) (aux_lem_26730 s S β h)
theorem aux_lem_5159 (x y : aux_sym_6440 L) : AuxNs639 fun a => x.step a ⊔ y.step a :=
  AuxNs4732.aux_lem_5159 x y
theorem aux_lem_9909 (x y : aux_sym_6440 L) : AuxNs639 fun a => x.step a ⊓ y.step a :=
  AuxNs4732.aux_lem_9909 x y
instance : Lattice (aux_sym_6440 L) where
  le x y := ∀ a, x.step a ≤ y.step a
  le_refl _ _ := le_rfl
  le_trans _ _ _ h h' a := (h a).trans (h' a)
  le_antisymm _ _ h h' := aux_sym_6440.ext (funext fun a => (h a).antisymm (h' a))
  sup x y := aux_decl_157 _ (aux_lem_5159 x y)
  inf x y := aux_decl_157 _ (aux_lem_9909 x y)
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h h' a := sup_le (h a) (h' a)
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h h' a := le_inf (h a) (h' a)
def auxDef_3954 (b a : L) [h : Fact (b ≤ a)] : L →o Set.Icc b a where
  toFun S := ⟨S ⊓ a ⊔ b, le_sup_right, sup_le inf_le_right h.out⟩
  monotone' _ _ l := sup_le_sup_right (inf_le_inf_right a l) b
theorem aux_le_lem_437 (b a : L) [Fact (b ≤ a)] (S T : L) (h : T ≤ S) :
    val (auxDef_3954 b a S) - val (auxDef_3954 b a T) ≤ 1 * (val S - val T) := by
  have := (AuxStruct315.aux_le_lem_9554 (T ⊓ a) (S ⊓ a) b).trans (AuxStruct315.aux_le_lem_9678 T S a)
  rw [AuxStruct315.aux_eq_lem_3923 (sup_le_sup_right (inf_le_inf_right a h) b), AuxStruct315.aux_eq_lem_3923 h] at this
  simp only [aux_sym_7861.aux_eq_lem_1032]
  exact (sub_sub_sub_cancel_right _ _ _).trans_le (this.trans (one_mul _).symm.le)
def aux_sym_81 (b a : L) [h : Fact (b ≤ a)] (x : aux_sym_6440 L) : aux_sym_6440 (Set.Icc b a) :=
  auxDef_2180 (auxDef_3954 b a) 1 (aux_le_lem_437 b a) 
    (Subtype.ext (show ⊤ ⊓ a ⊔ b = a by rw [top_inf_eq, sup_eq_left.2 h.out]))
    (Subtype.ext (show ⊥ ⊓ a ⊔ b = b by rw [bot_inf_eq, bot_sup_eq])) x

theorem aux_sym_7735 (c a : ℝ) : (const c : aux_sym_6440 L).step a = if a ≤ c then ⊤ else ⊥ := rfl
theorem aux_sym_4019 (S : L) (a : ℝ) :
    (aux_sym_294 S).step a = if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := rfl
@[simp] theorem aux_sym_3903 (x : aux_sym_6440 L) (c a : ℝ) : (x.aux_sym_366 c).step a = x.step (a - c) := rfl
theorem aux_lem_33349 (t : ℝ≥0) (x : aux_sym_6440 L) (a : ℝ) :
    (aux_sym_226 t x).step a = if t = 0 then (const 0 : aux_sym_6440 L).step a else x.step (a / t) := rfl
theorem eq_of_nnreal_lem_444 {t : ℝ≥0} (ht : t ≠ 0) (x : aux_sym_6440 L) (a : ℝ) :
    (aux_sym_226 t x).step a = x.step (a / t) :=
  if_neg ht
theorem aux_sym_7525 (A : ℝ≥0) (x : aux_sym_6440 L) (a : ℝ) :
    (aux_decl_133 A x).step a = if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := rfl
@[simp] theorem aux_eq_lem_12189 (δ θ : ℝ) (hδ : 0 < δ) (x : aux_sym_6440 L) (a : ℝ) :
    (aux_decl_82 δ θ hδ x).step a = x.step (θ + δ * ⌈(a - θ) / δ⌉) := rfl
@[simp] theorem aux_sym_824 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589) (ht) (x : aux_sym_6440 L) (a : ℝ) :
    (aux_decl_211 f aux_sym_6589 ht x).step a = f (x.step a) := rfl
theorem aux_eq_lem_12571 {c a : ℝ} (h : a ≤ c) : (const c : aux_sym_6440 L).step a = ⊤ :=
  if_pos h
theorem aux_eq_lem_3421 {c a : ℝ} (h : c < a) : (const c : aux_sym_6440 L).step a = ⊥ :=
  if_neg h.not_ge
theorem aux_eq_lem_13615 (S : L) {a : ℝ} (h : a ≤ 0) : (aux_sym_294 S).step a = ⊤ :=
  if_pos h
theorem aux_eq_lem_7326 (S : L) {a : ℝ} (h₀ : 0 < a) (h₁ : a ≤ 1) : (aux_sym_294 S).step a = S :=
  (if_neg h₀.not_ge).trans (if_pos h₁)
theorem aux_eq_lem_12890 (S : L) {a : ℝ} (h : 1 < a) : (aux_sym_294 S).step a = ⊥ :=
  (if_neg (one_pos.trans h).not_ge).trans (if_neg h.not_ge)
@[simp] theorem aux_eq_lem_6083 (x : aux_sym_6440 L) : x.aux_sym_366 0 = x := by
  ext; simp
theorem aux_eq_lem_752 (x : aux_sym_6440 L) (c d : ℝ) :
    (x.aux_sym_366 c).aux_sym_366 d = x.aux_sym_366 (c + d) := by
  ext; simp [sub_sub, add_comm]
@[simp] theorem aux_eq_lem_6468 {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (C aux_sym_6589 ht hb) (x : aux_sym_6440 L) (a : ℝ) :
    (auxDef_2180 f C aux_sym_6589 ht hb x).step a = f (x.step a) := rfl
theorem aux_eq_lem_6176 (x y : aux_sym_6440 L) (c : ℝ) :
    (aux_sym_39 x y).step c = ⨅ c' ∈ Set.Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := rfl
theorem aux_sym_9987 (φ : ℝ → ℝ) (h : AuxNs1460 φ) (x : aux_sym_6440 L) (a : ℝ) :
    (comp φ h x).step a = ⨆ b ∈ {b | a ≤ φ b}, x.step b := rfl
theorem i_sup_le_of_finset_lem {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h) (a : ℝ) :
    (aux_decl_351 s S β h).step a = ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := rfl
@[simp] theorem aux_eq_lem_760 (x y : aux_sym_6440 L) (a : ℝ) : (x ⊔ y).step a = x.step a ⊔ y.step a := rfl
@[simp] theorem aux_eq_lem_5913 (x y : aux_sym_6440 L) (a : ℝ) : (x ⊓ y).step a = x.step a ⊓ y.step a := rfl
theorem aux_eq_lem_6985 (b a : L) [Fact (b ≤ a)] (x : aux_sym_6440 L) (c : ℝ) :
    ((aux_sym_81 b a x).step c).1 = x.step c ⊓ a ⊔ b := rfl
theorem aux_eq_lem_550 {x y : aux_sym_6440 L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a = y.step a) :
    x = y :=
  le_antisymm (AuxNs4732.aux_le_lem_3629 hD fun b hb => (h b hb).le)
    (AuxNs4732.aux_le_lem_3629 hD fun b hb => (h b hb).ge)
theorem aux_le_lem_4960 {x y : aux_sym_6440 L} {D : Set ℝ} (hD : Dense D) (h : ∀ a ∈ D, x.step a ≤ y.step a) :
    x ≤ y :=
  AuxNs4732.aux_le_lem_3629 hD h
theorem i_sup_le_lem_24 {x : aux_sym_6440 L} (hx : (Set.range x.step).Finite) :
    ∃ (n : ℕ) (β : Fin (n + 1) → ℝ),
    StrictMono β ∧ x.step (β 0) = ⊤ ∧ ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i) :=
  AuxNs4732.i_sup_le_lem_24 hx
section h_step_31265
variable {L' : Type*} [aux_sym_7861 L'] (f : L →o L') (aux_sym_6589 : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
include aux_sym_6589 in
theorem aux_eq_lem_5399 : f ⊥ = ⊥ :=
  aux_eq_lem_7103 aux_sym_6589
theorem aux_eq_lem_8661 (c : ℝ) : aux_decl_211 f aux_sym_6589 ht (const c) = const c := by
  ext; simp [aux_sym_7735, apply_ite f, ht, aux_eq_lem_7103 aux_sym_6589]
theorem aux_eq_lem_1166 (S : L) : aux_decl_211 f aux_sym_6589 ht (aux_sym_294 S) = aux_sym_294 (f S) := by
  ext; simp [aux_sym_4019, apply_ite f, ht, aux_eq_lem_7103 aux_sym_6589]
theorem eq_of_nnreal_lem_102 (t : ℝ≥0) (x : aux_sym_6440 L) :
    aux_decl_211 f aux_sym_6589 ht (aux_sym_226 t x) = aux_sym_226 t (aux_decl_211 f aux_sym_6589 ht x) := by
  ext; simp [aux_lem_33349, aux_sym_7735, apply_ite f, ht, aux_eq_lem_7103 aux_sym_6589]
theorem eq_of_nnreal_lem_240 (A : ℝ≥0) (x : aux_sym_6440 L) :
    aux_decl_211 f aux_sym_6589 ht (aux_decl_133 A x) = aux_decl_133 A (aux_decl_211 f aux_sym_6589 ht x) := by
  ext; simp [aux_sym_7525, apply_ite f, ht, aux_eq_lem_7103 aux_sym_6589]
end h_step_31265
end aux_sym_6440

end aux_sym_4249
