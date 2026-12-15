module

public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
noncomputable section
attribute [local instance] Val.witt_subspace_exists_lem_2

variable {ι κ : Type} {s s' : ℕ} {P P' p q q' : (ι → F) → Prop}

def CoreArithmeticNs170 (P : (ι → F) → Prop) (s : ℕ) (q : (ι → F) → Prop) : Prop :=
  ∃ Φ : (ι → F) → ConvexMeasureNs1494, IsTensorLiouvilleEqPred58 s Φ ∧ ∀ x, P x → Φ x = propIndicator (q x)

lemma CoreArithmeticNs170.convexMeasureDef_16 (h : IsTensorLiouvilleEqPred58 s fun x => propIndicator (p x)) (e : ∀ x, P x → (p x ↔ q x)) : CoreArithmeticNs170 P s q :=
  ⟨_, h, fun x hx => core_arithmetic_eq_lem_7614 (e x hx)⟩

lemma CoreArithmeticNs170.mono (h : CoreArithmeticNs170 P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : CoreArithmeticNs170 P' s' q' :=
  let ⟨Φ, h1, h2⟩ := h
  ⟨Φ, tensor_liouville_eq_lem_548 h1 hs, fun x hx => (h2 x (hP x hx)).trans (core_arithmetic_eq_lem_7614 (e x hx))⟩

lemma CoreArithmeticNs170.core_arithmetic_eq_lem_264 (h : CoreArithmeticNs170 P s p) (h' : CoreArithmeticNs170 (fun x => P x ∧ p x) s' q) : CoreArithmeticNs170 P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, h1, h2⟩ := h
  obtain ⟨Ψ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := h'
  refine ⟨_, h1.mul linear_recurrence_eq_lem_486, fun x hx => ?_⟩
  rw [h2 x hx, prod_eq_lem_524]
  by_cases hp : p x
  · rw [linear_recurrence_eq_lem_500 x ⟨hx, hp⟩]
  · simp [hp]

lemma CoreArithmeticNs170.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : CoreArithmeticNs170 (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : CoreArithmeticNs170 P (card B + s) q := by
  obtain ⟨Φ, h1, h2⟩ := h
  refine ⟨_, tensor_liouville_prop_of_card_sum_lem h1, fun x hx => ?_⟩
  rw [← PlaquetteModels.TensorLiouvilleNs80.sum_eq_lem_2570 (f x) fun b => e x b hx]
  exact sum_congr rfl fun b _ => h2 _ hx

lemma core_arithmetic_eq_lem_24338 (h : IsTensorLiouvilleEqPred58 s fun x => propIndicator (P x)) {o : (ι → F) → F} (ho : LinearRecurrenceNs152 o) :
    IsTensorLiouvilleEqPred58 (10 * s + 2) fun x => propIndicator (o x = propIndicator (P x)) := by
  have v : LinearRecurrenceNs152 fun z : ι ⊕ Unit → F => z (.inr ()) := .polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem ((TensorLiouvilleNs122.val (ho.core_arithmetic_eq_lem_22754 Sum.inl) v v fun a b _ =>
    if a = 1 then propIndicator (b = 1) else if b = 1 then -1 else 1).mul (tensor_liouville_eq_lem_526 _ _ _ _ v (tensor_liouville_eq_lem_614 h Sum.inl))))
    (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (univ : Finset F) = {0, 1} from rfl, sum_pair zero_ne_one]
  rcases core_arithmetic_eq_zero_lem_560 (o x) with a | a <;> by_cases b : P x <;> simp [a, b]

lemma core_arithmetic_eq_lem_13576 {g : (ι → F) → κ → F} (h : CoreArithmeticNs2252 s g) (hs : s ≤ s') : CoreArithmeticNs2252 s' g := tensor_liouville_eq_lem_548 h hs

lemma CoreArithmeticNs170.matrix_linear_eq_lem_60 [Fintype κ] {g : (ι → F) → κ → F} (hP : IsTensorLiouvilleEqPred58 s fun x => propIndicator (P x))
    (h : CoreArithmeticNs170 (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    CoreArithmeticNs2252 (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Φ, h1, h2⟩ := h
  have v : LinearRecurrenceNs152 fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := .polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem ((core_arithmetic_eq_lem_24338 (tensor_liouville_eq_lem_614 hP fun i => Sum.inl (Sum.inl i)) v).mul
    (core_arithmetic_eq_lem_6644 v (tensor_liouville_eq_lem_614 h1 Sum.inl) (core_arithmetic_eq_lem_4814 (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (Sum.inr k))) (g := fun _ => 0)
    fun _ => .const 0)))) (by simp; omega)) fun x => ?_
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Sum.elim_inl, Sum.elim_inr, Equiv.funUnique_symm_apply, uniqueElim_const, sum_exists_lem_338]
  by_cases b : P fun i => x (.inl i)
  · simp [b, h2 x b]
  · simp [b]

variable {X WittSubspaceNs754 Kv : Type}

def CoreArithmeticNs1920 (T : X → WittSubspaceNs754 → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace CoreArithmeticNs1920
variable {T : X → WittSubspaceNs754 → F} {r : X → F} {φ : X → X} (h : CoreArithmeticNs1920 T r φ)
include h
lemma core_arithmetic_eq_lem_6448 (x : X) : φ (φ x) = x :=
  have k := (h x _).2 rfl
  ((h _ x).1 ⟨k.1.symm, k.2.symm⟩).symm
lemma matrix_linear_ne_zero_of_matrix_lem_2 (x : X) : φ x ≠ x := fun e => ((h x x).2 e.symm).2 rfl
lemma statement_type_bridge {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have k := (h y _).2 rfl
  rw [← h.core_arithmetic_eq_lem_6448 y, (h x _).1 ⟨a.trans k.1, b ▸ k.2⟩, h.core_arithmetic_eq_lem_6448]
end CoreArithmeticNs1920

lemma core_arithmetic_eq_lem_11720 [Fintype X] [Fintype WittSubspaceNs754] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → WittSubspaceNs754 → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, LinearRecurrenceNs152 (T · z k)) (hr : ∀ z, LinearRecurrenceNs152 (r · z))
    (core_arithmetic_eq_lem_15176 : ∀ z k, LinearRecurrenceNs152 (v · z k)) (ho : ∀ z k, LinearRecurrenceNs152 (o · z k)) (φ : (ι → F) → X → X) :
    CoreArithmeticNs170 (fun x => CoreArithmeticNs1920 (T x) (r x) (φ x)) (2000 * card X * (card WittSubspaceNs754 + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  refine CoreArithmeticNs170.convexMeasureDef_16 (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_876 ι (X × Bool) (Option WittSubspaceNs754) Kv (w + 1)
    (fun x z k => k.elim (r x z.1 + cond z.2 1 0) (T x z.1)) (fun x z => cond z.2 (o x z.1) (v x z.1))
    (by simp [pow_succ]; omega) ?_ ?_) (by simp; ring_nf; omega)) fun x h => ?_
  · rintro z (_ | k)
    exacts [(hr z.1).map (· + cond z.2 1 0), hT _ _]
  · rintro ⟨z, _ | _⟩ k
    exacts [core_arithmetic_eq_lem_15176 _ _, ho _ _]
  have flip : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  have flip' : ∀ a b : F, a = b + 1 ↔ a ≠ b := by decide
  have tag : ∀ (a b : F) (t u : WittSubspaceNs754 → F),
      ((fun k : Option WittSubspaceNs754 => k.elim a t) = fun k => k.elim b u) ↔ t = u ∧ a = b := fun a b t u => by
    simp only [funext_iff, Option.forall, Option.elim, and_comm]
  simp only [tag, Prod.forall, Bool.forall_bool, cond, add_zero, add_left_inj]
  simp only [flip, flip', h _ _]
  refine ⟨fun H z => ((H z).2 _).1 rfl, fun H z => ⟨fun y => ⟨fun e => ?_, fun e => ?_⟩, fun y => ⟨fun e => ?_,
    fun e => ?_⟩⟩⟩
  · rw [h.statement_type_bridge e.1 e.2]
  · rw [H, e, h.core_arithmetic_eq_lem_6448]
  · rw [H, e]
  · rw [h.statement_type_bridge e.1 e.2]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
