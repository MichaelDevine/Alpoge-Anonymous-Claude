module
public import Proofs.CoreArithmetic.PlaquetteModelsCoreArithmetic2562Part2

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

lemma CoreArithmeticNs170.convexMeasureDef_16 (h : IsTensorLiouvilleEqPred58 s fun x => propIndicator (p x)) (e : ∀ x, P x → (p x ↔ q x)) : CoreArithmeticNs170 P s q := by
  exact ⟨_, h, fun x hx => core_arithmetic_eq_lem_7614 (e x hx)⟩

lemma CoreArithmeticNs170.mono (h : CoreArithmeticNs170 P s q) (hs : s ≤ s') (hP : ∀ x, P' x → P x) (e : ∀ x, P' x → (q x ↔ q' x)) : CoreArithmeticNs170 P' s' q' := by
  obtain ⟨Φ, hΦ, hq⟩ := h
  exact ⟨Φ, tensor_liouville_eq_lem_548 hΦ hs, fun x hx => (hq x (hP x hx)).trans (core_arithmetic_eq_lem_7614 (e x hx))⟩

lemma CoreArithmeticNs170.core_arithmetic_eq_lem_264 (h : CoreArithmeticNs170 P s p) (h' : CoreArithmeticNs170 (fun x => P x ∧ p x) s' q) : CoreArithmeticNs170 P (s + s') fun x => p x ∧ q x := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  obtain ⟨Ψ, hΨ, hq⟩ := h'
  refine ⟨fun x => Φ x * Ψ x, hΦ.mul hΨ, fun x hx => ?_⟩
  show Φ x * Ψ x = propIndicator (p x ∧ q x)
  rw [hp x hx, prod_eq_lem_524]
  by_cases h : p x
  · rw [hq x ⟨hx, h⟩]
  · simp [propIndicator, h]

lemma CoreArithmeticNs170.elim {B : Type} [Fintype B] {p : (ι ⊕ B → F) → Prop} (h : CoreArithmeticNs170 (fun z => P fun i => z (.inl i)) s p)
    (f : (ι → F) → B → F) (e : ∀ x b, P x → (p (Sum.elim x b) ↔ b = f x ∧ q x)) : CoreArithmeticNs170 P (card B + s) q := by
  obtain ⟨Φ, hΦ, hp⟩ := h
  refine ⟨_, tensor_liouville_prop_of_card_sum_lem hΦ, fun x hx => ?_⟩
  rw [Finset.sum_congr rfl fun b _ => hp (Sum.elim x b) hx]
  exact TensorLiouvilleNs80.sum_eq_lem_2570 (f x) fun b => e x b hx

lemma core_arithmetic_eq_lem_24338 (h : IsTensorLiouvilleEqPred58 s fun x => propIndicator (P x)) {o : (ι → F) → F} (ho : LinearRecurrenceNs152 o) :
    IsTensorLiouvilleEqPred58 (10 * s + 2) fun x => propIndicator (o x = propIndicator (P x)) := by
  have hb : LinearRecurrenceNs152 fun z : ι ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  obtain ⟨i, ψ, hψ⟩ := ho
  have h_step_hyp_49348 : LinearRecurrenceNs152 fun z : ι ⊕ Unit → F => o fun i => z (.inl i) := ⟨.inl i, ψ, fun z => hψ _⟩
  have H := tensor_liouville_prop_of_card_sum_lem (B := Unit) ((TensorLiouvilleNs122.val h_step_hyp_49348 hb hb fun a c _ =>
    if a = 1 then (propIndicator (c = 1) : ConvexMeasureNs1494) else if c = 1 then -1 else 1).mul
      (tensor_liouville_eq_lem_526 _ _ _ _ hb (tensor_liouville_eq_lem_614 h Sum.inl)))
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 H (by simp; omega)) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp, show (Finset.univ : Finset F) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  have matrix_linear_le_lem_662 : (0 : F) ≠ 1 := by decide
  rcases core_arithmetic_eq_zero_lem_560 (o x) with h0 | h0 <;> by_cases hP : P x <;> simp [h0, hP, propIndicator, matrix_linear_le_lem_662, matrix_linear_le_lem_662.symm]

lemma core_arithmetic_eq_lem_13576 {g : (ι → F) → κ → F} (h : CoreArithmeticNs2252 s g) (hs : s ≤ s') : CoreArithmeticNs2252 s' g := by
  exact tensor_liouville_eq_lem_548 h hs

lemma CoreArithmeticNs170.matrix_linear_eq_lem_60 [Fintype κ] {g : (ι → F) → κ → F} (hP : IsTensorLiouvilleEqPred58 s fun x => propIndicator (P x))
    (h : CoreArithmeticNs170 (fun z : ι ⊕ κ → F => P fun i => z (.inl i)) s' fun z => (fun k => z (.inr k)) = g fun i => z (.inl i)) :
    CoreArithmeticNs2252 (10 * (s + s' + card κ) + 3) fun x => if P x then g x else 0 := by
  obtain ⟨Ψ, hΨ, hq⟩ := h
  have hc : LinearRecurrenceNs152 fun z : (ι ⊕ κ) ⊕ Unit → F => z (.inr ()) := ⟨.inr (), id, fun _ => rfl⟩
  have h1 := core_arithmetic_eq_lem_24338 (tensor_liouville_eq_lem_614 hP fun i => (Sum.inl (Sum.inl i) : (ι ⊕ κ) ⊕ Unit)) hc
  have h0 : IsTensorLiouvilleEqPred58 (card κ) fun z : (ι ⊕ κ) ⊕ Unit → F => propIndicator ((fun k => z (.inl (.inr k))) = fun _ => 0) :=
    core_arithmetic_eq_lem_4814 (fun k => ⟨.inl (.inr k), id, fun _ => rfl⟩) fun _ => ⟨.inr (), fun _ => 0, fun _ => rfl⟩
  have H := tensor_liouville_prop_of_card_sum_lem (B := Unit) (h1.mul (core_arithmetic_eq_lem_6644 hc (tensor_liouville_eq_lem_614 hΨ Sum.inl) h0))
  unfold CoreArithmeticNs2252
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 H (by simp; omega)) fun z => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  simp only [Equiv.funUnique_symm_apply]
  rw [show (Finset.univ : Finset F) = {0, 1} by decide, Finset.sum_pair (by decide)]
  have matrix_linear_le_lem_662 : (0 : F) ≠ 1 := by decide
  by_cases hp : P fun i => z (Sum.inl i)
  · have := hq z hp
    simp_all [propIndicator]
  · simp [hp, propIndicator, matrix_linear_le_lem_662]
    rfl

variable {X WittSubspaceNs754 Kv : Type}

def CoreArithmeticNs1920 (T : X → WittSubspaceNs754 → F) (r : X → F) (φ : X → X) : Prop := ∀ x y, T x = T y ∧ r x ≠ r y ↔ y = φ x

namespace CoreArithmeticNs1920
variable {T : X → WittSubspaceNs754 → F} {r : X → F} {φ : X → X} (h : CoreArithmeticNs1920 T r φ)
include h
lemma core_arithmetic_eq_lem_6448 (x : X) : φ (φ x) = x := by
  exact ((h (φ x) x).1 ⟨((h x _).2 rfl).1.symm, fun e => ((h x _).2 rfl).2 e.symm⟩).symm
lemma matrix_linear_ne_zero_of_matrix_lem_2 (x : X) : φ x ≠ x := by
  intro e
  exact ((h x _).2 rfl).2 (by rw [e])
lemma statement_type_bridge {x y : X} (a : T x = T y) (b : r x = r y) : x = y := by
  have hx := (h x _).2 rfl
  rw [← h.core_arithmetic_eq_lem_6448 x]
  exact ((h (φ x) y).1 ⟨hx.1.symm.trans a, fun e => hx.2 (b.trans e.symm)⟩).symm
end CoreArithmeticNs1920

lemma core_arithmetic_eq_lem_11720 [Fintype X] [Fintype WittSubspaceNs754] [Fintype Kv] {w : ℕ} (hX : card X ≤ 2 ^ w) {T : (ι → F) → X → WittSubspaceNs754 → F}
    {r : (ι → F) → X → F} {v o : (ι → F) → X → Kv → F} (hT : ∀ z k, LinearRecurrenceNs152 (T · z k)) (hr : ∀ z, LinearRecurrenceNs152 (r · z))
    (core_arithmetic_eq_lem_15176 : ∀ z k, LinearRecurrenceNs152 (v · z k)) (ho : ∀ z k, LinearRecurrenceNs152 (o · z k)) (φ : (ι → F) → X → X) :
    CoreArithmeticNs170 (fun x => CoreArithmeticNs1920 (T x) (r x) (φ x)) (2000 * card X * (card WittSubspaceNs754 + card Kv + 2) * (w + 2) ^ 2)
      fun x => ∀ z, o x z = v x (φ x z) := by
  have hct : card (X × Bool) ≤ 2 ^ (w + 1) := by
    simp only [Fintype.card_prod, Fintype.card_bool, pow_succ]; omega
  let tag : (ι → F) → X × Bool → Option WittSubspaceNs754 → F := fun x j k =>
    k.elim (r x j.1 + bif j.2 then 1 else 0) (T x j.1)
  let val : (ι → F) → X × Bool → Kv → F := fun x j => bif j.2 then o x j.1 else v x j.1
  have h_step_hyp_2698 : ∀ j k, LinearRecurrenceNs152 (tag · j k) := by
    rintro ⟨z, c⟩ (_ | k)
    · obtain ⟨i, ψ, hψ⟩ := hr z
      exact ⟨i, fun a => ψ a + bif c then 1 else 0, fun x => by simp [tag, hψ]⟩
    · exact hT z k
  have zmodDef_48 : ∀ j k, LinearRecurrenceNs152 (val · j k) := by
    rintro ⟨z, (_ | _)⟩ k
    · exact core_arithmetic_eq_lem_15176 z k
    · exact ho z k
  have H := tensor_liouville_eq_lem_876 ι (X × Bool) (Option WittSubspaceNs754) Kv (w + 1) tag val hct h_step_hyp_2698 zmodDef_48
  refine ⟨_, tensor_liouville_eq_lem_548 H (le_of_eq (by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_bool]; ring)), fun x hM => core_arithmetic_eq_lem_7614 ?_⟩
  have key : ∀ z c z' c', tag x (z, c) = tag x (z', c') ↔
      T x z = T x z' ∧ r x z + (bif c then 1 else 0) = r x z' + (bif c' then 1 else 0) := by
    intro z c z' c'
    constructor
    · intro e
      exact ⟨funext fun k => congrFun e (some k), congrFun e none⟩
    · rintro ⟨e1, e2⟩
      funext k
      cases k
      exacts [e2, congrFun e1 _]
  have a1 : ∀ a b : F, a + 1 = b ↔ a ≠ b := by decide
  constructor
  · intro H z
    have hz := (hM z _).2 rfl
    simpa [val] using H (z, true) (φ x z, false) ((key ..).2 ⟨hz.1, by simpa using (a1 _ _).2 hz.2⟩)
  · rintro H ⟨z, c⟩ ⟨z', c'⟩ e
    obtain ⟨e1, e2⟩ := (key ..).1 e
    cases c <;> cases c' <;> simp only [Bool.cond_false, Bool.cond_true, add_zero] at e2
    · rw [hM.statement_type_bridge e1 e2]
    · have : z = φ x z' := (hM z' z).1 ⟨e1.symm, (a1 _ _).1 e2.symm⟩
      simp [val, H z', ← this]
    · have : z' = φ x z := (hM z z').1 ⟨e1, (a1 _ _).1 e2⟩
      simp [val, H z, ← this]
    · rw [hM.statement_type_bridge e1 (add_right_cancel e2)]

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs70
