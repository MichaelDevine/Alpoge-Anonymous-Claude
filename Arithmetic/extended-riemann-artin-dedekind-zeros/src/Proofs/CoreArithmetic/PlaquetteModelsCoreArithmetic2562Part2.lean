module

public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleStruct14Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {ι κ : Type} {s s' : ℕ}


lemma core_arithmetic_prop_lem_2562 {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, LinearRecurrenceNs152 (g · k))
    (Φ : (K → F) → ConvexMeasureNs1494) (hΦ : ∀ x, TensorLiouvilleNs178 (Φ x) := by tac_step_10) :
    TensorLiouvilleNs122 (8 * 2 ^ card K) fun x => Φ (g x) := by
  exact (tensor_liouville_prop_lem_96 K Φ hΦ).comp hg
lemma core_arithmetic_eq_lem_4814 {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, LinearRecurrenceNs152 (f · k))
    (hg : ∀ k, LinearRecurrenceNs152 (g · k)) :
    TensorLiouvilleNs122 (card K) fun x => propIndicator (f x = g x) := by
  exact (card_eq_lem_458 fun k => tensor_liouville_eq_lem_718 (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp)
    fun x => core_arithmetic_eq_lem_7614 funext_iff.symm
lemma core_arithmetic_eq_lem_25116 {n} (c : Fin (n + 1) → F) : matrixDef_726 c = (c 0).val + 2 * matrixDef_726 fun i => c i.succ := by
  simp only [inj_sum_eq_lem_4, Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Fin.val_succ,
    pow_succ, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)
lemma core_arithmetic_eq_lem_9354 {n k} {a : Fin n → F} (h : matrixDef_726 a = k) : a = normDef_18 n k := by
  subst h; exact inj_eq_lem_192 (abs_le_lem_134 (sum_lt_lem_102 a)).symm

lemma sum_eq_lem_190 [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, LinearRecurrenceNs152 (a · j i)) (ho : ∀ i, LinearRecurrenceNs152 (o · i)) :
    TensorLiouvilleNs122 (300 * (card J + 1) * (w + 1)) fun x => propIndicator (matrixDef_726 (o x) = ∑ j, matrixDef_726 (a x j)) := by
  suffices H : ∀ (S : Finset J) {ι : Type} [Nonempty ι] {a : (ι → F) → J → Fin w → F}
      {o : (ι → F) → Fin w → F}, (∀ j i, LinearRecurrenceNs152 (a · j i)) → (∀ i, LinearRecurrenceNs152 (o · i)) →
      TensorLiouvilleNs122 (300 * (#S + 1) * (w + 1)) fun x => propIndicator (matrixDef_726 (o x) = ∑ j ∈ S, matrixDef_726 (a x j)) by
    simpa using H univ ha ho
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro ι _ a o ha ho
    refine (TensorLiouvilleStruct14 w (a := o) (b := o) (c := o) (ci := fun _ => 0) ho ho ho (LinearRecurrenceNs152.const _)).mono
      (by simp; omega) fun x => core_arithmetic_eq_lem_7614 ?_
    simp
  | @insert j S hj ih =>
    intro ι _ a o ha ho
    refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (B := Fin w) (tensor_liouville_eq_lem_780 (ih (a := fun y => a fun i => y (.inl i))
      (o := fun y i => y (.inr i)) (fun j i => (ha j i).core_arithmetic_eq_lem_22754 _) fun i => LinearRecurrenceNs152.polynomialRingsDef_42 _)
      (TensorLiouvilleStruct14 w (a := fun y => a (fun i => y (.inl i)) j) (b := fun y i => y (.inr i))
        (c := fun y => o fun i => y (.inl i)) (ci := fun _ => 0) (fun i => (ha j i).core_arithmetic_eq_lem_22754 _)
        (fun i => LinearRecurrenceNs152.polynomialRingsDef_42 _) (fun i => (ho i).core_arithmetic_eq_lem_22754 _) (LinearRecurrenceNs152.const _)))
      (fun x => normDef_18 w (∑ j ∈ S, matrixDef_726 (a x j))) fun x b => ?_) (by simp [hj]; nlinarith)
    simp only [Sum.elim_inl, Sum.elim_inr, ZMod.val_zero, add_zero, Finset.sum_insert hj]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨core_arithmetic_eq_lem_9354 h1, by rw [← h1]; exact h2⟩
    · rintro ⟨rfl, h2⟩
      have : ∑ j ∈ S, matrixDef_726 (a x j) < 2 ^ w := by have := sum_lt_lem_102 (o x); omega
      rw [abs_le_lem_134 this]; exact ⟨rfl, h2⟩

def IsWittSubspaceLtPred2 {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma core_arithmetic_eq_lem_22974 {n w} (h : n ≤ w) (a : Fin n → F) : matrixDef_726 (IsWittSubspaceLtPred2 w a) = matrixDef_726 a := by
  let g : ℕ → ℕ := fun j => if h : j < n then (a ⟨j, h⟩).val * 2 ^ j else 0
  have e1 : matrixDef_726 (IsWittSubspaceLtPred2 w a) = ∑ j ∈ range w, g j := by
    rw [inj_sum_eq_lem_4, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [IsWittSubspaceLtPred2, g]; split_ifs <;> simp
  have e2 : matrixDef_726 a = ∑ j ∈ range n, g j := by
    rw [inj_sum_eq_lem_4, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun i _ => by simp [g, i.2]
  rw [e1, e2]
  exact (Finset.sum_subset (range_mono h) fun j _ hj =>
    by simp only [g, dif_neg (by simpa using hj : ¬ j < n)]).symm
lemma core_arithmetic_eq_lem_2484 [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, LinearRecurrenceNs152 (a · i)) (i) :
    LinearRecurrenceNs152 fun x => IsWittSubspaceLtPred2 w (a x) i := by
  unfold IsWittSubspaceLtPred2; exact LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => h _) fun _ => LinearRecurrenceNs152.const 0

lemma core_arithmetic_eq_lem_13424 {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (core_arithmetic_eq_lem_15176 : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : TensorLiouvilleNs122 s fun x : ι ⊕ G × Fin w → F =>
      propIndicator (∀ g, matrixDef_726 (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : TensorLiouvilleNs122 s' fun x : ι ⊕ G × Fin w → F =>
      propIndicator (p (fun i => x (.inl i)) fun g => matrixDef_726 fun i => x (.inr (g, i)))) :
    TensorLiouvilleNs122 (card G * w + (s + s')) fun x => propIndicator (p x (v x)) := by
  have hv' : ∀ x g, matrixDef_726 (normDef_18 w (v x g)) = v x g := fun x g => abs_le_lem_134 (core_arithmetic_eq_lem_15176 x g)
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 h h') (fun x q => normDef_18 w (v x q.1) q.2) fun x b => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (core_arithmetic_eq_lem_9354 (hb q.1)) q.2,
    by rintro rfl g; exact hv' x g⟩).trans (and_congr_right ?_)
  rintro rfl; simp [hv']

lemma core_arithmetic_eq_lem_21078 [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, LinearRecurrenceNs152 (a · j k)) (ho : ∀ j k, LinearRecurrenceNs152 (o · j k))
    (hg : ∀ j k, LinearRecurrenceNs152 (g · j k)) :
    TensorLiouvilleNs122 (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => propIndicator (∀ j, o x j = g x (a x j)) := by
  refine (tensor_liouville_eq_lem_876 ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id)
    (fun x => Sum.elim (o x) (g x)) (by simpa using h)
    (by rintro (j | y) k; exacts [ha j k, LinearRecurrenceNs152.const _])
    (by rintro (j | y) k; exacts [ho j k, hg y k])).mono (by simp)
    fun x => core_arithmetic_eq_lem_7614 ⟨fun H j => H (.inl j) (.inr (a x j)) rfl, ?_⟩
  rintro H (j | y) (j' | y') e <;> simp only [Sum.elim_inl, Sum.elim_inr, id] at e ⊢
  · rw [H, H, e]
  · rw [H, e]
  · rw [H, e]
  · rw [e]

lemma core_arithmetic_le_lem_6278 {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F}
    (ha : ∀ j, LinearRecurrenceNs152 (act · j)) (matrix_eq_zero_lem_168 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    TensorLiouvilleNs122 (20 * (card J + 1) * (w + 1)) fun x => propIndicator (matrix_linear_le_lem_368 (act x · = 1) (card J) ≤ n) := by
  haveI : Nonempty (ι ⊕ Fin (card J + 1) × Fin (w + 1)) := ⟨.inr (0, 0)⟩
  have hct : ∀ x t, matrix_linear_le_lem_368 (act x · = 1) t < 2 ^ (w + 1) := fun x t =>
    (card_le_univ _).trans_lt matrix_eq_zero_lem_168
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_648 (act := fun y => act fun i => y (.inl i))
      (r := fun y t k => y (.inr (t, k))) (fun j => (ha j).core_arithmetic_eq_lem_22754 _) fun t k => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (TensorLiouvilleNs80.TensorLiouvilleStruct24 (w + 1) (a := fun y k => y (.inr (Fin.last _, k)))
      (b := fun _ => normDef_18 (w + 1) n) (ci := fun _ => 1) (co := fun _ => 1) (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 _)
      (fun k => LinearRecurrenceNs152.const _) (LinearRecurrenceNs152.const _) (LinearRecurrenceNs152.const _)))
    (fun x q => normDef_18 (w + 1) (matrix_linear_le_lem_368 (act x · = 1) q.1) q.2) fun x b => ?_) ?_
  · have hv' : ∀ t, matrixDef_726 (normDef_18 (w + 1) (matrix_linear_le_lem_368 (act x · = 1) t)) = matrix_linear_le_lem_368 (act x · = 1) t :=
      fun t => abs_le_lem_134 (hct x t)
    simp only [Sum.elim_inl, Sum.elim_inr]
    refine (and_congr_left' ⟨fun hb => funext fun q => congrFun (core_arithmetic_eq_lem_9354 (hb q.1)) q.2,
      by rintro rfl t; exact hv' t⟩).trans (and_congr_right ?_)
    rintro rfl
    simp [hv', abs_le_lem_134 hn, ← le_iff_lt_or_eq]
  · simp only [Fintype.card_prod, Fintype.card_fin]
    nlinarith [Nat.zero_le (card J * w)]

lemma core_arithmetic_eq_lem_21330 {ι : Type} {a b c e : (ι → F) → F} (ha : LinearRecurrenceNs152 a) (hb : LinearRecurrenceNs152 b) (hc : LinearRecurrenceNs152 c) (he : LinearRecurrenceNs152 e)
    (p : F → F → F → F → Prop) : TensorLiouvilleNs122 128 fun x => propIndicator (p (a x) (b x) (c x) (e x)) := by
  exact (core_arithmetic_prop_lem_2562 (K := Bool × Bool) (g := fun x k => match k with
    | (false, false) => a x | (false, true) => b x | (true, false) => c x | (true, true) => e x)
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun y =>
      propIndicator (p (y (false, false)) (y (false, true)) (y (true, false)) (y (true, true)))).mono
    (by simp) fun x => rfl
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma core_arithmetic_eq_lem_14994 (h : ∀ j, S j → v j = v' j) : convexMeasureDef_48 S v = convexMeasureDef_48 S v' := by
  funext i; unfold convexMeasureDef_48; split_ifs with hi
  · exact h _ hi.choose_spec.1
  · rfl
lemma core_arithmetic_iff_lem_356 {K : Type} (v : J → K → F) (i k) : convexMeasureDef_48 S v i k = convexMeasureDef_48 S (v · k) i := by
  unfold convexMeasureDef_48; split_ifs <;> rfl
lemma core_arithmetic_iff_lem_890 {p : Prop} : (propIndicator p : F) = 1 ↔ p := by
  by_cases hp : p <;> simp [propIndicator, hp]
end
lemma cont_le_lem_6 {α β : Type} (s : α ↪ β) (f g : α → F) :
    (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔ ∀ a, f a = g a := by
  simp only [← funext_iff]; exact (Function.extend_injective s.injective 0).eq_iff
lemma core_arithmetic_eq_lem_1482 {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    LinearRecurrenceNs152 fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := by
  unfold Function.extend; exact LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => LinearRecurrenceNs152.polynomialRingsDef_42 _) fun _ => LinearRecurrenceNs152.const 0

lemma core_arithmetic_eq_lem_15958 {D : Type} {Φ : (D ⊕ ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) (d : D → F) :
    TensorLiouvilleNs122 (s + 2) fun x => Φ (Sum.elim d x) := by
  haveI : Nonempty (ι ⊕ Unit) := ⟨.inr ()⟩
  refine (tensor_liouville_prop_of_card_sum_lem (B := Unit) ((tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ()))
    fun a _ _ => a = 0).mul (h.comp (g := fun y : ι ⊕ Unit → F => Sum.elim d fun i => y (.inl i))
      (by rintro (j | i); exacts [LinearRecurrenceNs152.const _, LinearRecurrenceNs152.polynomialRingsDef_42 _])))).mono
    (by rw [Fintype.card_unit]; omega) fun x => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]
  exact (Fintype.sum_equiv (Equiv.funUnique Unit F) _ (fun c => propIndicator (c = 0) * Φ (Sum.elim d x))
    fun _ => rfl).trans (by simp)

lemma core_arithmetic_exists_lem_672 (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt (2 * a) one_lt_two).eventually
      (gt_mem_nhds zero_lt_one))
  refine ⟨N + κ + 2, fun b hb => ?_⟩
  have h1 : ((b : ℝ) ^ (2 * a) / 2 ^ b) < 1 := hN b (by omega)
  rw [div_lt_one (by positivity)] at h1
  have h3 : κ * b + 2 ≤ b ^ 2 := by nlinarith [Nat.mul_le_mul_right b (show κ + 2 ≤ b by omega)]
  calc (κ * b + 2) ^ a ≤ (b ^ 2) ^ a := Nat.pow_le_pow_left h3 a
    _ = b ^ (2 * a) := by rw [← pow_mul]
    _ ≤ 2 ^ b := by exact_mod_cast h1.le

lemma core_arithmetic_eq_lem_6644 {Φ Ψ : (ι → F) → ConvexMeasureNs1494} {b : (ι → F) → F} (hb : LinearRecurrenceNs152 b) (h : TensorLiouvilleNs122 s Φ) (h' : TensorLiouvilleNs122 s' Ψ) :
    TensorLiouvilleNs122 (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x := by
  refine ((tensor_liouville_eq_lem_526 _ _ _ _ hb h).mul (tensor_liouville_eq_lem_526 _ _ _ _ (hb.map (· + 1)) h')).mono le_rfl fun x => ?_
  rcases (by decide : ∀ c : F, c = 0 ∨ c = 1) (b x) with e | e <;>
    simp [e, show (1 + 1 : F) ≠ 1 by decide]

lemma core_arithmetic_eq_lem_15616 (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then propIndicator p else propIndicator q : ConvexMeasureNs1494) = propIndicator ((c → p) ∧ (¬ c → q)) := by
  by_cases hc : c <;> simp [hc]
lemma core_arithmetic_prop_lem_3440 {A : ℕ} {Φ : (ι → F) → ConvexMeasureNs1494} (h : CoreArithmeticNs818 A Φ) (hΦ : ∀ x, TensorLiouvilleNs178 (Φ x) := by tac_step_10) :
    TensorLiouvilleNs122 (8 * 2 ^ A) Φ := by
  obtain ⟨S, hS, h_coeff_mem_hyp_10⟩ := h
  refine tensor_liouville_eq_lem_548 (s := 8 * 2 ^ Fintype.card S) (tensor_liouville_eq_lem_960 (core_arithmetic_prop_lem_2562 (K := S)
    (g := fun (x : ι → F) k => x k) (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 _)
    (fun y => Φ fun i => if h : i ∈ S then y ⟨i, h⟩ else 0) fun y => hΦ _)
      fun x => h_coeff_mem_hyp_10 x (fun i => if h : i ∈ S then x i else 0) fun i hi => by rw [dif_pos hi]) ?_
  exact Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right two_pos (by simpa using hS))
lemma sum_exists_lem_210 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → ConvexMeasureNs1494) :
    ∑ y, propIndicator (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) := by
  refine (Fintype.sum_of_injective (fun y => Function.extend e y 0) (fun y z h => ?_) _ _
    (fun y hy => ?_) fun y => ?_).symm
  · ext a; simpa [e.injective.extend_apply] using congrFun h (e a)
  · by_contra coeff_ne_zero_of_val_lem
    refine hy ⟨fun a => y (e a), funext fun p => ?_⟩
    by_cases hp : ∃ a, e a = p
    · obtain ⟨a, rfl⟩ := hp; exact e.injective.extend_apply ..
    · exact (Function.extend_apply' _ _ _ hp).trans (prod_eq_lem_388 (left_ne_zero_of_mul coeff_ne_zero_of_val_lem) p hp).symm
  · have hz : ∀ p, (¬ ∃ a, e a = p) → Function.extend e y 0 p = 0 :=
      fun p hp => Function.extend_apply' _ _ _ hp
    rw [core_arithmetic_eq_zero_lem_194 hz, one_mul]

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def matrixLinearDef_900 (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_eq_lem_2646 {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → ConvexMeasureNs1494) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := by
  exact sum_eq_lem_2580 f
lemma core_arithmetic_eq_zero_lem_560 (a : F) : a = 0 ∨ a = 1 := by
  revert a; decide

end
end PlacedTensorLiouville.PlaquetteModels
