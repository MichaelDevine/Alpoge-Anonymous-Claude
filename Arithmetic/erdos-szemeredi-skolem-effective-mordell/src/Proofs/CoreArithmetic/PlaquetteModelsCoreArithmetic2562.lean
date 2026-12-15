module

public import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleStruct14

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

lemma core_arithmetic_prop_lem_2562 {K : Type} [Fintype K] {g : (ι → F) → K → F} (hg : ∀ k, LinearRecurrenceNs152 (g · k)) (Φ : (K → F) → ConvexMeasureNs1494)
    (hΦ : ∀ x, TensorLiouvilleNs178 (Φ x) := by tac_step_10) : TensorLiouvilleNs122 (8 * 2 ^ card K) fun x => Φ (g x) := (tensor_liouville_prop_lem_96 K Φ hΦ).comp hg
lemma core_arithmetic_eq_lem_4814 {K : Type} [Fintype K] {f g : (ι → F) → K → F} (hf : ∀ k, LinearRecurrenceNs152 (f · k)) (hg : ∀ k, LinearRecurrenceNs152 (g · k)) :
    TensorLiouvilleNs122 (card K) fun x => propIndicator (f x = g x) :=
  (card_eq_lem_458 fun k => tensor_liouville_eq_lem_718 (hf k) (hg k) (hf k) fun a b _ => a = b).mono (by simp) fun x => by
    simp only [funext_iff]
lemma core_arithmetic_eq_lem_25116 {n} (c : Fin (n + 1) → F) : matrixDef_726 c = (c 0).val + 2 * matrixDef_726 fun i => c i.succ := by
  simp only [inj_sum_eq_lem_4, Fin.sum_univ_succ, mul_sum, Fin.val_succ, pow_succ, Fin.val_zero, pow_zero, mul_one]
  congr 1; exact sum_congr rfl fun i _ => by ring
lemma core_arithmetic_eq_lem_9354 {n k} {a : Fin n → F} (h : matrixDef_726 a = k) : a = normDef_18 n k :=
  inj_eq_lem_192 (by rw [abs_le_lem_134 (h ▸ sum_lt_lem_102 a), h])

lemma CoreArithmeticStruct176 (n : ℕ) : ∀ {ι : Type} {a b c : (ι → F) → Fin n → F} {ci : (ι → F) → F},
    (∀ i, LinearRecurrenceNs152 (a · i)) → (∀ i, LinearRecurrenceNs152 (b · i)) → (∀ i, LinearRecurrenceNs152 (c · i)) → LinearRecurrenceNs152 ci →
    TensorLiouvilleNs122 (257 * n + 1) fun x => propIndicator (matrixDef_726 (c x) = matrixDef_726 (a x) + matrixDef_726 (b x) + (ci x).val) := by
  induction n with
  | zero => exact fun _ _ _ hi => tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_718 hi hi hi fun o _ _ => 0 = o.val) fun x => by simp [inj_sum_eq_lem_4]
  | succ n ih =>
    intro ι a b c ci ha hb hc hi
    have v : LinearRecurrenceNs152 fun x : ι ⊕ Unit → F => x (.inr ()) := LinearRecurrenceNs152.polynomialRingsDef_42 _
    refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (core_arithmetic_prop_lem_2562 (K := Fin 5) (g := fun x => ![a (fun j => x (.inl j)) 0,
      b (fun j => x (.inl j)) 0, c (fun j => x (.inl j)) 0, ci fun j => x (.inl j), x (.inr ())]) (fun k => by
        fin_cases k
        exacts [(ha 0).core_arithmetic_eq_lem_22754 Sum.inl, (hb 0).core_arithmetic_eq_lem_22754 Sum.inl, (hc 0).core_arithmetic_eq_lem_22754 Sum.inl, hi.core_arithmetic_eq_lem_22754 Sum.inl, v])
      fun w => propIndicator ((w 2).val + 2 * (w 4).val = (w 0).val + (w 1).val + (w 3).val))
      (ih (a := fun x i => a (fun j => x (.inl j)) i.succ) (b := fun x i => b (fun j => x (.inl j)) i.succ)
        (c := fun x i => c (fun j => x (.inl j)) i.succ) (fun i => (ha _).core_arithmetic_eq_lem_22754 Sum.inl)
        (fun i => (hb _).core_arithmetic_eq_lem_22754 Sum.inl) (fun i => (hc _).core_arithmetic_eq_lem_22754 Sum.inl) v))
      (fun x _ => a x 0 * b x 0 + a x 0 * ci x + b x 0 * ci x) fun x u => ?_) (by simp; omega)
    simp only [Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_lem_25116 (a x), core_arithmetic_eq_lem_25116 (b x), core_arithmetic_eq_lem_25116 (c x), funext_iff,
      Unique.forall_iff]
    simp
    generalize (matrixDef_726 fun i => a x i.succ) = A, (matrixDef_726 fun i => b x i.succ) = B, (matrixDef_726 fun i => c x i.succ) = C,
      a x 0 = p, b x 0 = q, ci x = i, u () = y, c x 0 = z
    have k : ∀ p q i y : F, y = p * q + p * i + q * i ↔ y.val = (p.val + q.val + i.val) / 2 := by decide
    have := ZMod.val_lt z
    rw [k]; omega

lemma sum_eq_lem_190 [Nonempty ι] {J : Type} [Fintype J] {w} {a : (ι → F) → J → Fin w → F}
    {o : (ι → F) → Fin w → F} (ha : ∀ j i, LinearRecurrenceNs152 (a · j i)) (ho : ∀ i, LinearRecurrenceNs152 (o · i)) :
    TensorLiouvilleNs122 (300 * (card J + 1) * (w + 1)) fun x => propIndicator (matrixDef_726 (o x) = ∑ j, matrixDef_726 (a x j)) := by
  have key : ∀ (S : Finset J) (ι : Type) [Nonempty ι] (a : (ι → F) → J → Fin w → F) (o : (ι → F) → Fin w → F),
      (∀ j i, LinearRecurrenceNs152 (a · j i)) → (∀ i, LinearRecurrenceNs152 (o · i)) →
      TensorLiouvilleNs122 (300 * (#S + 1) * (w + 1)) fun x => propIndicator (matrixDef_726 (o x) = ∑ j ∈ S, matrixDef_726 (a x j)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      exact fun ι _ a o ha ho => (CoreArithmeticStruct176 w ho ho ho (LinearRecurrenceNs152.const 0)).mono (by simp; omega) fun x =>
        core_arithmetic_eq_lem_7614 (by simp)
    | insert j S hj ih =>
      intro ι _ a o ha ho
      refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (ih (ι ⊕ Fin w) (fun x => a fun i => x (.inl i)) (fun x i => x (.inr i))
        (fun j i => (ha j i).core_arithmetic_eq_lem_22754 Sum.inl) fun i => LinearRecurrenceNs152.polynomialRingsDef_42 _) (CoreArithmeticStruct176 w (fun i => (ha j i).core_arithmetic_eq_lem_22754 Sum.inl)
        (fun i => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr i)) (fun i => (ho i).core_arithmetic_eq_lem_22754 Sum.inl) (LinearRecurrenceNs152.const 0)))
        (fun x => normDef_18 w (∑ j ∈ S, matrixDef_726 (a x j))) fun x u => ?_) (by simp [hj]; nlinarith)
      simp only [Sum.elim_inl, Sum.elim_inr, sum_insert hj, ZMod.val_zero, add_zero]
      refine ⟨fun h => ⟨core_arithmetic_eq_lem_9354 h.1, by rw [h.2, h.1]⟩, fun h => ?_⟩
      have := sum_lt_lem_102 (o x)
      have e : matrixDef_726 u = _ := h.1 ▸ abs_le_lem_134 (by omega)
      exact ⟨e, by rw [h.2, ← e]⟩
  exact key univ ι a o ha ho

def IsWittSubspaceLtPred2 {n} (w : ℕ) (a : Fin n → F) (i : Fin w) : F := if h : i < n then a ⟨i, h⟩ else 0
lemma core_arithmetic_eq_lem_22974 {n w} (h : n ≤ w) (a : Fin n → F) : matrixDef_726 (IsWittSubspaceLtPred2 w a) = matrixDef_726 a := by
  rw [inj_sum_eq_lem_4, inj_sum_eq_lem_4, Finset.sum_fin_eq_sum_range, Finset.sum_fin_eq_sum_range,
    ← sum_subset (range_mono h) fun i _ hi => by simp at hi; simp [IsWittSubspaceLtPred2, hi.not_gt]]
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.1 hi
  simp [IsWittSubspaceLtPred2, this, this.trans_le h]
lemma core_arithmetic_eq_lem_2484 [Nonempty ι] {n w} {a : (ι → F) → Fin n → F} (h : ∀ i, LinearRecurrenceNs152 (a · i)) (i) :
    LinearRecurrenceNs152 fun x => IsWittSubspaceLtPred2 w (a x) i := LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => h _) fun _ => LinearRecurrenceNs152.const _

lemma core_arithmetic_eq_lem_13424 {G : Type} [Fintype G] {w} {v : (ι → F) → G → ℕ} (core_arithmetic_eq_lem_15176 : ∀ x g, v x g < 2 ^ w)
    {p : (ι → F) → (G → ℕ) → Prop}
    (h : TensorLiouvilleNs122 s fun x : ι ⊕ G × Fin w → F => propIndicator (∀ g, matrixDef_726 (fun i => x (.inr (g, i))) = v (fun i => x (.inl i)) g))
    (h' : TensorLiouvilleNs122 s' fun x : ι ⊕ G × Fin w → F => propIndicator (p (fun i => x (.inl i)) fun g => matrixDef_726 fun i => x (.inr (g, i)))) :
    TensorLiouvilleNs122 (card G * w + (s + s')) fun x => propIndicator (p x (v x)) := by
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 h h') (fun x k => normDef_18 w (v x k.1) k.2) fun x u => ?_) (by simp)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨funext fun k => congrFun (core_arithmetic_eq_lem_9354 (h.1 k.1)) k.2, by simpa only [h.1] using h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  simpa only [abs_le_lem_134 (core_arithmetic_eq_lem_15176 ..), implies_true, true_and] using h

lemma core_arithmetic_eq_lem_21078 [Nonempty ι] {J K1 K2 : Type} [Fintype J] [Fintype K1] [Fintype K2] {σ : ℕ}
    (h : card J + 2 ^ card K1 ≤ 2 ^ σ) {a : (ι → F) → J → K1 → F} {o : (ι → F) → J → K2 → F}
    {g : (ι → F) → (K1 → F) → K2 → F} (ha : ∀ j k, LinearRecurrenceNs152 (a · j k)) (ho : ∀ j k, LinearRecurrenceNs152 (o · j k))
    (hg : ∀ j k, LinearRecurrenceNs152 (g · j k)) : TensorLiouvilleNs122 (1000 * (card J + 2 ^ card K1) * (card K1 + card K2 + 1) * (σ + 1) ^ 2)
      fun x => propIndicator (∀ j, o x j = g x (a x j)) := by
  refine (tensor_liouville_eq_lem_876 ι (J ⊕ (K1 → F)) K1 K2 σ (fun x => Sum.elim (a x) id) (fun x => Sum.elim (o x) (g x))
    (by simpa) (by rintro (j | j) k; exacts [ha _ _, LinearRecurrenceNs152.const _])
    (by rintro (j | j) k; exacts [ho _ _, hg _ _])).mono (by simp) fun x => core_arithmetic_eq_lem_7614
    ⟨fun H j => H (.inl j) (.inr _) rfl, fun H => ?_⟩
  rintro (j | j) (j' | j') e <;> simp at e ⊢ <;> simp [H, e]

lemma core_arithmetic_le_lem_6278 {ι J : Type} [Fintype J] {w n : ℕ} {act : (ι → F) → J → F} (ha : ∀ j, LinearRecurrenceNs152 (act · j))
    (matrix_eq_zero_lem_168 : card J < 2 ^ (w + 1)) (hn : n < 2 ^ (w + 1)) :
    TensorLiouvilleNs122 (20 * (card J + 1) * (w + 1)) fun x => propIndicator (matrix_linear_le_lem_368 (act x · = 1) (card J) ≤ n) := by
  have v : ∀ t, LinearRecurrenceNs152 fun x : ι ⊕ Fin (card J + 1) × Fin (w + 1) → F => x (.inr t) := fun t => LinearRecurrenceNs152.polynomialRingsDef_42 _
  have hc : ∀ (p : J → Prop) t, matrixDef_726 (normDef_18 (w + 1) (matrix_linear_le_lem_368 p t)) = matrix_linear_le_lem_368 p t := fun p t =>
    abs_le_lem_134 ((card_le_univ _).trans_lt matrix_eq_zero_lem_168)
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (tensor_liouville_eq_lem_648 (fun j => (ha j).core_arithmetic_eq_lem_22754 Sum.inl) fun t k => v (t, k))
    (PlaquetteModels.TensorLiouvilleNs80.TensorLiouvilleStruct24 (w + 1) (fun k => v (.last _, k)) (fun k => LinearRecurrenceNs152.const (normDef_18 (w + 1) n k))
      (LinearRecurrenceNs152.const 1) (LinearRecurrenceNs152.const 1))) (fun x p => normDef_18 (w + 1) (matrix_linear_le_lem_368 (act x · = 1) p.1) p.2) fun x b => ?_)
    (by simp; nlinarith [Nat.zero_le (card J * w)])
  simp only [Sum.elim_inl, Sum.elim_inr, and_true, true_iff, abs_le_lem_134 hn, ← le_iff_lt_or_eq]
  refine ⟨fun h => ⟨funext fun p => congrFun (inj_eq_lem_192 ((h.1 p.1).trans (hc _ _).symm)) p.2,
    (h.1 (.last _)).ge.trans h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  exact ⟨fun t => hc (act x · = 1) t, (hc (act x · = 1) _).le.trans h⟩

lemma core_arithmetic_eq_lem_21330 {ι : Type} {a b c e : (ι → F) → F} (ha : LinearRecurrenceNs152 a) (hb : LinearRecurrenceNs152 b) (hc : LinearRecurrenceNs152 c) (he : LinearRecurrenceNs152 e)
    (p : F → F → F → F → Prop) : TensorLiouvilleNs122 128 fun x => propIndicator (p (a x) (b x) (c x) (e x)) :=
  core_arithmetic_prop_lem_2562 (K := Bool × Bool) (g := fun x k => cond k.1 (cond k.2 (a x) (b x)) (cond k.2 (c x) (e x)))
    (by rintro ⟨_ | _, _ | _⟩ <;> assumption) fun u => propIndicator (p (u (true, true)) (u (true, false)) (u (false, true))
      (u (false, false)))
section
variable {J : Type} [Fintype J] {S : J → Prop} {v v' : J → F}
lemma core_arithmetic_eq_lem_14994 (h : ∀ j, S j → v j = v' j) : convexMeasureDef_48 S v = convexMeasureDef_48 S v' := funext fun i => by
  unfold convexMeasureDef_48; split_ifs with q
  exacts [h _ q.choose_spec.1, rfl]
lemma core_arithmetic_iff_lem_356 {K : Type} (v : J → K → F) (i k) : convexMeasureDef_48 S v i k = convexMeasureDef_48 S (v · k) i := by
  unfold convexMeasureDef_48; split_ifs <;> rfl
lemma core_arithmetic_iff_lem_890 {p : Prop} : (propIndicator p : F) = 1 ↔ p := by by_cases p <;> simp [*]
end
lemma cont_le_lem_6 {α β : Type} (s : α ↪ β) (f g : α → F) : (∀ b, Function.extend s f 0 b = Function.extend s g 0 b) ↔
    ∀ a, f a = g a := by rw [← funext_iff, (Function.extend_injective s.injective 0).eq_iff, funext_iff]
lemma core_arithmetic_eq_lem_1482 {α β ι : Type} [Nonempty ι] (s : α → β) (r : α → ι) (b) :
    LinearRecurrenceNs152 fun x : ι → F => Function.extend s (fun a => x (r a)) 0 b := LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => .polynomialRingsDef_42 _) fun _ => .const _

lemma core_arithmetic_eq_lem_15958 {D : Type} {Φ : (D ⊕ ι → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) (d : D → F) :
    TensorLiouvilleNs122 (s + 2) fun x => Φ (Sum.elim d x) := by
  have z : LinearRecurrenceNs152 fun x : ι ⊕ Unit → F => x (.inr ()) := LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem ((tensor_liouville_eq_lem_718 z z z fun a _ _ => a = 0).mul (h.comp
    (g := fun x => Sum.elim d fun i => x (.inl i)) ?_))) (by simp; omega)) fun x => ?_
  · rintro (i | i); exacts [LinearRecurrenceNs152.const _, LinearRecurrenceNs152.polynomialRingsDef_42 _]
  · simpa [funext_iff, Unique.forall_iff] using (sum_exists_lem_338 (0 : Unit → F) fun _ => Φ (Sum.elim d x)).symm

lemma core_arithmetic_exists_lem_672 (κ a : ℕ) : ∃ b₀, ∀ b ≥ b₀, (κ * b + 2) ^ a ≤ 2 ^ b := by
  have := (tendsto_pow_const_div_const_pow_of_one_lt (2 * a) (r := 2) one_lt_two).eventually_lt_const one_pos
  obtain ⟨b₀, h⟩ := Filter.eventually_atTop.1 this
  refine ⟨b₀ + κ + 2, fun b hb => ?_⟩
  have := (div_lt_one (by positivity)).1 (h b (by omega))
  refine le_trans ?_ (by exact_mod_cast this.le : b ^ (2 * a) ≤ 2 ^ b)
  rw [pow_mul]; gcongr; nlinarith [(by omega : κ + 2 ≤ b)]

lemma core_arithmetic_eq_lem_6644 {Φ Ψ : (ι → F) → ConvexMeasureNs1494} {b : (ι → F) → F} (hb : LinearRecurrenceNs152 b) (h : TensorLiouvilleNs122 s Φ) (h' : TensorLiouvilleNs122 s' Ψ) :
    TensorLiouvilleNs122 (10 * s + 10 * s') fun x => if b x = 1 then Φ x else Ψ x :=
  tensor_liouville_eq_lem_960 ((tensor_liouville_eq_lem_526 _ _ _ _ hb h).mul (tensor_liouville_eq_lem_526 _ _ _ _ (hb.map fun a => propIndicator (a ≠ 1)) h')) fun x => by
    by_cases q : b x = 1 <;> simp [q]

lemma core_arithmetic_eq_lem_15616 (c : Prop) {_ : Decidable c} (p q : Prop) :
    (if c then propIndicator p else propIndicator q : ConvexMeasureNs1494) = propIndicator ((c → p) ∧ (¬ c → q)) := by by_cases c <;> simp [*]
lemma core_arithmetic_prop_lem_3440 {A : ℕ} {Φ : (ι → F) → ConvexMeasureNs1494} (h : CoreArithmeticNs818 A Φ) (hΦ : ∀ x, TensorLiouvilleNs178 (Φ x) := by tac_step_10) :
    TensorLiouvilleNs122 (8 * 2 ^ A) Φ := by
  obtain ⟨s, a, b⟩ := h
  exact tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_960 (core_arithmetic_prop_lem_2562 (K := s) (fun k => .polynomialRingsDef_42 k.1)
    (fun u => Φ fun i => if h : i ∈ s then u ⟨i, h⟩ else 0) fun _ => hΦ _)
    fun x => b _ _ fun i h => by simp [h]) (by simp; gcongr)
lemma sum_exists_lem_210 {A B : Type} [Fintype A] [Fintype B] (e : A ↪ B) (H : (B → F) → ConvexMeasureNs1494) :
    ∑ y, propIndicator (∀ p, (¬ ∃ a, e a = p) → y p = 0) * H y = ∑ y, H (Function.extend e y 0) :=
  (Fintype.sum_of_injective _ (Function.extend_injective e.injective 0) _ _ (fun y h => by
    rw [core_arithmetic_eq_zero_lem_742 fun z => h ⟨y ∘ e, funext fun p => ?_⟩, zero_mul]
    by_cases q : ∃ a, e a = p
    exacts [by obtain ⟨a, rfl⟩ := q; exact e.injective.extend_apply .., (Function.extend_apply' _ _ _ q).trans (z p q).symm])
    fun y => by rw [tensor_liouville_eq_lem_104, if_pos, one_mul]; exact fun p q => Function.extend_apply' _ _ _ q).symm

def wt {J : Type} [Fintype J] (a : J → F) : ℕ := #{j | a j = 1}
def matrixLinearDef_900 (w : ℕ) : ℕ := (Nat.log 2 w + 1) ^ 3
lemma sum_eq_lem_2646 {J J' : Type} [Fintype J] [Fintype J'] (f : (J ⊕ J' → F) → ConvexMeasureNs1494) :
    ∑ u, f u = ∑ a, ∑ b, f (Sum.elim a b) := sum_eq_lem_2580 f
lemma core_arithmetic_eq_zero_lem_560 (a : F) : a = 0 ∨ a = 1 := by revert a; decide

end
end PlacedTensorLiouville.PlaquetteModels
