module

public import Proofs.CoreArithmetic.PlaquetteModelsMatrixLinearNs2886Part2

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
attribute [local instance] Val.witt_subspace_exists_lem_2
set_option maxRecDepth 8000
section
variable {q N a b i j : ℕ}
lemma core_arithmetic_le_lem_4460 (h : a ≤ q) : a ≤ q ^ 1 := by simpa
lemma core_arithmetic_le_lem_6130 (n) (h : a ≤ q ^ i) : a ^ n ≤ q ^ (i * n) := by rw [pow_mul]; gcongr
lemma core_arithmetic_le_lem_4282 (h : a ≤ N) : a ≤ N * q ^ 0 := by simpa
lemma core_arithmetic_le_lem_2992 (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : a * b ≤ N * q ^ (i + j) := by
  rw [pow_add, ← mul_assoc]; gcongr
lemma core_arithmetic_le_lem_4974 (h : a ≤ N * q ^ i) (h' : b ≤ q ^ j) : b * a ≤ N * q ^ (i + j) := mul_comm a b ▸ core_arithmetic_le_lem_2992 h h'
lemma core_arithmetic_le_lem_1562 [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : b ≤ N * q ^ j) : a + b ≤ N * q ^ (i + j + 1) :=
  (add_le_add h h').trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (core_arithmetic_le_lem_4540 le_rfl le_rfl))
lemma abs_le_lem_42 [Fact (2 ≤ q)] (h : a ≤ N * q ^ i) (h' : i ≤ j) : a ≤ N * q ^ j :=
  h.trans (Nat.mul_le_mul_left _ (core_arithmetic_le_lem_1202 h'))
end
syntax "pb" : tactic
macro_rules | `(tactic| pb) => `(tactic| first
  | with_reducible assumption | with_reducible exact le_rfl | exact core_arithmetic_le_lem_4460 (by omega)
  | ((with_reducible apply core_arithmetic_le_lem_4540) <;> pb) | ((with_reducible apply abs_eq_lem_82) <;> pb) | ((with_reducible apply core_arithmetic_le_lem_6130); pb))
syntax "tac_step" : tactic
macro_rules | `(tactic| tac_step) => `(tactic| first
  | with_reducible assumption | exact core_arithmetic_le_lem_4282 (by omega) | ((with_reducible apply core_arithmetic_le_lem_1562) <;> tac_step)
  | ((with_reducible apply core_arithmetic_le_lem_2992); (case h' => pb); tac_step) | ((with_reducible apply core_arithmetic_le_lem_4974); (case h' => pb); tac_step))
macro "nb" : tactic => `(tactic| (apply abs_le_lem_42; (case h => tac_step); omega))

variable {ι κ R N N' : Type} {s s' m S : ℕ}
lemma CoreArithmeticNs2252.le {g g' : (ι → F) → κ → F} (h : CoreArithmeticNs2252 s g) (hs : s ≤ s') (e : ∀ x, g' x = g x) : CoreArithmeticNs2252 s' g' := by
  rw [funext e]; exact tensor_liouville_eq_lem_548 h hs
lemma CoreArithmeticNs2252.core_arithmetic_eq_lem_22754 {g : (ι → F) → κ → F} (h : CoreArithmeticNs2252 s g) (r : ι → R) : CoreArithmeticNs2252 s fun x => g fun i => x (r i) :=
  tensor_liouville_eq_lem_614 h (Sum.map r id)
lemma CoreArithmeticNs2252.comp [Fintype κ] {g : (ι → F) → κ → F} {f : (κ → F) → R → F} (h : CoreArithmeticNs2252 s g) (h' : CoreArithmeticNs2252 s' f) :
    CoreArithmeticNs2252 (card κ + (s + s')) fun x => f (g x) :=
  CoreArithmeticNs2252.use (h.core_arithmetic_eq_lem_22754 (R := ι ⊕ R) .inl)
    (tensor_liouville_eq_lem_614 h' (Sum.elim Sum.inr fun r => Sum.inl (Sum.inr r)) :)
lemma CoreArithmeticNs2252.coreArithmeticDef_34 [Fintype N] {g : N → (ι → F) → κ → F} (h : ∀ j, CoreArithmeticNs2252 s (g j)) :
    CoreArithmeticNs2252 (card N * s) fun x (p : N × κ) => g p.1 x p.2 :=
  tensor_liouville_eq_lem_960 (card_eq_lem_458 fun j => tensor_liouville_eq_lem_614 (h j) (Sum.map id (j, ·))) fun x => by simp [funext_iff]
lemma CoreArithmeticNs2252.core_arithmetic_prop_lem_58 [Fintype κ] {g : (ι → F) → κ → F} (h : ∀ k, CoreArithmeticNs2252 s fun x (_ : Unit) => g x k) :
    CoreArithmeticNs2252 (card κ * s) g :=
  tensor_liouville_eq_lem_960 (card_eq_lem_458 fun k => tensor_liouville_eq_lem_614 (h k) (Sum.map id fun _ => k)) fun x => by simp [funext_iff]
lemma CoreArithmeticNs2252.core_arithmetic_eq_lem_1902 [Fintype κ] (r : κ → ι) (g : (κ → F) → F) :
    CoreArithmeticNs2252 (16 * 2 ^ card κ) fun x (_ : Unit) => g fun k => x (r k) :=
  tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_614 (tensor_liouville_prop_lem_96 (κ ⊕ Unit) fun y => propIndicator ((fun k => y (.inr k)) = fun _ => g fun k => y (.inl k)))
    (Sum.map r id)) (by simp [pow_succ]; omega)
lemma CoreArithmeticNs2252.convexMeasureDef_48 {J V : Type} [Fintype J] [Fintype V] {σ n : ℕ} (h : card J + n ≤ 2 ^ σ) (act : J → ι)
    (val : J → V → ι) : CoreArithmeticNs2252 (10 ^ 5 * (card J + n) * (card V + σ + 1) * (σ + 1) ^ 2)
      fun x (p : Fin n × V) => convexMeasureDef_48 (fun j => x (act j) = 1) (fun j k => x (val j k)) p.1 p.2 :=
  tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_704 _ J V σ n _ _ _ h (fun j => LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (act j))) (fun j k => LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (val j k)))
    fun i k => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr (i, k))) fun x => by simp [funext_iff]

lemma CoreArithmeticNs2546.IsCoreArithmeticExistsPred526 {Λ : Type} [Fintype Λ] {ν : (R → F) → N} {σ : Λ → (R → F) → N'} (h : CoreArithmeticNs2546 m S ν)
    (h' : ∀ i, CoreArithmeticNs2546 m S (σ i)) (sl : N → Option Λ) (g : N → Option N' → F) :
    CoreArithmeticNs2252 ((card Λ + 1) * (2 * (m + S) + 16 * (2 ^ m) ^ 2)) fun ω (_ : Unit) => g (ν ω) ((sl (ν ω)).map (σ · ω)) := by
  obtain ⟨I, _, μ, dec, h1, h2, h3⟩ := h
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (card_eq_lem_458 (p := fun (o : Option Λ) x => sl (ν fun i => x (.inl i)) = o →
    x (.inr ()) = g (ν fun i => x (.inl i)) (o.map (σ · fun i => x (.inl i)))) fun o => ?_) (by simp; rfl))
    fun x => by simp [funext_iff, Unique.forall_iff]
  obtain ⟨I', _, μ', matrix_linear_eq_zero_lem_1628, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ : CoreArithmeticNs2546 m S fun ω => o.map (σ · ω) := by
    cases o with
    | none => exact ⟨Empty, inferInstance, 0, fun _ => none, by simp, fun _ => rfl,
        tensor_liouville_eq_lem_960 tensor_liouville_eq_lem_76 fun _ => by simp [funext_iff]⟩
    | some i =>
      obtain ⟨I', _, μ', matrix_linear_eq_zero_lem_1628, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := h' i
      exact ⟨I', _, μ', fun u => some (matrix_linear_eq_zero_lem_1628 u), linear_recurrence_eq_lem_486, fun ω => congrArg some (linear_recurrence_eq_lem_500 ω), linear_recurrence_eq_lem_320⟩
  have := CoreArithmeticNs2252.use (h3.core_arithmetic_eq_lem_22754 (R := R ⊕ Unit) .inl)
    (CoreArithmeticNs2252.use (linear_recurrence_eq_lem_320.core_arithmetic_eq_lem_22754 fun i => .inl (.inl i))
    (tensor_liouville_eq_lem_614 (tensor_liouville_prop_lem_96 ((Unit ⊕ I) ⊕ I') fun y => propIndicator (sl (dec fun i => y (.inl (.inr i))) = o →
      y (.inl (.inl ())) = g (dec fun i => y (.inl (.inr i))) (matrix_linear_eq_zero_lem_1628 fun i => y (.inr i))))
      (Sum.map (Sum.map .inr id) id)))
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 this ?_) fun x => by simp only [h2, linear_recurrence_eq_lem_500]; rfl
  have := Nat.mul_le_mul (core_arithmetic_eq_lem_192 h1) (core_arithmetic_eq_lem_192 linear_recurrence_eq_lem_486)
  simp [pow_add, mul_assoc, sq]; omega

def core_arithmetic_eq_lem_62 {J : Type} [Fintype J] (S : J → Prop) (i : ℕ) : Option J :=
  if h : ∃ j, S j ∧ artinGaloisDef_56 S j = i then some h.choose else none
lemma core_arithmetic_eq_lem_6212 {J V : Type} [Fintype J] [Zero V] (S : J → Prop) (v : J → V) (i) :
    convexMeasureDef_48 S v i = (core_arithmetic_eq_lem_62 S i).elim 0 v := by unfold convexMeasureDef_48 core_arithmetic_eq_lem_62; split_ifs <;> rfl
lemma core_arithmetic_iff_lem_410 {J : Type} [Fintype J] {S : J → Prop} {i j} : core_arithmetic_eq_lem_62 S i = some j ↔ S j ∧ artinGaloisDef_56 S j = i := by
  unfold core_arithmetic_eq_lem_62; split_ifs with h
  · exact ⟨fun e => Option.some.inj e ▸ h.choose_spec,
      fun e => congrArg _ (tensor_liouville_lt_lem_4 h.choose_spec.1 e.1 (h.choose_spec.2.trans e.2.symm))⟩
  · simpa using fun a b => h ⟨j, a, b⟩
lemma core_arithmetic_eq_zero_lem_402 {A K : Type} [Fintype A] [Fintype K] (h : card A < 2 ^ card K) :
    ∃ e : Option A ↪ (K → F), e none = 0 := by
  obtain ⟨e⟩ : Nonempty (Option A ↪ (K → F)) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨⟨fun o => e o - e none, fun a b h => by simpa using h⟩, sub_self _⟩
lemma prod_eq_lem_548 {S C : Type} [Fintype S] [Fintype C] (o : S → Option C) (f : C → ConvexMeasureNs1494)
    (h : ∀ c, f c ≠ 1 → ∃! s, o s = some c) : ∏ s, (o s).elim 1 f = ∏ c, f c := by
  rw [prod_congr rfl (g := fun s => ∏ c, if o s = some c then f c else 1) fun s _ => by cases o s <;> simp, prod_comm]
  refine prod_congr rfl fun c _ => ?_
  by_cases q : f c = 1
  · simp [q]
  obtain ⟨s, a, b⟩ := h c q
  rw [Fintype.prod_eq_single s fun t e => if_neg fun r => e (b t r), if_pos a]
lemma sum_eq_lem_930 {A B : Type} [Fintype A] [Fintype B] {p : A → Prop} {q : B → Prop} {f : A → ConvexMeasureNs1494} {g : B → ConvexMeasureNs1494} (φ : A → B)
    (h1 : ∀ a, p a → q (φ a) ∧ g (φ a) = f a) (h2 : ∀ a b, p a → p b → φ a = φ b → a = b)
    (h3 : ∀ b, q b → ∃ a, p a ∧ φ a = b) : ∑ a, propIndicator (p a) * f a = ∑ b, propIndicator (q b) * g b := by
  simp only [tensor_liouville_eq_lem_104, ite_mul, one_mul, zero_mul, ← sum_filter]
  exact sum_bij (fun a _ => φ a) (fun a h => by simpa using (h1 a (by simpa using h)).1)
    (fun a h b h' => h2 a b (by simpa using h) (by simpa using h')) (fun b h => by simpa using h3 b (by simpa using h))
    fun a h => (h1 a (by simpa using h)).2.symm

def combinatoricsGraphDef_36 {J : Type} [Fintype J] (S : J → Prop) : ℕ := #{j | S j}
lemma core_arithmetic_iff_lem_598 {J : Type} [Fintype J] {S : J → Prop} {i} : core_arithmetic_eq_lem_62 S i = none ↔ combinatoricsGraphDef_36 S ≤ i := by
  rw [← not_lt, Option.eq_none_iff_forall_ne_some]
  exact ⟨fun h hi => let ⟨j, a⟩ := tensor_liouville_exists_of_abs_lem hi; h j (core_arithmetic_iff_lem_410.2 a),
    fun h j a => h ((core_arithmetic_iff_lem_410.1 a).2 ▸ abs_lt_lem_484 (core_arithmetic_iff_lem_410.1 a).1)⟩
lemma core_arithmetic_eq_lem_3558 (p : Prop) : ((propIndicator p : F) = 1) = p := propext (core_arithmetic_iff_lem_458.1 rfl)

end
end PlacedTensorLiouville.PlaquetteModels
