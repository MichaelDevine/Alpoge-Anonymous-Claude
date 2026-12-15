module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
open Finset CombinatoricsGraphNs1028 Classical
open W (F)
open Comp (LinearRecurrenceNs152)
open Fintype (card)
noncomputable section
variable [Val] {ι J B : Type} {D i s s' : ℕ} {Φ Ψ : (ι → F) → ConvexMeasureNs1494}

omit [Val] in
lemma sum_eq_lem_2472 (f : (Unit → F) → ConvexMeasureNs1494) : ∑ b, f b = f (fun _ => 0) + f fun _ => 1 := by
  rw [← (Equiv.funUnique Unit F).symm.sum_comp]
  exact Fin.sum_univ_two _

lemma core_arithmetic_eq_lem_17780 {p : (ι → F) → Prop} (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) : TensorLiouvilleNs122 (10 * s + 11) fun x => propIndicator (¬ p x) := by
  have h1 : TensorLiouvilleNs122 (1 + s) fun y : ι ⊕ Unit → F => (-1 : ConvexMeasureNs1494) * propIndicator (p fun i => y (Sum.inl i)) :=
    (TensorLiouvilleNs122.val (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr ())) fun _ _ _ => -1).mul (tensor_liouville_eq_lem_614 h Sum.inl)
  refine TensorLiouvilleNs122.mono (tensor_liouville_prop_of_card_sum_lem (B := Unit) (core_arithmetic_eq_lem_6644 (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr ())) (tensor_liouville_eq_lem_76 (s := 0)) h1)) (by simp; omega) fun x => ?_
  rw [sum_eq_lem_2472]
  by_cases hp : p x <;> simp [propIndicator, hp]

lemma sum_prod_eq_zero_lem_4 [Fintype J] (f : J → ConvexMeasureNs1494) :
    ∑ e : J → F, propIndicator (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * propIndicator (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  refine (Fintype.sum_of_injective (fun j k => (propIndicator (k = j) : F)) (fun j j' e => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · simpa [propIndicator] using congrFun e j
  · by_contra h0
    obtain ⟨h1, h2⟩ : (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) ∧ ¬ ∀ j, e j = 0 :=
      prod_eq_lem_388 (K := ConvexMeasureNs1494) (by rw [prod_eq_lem_524]; exact left_ne_zero_of_mul h0)
    obtain ⟨j, hj⟩ := not_forall.mp h2
    have hj1 : e j = 1 := (core_arithmetic_eq_zero_lem_560 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    by_cases hk : k = j
    · simp [propIndicator, hk, hj1]
    · simp [propIndicator, hk, h1 (j, k) (Ne.symm hk) hj1]
  · rw [Finset.prod_eq_single j (fun k _ hk => by simp [propIndicator, hk]) (by simp)]
    simp [propIndicator]

lemma sum_eq_lem_1070 [Fintype J] {Φ : J → (ι → F) → ConvexMeasureNs1494} (h : ∀ j, TensorLiouvilleNs122 s (Φ j)) :
    TensorLiouvilleNs122 (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have hp : TensorLiouvilleNs122 (Fintype.card (J × J) * 1) fun y : ι ⊕ J → F =>
      propIndicator (∀ q : J × J, q.1 ≠ q.2 → y (Sum.inr q.1) = 1 → y (Sum.inr q.2) = 0) :=
    card_eq_lem_458 fun q => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr q.1)) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr q.2)) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr q.2))
      fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0
  have hz : TensorLiouvilleNs122 (10 * (Fintype.card J * 1) + 11) fun y : ι ⊕ J → F => propIndicator (¬ ∀ j, y (Sum.inr j) = 0) :=
    core_arithmetic_eq_lem_17780 (card_eq_lem_458 fun j => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr j)) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr j)) (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr j)) fun a _ _ => a = 0)
  have hq : TensorLiouvilleNs122 (Fintype.card J * (10 * s)) fun y : ι ⊕ J → F =>
      ∏ j, if y (Sum.inr j) = 1 then Φ j (fun i => y (Sum.inl i)) else 1 :=
    card_prod_eq_lem_10 fun j => tensor_liouville_eq_lem_526 _ _ _ _ (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr j)) (tensor_liouville_eq_lem_614 (h j) Sum.inl)
  refine TensorLiouvilleNs122.mono (tensor_liouville_prop_of_card_sum_lem (B := J) ((hp.mul hz).mul hq)) (le_of_eq ?_) fun x => ?_
  · simp only [Fintype.card_prod]; ring
  · exact sum_prod_eq_zero_lem_4 (J := J) fun j => Φ j x

def CoreArithmeticNs3620 (D i s : ℕ) (Φ : (ι → F) → ConvexMeasureNs1494) : Prop :=
  TensorLiouvilleNs122 s Φ ∧ ∀ y, WittSubspaceNs1200 i (i + 1) (Φ y) ∧ norm_integral_eq_of_measurable_lem D (Φ y) ≤ 2 ^ (2 * s)

omit [Val] in
private lemma sum_le_of_card_lem_8 {κ : Type} [Fintype κ] {f : κ → ConvexMeasureNs1494} {a c : ℕ} (h : ∀ k, norm_integral_eq_of_measurable_lem D (f k) ≤ 2 ^ c)
    (ha : Fintype.card κ ≤ 2 ^ a) : norm_integral_eq_of_measurable_lem D (∑ k, f k) ≤ 2 ^ (a + c) := by
  refine (sum_prod_le_lem_34 _ _).trans ((sum_le_card_nsmul _ _ _ fun k _ => h k).trans ?_)
  rw [nsmul_eq_mul, card_univ, pow_add]
  gcongr
  exact_mod_cast ha

namespace CoreArithmeticNs3620
lemma mono (h : CoreArithmeticNs3620 D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : CoreArithmeticNs3620 D i s' Ψ := by
  refine ⟨TensorLiouvilleNs122.mono h.1 hs e, fun y => ?_⟩
  rw [← e]
  exact ⟨(h.2 y).1, (h.2 y).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩
lemma core_arithmetic_eq_lem_2 {p : (ι → F) → Prop} (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) : CoreArithmeticNs3620 D i s fun x => propIndicator (p x) := by
  refine ⟨h, fun y => ⟨?_, (convex_measure_le_lem_1518 _).trans (one_le_pow₀ one_le_two)⟩⟩
  show WittSubspaceNs1200 i (i + 1) (propIndicator (p y))
  by_cases hp : p y
  · rw [core_arithmetic_eq_zero_lem_194 hp]; simpa using WittSubspaceNs1200.combinatorics_graph_eq_lem_22 (lo := i) (hi := i + 1) 1
  · rw [core_arithmetic_eq_zero_lem_742 hp]; exact WittSubspaceNs1200.mvpoly_poly_eq_lem_20
lemma comp {κ : Type} (h : CoreArithmeticNs3620 D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, LinearRecurrenceNs152 fun x => g x j) :
    CoreArithmeticNs3620 D i s fun x => Φ (g x) :=
  ⟨h.1.comp hg, fun x => h.2 (g x)⟩
lemma mul (h : CoreArithmeticNs3620 D i s Φ) (h' : CoreArithmeticNs3620 D i s' Ψ) : CoreArithmeticNs3620 D i (s + s') fun x => Φ x * Ψ x := by
  refine ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, ?_⟩⟩
  calc norm_integral_eq_of_measurable_lem D (Φ y * Ψ y) ≤ norm_integral_eq_of_measurable_lem D (Φ y) * norm_integral_eq_of_measurable_lem D (Ψ y) := card_le_of_matrix_lem_6
    _ ≤ 2 ^ (2 * s) * 2 ^ (2 * s') := mul_le_mul (h.2 y).2 (h'.2 y).2 (convex_measure_eq_zero_lem_728 _ _) (by positivity)
    _ = 2 ^ (2 * (s + s')) := by rw [mul_add, pow_add]
lemma core_arithmetic_prop_lem_8 [Fintype B] {Φ : (ι ⊕ B → F) → ConvexMeasureNs1494} (h : CoreArithmeticNs3620 D i s Φ) :
    CoreArithmeticNs3620 D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) := by
  refine ⟨tensor_liouville_prop_of_card_sum_lem h.1, fun y => ⟨WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun b _ => (h.2 _).1, ?_⟩⟩
  refine (sum_le_of_card_lem_8 (a := Fintype.card B) (fun b => (h.2 _).2) (by simp)).trans
    (pow_le_pow_right₀ one_le_two (by omega))
lemma sum_eq_lem_52 [Fintype J] {Φ : J → (ι → F) → ConvexMeasureNs1494} (h : ∀ j, CoreArithmeticNs3620 D i s (Φ j)) :
    CoreArithmeticNs3620 D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨sum_eq_lem_1070 fun j => (h j).1, fun y => ⟨WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun j _ => ((h j).2 y).1, ?_⟩⟩
  rcases Nat.eq_zero_or_pos (Fintype.card J) with matrix_eq_zero_lem_168 | matrix_eq_zero_lem_168
  · have := Fintype.card_eq_zero_iff.mp matrix_eq_zero_lem_168
    simp
  refine (sum_le_of_card_lem_8 (a := Fintype.card J) (fun j => ((h j).2 y).2) Nat.lt_two_pow_self.le).trans
    (pow_le_pow_right₀ one_le_two (by nlinarith))
end CoreArithmeticNs3620

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
