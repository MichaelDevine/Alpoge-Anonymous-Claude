module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132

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
  have v : LinearRecurrenceNs152 fun x : ι ⊕ Unit → F => x (.inr ()) := .polynomialRingsDef_42 _
  refine (tensor_liouville_prop_of_card_sum_lem (core_arithmetic_eq_lem_6644 v (tensor_liouville_eq_lem_76 (s := 0)) ((TensorLiouvilleNs122.val v v v fun _ _ _ => -1).mul (tensor_liouville_eq_lem_614 h .inl)))).mono
    (by simp; omega) fun x => ?_
  rw [sum_eq_lem_2472]
  by_cases q : p x <;> simp [q]

lemma sum_prod_eq_zero_lem_4 [Fintype J] (f : J → ConvexMeasureNs1494) :
    ∑ e : J → F, propIndicator (∀ q : J × J, q.1 ≠ q.2 → e q.1 = 1 → e q.2 = 0) * propIndicator (¬ ∀ j, e j = 0) *
      ∏ j, (if e j = 1 then f j else 1) = ∑ j, f j := by
  have one : ∀ p : Prop, (propIndicator p : F) = 1 ↔ p := fun p => by by_cases q : p <;> simp [q]
  refine (Fintype.sum_of_injective (fun j k => (propIndicator (k = j) : F)) (fun j j' h => ?_) _ _ (fun e he => ?_)
    fun j => ?_).symm
  · exact (one _).1 ((congrFun h j).symm.trans (core_arithmetic_eq_zero_lem_194 rfl))
  · by_contra coeff_ne_zero_of_val_lem
    have h1 := prod_eq_lem_388 (left_ne_zero_of_mul (left_ne_zero_of_mul coeff_ne_zero_of_val_lem))
    obtain ⟨j, hj⟩ := not_forall.1 (prod_eq_lem_388 (right_ne_zero_of_mul (left_ne_zero_of_mul coeff_ne_zero_of_val_lem)))
    have hj := (core_arithmetic_eq_zero_lem_560 _).resolve_left hj
    refine he ⟨j, funext fun k => ?_⟩
    beta_reduce
    by_cases q : k = j
    · rw [core_arithmetic_eq_zero_lem_194 q, q, hj]
    · rw [core_arithmetic_eq_zero_lem_742 q, h1 (j, k) (Ne.symm q) hj]
  · rw [core_arithmetic_eq_zero_lem_194, core_arithmetic_eq_zero_lem_194, one_mul, one_mul]
    · simp only [one, prod_ite_eq', mem_univ, ite_true]
    · exact fun h => one_ne_zero ((core_arithmetic_eq_zero_lem_194 rfl).symm.trans (h j))
    · exact fun q h1 h2 => core_arithmetic_eq_zero_lem_742 fun h3 => h1 (((one _).1 h2).trans h3.symm)

lemma sum_eq_lem_1070 [Fintype J] {Φ : J → (ι → F) → ConvexMeasureNs1494} (h : ∀ j, TensorLiouvilleNs122 s (Φ j)) :
    TensorLiouvilleNs122 (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  have v : ∀ j, LinearRecurrenceNs152 fun x : ι ⊕ J → F => x (.inr j) := fun j => .polynomialRingsDef_42 _
  refine (tensor_liouville_prop_of_card_sum_lem (((card_eq_lem_458 fun q : J × J => tensor_liouville_eq_lem_718 (v q.1) (v q.2) (v q.2) fun a b _ => q.1 ≠ q.2 → a = 1 → b = 0).mul
    (core_arithmetic_eq_lem_17780 (card_eq_lem_458 fun j => tensor_liouville_eq_lem_718 (v j) (v j) (v j) fun a _ _ => a = 0))).mul
    (card_prod_eq_lem_10 fun j => tensor_liouville_eq_lem_526 _ _ _ _ (v j) (tensor_liouville_eq_lem_614 (h j) .inl)))).mono (le_of_eq (by simp; ring)) fun x => ?_
  exact sum_prod_eq_zero_lem_4 fun j => Φ j x

def CoreArithmeticNs3620 (D i s : ℕ) (Φ : (ι → F) → ConvexMeasureNs1494) : Prop :=
  TensorLiouvilleNs122 s Φ ∧ ∀ y, WittSubspaceNs1200 i (i + 1) (Φ y) ∧ norm_integral_eq_of_measurable_lem D (Φ y) ≤ 2 ^ (2 * s)

namespace CoreArithmeticNs3620
lemma mono (h : CoreArithmeticNs3620 D i s Φ) (hs : s ≤ s') (e : ∀ x, Φ x = Ψ x) : CoreArithmeticNs3620 D i s' Ψ :=
  ⟨h.1.mono hs e, fun y => e y ▸ ⟨(h.2 y).1, (h.2 y).2.trans (by gcongr; norm_num)⟩⟩
lemma core_arithmetic_eq_lem_2 {p : (ι → F) → Prop} (h : TensorLiouvilleNs122 s fun x => propIndicator (p x)) : CoreArithmeticNs3620 D i s fun x => propIndicator (p x) :=
  ⟨h, fun _ => ⟨(TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem, (convex_measure_le_lem_1518 _).trans (one_le_pow₀ one_le_two)⟩⟩
lemma comp {κ : Type} (h : CoreArithmeticNs3620 D i s Φ) {g : (κ → F) → ι → F} (hg : ∀ j, LinearRecurrenceNs152 fun x => g x j) :
    CoreArithmeticNs3620 D i s fun x => Φ (g x) := ⟨h.1.comp hg, fun _ => h.2 _⟩
lemma mul (h : CoreArithmeticNs3620 D i s Φ) (h' : CoreArithmeticNs3620 D i s' Ψ) : CoreArithmeticNs3620 D i (s + s') fun x => Φ x * Ψ x :=
  ⟨h.1.mul h'.1, fun y => ⟨(h.2 y).1.mul (h'.2 y).1, card_le_of_matrix_lem_6.trans (by
    rw [mul_add, pow_add]
    exact mul_le_mul (h.2 y).2 (h'.2 y).2 (convex_measure_eq_zero_lem_728 ..) (by positivity))⟩⟩
omit [Val] in
private lemma sum_le_lem_728 [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {f : J → ConvexMeasureNs1494} (h : ∀ j, norm_integral_eq_of_measurable_lem D (f j) ≤ 2 ^ s)
    (hs : n + s ≤ s') : norm_integral_eq_of_measurable_lem D (∑ j, f j) ≤ 2 ^ s' :=
  calc norm_integral_eq_of_measurable_lem D (∑ j, f j) ≤ card J * 2 ^ s := (sum_prod_le_lem_34 ..).trans
        ((sum_le_card_nsmul _ _ _ fun j _ => h j).trans_eq (by simp))
    _ ≤ 2 ^ n * 2 ^ s := by gcongr; exact_mod_cast hn
    _ ≤ 2 ^ s' := by rw [← pow_add]; gcongr; norm_num
lemma core_arithmetic_prop_lem_8 [Fintype B] {Φ : (ι ⊕ B → F) → ConvexMeasureNs1494} (h : CoreArithmeticNs3620 D i s Φ) :
    CoreArithmeticNs3620 D i (card B + s) fun x => ∑ b : B → F, Φ (Sum.elim x b) :=
  ⟨h.1.core_arithmetic_prop_lem_8, fun _ => ⟨WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun _ _ => (h.2 _).1,
    sum_le_lem_728 (n := card B) (by simp) (fun _ => (h.2 _).2) (by omega)⟩⟩
lemma sum_eq_lem_52 [Fintype J] {Φ : J → (ι → F) → ConvexMeasureNs1494} (h : ∀ j, CoreArithmeticNs3620 D i s (Φ j)) :
    CoreArithmeticNs3620 D i (card J * (card J + 11 + 10 * s) + 11) fun x => ∑ j, Φ j x := by
  refine ⟨sum_eq_lem_1070 fun j => (h j).1, fun _ => ⟨WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun j _ => ((h j).2 _).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with q | q
  · simp
  · exact sum_le_lem_728 (n := card J) Nat.lt_two_pow_self.le (fun j => ((h j).2 _).2)
      (by nlinarith [Fintype.card_pos (α := J)])
end CoreArithmeticNs3620

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs2606
