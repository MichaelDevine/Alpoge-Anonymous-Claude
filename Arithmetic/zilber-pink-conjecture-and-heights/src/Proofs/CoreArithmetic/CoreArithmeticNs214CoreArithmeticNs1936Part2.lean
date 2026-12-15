module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2

@[expose] public section

namespace PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
open Finset CombinatoricsGraphNs1028 Classical
open TensorSpectrum (BitHypercube)
open W (F)
open Comp (LinearRecurrenceNs152 matrixDef_726 normDef_18 abs_le_lem_134 sum_lt_lem_102 inj_eq_lem_192 inj_sum_eq_lem_4)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable [Val] {ι κ : Type} {D j l s s' : ℕ}

def CoreArithmeticNs1936 (D j s : ℕ) (f : (ι → ArtinGaloisJoinNs l) → ConvexMeasureNs1494) : Prop :=
  ArtinGaloisNs444 s f ∧ ∀ a, WittSubspaceNs1200 j (j + 1) (f a) ∧ norm_integral_eq_of_measurable_lem D (f a) ≤ 2 ^ (2 * s)

def CoreArithmeticNs1582 (g : (ι → ArtinGaloisJoinNs l) → ArtinGaloisJoinNs l) : Prop := ∃ r : Option ι, ∀ x, g x = r.elim 0 x

omit [Val] in
lemma CoreArithmeticNs1582.polynomialRingsDef_42 (i : ι) : CoreArithmeticNs1582 fun x : ι → ArtinGaloisJoinNs l => x i :=
  ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma CoreArithmeticNs1582.opt (o : Option κ) (r : κ → ι) : CoreArithmeticNs1582 fun x : ι → ArtinGaloisJoinNs l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

private lemma prod_le_lem_246 {D s : ℕ} {J : Type} [Fintype J] {f : J → ConvexMeasureNs1494} (h : ∀ c, norm_integral_eq_of_measurable_lem D (f c) ≤ 2 ^ (2 * s)) :
    norm_integral_eq_of_measurable_lem D (∏ c, f c) ≤ 2 ^ (2 * (card J * s)) :=
  (abs_prod_le_lem_24 _ _).trans <| (prod_le_prod₀ (fun c _ => convex_measure_eq_zero_lem_728 _ _) fun c _ => h c).trans <| by
    rw [prod_const, card_univ, ← pow_mul]; ring_nf; rfl

private lemma sum_le_of_card_lem_8 {D k m : ℕ} {B : Type} [Fintype B] {f : B → ConvexMeasureNs1494} (hc : card B ≤ 2 ^ k)
    (h : ∀ b, norm_integral_eq_of_measurable_lem D (f b) ≤ 2 ^ m) : norm_integral_eq_of_measurable_lem D (∑ b, f b) ≤ 2 ^ (k + m) :=
  (sum_prod_le_lem_34 _ _).trans <| (sum_le_card_nsmul _ _ _ fun b _ => h b).trans <| by
    rw [nsmul_eq_mul, card_univ, pow_add]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma sum_eq_lem_1022 {J : Type} [Fintype J] {Φ : J → (ι → F) → ConvexMeasureNs1494} (h : ∀ c, TensorLiouvilleNs122 s (Φ c)) :
    TensorLiouvilleNs122 (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have hg : ∀ c, TensorLiouvilleNs122 (10 * s) fun z : ι ⊕ J → F => if z (.inr c) = 1 then Φ c (fun i => z (.inl i)) else 1 :=
    fun c => tensor_liouville_eq_lem_526 _ _ _ _ ⟨.inr c, id, fun _ => rfl⟩ (tensor_liouville_eq_lem_614 (h c) Sum.inl)
  have hb := tensor_liouville_eq_lem_614 (tensor_liouville_prop_lem_96 J fun b => propIndicator (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  refine tensor_liouville_eq_lem_960 (tensor_liouville_prop_of_card_sum_lem (hb.mul (card_prod_eq_lem_10 hg))) fun x => Fintype.sum_of_injective (fun c => Pi.single c 1)
    (fun c c' e => by_contra fun hc => by simpa [Pi.single_apply, Ne.symm hc] using congrFun e c') _ _ (fun b hb => ?_) fun c => ?_
  · rw [core_arithmetic_eq_zero_lem_742 fun ⟨c, e⟩ => hb ⟨c, e.symm⟩, zero_mul]
  · rw [core_arithmetic_eq_zero_lem_194 ⟨c, rfl⟩, one_mul, prod_eq_single c (fun c' _ hc => by simp [hc]) (by simp)]
    simp

namespace CoreArithmeticNs1936
variable {f g : (ι → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}

lemma mono (h : CoreArithmeticNs1936 D j s f) (hs : s ≤ s') : CoreArithmeticNs1936 D j s' f :=
  ⟨tensor_liouville_eq_lem_548 h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : CoreArithmeticNs1936 D j s f) (e : ∀ a, g a = f a) : CoreArithmeticNs1936 D j s g :=
  ⟨tensor_liouville_eq_lem_960 h.1 fun _ => e _, fun a => e a ▸ h.2 a⟩

lemma comp [Nonempty κ] (h : CoreArithmeticNs1936 D j s f) {t : (κ → ArtinGaloisJoinNs l) → ι → ArtinGaloisJoinNs l} (ht : ∀ i, CoreArithmeticNs1582 (t · i)) :
    CoreArithmeticNs1936 D j s fun x => f (t x) := by
  refine ⟨h.1.comp (g := fun y tensorLiouvilleDef_126 => t (fun k p => y (k, p)) tensorLiouvilleDef_126.1 tensorLiouvilleDef_126.2) fun tensorLiouvilleDef_126 => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht tensorLiouvilleDef_126.1
  cases r with
  | none => exact ⟨(Classical.arbitrary κ, tensorLiouvilleDef_126.2), fun _ => 0, fun y => by simp [hr]⟩
  | some k => exact ⟨(k, tensorLiouvilleDef_126.2), id, fun y => by simp [hr]⟩

lemma sum_prod_mem_of_mvpoly_poly_lem {J : Type} [Fintype J] {f : J → (ι → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : ∀ c, CoreArithmeticNs1936 D j s (f c)) :
    CoreArithmeticNs1936 D j (card J * s) fun x => ∏ c, f c x :=
  ⟨card_prod_eq_lem_10 fun c => (h c).1, fun a => ⟨WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun c _ => ((h c).2 a).1, prod_le_lem_246 fun c => ((h c).2 a).2⟩⟩

lemma core_arithmetic_prop_lem_8 {B : Type} [Fintype B] {f : (ι ⊕ B → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : CoreArithmeticNs1936 D j s f) :
    CoreArithmeticNs1936 D j (card B * 2 ^ l + s) fun x => ∑ b : B → ArtinGaloisJoinNs l, f (Sum.elim x b) := by
  have hc : card (B × BitHypercube l) = card B * 2 ^ l := by simp
  have hr := tensor_liouville_eq_lem_614 h.1 fun tensorLiouvilleDef_126 : (ι ⊕ B) × BitHypercube l =>
    (tensorLiouvilleDef_126.1.elim (fun i => .inl (i, tensorLiouvilleDef_126.2)) fun b => .inr (b, tensorLiouvilleDef_126.2) : ι × BitHypercube l ⊕ B × BitHypercube l)
  refine ⟨tensor_liouville_eq_lem_960 (hc ▸ tensor_liouville_prop_of_card_sum_lem hr) fun y => Fintype.sum_equiv (Equiv.curry _ _ _).symm _ _ fun b => ?_,
    fun a => ⟨WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun b _ => (h.2 _).1, ?_⟩⟩
  · congr 1; funext i p; cases i <;> rfl
  · refine (sum_le_of_card_lem_8 (k := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) fun b => (h.2 _).2).trans
      (pow_le_pow_right₀ one_le_two (by nlinarith [Nat.zero_le (card B * 2 ^ l)]))

lemma add {J : Type} [Fintype J] {f : J → (ι → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : ∀ c, CoreArithmeticNs1936 D j s (f c)) :
    CoreArithmeticNs1936 D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨sum_eq_lem_1022 fun c => (h c).1, fun a => ⟨WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with matrix_eq_zero_lem_168 | matrix_eq_zero_lem_168
  · simp
  · have : 10 * s ≤ card J * (10 * s) := Nat.le_mul_of_pos_left _ Fintype.card_pos
    exact (sum_le_of_card_lem_8 Nat.lt_two_pow_self.le fun c => ((h c).2 a).2).trans
      (pow_le_pow_right₀ one_le_two (by generalize card J * (10 * s) = X at *; omega))

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    CoreArithmeticNs1936 D j (card J * 2 ^ l) fun x : ι → ArtinGaloisJoinNs l => propIndicator (∀ c, x (a c) = x (b c)) := by
  refine ⟨TensorLiouvilleNs122.mono (card_eq_lem_458 fun c => card_eq_lem_458 fun p : BitHypercube l => tensor_liouville_eq_lem_718 (f := fun y => y (a c, p)) (g := fun y => y (b c, p)) (k := fun y => y (a c, p))
      ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ ⟨_, id, fun _ => rfl⟩ fun u v _ => u = v) (by simp)
      fun y => core_arithmetic_eq_lem_7614 (by simp [funext_iff]), fun x => ⟨TensorLiouvilleNs178.tensor_liouville_eq_lem (by tac_step_10), (convex_measure_le_lem_1518 _).trans (one_le_pow₀ one_le_two)⟩⟩

end CoreArithmeticNs1936

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
