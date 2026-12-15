module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132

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
lemma CoreArithmeticNs1582.polynomialRingsDef_42 (i : ι) : CoreArithmeticNs1582 fun x : ι → ArtinGaloisJoinNs l => x i := ⟨some i, fun _ => rfl⟩
omit [Val] in
lemma CoreArithmeticNs1582.opt (o : Option κ) (r : κ → ι) : CoreArithmeticNs1582 fun x : ι → ArtinGaloisJoinNs l => o.elim 0 fun k => x (r k) :=
  ⟨o.map r, fun _ => by cases o <;> rfl⟩

lemma sum_eq_lem_1022 {J : Type} [Fintype J] {Φ : J → (ι → F) → ConvexMeasureNs1494} (h : ∀ c, TensorLiouvilleNs122 s (Φ c)) :
    TensorLiouvilleNs122 (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, Φ c x := by
  have h_exists_hyp_350 := tensor_liouville_eq_lem_614 (tensor_liouville_prop_lem_96 J fun b => propIndicator (∃ c, b = Pi.single c 1)) (Sum.inr : J → ι ⊕ J)
  have gate := card_prod_eq_lem_10 fun c => tensor_liouville_eq_lem_526 _ _ _ _ (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr c : ι ⊕ J)) (tensor_liouville_eq_lem_614 (h c) Sum.inl)
  refine tensor_liouville_eq_lem_960 (tensor_liouville_prop_of_card_sum_lem (h_exists_hyp_350.mul gate)) fun x => ?_
  refine Fintype.sum_of_injective (fun c => Pi.single c (1 : F)) (fun c c' e => ?_) _ _ (fun b hb => ?_) fun c => ?_
  · by_contra coeff_ne_zero_of_val_lem
    simpa [coeff_ne_zero_of_val_lem] using congrFun e c
  · exact mul_eq_zero_of_left (core_arithmetic_eq_zero_lem_742 fun ⟨c, e⟩ => hb ⟨c, e.symm⟩) _
  · rw [core_arithmetic_eq_zero_lem_194 ⟨c, rfl⟩, one_mul, Fintype.prod_eq_single c fun c' hc => by simp [hc]]
    simp

namespace CoreArithmeticNs1936
variable {f g : (ι → ArtinGaloisJoinNs l) → ConvexMeasureNs1494}

lemma mono (h : CoreArithmeticNs1936 D j s f) (hs : s ≤ s') : CoreArithmeticNs1936 D j s' f :=
  ⟨tensor_liouville_eq_lem_548 h.1 hs, fun a => ⟨(h.2 a).1, (h.2 a).2.trans (pow_le_pow_right₀ one_le_two (by omega))⟩⟩

lemma congr (h : CoreArithmeticNs1936 D j s f) (e : ∀ a, g a = f a) : CoreArithmeticNs1936 D j s g := by rwa [funext e]

lemma comp [Nonempty κ] (h : CoreArithmeticNs1936 D j s f) {t : (κ → ArtinGaloisJoinNs l) → ι → ArtinGaloisJoinNs l} (ht : ∀ i, CoreArithmeticNs1582 (t · i)) :
    CoreArithmeticNs1936 D j s fun x => f (t x) := by
  refine ⟨TensorLiouvilleNs122.comp h.1 (g := fun x q => t (fun k p => x (k, p)) q.1 q.2) fun q => ?_, fun a => h.2 _⟩
  obtain ⟨r, hr⟩ := ht q.1
  simp only [hr]
  cases r with
  | none => exact LinearRecurrenceNs152.const 0
  | some k => exact LinearRecurrenceNs152.polynomialRingsDef_42 (k, q.2)

lemma sum_prod_mem_of_mvpoly_poly_lem {J : Type} [Fintype J] {f : J → (ι → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : ∀ c, CoreArithmeticNs1936 D j s (f c)) :
    CoreArithmeticNs1936 D j (card J * s) fun x => ∏ c, f c x := by
  refine ⟨card_prod_eq_lem_10 fun c => (h c).1, fun a => ⟨WittSubspaceNs1200.sum_prod_mem_of_mvpoly_poly_lem fun c _ => ((h c).2 a).1, (abs_prod_le_lem_24 ..).trans ?_⟩⟩
  refine (prod_le_prod₀ (fun c _ => convex_measure_eq_zero_lem_728 ..) fun c _ => ((h c).2 a).2).trans_eq ?_
  rw [prod_const, ← pow_mul, card_univ]
  congr 1; ring

private lemma sum_le_lem_728 {J : Type} [Fintype J] {w : J → ConvexMeasureNs1494} {n : ℕ} (matrix_eq_zero_lem_168 : card J ≤ 2 ^ n)
    (h : ∀ c, norm_integral_eq_of_measurable_lem D (w c) ≤ 2 ^ (2 * s)) (hs : n + 2 * s ≤ 2 * s') : norm_integral_eq_of_measurable_lem D (∑ c, w c) ≤ 2 ^ (2 * s') := by
  refine (sum_prod_le_lem_34 ..).trans ((sum_le_card_nsmul _ _ _ fun c _ => h c).trans ?_)
  have hJ' : (card J : ℝ) ≤ 2 ^ n := by exact_mod_cast matrix_eq_zero_lem_168
  rw [card_univ, nsmul_eq_mul]
  calc _ ≤ (2 : ℝ) ^ n * 2 ^ (2 * s) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ one_le_two hs

lemma core_arithmetic_prop_lem_8 {B : Type} [Fintype B] {f : (ι ⊕ B → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : CoreArithmeticNs1936 D j s f) :
    CoreArithmeticNs1936 D j (card B * 2 ^ l + s) fun x => ∑ b : B → ArtinGaloisJoinNs l, f (Sum.elim x b) := by
  refine ⟨?_, fun a => ⟨WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun b _ => (h.2 _).1,
    sum_le_lem_728 (n := card B * 2 ^ l) (by simp [← pow_mul, mul_comm]) (fun b => (h.2 _).2) (by omega)⟩⟩
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem (B := B × BitHypercube l) (tensor_liouville_eq_lem_614 h.1
    fun y => y.1.elim (fun i => .inl (i, y.2)) fun b => .inr (b, y.2))) (by simp)) fun x => ?_
  refine ((Equiv.curry B (BitHypercube l) F).sum_comp _).symm.trans (sum_congr rfl fun u _ => congrArg _ ?_)
  ext (i | i) <;> rfl

lemma add {J : Type} [Fintype J] {f : J → (ι → ArtinGaloisJoinNs l) → ConvexMeasureNs1494} (h : ∀ c, CoreArithmeticNs1936 D j s (f c)) :
    CoreArithmeticNs1936 D j (card J + (8 * 2 ^ card J + card J * (10 * s))) fun x => ∑ c, f c x := by
  refine ⟨sum_eq_lem_1022 fun c => (h c).1, fun a => ⟨WittSubspaceNs1200.core_arithmetic_prop_lem_8 fun c _ => ((h c).2 a).1, ?_⟩⟩
  rcases isEmpty_or_nonempty J with _ | _
  · simp
  have := Nat.mul_le_mul_right (10 * s) (Fintype.card_pos (α := J))
  exact sum_le_lem_728 Nat.lt_two_pow_self.le (fun c => ((h c).2 a).2) (by omega)

lemma eq {J : Type} [Fintype J] (a b : J → ι) :
    CoreArithmeticNs1936 D j (card J * 2 ^ l) fun x : ι → ArtinGaloisJoinNs l => propIndicator (∀ c, x (a c) = x (b c)) := by
  refine ⟨?_, fun x => ⟨(TensorLiouvilleNs178.propIndicator _).tensor_liouville_eq_lem, (convex_measure_le_lem_1518 _).trans (one_le_pow₀ one_le_two)⟩⟩
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (card_eq_lem_458 fun c => card_eq_lem_458 fun p : BitHypercube l => tensor_liouville_eq_lem_718 (LinearRecurrenceNs152.polynomialRingsDef_42 (a c, p)) (LinearRecurrenceNs152.polynomialRingsDef_42 (b c, p))
    (LinearRecurrenceNs152.polynomialRingsDef_42 (a c, p)) fun u v _ => u = v) (by simp)) fun x => core_arithmetic_eq_lem_7614 ?_
  simp only [funext_iff]

end CoreArithmeticNs1936

end
end PlacedTensorLiouville.PlaquetteModels.CoreArithmeticNs214
