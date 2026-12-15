module

public import Proofs.TensorLiouville.PlaquetteModelsCoreArithmeticNs1946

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

namespace TensorLiouvilleNs94

lemma abs_lt_lem_478 (i : ℕ) (σ : SignType) (h : ℤ) : mono i (σ, h) = (σ : ConvexMeasureNs1494) * mono i (1, h) := by
  rcases σ with _ | _ | _ <;> simp [mono]
lemma tensor_liouville_eq_zero_lem_16 (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : ConvexMeasureNs1494) := by
  rw [abs_lt_lem_478, mono, Finsupp.single_zero]; exact mul_one _
lemma tensor_liouville_eq_zero_lem_62 (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by simp [mono]
lemma tensor_liouville_eq_lem_558 (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = propIndicator p * mono i a := by
  by_cases h : p <;> simp [h, tensor_liouville_eq_zero_lem_62]

def TensorLiouvilleNs92 (V : Val) (i : ℕ) {κ : Type} (ψ : (κ → F) → SignType × ℤ) : Prop :=
  ∀ (ι : Type) [Nonempty ι] (g : (ι → F) → κ → F), (∀ k, LinearRecurrenceNs152 (g · k)) → TensorLiouvilleNs122 1 fun x => mono i (ψ (g x))

structure AbsAbsStruct where
  κ : Type
  [fin : Fintype κ]
  ψ : (κ → F) → SignType × ℤ
attribute [instance] AbsAbsStruct.fin

lemma abs_le_lem_804 {M : Type} [Fintype M] [Nonempty M] (hM : card M ≤ 256) (T : M → AbsAbsStruct) {a R : ℕ}
    (ha : ∀ m, card (T m).κ ≤ a) (hR : ∀ m y, |((T m).ψ y).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧
      ∀ (V : Val) (i : ℕ), V.ConvexMeasureNs74 i φ → ∀ m, TensorLiouvilleNs92 V i (T m).ψ := by
  obtain ⟨IsCoreArithmeticExistsPred526⟩ : Nonempty (M ↪ (Fin 8 → F)) := Function.Embedding.nonempty_of_card_le (by simpa using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m =>
    (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  obtain ⟨dec, hd⟩ : ∃ dec : (Fin 8 → F) → M, ∀ m, dec (IsCoreArithmeticExistsPred526 m) = m := ⟨_, Function.leftInverse_invFun IsCoreArithmeticExistsPred526.injective⟩
  refine ⟨fun y => (T (dec fun k => y (Fin.natAdd a k))).ψ fun k => y (Fin.castAdd 8 (e _ k)), fun y => hR _ _,
    fun V i hV m ι _ g hg => ?_⟩
  refine tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.tensor_liouville_eq_lem_910 hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (IsCoreArithmeticExistsPred526 m)) fun k => ?_)
    fun x => ?_
  · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
    · simp only [Function.extend_def]
      exact LinearRecurrenceNs152.linear_recurrence_prop_lem (fun _ => hg _) fun _ => LinearRecurrenceNs152.const _
    · exact LinearRecurrenceNs152.const _
  · have key : ∀ m', m' = m → (T m).ψ (g x) = (T m').ψ fun k =>
        Fin.append (Function.extend (e m) (g x) 0) (IsCoreArithmeticExistsPred526 m) (Fin.castAdd 8 (e m' k)) := by
      rintro _ rfl
      simp only [Fin.append_left, (e _).injective.extend_apply]
    exact congrArg _ (key _ (by simp only [Fin.append_right, hd]))

def matrix_linear_prop_lem_2 {MatrixLinearNs1998 E : Type} (f : (MatrixLinearNs1998 → F) → E → F) (y : MatrixLinearNs1998 ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma tensor_liouville_eq_zero_lem_30 {MatrixLinearNs1998 E : Type} (f : (MatrixLinearNs1998 → F) → E → F) (y : MatrixLinearNs1998 ⊕ E → F) : (matrix_linear_prop_lem_2 f y).2 = 0 := by
  unfold matrix_linear_prop_lem_2; split_ifs <;> rfl
lemma tensor_liouville_eq_lem_848 {MatrixLinearNs1998 E : Type} (i : ℕ) (f : (MatrixLinearNs1998 → F) → E → F) (c : MatrixLinearNs1998 → F) (a : E → F) :
    mono i (matrix_linear_prop_lem_2 f (Sum.elim c a)) = propIndicator (a = f c) :=
  (tensor_liouville_eq_lem_558 ..).trans (by rw [tensor_liouville_eq_zero_lem_16]; exact mul_one _)

variable [V : Val] {ι MatrixLinearNs1998 E IsCoreArithmeticEqPred2670 J : Type} {s i : ℕ}

lemma tensor_liouville_eq_lem_682 [Nonempty ι] [Fintype IsCoreArithmeticEqPred2670] [Fintype E] {f : (MatrixLinearNs1998 → F) → E → F} (hf : TensorLiouvilleNs92 V i (matrix_linear_prop_lem_2 f))
    {cd : (ι → F) → IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F} (hc : ∀ b k, LinearRecurrenceNs152 (cd · b k)) {Φ : (ι ⊕ IsCoreArithmeticEqPred2670 × E → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) :
    TensorLiouvilleNs122 (card (IsCoreArithmeticEqPred2670 × E) + (card IsCoreArithmeticEqPred2670 + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have h1 := card_prod_eq_lem_10 fun b : IsCoreArithmeticEqPred2670 => hf (ι ⊕ IsCoreArithmeticEqPred2670 × E)
    (fun x => Sum.elim (cd (fun j => x (.inl j)) b) fun k => x (.inr (b, k)))
    (by rintro (k | k); exacts [(hc b k).core_arithmetic_eq_lem_22754 Sum.inl, LinearRecurrenceNs152.polynomialRingsDef_42 _])
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_prop_of_card_sum_lem (h1.mul h)) (by simp)) fun x => ?_
  simp only [tensor_liouville_eq_lem_848, Sum.elim_inl, Sum.elim_inr, prod_eq_lem_438]
  rw [← sum_exists_lem_338 (fun p : IsCoreArithmeticEqPred2670 × E => f (cd x p.1) p.2) fun a => Φ (Sum.elim x a)]
  refine sum_congr rfl fun a _ => ?_
  simp only [funext_iff, Prod.forall]

lemma tensor_liouville_eq_lem_28 [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (Q : ℕ → Prop) :
    TensorLiouvilleNs122 (4000 * (card J + 1)) fun x => propIndicator (Q (wt (a x))) := by
  have h1 : card J < 2 ^ (Nat.log 2 (card J) + 1) := Nat.lt_pow_succ_log_self one_lt_two _
  have h2 : 2 ^ (Nat.log 2 (card J) + 1) ≤ 2 * card J + 2 := by
    rcases (card J).eq_zero_or_pos with h | h
    · simp [h]
    · have := Nat.pow_log_le_self 2 h.ne'
      rw [pow_succ]; omega
  have h3 : Nat.log 2 (card J) ≤ card J := Nat.log_le_self _ _
  generalize Nat.log 2 (card J) = l at h1 h2 h3
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_22002 (w := l + 1) (fun j => (ha j).core_arithmetic_eq_lem_22754 Sum.inl) fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr k))
    (core_arithmetic_prop_lem_2562 (fun k => LinearRecurrenceNs152.polynomialRingsDef_42 (.inr k)) fun o => propIndicator (Q (matrixDef_726 o)))) (fun x => normDef_18 (l + 1) (wt (a x))) fun x o => ?_)
    (by simp only [Fintype.card_fin]; omega)
  simp only [Sum.elim_inl, Sum.elim_inr]
  refine ⟨fun h => ⟨core_arithmetic_eq_lem_9354 h.1, h.1 ▸ h.2⟩, ?_⟩
  rintro ⟨rfl, h⟩
  have : matrixDef_726 (normDef_18 (l + 1) (wt (a x))) = wt (a x) := abs_le_lem_134 ((card_le_univ _).trans_lt h1)
  exact ⟨this, this.symm ▸ h⟩

lemma tensor_liouville_eq_lem_934 [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, LinearRecurrenceNs152 (act · j)) (core_arithmetic_eq_lem_15176 : ∀ j, LinearRecurrenceNs152 (val · j))
    (ho : ∀ j, LinearRecurrenceNs152 (out · j)) : TensorLiouvilleNs122 (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      propIndicator (∀ o, out x o = convexMeasureDef_48 (act x · = 1) (val x) (ε o)) := by
  refine tensor_liouville_eq_lem_960 (tensor_liouville_eq_lem_548 (tensor_liouville_eq_lem_704 ι J Unit σ N act (fun x j _ => val x j) (fun x k _ => out x (ε.symm k)) h ha
    (fun j _ => core_arithmetic_eq_lem_15176 j) fun j _ => ho _) ?_) fun x => core_arithmetic_eq_lem_7614 ?_
  · rw [pow_succ' (σ + 2) 2]
    rw [mul_assoc (10 ^ 5 * (card J + N)), Fintype.card_unit]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2))
  · simp only [funext_iff, core_arithmetic_iff_lem_356, ε.surjective.forall, Equiv.symm_apply_apply, forall_const]

omit V in
lemma tensor_liouville_iff_lem_42 [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : convexMeasureDef_48 (a · = 1) v n = 0 :=
  @tensor_liouville_eq_zero_of_abs_lem_2 Val.witt_subspace_exists_lem_2 _ _ _ _ _ _ _ (by unfold wt at h; convert h)

omit V in
lemma tensor_liouville_iff_lem_40 [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, convexMeasureDef_48 (a · = 1) v (ε o) = convexMeasureDef_48 (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun h j hj => ?_, fun h o => by rw [@core_arithmetic_eq_lem_14994 Val.witt_subspace_exists_lem_2 _ _ (a · = 1) _ _ h]⟩
  have := h (ε.symm ⟨artinGaloisDef_56 (a · = 1) j, (@abs_lt_lem_484 Val.witt_subspace_exists_lem_2 _ _ (a · = 1) _ hj).trans_le (by unfold wt at hS; convert hS)⟩)
  simpa only [Equiv.apply_symm_apply, @tensor_liouville_exists_lem_44 Val.witt_subspace_exists_lem_2 _ _ _ _ (a · = 1) _ _ hj] using this

end TensorLiouvilleNs94
end
end PlacedTensorLiouville.PlaquetteModels
