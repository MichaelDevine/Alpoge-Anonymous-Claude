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
  cases σ <;> simp [mono, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def]
lemma tensor_liouville_eq_zero_lem_16 (i : ℕ) (σ : SignType) : mono i (σ, 0) = (σ : ConvexMeasureNs1494) := by
  cases σ <;> simp [mono, AddMonoidAlgebra.one_def]
lemma tensor_liouville_eq_zero_lem_62 (i : ℕ) (h : ℤ) : mono i (0, h) = 0 := by
  simp [mono]
lemma tensor_liouville_eq_lem_558 (i : ℕ) (p : Prop) {_ : Decidable p} (a : SignType × ℤ) :
    mono i (if p then a else (0, 0)) = propIndicator p * mono i a := by
  by_cases hp : p <;> simp [hp, core_arithmetic_eq_zero_lem_194, core_arithmetic_eq_zero_lem_742, tensor_liouville_eq_zero_lem_62]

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
  obtain ⟨IsCoreArithmeticExistsPred526⟩ : Nonempty (M ↪ (Fin 8 → F)) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Fintype.card_fun, ZMod.card] using hM)
  have e : ∀ m, (T m).κ ↪ Fin a := fun m => (Function.Embedding.nonempty_of_card_le (by simpa using ha m)).some
  refine ⟨fun y => (T (Function.invFun IsCoreArithmeticExistsPred526 fun j => y (Fin.natAdd a j))).ψ fun k =>
    y (Fin.castAdd 8 (e (Function.invFun IsCoreArithmeticExistsPred526 fun j => y (Fin.natAdd a j)) k)), fun y => hR _ _, ?_⟩
  intro V i hV m ι _ g hg
  refine tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.tensor_liouville_eq_lem_910 (V₀ := V) hV (g := fun x => Fin.append (Function.extend (e m) (g x) 0) (IsCoreArithmeticExistsPred526 m)) ?_)
    fun x => ?_
  · intro k
    induction k using Fin.addCases with
    | left j =>
      simp only [Fin.append_left]
      by_cases hj : ∃ k', e m k' = j
      · obtain ⟨k', rfl⟩ := hj
        simpa [(e m).injective.extend_apply] using hg k'
      · have : (fun x => Function.extend (e m) (g x) 0 j) = fun _ => 0 :=
          funext fun x => by rw [Function.extend_apply' _ _ _ hj]; rfl
        rw [this]; exact LinearRecurrenceNs152.const 0
    | right j => simpa [Fin.append_right] using LinearRecurrenceNs152.const (ι := ι) (IsCoreArithmeticExistsPred526 m j)
  · have hd : (Function.invFun IsCoreArithmeticExistsPred526 fun j => Fin.append (Function.extend (e m) (g x) 0) (IsCoreArithmeticExistsPred526 m) (Fin.natAdd a j)) = m := by
      simp only [Fin.append_right]; exact Function.leftInverse_invFun IsCoreArithmeticExistsPred526.injective m
    have key : ∀ m', m' = m → (T m').ψ (fun k => Fin.append (Function.extend (e m) (g x) 0) (IsCoreArithmeticExistsPred526 m)
        (Fin.castAdd 8 (e m' k))) = (T m).ψ (g x) := by
      rintro _ rfl; congr 1; funext k; rw [Fin.append_left]; exact (e _).injective.extend_apply _ _ _
    exact (congrArg (mono i) (key _ hd)).symm

def matrix_linear_prop_lem_2 {MatrixLinearNs1998 E : Type} (f : (MatrixLinearNs1998 → F) → E → F) (y : MatrixLinearNs1998 ⊕ E → F) : SignType × ℤ :=
  if (fun k => y (.inr k)) = f fun k => y (.inl k) then (1, 0) else (0, 0)
lemma tensor_liouville_eq_zero_lem_30 {MatrixLinearNs1998 E : Type} (f : (MatrixLinearNs1998 → F) → E → F) (y : MatrixLinearNs1998 ⊕ E → F) : (matrix_linear_prop_lem_2 f y).2 = 0 := by
  unfold matrix_linear_prop_lem_2; split_ifs <;> rfl
lemma tensor_liouville_eq_lem_848 {MatrixLinearNs1998 E : Type} (i : ℕ) (f : (MatrixLinearNs1998 → F) → E → F) (c : MatrixLinearNs1998 → F) (a : E → F) :
    mono i (matrix_linear_prop_lem_2 f (Sum.elim c a)) = propIndicator (a = f c) := by
  by_cases h : a = f c <;> simp [matrix_linear_prop_lem_2, h, core_arithmetic_eq_zero_lem_194, core_arithmetic_eq_zero_lem_742, tensor_liouville_eq_zero_lem_16]

variable [V : Val] {ι MatrixLinearNs1998 E IsCoreArithmeticEqPred2670 J : Type} {s i : ℕ}

lemma tensor_liouville_eq_lem_682 [Nonempty ι] [Fintype IsCoreArithmeticEqPred2670] [Fintype E] {f : (MatrixLinearNs1998 → F) → E → F} (hf : TensorLiouvilleNs92 V i (matrix_linear_prop_lem_2 f))
    {cd : (ι → F) → IsCoreArithmeticEqPred2670 → MatrixLinearNs1998 → F} (hc : ∀ b k, LinearRecurrenceNs152 (cd · b k)) {Φ : (ι ⊕ IsCoreArithmeticEqPred2670 × E → F) → ConvexMeasureNs1494} (h : TensorLiouvilleNs122 s Φ) :
    TensorLiouvilleNs122 (card (IsCoreArithmeticEqPred2670 × E) + (card IsCoreArithmeticEqPred2670 + s)) fun x => Φ (Sum.elim x fun p => f (cd x p.1) p.2) := by
  have hb : ∀ b : IsCoreArithmeticEqPred2670, TensorLiouvilleNs122 1 fun y : ι ⊕ IsCoreArithmeticEqPred2670 × E → F =>
      mono i (matrix_linear_prop_lem_2 f (Sum.elim (cd (fun j => y (.inl j)) b) fun e => y (.inr (b, e)))) := fun b =>
    hf _ _ (by
      rintro (k | e)
      · simpa using (hc b k).core_arithmetic_eq_lem_22754 Sum.inl
      · simpa using LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inr (b, e) : ι ⊕ IsCoreArithmeticEqPred2670 × E))
  refine TensorLiouvilleNs122.mono (tensor_liouville_prop_of_card_sum_lem ((card_prod_eq_lem_10 hb).mul h)) (by simp) fun x => ?_
  refine (Fintype.sum_congr _ (fun u => propIndicator (u = fun p : IsCoreArithmeticEqPred2670 × E => f (cd x p.1) p.2) * Φ (Sum.elim x u))
    fun u => ?_).trans (sum_exists_lem_338 (fun p : IsCoreArithmeticEqPred2670 × E => f (cd x p.1) p.2) fun u => Φ (Sum.elim x u))
  simp only [Sum.elim_inl, Sum.elim_inr, tensor_liouville_eq_lem_848, prod_eq_lem_438]
  congr 1
  exact core_arithmetic_eq_lem_7614 ⟨fun H => funext fun p => congrFun (H p.1) p.2, fun H b => funext fun e => congrFun H (b, e)⟩

lemma tensor_liouville_eq_lem_28 [Nonempty ι] [Fintype J] {a : (ι → F) → J → F} (ha : ∀ j, LinearRecurrenceNs152 (a · j)) (Q : ℕ → Prop) :
    TensorLiouvilleNs122 (4000 * (card J + 1)) fun x => propIndicator (Q (wt (a x))) := by
  obtain ⟨l, h1, h2⟩ : ∃ l, card J < 2 ^ (l + 1) ∧ 2 ^ (l + 1) ≤ 2 * card J + 2 := by
    refine ⟨Nat.log 2 (card J), Nat.lt_pow_succ_log_self (by norm_num) _, ?_⟩
    rcases Nat.eq_zero_or_pos (card J) with h0 | h0
    · simp [h0]
    · have := Nat.pow_log_le_self 2 h0.ne'; rw [pow_succ]; omega
  have h3 : l + 1 < 2 ^ (l + 1) := Nat.lt_two_pow_self
  have hA : ∀ j, LinearRecurrenceNs152 fun y : ι ⊕ Fin (l + 1) → F => a (fun i => y (.inl i)) j := fun j => (ha j).core_arithmetic_eq_lem_22754 Sum.inl
  have hO : ∀ k : Fin (l + 1), LinearRecurrenceNs152 fun y : ι ⊕ Fin (l + 1) → F => y (.inr k) := fun k => LinearRecurrenceNs152.polynomialRingsDef_42 _
  refine tensor_liouville_eq_lem_548 (card_eq_lem_180 (tensor_liouville_eq_lem_780 (core_arithmetic_eq_lem_22002 hA hO) (core_arithmetic_prop_lem_2562 hO fun z => propIndicator (Q (matrixDef_726 z))))
    (fun x => normDef_18 (l + 1) (wt (a x))) (q := fun x => Q (wt (a x))) fun x b => ?_) ?_
  · simp only [Sum.elim_inl, Sum.elim_inr]
    have hw : wt (a x) < 2 ^ (l + 1) :=
      lt_of_le_of_lt ((Finset.card_filter_le _ _).trans Finset.card_univ.le) h1
    constructor
    · rintro ⟨e1, e2⟩; exact ⟨core_arithmetic_eq_lem_9354 e1, e1 ▸ e2⟩
    · rintro ⟨rfl, hq⟩; rw [abs_le_lem_134 hw]; exact ⟨rfl, hq⟩
  · simp only [Fintype.card_fin]
    generalize 2 ^ (l + 1) = P at *
    omega

lemma tensor_liouville_eq_lem_934 [Fintype J] {O : Type} {N σ : ℕ} (ε : O ≃ Fin N) {act val : (ι → F) → J → F}
    {out : (ι → F) → O → F} (h : card J + N ≤ 2 ^ σ) (ha : ∀ j, LinearRecurrenceNs152 (act · j)) (core_arithmetic_eq_lem_15176 : ∀ j, LinearRecurrenceNs152 (val · j))
    (ho : ∀ j, LinearRecurrenceNs152 (out · j)) : TensorLiouvilleNs122 (10 ^ 5 * (card J + N) * (σ + 2) ^ 3) fun x =>
      propIndicator (∀ o, out x o = convexMeasureDef_48 (act x · = 1) (val x) (ε o)) := by
  refine TensorLiouvilleNs122.mono (tensor_liouville_eq_lem_704 ι J Unit σ N act (fun x j _ => val x j) (fun x i _ => out x (ε.symm i)) h ha
    (fun j _ => core_arithmetic_eq_lem_15176 j) (fun i _ => ho _)) ?_ fun x => core_arithmetic_eq_lem_7614 ?_
  · have : (1 + σ + 1) * (σ + 1) ^ 2 ≤ (σ + 2) ^ 3 := by
      rw [show (σ + 2) ^ 3 = (σ + 2) * (σ + 2) ^ 2 by ring]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 2)
    simp only [Fintype.card_unit]
    calc _ = 10 ^ 5 * (card J + N) * ((1 + σ + 1) * (σ + 1) ^ 2) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  · constructor
    · intro H o; simpa [core_arithmetic_iff_lem_356] using congrFun (H (ε o)) ()
    · intro H i; funext u; simpa [core_arithmetic_iff_lem_356] using H (ε.symm i)

omit V in
lemma tensor_liouville_iff_lem_42 [Fintype J] {a : J → F} {n : ℕ} (h : wt a ≤ n) (v : J → F) : convexMeasureDef_48 (a · = 1) v n = 0 := by
  exact tensor_liouville_eq_zero_of_abs_lem_2 (V₀ := Val.witt_subspace_exists_lem_2) (by unfold wt at h; convert h)

omit V in
lemma tensor_liouville_iff_lem_40 [Fintype J] {O : Type} {N : ℕ} (ε : O ≃ Fin N) {a : J → F} (hS : wt a ≤ N) (v v' : J → F) :
    (∀ o, convexMeasureDef_48 (a · = 1) v (ε o) = convexMeasureDef_48 (a · = 1) v' (ε o)) ↔ ∀ j, a j = 1 → v j = v' j := by
  refine ⟨fun H j hj => ?_, fun H o => by rw [@core_arithmetic_eq_lem_14994 Val.witt_subspace_exists_lem_2 _ _ _ _ _ H]⟩
  have hr : artinGaloisDef_56 (a · = 1) j < N :=
    lt_of_lt_of_le (abs_lt_lem_484 (V₀ := Val.witt_subspace_exists_lem_2) (S := (a · = 1)) hj) (by unfold wt at hS; convert hS)
  simpa [tensor_liouville_exists_lem_44 (V₀ := Val.witt_subspace_exists_lem_2) (S := (a · = 1)) hj] using H (ε.symm ⟨_, hr⟩)

end TensorLiouvilleNs94
end
end PlacedTensorLiouville.PlaquetteModels
