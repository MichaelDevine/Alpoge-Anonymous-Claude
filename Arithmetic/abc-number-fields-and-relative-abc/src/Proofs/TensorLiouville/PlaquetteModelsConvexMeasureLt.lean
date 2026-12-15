module

public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132
import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleExists
import Proofs.TensorLiouville.MatrixLinearNs2450TensorLiouvilleLe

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

@[reducible] def Val.IsConvexMeasureLtPred44 (r b D : ℕ) : Val := ⟨b + 2, Fin r, Fin.val, fun _ v =>
  (if v 0 = 0 then 0 else if v 1 = 0 then 1 else -1, (matrixDef_726 (fun k : Fin b => v k.succ.succ) : ℤ) - D)⟩

theorem tensor_liouville_prop_lem_34 {V : Val} {T s α r b D : ℕ} {ι I : Type} {Φ : I → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (hV : V.ConvexMeasureSitesNs2 D 0 r)
    (h1 : card V.IsPolynomialRingsExistsPred124 * 2 ^ V.a ≤ 2 ^ b) (h2 : 2 * D < 2 ^ b) (h : @CoreArithmeticNs1730 V _ _ _ s α Φ) :
    @CoreArithmeticNs1730 (Val.IsConvexMeasureLtPred44 r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ := by
  have core_arithmetic_prop_lem_212 : (Val.IsConvexMeasureLtPred44 r b D).CoreArithmeticClosureNs V ((Val.IsConvexMeasureLtPred44 (r + 1) b D).φ (0 : Fin (r + 1))) (IsAbsEqZeroPred32 b D) :=
    ⟨fun t => ⟨(⟨V.var t, (hV t).2.1⟩ : Fin r), Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => tensor_liouville_eq_zero_of_abs_lem h2 ((hV t).2.2 v)⟩
  exact CoreArithmeticNs1730.tensor_liouville_prop_lem_32 core_arithmetic_prop_lem_212 h1 (Fintype.card_fin _) h

private lemma tensor_liouville_exists_lem_52 {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @CoreArithmeticNs638 (Val.IsConvexMeasureLtPred44 (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      IsTensorLiouvilleEqPred58 1 (fun x => (sg x : ConvexMeasureNs1494)) ∧
      (∀ k, IsTensorLiouvilleEqPred58 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => propIndicator (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, matrixDef_726 (nb x) ≤ 2 ^ b) ∧ ∀ x, @CoreArithmeticNs638.ev (Val.IsConvexMeasureLtPred44 (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((matrixDef_726 (nb x) : ℤ) - D)) (sg x : ℤ) := by
  let _ := Val.witt_subspace_exists_lem_2
  let R := Fin 3 ⊕ Fin (b + 2)
  have hD : matrixDef_726 (normDef_18 (b + 1) D) = D := abs_le_lem_134 (by have := Nat.two_pow_pos b; omega)
  rcases f with s | ⟨j, γ, l⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => normDef_18 (b + 1) D, ?_,
      fun k => tensor_liouville_eq_lem_718 (ι := R ⊕ Unit) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ())) (LinearRecurrenceNs152.const 0) (LinearRecurrenceNs152.const 0)
        fun o _ _ => o = normDef_18 (b + 1) D k, fun _ => hD.trans_le h4, fun x => ?_⟩
    · refine tensor_liouville_eq_lem_960 (TensorLiouvilleNs122.val (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl 0)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl 1)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl 2))
        fun p q o => (s ![p, q, o] : ConvexMeasureNs1494)) fun x => ?_
      exact congrArg (fun v => (s v : ConvexMeasureNs1494)) (funext fun t => by fin_cases t <;> rfl)
    · simp only [CoreArithmeticNs638.ev, Sum.elim_inl, hD, sub_self, Finsupp.single_zero]
      generalize s _ = σ
      cases σ
      exacts [by simp, by simp [AddMonoidAlgebra.single_neg, AddMonoidAlgebra.one_def], rfl]
  · let sg : F → F → F → SignType := fun g p q =>
      if γ g = 1 then (if l 0 p = 0 then 0 else if l 1 q = 0 then 1 else -1) else 1
    let num : (R → F) → Fin b → F := fun x k => l k.succ.succ (x (.inr k.succ.succ))
    refine ⟨j, fun x => sg (x (.inl 0)) (x (.inr 0)) (x (.inr 1)),
      fun x k => if γ (x (.inl 0)) = 1 then IsWittSubspaceLtPred2 (b + 1) (num x) k else normDef_18 (b + 1) D k,
      TensorLiouvilleNs122.val (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) (LinearRecurrenceNs152.polynomialRingsDef_42 _) fun g p q => (sg g p q : ConvexMeasureNs1494),
      fun k => tensor_liouville_eq_lem_718 (ι := R ⊕ Unit) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inl 0)))
        (core_arithmetic_eq_lem_2484 (a := fun x => num fun t => x (.inl t)) (fun i => (LinearRecurrenceNs152.polynomialRingsDef_42 _).map (l i.succ.succ)) k)
        fun o g p => o = if γ g = 1 then p else normDef_18 (b + 1) D k, fun x => ?_, fun x => ?_⟩
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [hg, ite_true, ite_false]
      exacts [(core_arithmetic_eq_lem_22974 b.le_succ _).trans_le (sum_lt_lem_102 _).le, hD.trans_le h4]
    · by_cases hg : γ (x (.inl 0)) = 1 <;> simp only [CoreArithmeticNs638.ev, Sum.elim_inr, sg, hg, ite_true, ite_false]
      · rw [show (fun k => IsWittSubspaceLtPred2 (b + 1) (num x) k) = IsWittSubspaceLtPred2 (b + 1) (num x) from rfl, core_arithmetic_eq_lem_22974 b.le_succ]; rfl
      · rw [show (fun k => normDef_18 (b + 1) D k) = normDef_18 (b + 1) D from rfl, hD, sub_self, Finsupp.single_zero]; rfl

theorem tensor_liouville_eq_lem_118 {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @CoreArithmeticNs1730 (Val.IsConvexMeasureLtPred44 r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (BitHypercube T → ι → F) → ℤ, @CoreArithmeticNs1730 Val.witt_subspace_exists_lem_2 _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : ConvexMeasureNs1494)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * abs_le_lem_984 H r (tensorLiouvilleDef_130 (Finsupp.single 0 (H 0)) * Φ i x) := by
  let _ := Val.witt_subspace_exists_lem_2
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  choose j sg nb c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 using tensor_liouville_exists_lem_52 (r := r) h4
  have hw : 0 < w := Nat.pos_of_ne_zero fun e => by have := h2 0; rw [e, h0] at this; omega
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    refine lt_of_le_of_lt ?_ h3
    rw [pow_add]; nlinarith [Nat.zero_le (2 ^ b * 2 ^ T)]
  obtain ⟨Ψ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := MatrixLinearNs2450.tensor_liouville_prop_lem_216 (r := r) (V := Val.IsConvexMeasureLtPred44 (r + 1) b D) h1 h0 hw hm h4 ⟨j, sg, nb, c1, c2, matrix_linear_eq_lem_12938⟩ combinatoricsGraphDef_634 h
  refine ⟨Ψ, linear_recurrence_eq_lem_486.mono ?_ le_rfl fun _ _ => rfl, linear_recurrence_eq_lem_500⟩
  have a1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by
    rw [mul_left_comm]; exact Nat.mul_le_mul_left _ (by omega)
  have a2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    rw [← mul_assoc, mul_left_comm]
    gcongr <;> omega
  omega

end
end PlacedTensorLiouville.PlaquetteModels
