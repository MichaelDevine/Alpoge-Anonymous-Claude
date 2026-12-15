module
public import Proofs.CoreArithmetic.PlaquetteModelsAbsLe2132Part2
import Proofs.TensorLiouville.PlaquetteModelsTensorLiouvilleExistsPart2
import Proofs.TensorLiouville.MatrixLinearNs2450TensorLiouvilleLePart2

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
    @CoreArithmeticNs1730 (Val.IsConvexMeasureLtPred44 r b D) _ _ _ (10 ^ 5 * (s + 2 ^ b) * (b + 1) ^ 3) α Φ :=
  CoreArithmeticNs1730.tensor_liouville_prop_lem_32 (W := Val.IsConvexMeasureLtPred44 r b D) (V := V) (K := Fin (b + 2))
    (dec := @Val.φ (Val.IsConvexMeasureLtPred44 (r + 1) b D) (0 : Fin (r + 1))) (enc := IsAbsEqZeroPred32 b D)
    ⟨fun t => ⟨⟨V.var t, (hV t).2.1⟩, Function.Embedding.refl _, rfl, fun _ => rfl⟩,
      fun t v => tensor_liouville_eq_zero_of_abs_lem h2 ((hV t).2.2 v)⟩ h1 (by simp) h

private lemma tensor_liouville_exists_lem_52 {r b D : ℕ} (h4 : D ≤ 2 ^ b) (f : @CoreArithmeticNs638 (Val.IsConvexMeasureLtPred44 (r + 1) b D)) :
    ∃ (j : Fin (r + 1)) (sg : (Fin 3 ⊕ Fin (b + 2) → F) → SignType) (nb : (Fin 3 ⊕ Fin (b + 2) → F) → Fin (b + 1) → F),
      IsTensorLiouvilleEqPred58 1 (fun x => (sg x : ConvexMeasureNs1494)) ∧
      (∀ k, IsTensorLiouvilleEqPred58 1 fun x : (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit → F => propIndicator (x (.inr ()) = nb (fun t => x (.inl t)) k)) ∧
      (∀ x, matrixDef_726 (nb x) ≤ 2 ^ b) ∧ ∀ x, @CoreArithmeticNs638.ev (Val.IsConvexMeasureLtPred44 (r + 1) b D) f x =
        AddMonoidAlgebra.single (Finsupp.single (j : ℕ) ((matrixDef_726 (nb x) : ℤ) - D)) (sg x : ℤ) := by
  have core_arithmetic_eq_lem_15176 : matrixDef_726 (normDef_18 (b + 1) D) = D := abs_le_lem_134 (by have := Nat.one_le_two_pow (n := b); rw [pow_succ]; omega)
  have hc : ∀ c : SignType, (c : ConvexMeasureNs1494) = AddMonoidAlgebra.single 0 (c : ℤ) := by
    intro c; cases c <;> simp [AddMonoidAlgebra.one_def]
  rcases f with s | ⟨t, gt, lits⟩
  · refine ⟨0, fun x => s fun t => x (.inl t), fun _ => normDef_18 (b + 1) D, ?_, fun k => ?_,
      fun _ => (le_of_eq core_arithmetic_eq_lem_15176).trans h4, fun x => ?_⟩
    · exact tensor_liouville_eq_lem_960 (V₀ := Val.witt_subspace_exists_lem_2) (TensorLiouvilleNs122.val (V₀ := Val.witt_subspace_exists_lem_2) (ι := Fin 3 ⊕ Fin (b + 2)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl 0))
        (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl 1)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl 2)) fun a b c => ((s ![a, b, c] : SignType) : ConvexMeasureNs1494)) fun x =>
          congrArg (fun v => ((s v : SignType) : ConvexMeasureNs1494)) (funext fun i => by fin_cases i <;> rfl)
    · exact tensor_liouville_eq_lem_718 (V₀ := Val.witt_subspace_exists_lem_2) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ()))
        (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ())) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ())) fun a _ _ => a = normDef_18 (b + 1) D k
    · show ((s _ : SignType) : ConvexMeasureNs1494) = _
      rw [core_arithmetic_eq_lem_15176, sub_self, Finsupp.single_zero, hc]
  · let h_step_hyp_29908 : F → F → F → SignType := fun a c d =>
      if gt a = 1 then (if lits 0 c = 0 then 0 else if lits 1 d = 0 then 1 else -1) else 1
    let bits : (Fin 3 ⊕ Fin (b + 2) → F) → Fin b → F := fun y i => lits i.succ.succ (y (.inr i.succ.succ))
    refine ⟨t, fun y => h_step_hyp_29908 (y (.inl 0)) (y (.inr 0)) (y (.inr 1)),
      fun y k => if gt (y (.inl 0)) = 1 then IsWittSubspaceLtPred2 (b + 1) (bits y) k else normDef_18 (b + 1) D k, ?_, fun k => ?_,
      fun y => ?_, fun y => ?_⟩
    · exact TensorLiouvilleNs122.val (V₀ := Val.witt_subspace_exists_lem_2) (ι := Fin 3 ⊕ Fin (b + 2)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl 0)) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr 0))
        (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr 1)) fun a c d => ((h_step_hyp_29908 a c d : SignType) : ConvexMeasureNs1494)
    · exact tensor_liouville_eq_lem_718 (V₀ := Val.witt_subspace_exists_lem_2) (ι := (Fin 3 ⊕ Fin (b + 2)) ⊕ Unit) (LinearRecurrenceNs152.polynomialRingsDef_42 (.inr ()))
        (LinearRecurrenceNs152.polynomialRingsDef_42 (.inl (.inl 0)))
        (@core_arithmetic_eq_lem_2484 Val.witt_subspace_exists_lem_2 _ _ _ _ (fun x i => bits (fun t => x (.inl t)) i)
          (fun i => (LinearRecurrenceNs152.polynomialRingsDef_42 (Sum.inl (Sum.inr i.succ.succ))).map (lits i.succ.succ)) k)
        fun a g c => a = if gt g = 1 then c else normDef_18 (b + 1) D k
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@core_arithmetic_eq_lem_22974 Val.witt_subspace_exists_lem_2 _ _ (by omega)]
        exact (sum_lt_lem_102 _).le
      · simp only [hg, ite_false]
        exact (le_of_eq core_arithmetic_eq_lem_15176).trans h4
    · by_cases hg : gt (y (.inl 0)) = 1
      · simp only [hg, ite_true]
        rw [@core_arithmetic_eq_lem_22974 Val.witt_subspace_exists_lem_2 _ _ (by omega)]
        simp only [CoreArithmeticNs638.ev, Sum.elim_inr, hg, ite_true, mono, h_step_hyp_29908]
        rfl
      · simp only [hg, ite_false]
        rw [core_arithmetic_eq_lem_15176, sub_self, Finsupp.single_zero]
        simp only [CoreArithmeticNs638.ev, Sum.elim_inr, hg, ite_false, h_step_hyp_29908]
        simp [AddMonoidAlgebra.one_def]

theorem tensor_liouville_eq_lem_118 {T s α r b D w h₀ : ℕ} {H : ℕ → ℕ} {ι I : Type} {Φ : I → (BitHypercube T → ι → F) → ConvexMeasureNs1494} (hr : 1 ≤ r)
    (h0 : H 0 = h₀ * 2 ^ T + 1) (h1 : H (r - 1) = H 0) (h2 : ∀ j, H j < 2 ^ w) (h3 : (s + 1) * 2 ^ (b + T) + D < 2 ^ w)
    (h4 : D ≤ 2 ^ b) (h : @CoreArithmeticNs1730 (Val.IsConvexMeasureLtPred44 r b D) _ _ _ s α Φ) :
    ∃ Ψ : I → (BitHypercube T → ι → F) → ℤ, @CoreArithmeticNs1730 Val.witt_subspace_exists_lem_2 _ _ _
      (10 ^ 5 * (s * (b + 1) + r * (T + r + 1) * (w + r + 1) + h₀)) (α + T) (fun i x => (Ψ i x : ConvexMeasureNs1494)) ∧
      ∀ i x, (Ψ i x : ℚ) = 2 ^ H 0 * abs_le_lem_984 H r (tensorLiouvilleDef_130 (Finsupp.single 0 (H 0)) * Φ i x) := by
  obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h1
  choose j sg nb hsg hnb hle matrix_linear_eq_of_mvpoly_poly_lem_12 using fun f => tensor_liouville_exists_lem_52 (r := r) h4 f
  let K : MatrixLinearNs2450.TensorLiouvilleNs92 (@CoreArithmeticNs638 (Val.IsConvexMeasureLtPred44 (r + 1) b D)) (@ArtinGaloisNs1916 (Val.IsConvexMeasureLtPred44 (r + 1) b D)) (r + 1) (b + 1) (2 ^ b) :=
    ⟨j, sg, nb, hsg, hnb, hle⟩
  have hw : 0 < w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have := h2 0; simp at this; omega
    · exact hw
  have hm : 2 ^ T * (s * 2 ^ b) < 2 ^ w := by
    have : 2 ^ T * (s * 2 ^ b) = s * 2 ^ (b + T) := by rw [pow_add]; ring
    rw [this]; nlinarith [Nat.one_le_two_pow (n := b + T)]
  obtain ⟨Ψ, hΨ, e⟩ := MatrixLinearNs2450.tensor_liouville_prop_lem_216 (V := Val.IsConvexMeasureLtPred44 (r + 1) b D) (w := w) h1 h0 hw hm h4 K matrix_linear_eq_of_mvpoly_poly_lem_12 h
  refine ⟨Ψ, CoreArithmeticNs1730.mono (V := Val.witt_subspace_exists_lem_2) hΨ ?_ le_rfl fun _ _ => rfl, e⟩
  have e1 : s * (b + 1 + 1) ≤ 3 * (s * (b + 1)) := by nlinarith
  have e2 : (r + 1) * (T + r + 5) * (w + 1) ≤ 3 * ((r + 1) * (T + (r + 1) + 1) * (w + (r + 1) + 1)) := by
    have : T + r + 5 ≤ 3 * (T + (r + 1) + 1) := by omega
    calc (r + 1) * (T + r + 5) * (w + 1) ≤ (r + 1) * (3 * (T + (r + 1) + 1)) * (w + (r + 1) + 1) := by gcongr; omega
      _ = _ := by ring
  omega

end
end PlacedTensorLiouville.PlaquetteModels
