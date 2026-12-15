module

public import Proofs.CoreArithmetic.ConvexMeasureNs30CoreArithmeticNs1164

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs1896.ConvexMeasureNs30
open CoreArithmeticNs144 TensorSpectrum

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω] [Inhabited P]
  (D : ConvexMeasureNs30 P Z Ω)

theorem core_arithmetic_eq_lem_21352 : ∃ ψ : PlacedSiteTensor ℚ (P ⊕ Z) → ℝ, IsMultiplicativeSpectrumPoint ψ ∧ (∀ W : PlacedSiteTensor ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : CoreArithmeticNs444 P, x.T ≠ 0 → Real.exp (D.F.val x / D.G) ≤ ψ (mkPlacedTensor (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : PlacedSiteTensor ℚ (P ⊕ Z), CoreArithmeticNs2010 D.O S.f T.f → ψ S ≤ ψ T := by
  have drop : ∀ U : PlacedSiteTensor ℚ (P ⊕ Z), PlacedTensorLiouville.TensorRestricts U.f (1 * U).f := fun U =>
    PlacedTensorLiouville.TensorRestricts.sub' (fun _ a => ((), a)) fun _ => (one_mul _).symm
  have pad : ∀ U : PlacedSiteTensor ℚ (P ⊕ Z), PlacedTensorLiouville.TensorRestricts (1 * U).f U.f := fun U =>
    PlacedTensorLiouville.TensorRestricts.sub' (fun _ => Prod.snd) fun _ => one_mul _
  obtain ⟨ψ, hψ, H⟩ := (core_arithmetic_prop_lem_200 (D := D)).coreArithmeticDef_62 core_arithmetic_ne_zero_lem_52
    {r | (∃ W : PlacedSiteTensor ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)) ∨
      (∃ x : CoreArithmeticNs444 P, x.T ≠ 0 ∧ r = (Real.exp (D.F.val x / D.G), 1, 1, mkPlacedTensor (push (Sum.inl ∘ x.y) x.T))) ∨
      ∃ S T : PlacedSiteTensor ℚ (P ⊕ Z), CoreArithmeticNs2010 D.O S.f T.f ∧ r = (1, S, 1, T)} (by
      rintro _ (⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨S, T, h, rfl⟩) U <;> simp only [one_mul]
      · exact core_arithmetic_le_lem_1992 (D.exp_le_lem_568 hW ▸ Real.exp_pos _) fun r hr => (hr.tensor_liouville_le_lem_2 (drop U)).core_arithmetic_eq_lem_9070 W.f
      · have hφ : D.φ (push x.y x.T) = Real.exp (D.F.val x / D.G) := by rw [φ, D.F.push']; rfl
        have move : PlacedTensorLiouville.TensorRestricts (push Sum.inl (push x.y x.T)) (push (Sum.inl ∘ x.y : x.V → P ⊕ Z) x.T) :=
          PlacedTensorLiouville.TensorRestricts.sub' (fun _ a v => a (x.y v) v) fun _ => rfl
        rw [← hφ, ← le_inv_mul_iff₀ (D.exp_ne_zero_lem_12 _)]
        exact core_arithmetic_le_lem_1992 (inv_pos.2 (D.exp_ne_zero_lem_12 _)) fun r hr =>
          ((hr.tensor_liouville_le_lem_2 (move.tensorKronecker (PlacedTensorLiouville.TensorRestricts.core_arithmetic_eq_lem_114 U.f))).core_arithmetic_prop_lem_3604 (core_arithmetic_ne_zero_lem_100 hx _)).tensor_liouville_le_lem_2 (pad U)
      · exact core_arithmetic_le_lem_4738 fun r hr => core_arithmetic_le_lem_3252 (CoreArithmeticNs1164.core_arithmetic_prop_lem_3906 h hr))
  refine ⟨ψ, hψ, fun W hW => ?_, fun x hx => ?_, fun S T h => ?_⟩
  · simpa [hψ.one] using H _ (.inl ⟨W, hW, rfl⟩)
  · simpa [hψ.one] using H _ (.inr (.inl ⟨x, hx, rfl⟩))
  · simpa using H _ (.inr (.inr ⟨S, T, h, rfl⟩))

theorem tensor_liouville_le_of_sum_lem_4 : ∃ G : LogPlacedTensorCost (P ⊕ Z), G.TensorLiouvilleNs16 D.O ∧ G.tensorLiouvilleDef_10 Sum.inl = D.F ∧ ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hφ, absDef_164⟩ := D.core_arithmetic_eq_lem_21352
  obtain ⟨G, hG⟩ := LogPlacedTensorCost.log_eq_lem_30 hψ
  have hpos : ∀ x : CoreArithmeticNs444 (P ⊕ Z), x.T ≠ 0 → 0 < ψ (mkPlacedTensor (push x.y x.T)) := fun x hx =>
    let ⟨t, ht⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_100 hx x.y)
    one_pos.trans_le (hψ.matrix_linear_le_lem_14 _ t ht)
  have h_ne_zero_hyp_1506 : ∀ {Q : Type} (H : LogPlacedTensorCost Q) (x : CoreArithmeticNs444 Q), x.T = 0 → H.val x = 0 := fun H x hx =>
    (congrArg (fun T => H.val (core_arithmetic_eq_lem_4396 T x.y)) hx).trans (H.zero _)
  have upper : ∀ x, (G.tensorLiouvilleDef_6 _ D.core_arithmetic_lt_lem_90.le).val x ≤ integrable_integral_eq_of_tendsto_lem D.F D.w D.σ x := fun x => by
    by_cases hx : x.T = 0
    · exact (h_ne_zero_hyp_1506 _ x hx).trans_le (tensor_liouville_le_lem_20 _ _ D.nonneg x)
    rw [LogPlacedTensorCost.tensor_liouville_le_lem_36, hG, ← le_div_iff₀' D.core_arithmetic_lt_lem_90, ← tensor_liouville_ne_zero_lem_22, Real.log_le_iff_le_exp (hpos x hx)]
    exact (hu _ (core_arithmetic_ne_zero_lem_100 hx _)).trans_eq (D.exp_le_lem_568 (core_arithmetic_ne_zero_lem_100 hx _))
  refine ⟨G.tensorLiouvilleDef_6 _ D.core_arithmetic_lt_lem_90.le, LogPlacedTensorCost.TensorLiouvilleNs16.tensorLiouvilleDef_6 (fun {V} _ _ _ _ _ _ S T y _ _ hS hT h => ?_) _ _,
    LogPlacedTensorCost.ext (funext fun x => le_antisymm ((upper _).trans_eq (D.core_arithmetic_ne_zero_lem_340 x)) ?_), upper⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · rw [G.matrix_linear_prop_lem_2592 S y fun v => isEmptyElim v, G.matrix_linear_prop_lem_2592 T y fun v => isEmptyElim v]
    rw [hG, hG]
    exact Real.log_le_log (hpos (core_arithmetic_eq_lem_4396 S y) hS) (absDef_164 _ _ (h.push y))
  · by_cases hx : x.T = 0
    · exact (h_ne_zero_hyp_1506 _ x hx).trans_le (LogPlacedTensorCost.tensor_liouville_le_lem_6 _ x)
    show _ ≤ D.G * G.val (core_arithmetic_eq_lem_4396 x.T (Sum.inl ∘ x.y))
    rw [hG, ← div_le_iff₀' D.core_arithmetic_lt_lem_90, Real.le_log_iff_exp_le (hpos (core_arithmetic_eq_lem_4396 x.T (Sum.inl ∘ x.y)) hx)]
    exact hφ x hx

end PlacedTensorLiouville.CoreArithmeticNs1896.ConvexMeasureNs30
