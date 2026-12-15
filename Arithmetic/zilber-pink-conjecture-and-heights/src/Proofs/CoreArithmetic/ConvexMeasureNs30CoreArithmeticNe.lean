module

public import Proofs.CoreArithmetic.ConvexMeasureNs30CoreArithmeticNs1164Part2

@[expose] public section

open Finset

namespace PlacedTensorLiouville.CoreArithmeticNs1896.ConvexMeasureNs30
open CoreArithmeticNs144 TensorSpectrum

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Fintype Z] [DecidableEq Z] [Fintype Ω]
  [Inhabited P] (D : ConvexMeasureNs30 P Z Ω)

private theorem core_arithmetic_ne_zero_lem_124 {V V' : Type} {X : V → Type} (h : V → V') {T : (∀ v, X v) → ℚ}
    (hT : T ≠ 0) : PlacedTensorLiouville.push h T ≠ 0 := fun e =>
  hT (funext fun t => by simpa [PlacedTensorLiouville.push] using congrFun e fun _ => t)

theorem core_arithmetic_eq_lem_21352 : ∃ ψ : PlacedSiteTensor ℚ (P ⊕ Z) → ℝ, IsMultiplicativeSpectrumPoint ψ ∧
    (∀ W : PlacedSiteTensor ℚ (P ⊕ Z), W.f ≠ 0 → ψ W ≤ D.u W.f) ∧
    (∀ x : CoreArithmeticNs444 P, x.T ≠ 0 →
      Real.exp (D.F.val x / D.G) ≤ ψ (mkPlacedTensor (push (Sum.inl ∘ x.y) x.T))) ∧
    ∀ S T : PlacedSiteTensor ℚ (P ⊕ Z), CoreArithmeticNs2010 D.O S.f T.f → ψ S ≤ ψ T := by
  obtain ⟨ψ, hψ, hR⟩ := (core_arithmetic_prop_lem_200 (D := D)).coreArithmeticDef_62 (core_arithmetic_ne_zero_lem_52 (D := D))
    ({r | ∃ W : PlacedSiteTensor ℚ (P ⊕ Z), W.f ≠ 0 ∧ r = (1, W, D.u W.f, 1)} ∪
      {r | ∃ x : CoreArithmeticNs444 P, x.T ≠ 0 ∧
        r = (D.φ (push x.y x.T), 1, 1, mkPlacedTensor (push (Sum.inl ∘ x.y) x.T))} ∪
      {r | ∃ S T : PlacedSiteTensor ℚ (P ⊕ Z), CoreArithmeticNs2010 D.O S.f T.f ∧ r = (1, S, 1, T)}) (by
    rintro _ ((⟨W, hW, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨S, T, hST, rfl⟩) U <;> dsimp only <;>
      rw [one_mul]
    · exact core_arithmetic_le_lem_1992 (by rw [ConvexMeasureNs30.u, if_neg hW]; exact Real.exp_pos _) fun r h =>
        (h.tensor_liouville_le_lem_2 (TensorRestricts.sub' (fun _ x => ((), x)) fun _ => (one_mul _).symm)).core_arithmetic_eq_lem_9070 W.f
    · rw [← le_inv_mul_iff₀ (D.exp_ne_zero_lem_12 _)]
      exact core_arithmetic_le_lem_1992 (inv_pos.2 (D.exp_ne_zero_lem_12 _)) fun r h =>
        (CoreArithmeticNs1164.core_arithmetic_prop_lem_3604 (core_arithmetic_ne_zero_lem_124 x.y hx) (h.tensor_liouville_le_lem_2 (TensorRestricts.sub'
          (fun w a => (a.1 (Sum.elim id (fun _ => default) w), a.2)) fun _ => rfl))).tensor_liouville_le_lem_2
            (TensorRestricts.sub' (fun _ z => z.2) fun _ => one_mul _)
    · exact core_arithmetic_le_lem_1992 one_pos fun r h => by rw [one_mul]; exact h.core_arithmetic_prop_lem_3906 hST)
  exact ⟨ψ, hψ, fun W hW => by simpa [hψ.one] using hR _ (Or.inl (Or.inl ⟨W, hW, rfl⟩)),
    fun x hx => by
      simpa [hψ.one, ConvexMeasureNs30.φ, D.F.push _ _ _ hx] using hR _ (Or.inl (Or.inr ⟨x, hx, rfl⟩)),
    fun S T h => by simpa using hR _ (Or.inr ⟨S, T, h, rfl⟩)⟩

theorem tensor_liouville_le_of_sum_lem_4 : ∃ G : LogPlacedTensorCost (P ⊕ Z), G.TensorLiouvilleNs16 D.O ∧ G.tensorLiouvilleDef_10 Sum.inl = D.F ∧
    ∀ x, G.val x ≤ integrable_integral_eq_of_tendsto_lem D.F D.w D.σ x := by
  obtain ⟨ψ, hψ, hu, hF, absDef_164⟩ := D.core_arithmetic_eq_lem_21352
  obtain ⟨F, h_step_hyp_38258⟩ := LogPlacedTensorCost.log_eq_lem_30 hψ
  have up : ∀ x : CoreArithmeticNs444 (P ⊕ Z), D.G * F.val x ≤ integrable_integral_eq_of_tendsto_lem D.F D.w D.σ x := by
    rintro ⟨V, X, T, y⟩
    by_cases hT : T = 0
    · subst hT
      exact (mul_eq_zero_of_right _ (F.zero (X := X) y)).trans_le (tensor_liouville_le_lem_20 _ _ D.nonneg _)
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_124 y hT)
    have h2 := hu (mkPlacedTensor (push y T)) (core_arithmetic_ne_zero_lem_124 y hT)
    rw [ConvexMeasureNs30.u, if_neg (core_arithmetic_ne_zero_lem_124 y hT)] at h2
    rw [h_step_hyp_38258, ← tensor_liouville_ne_zero_lem_22]
    exact (le_div_iff₀' D.core_arithmetic_lt_lem_90).1
      ((Real.log_le_iff_le_exp (one_pos.trans_le (hψ.matrix_linear_le_lem_14 _ t ht))).2 h2)
  refine ⟨F.tensorLiouvilleDef_6 D.G D.core_arithmetic_lt_lem_90.le, fun {V} _ _ _ _ _ _ S T y _ _ hS _ h => ?_, ?_, up⟩
  · refine mul_le_mul_of_nonneg_left ?_ D.core_arithmetic_lt_lem_90.le
    cases isEmpty_or_nonempty V
    · rw [F.matrix_linear_prop_lem_2592 S y fun u => isEmptyElim u, F.matrix_linear_prop_lem_2592 T y fun u => isEmptyElim u]
    rw [h_step_hyp_38258, h_step_hyp_38258]
    obtain ⟨t, ht⟩ := Function.ne_iff.1 (core_arithmetic_ne_zero_lem_124 y hS)
    exact Real.log_le_log (one_pos.trans_le (hψ.matrix_linear_le_lem_14 _ t ht)) (absDef_164 _ _ (h.push y))
  have ext : ∀ A B : LogPlacedTensorCost P, A.val = B.val → A = B := by rintro ⟨⟩ ⟨⟩ ⟨⟩; rfl
  refine ext _ _ (funext fun x => le_antisymm ((up _).trans_eq (D.core_arithmetic_ne_zero_lem_340 x)) ?_)
  rcases x with ⟨V, X, T, y⟩
  by_cases hT : T = 0
  · subst hT
    exact (D.F.zero (X := X) y).trans_le (mul_nonneg D.core_arithmetic_lt_lem_90.le (F.tensor_liouville_le_lem_6 _))
  have h_step_hyp_6410 := hF (core_arithmetic_eq_lem_4396 T y) hT
  show _ ≤ D.G * F.val (core_arithmetic_eq_lem_4396 T (Sum.inl ∘ y))
  rw [h_step_hyp_38258, ← div_le_iff₀' D.core_arithmetic_lt_lem_90, Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le h_step_hyp_6410)]
  exact h_step_hyp_6410

end PlacedTensorLiouville.CoreArithmeticNs1896.ConvexMeasureNs30
