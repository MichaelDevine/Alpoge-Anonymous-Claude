import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem artin_galois_eq_lem_3752 : PolynomialRingsNs2064 := by
  intro K hN h_step_hyp_58844 hH hT h_card_hyp_78 L Ω F _ _ _ _ _ _ t hB hg C b
  have main : ∀ (n : ℕ) (S : MatrixLinearNs2202 L) (M : ComplexAnalyticNs64 Ω F S), S.n = n → CoreArithmeticNs2878 b.1 M →
      ∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), CoreArithmeticNs2878 b.1 M' ∧ S'.IsMatrixLinearIffPred42 ∧ ∀ j, ConvexMeasureNs1540 L b.1 j → M.MatrixLinearNs92 j → M'.MatrixLinearNs92 j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    rintro S M rfl hM
    have hM' := K.fill L Ω F t hB C.X b S M hM
    have step : (∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), CoreArithmeticNs2878 b.1 M' ∧ S'.n < S.n ∧
        ∀ j, ConvexMeasureNs1540 L b.1 j → M.MatrixLinearNs92 j → M'.MatrixLinearNs92 j) →
        ∃ (S' : MatrixLinearNs2202 L) (M' : ComplexAnalyticNs64 Ω F S'), CoreArithmeticNs2878 b.1 M' ∧ S'.IsMatrixLinearIffPred42 ∧ ∀ j, ConvexMeasureNs1540 L b.1 j → M.MatrixLinearNs92 j → M'.MatrixLinearNs92 j := by
      rintro ⟨S₁, M₁, h1, h2, h3⟩
      obtain ⟨S₂, M₂, h4, h5, core_arithmetic_eq_lem_23628⟩ := ih _ h2 S₁ M₁ rfl h1
      exact ⟨S₂, M₂, h4, h5, fun j hj h => core_arithmetic_eq_lem_23628 j hj (h3 j hj h)⟩
    by_cases hS : S.IsCoreArithmeticEqZeroPred4
    swap
    · exact step (hT L Ω F t hB hg C.X b S M hM' hS)
    by_cases hc : ∃ β ∈ S.convexMeasureDef_14, S.d β.1 = 0 ∧ S.d (S.matrix_linear_eq_lem_3368 β).1 = 0
    · exact step (h_card_hyp_78 L Ω F t hB hg C.X b S M hM' hS hc)
    obtain ⟨E, S', M', e, new, hE, hq, h', R, hj⟩ := hH L Ω F t hB C.X b S M hM (· ≠ 0)
    obtain ⟨r1, -, r2⟩ := h_step_hyp_58844 L Ω F S S' M M' e E new hE R
    have mvpoly_poly_eq_lem_416 : S'.IsCoreArithmeticEqZeroPred4 := fun i' => by
      rcases R.all i' with ⟨i, rfl⟩ | ⟨β, hβ, rfl⟩
      · rw [r1, e.genus]
        exact hS i
      · exact ⟨(r2 β hβ).1.ge, fun _ => (R.core_arithmetic_eq_lem_5888 β hβ).2.1⟩
    have core_arithmetic_eq_lem_15082 : ∀ β ∈ S.convexMeasureDef_14, (S'.d (e.up β).1 = 0 ↔ S'.d (S'.matrix_linear_eq_lem_3368 (e.up β)).1 ≠ 0) := by
      intro β hβ
      rw [e.fst, r1]
      by_cases h1 : β ∈ E
      · rw [(R.cut β h1).1, (r2 β h1).1]
        simpa using ((hq β hβ).mp (.inl h1)).1
      by_cases h2 : S.matrix_linear_eq_lem_3368 β ∈ E
      · have := (R.cut _ h2).2
        rw [S.prop_fld_1118] at this
        rw [this, (r2 _ h2).1]
        simpa using ((hq β hβ).mp (.inr h2)).1
      · rw [R.keep β h1 h2, e.fst, r1]
        have h3 := (hq β hβ).not.mp (not_or.mpr ⟨h1, h2⟩)
        exact ⟨fun h h' => hc ⟨β, hβ, h, h'⟩, fun h => not_not.mp fun h' => h3 ⟨h', h⟩⟩
    refine ⟨S', M', h', ⟨mvpoly_poly_eq_lem_416, fun β' hβ' => ?_⟩, hj⟩
    refine Iff.trans ?_ ⟨fun h => lt_of_le_of_ne (mvpoly_poly_eq_lem_416 _).1 (Ne.symm h), ne_of_gt⟩
    rcases R.all β'.1 with ⟨i, hi⟩ | ⟨β, hβ, hi⟩
    · obtain ⟨β, rfl⟩ := e.combinatorics_graph_eq_lem_462 β' i hi.symm
      exact core_arithmetic_eq_lem_15082 β ((R.nodes β).mp hβ')
    · rcases ((r2 β hβ).2 β' hβ').mp hi.symm with rfl | rfl <;> rw [S'.prop_fld_1118]
      · exact iff_not_comm.mp (core_arithmetic_eq_lem_15082 β (hE β hβ).1)
      · exact iff_not_comm.mp (core_arithmetic_eq_lem_15082 _ (S.artin_galois_ne_zero_lem_92.mpr (hE β hβ).1))
  obtain ⟨S, M, hM, hK⟩ := (hN L Ω F t hB hg C).1 b
  obtain ⟨S', M', h1, h2, h3⟩ := main _ S M rfl hM.pre
  refine ⟨S', M', K.fill L Ω F t hB C.X b S' M' h1, h2, fun γ hγ =>
    h3 ⟨C.ρ γ, γ.toRingEquiv, C.mvpoly_poly_eq_lem_416 γ⟩ ⟨fun c => ?_, fun c => (hγ c).symm⟩ (hK γ hγ)⟩
  exact γ.commutes ⟨algebraMap L Ω c, C.N.1.algebraMap_mem (algebraMap L _ c)⟩

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
