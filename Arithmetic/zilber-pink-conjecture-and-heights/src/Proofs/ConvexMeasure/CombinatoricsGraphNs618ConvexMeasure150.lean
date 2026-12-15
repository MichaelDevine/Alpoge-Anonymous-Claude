module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureZmodPart2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618Drop
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureStruct130Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104
namespace ConvexMeasureNs1094

def convexMeasureDef_150 : Fin 2 ≃ Unit ⊕ Unit where
  toFun i := if i = 0 then Sum.inl () else Sum.inr ()
  invFun := Sum.elim (fun _ => 0) fun _ => 1
  left_inv i := by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ <;> rfl

theorem convex_measure_prop_of_log_lem_42 (w : CombinatoricsGraphNs232) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : ConvexMeasureNs2052 ω S G) {n : ℕ} {V : Fin 2 → towerBound → ℤ}
    {q CoreArithmeticNs1650 : ℕ} [NeZero q] (hR : IsZmodExistsPred4 ω S n V q CoreArithmeticNs1650) (hn : ∀ P ∈ ω.S, (n : ℝ) * Real.log P ≤ S) :
    IsConvexMeasureLePred152 w ω S G n V q := by
  obtain ⟨⟨U, hU, hV0⟩, ⟨g, hg0, hg1⟩, h_prod_le_hyp_18⟩ := hR
  intro a c B e ha hc haS hca hB he h
  obtain ⟨hS, h_step_hyp_57512, h_log_le_hyp_990, hΛ⟩ := id hreg
  have coeff_ne_zero_of_val_lem : ω.S.Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    have h1 := ω.artin_galois_eq_of_sum_lem_26
    rw [hem, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P₀, hP₀⟩ := coeff_ne_zero_of_val_lem
  have h_le_hyp_7304 : CoreArithmeticNs1650 ≠ 0 := by
    rintro rfl
    exact (h_prod_le_hyp_18 P₀ hP₀).1 (dvd_zero _)
  have h_step_hyp_62268 : Loc (V 0) := by
    rw [hV0]
    exact hU.1.comp fun x => (x.val : ℤ)
  have h_step_hyp_20186 : Loc (V 1) := by
    have hL := ((h_step_hyp_62268.convex_measure_eq_lem_1760 g).mvpoly_poly_eq_lem_28 h_step_hyp_62268).comp fun p : ℤ × ℤ => (p.1 - p.2) / (CoreArithmeticNs1650 : ℤ)
    convert hL using 1
    funext o
    have h1 := congrFun hg0 o
    simp only [Function.comp_apply, mvpoly_poly_eq_lem_28] at h1 ⊢
    rw [h1, add_sub_cancel_left, Int.mul_ediv_cancel_left _ (by exact_mod_cast h_le_hyp_7304)]
  have h_mem_hyp_1054 : ∀ m μ, ((c m μ : ℝ≥0) : ℝ) ≤ S := fun m μ => (NNReal.coe_le_coe.2 (hca m μ)).trans (haS m μ)
  have hab : ∀ α, ConvexMeasureNs1910 n (![a, c] α) := by
    intro α
    fin_cases α
    · exact ha
    · exact hc
  have supp_coeff_le_of_mvpoly_poly_lem_80 : ∀ α m μ, ((![a, c] α m μ : ℝ≥0) : ℝ) ≤ S := by
    intro α m μ
    fin_cases α
    · exact haS m μ
    · exact h_mem_hyp_1054 m μ
  have hst : ConvexMeasureShapesNs ω S n (fun _ => ![a, c]) :=
    ⟨fun P _ => ⟨hab, supp_coeff_le_of_mvpoly_poly_lem_80⟩, by norm_num <;> linarith, hn⟩
  have core_arithmetic_eq_of_has_deriv_lem_2 := CombinatoricsGraphNs232.ConvexMeasureNs1088.tensor_liouville_eq_of_matrix_lem hst h convexMeasureDef_150
  have sumDef_588 : (fun P => (fun _ : Nat.Primes => ![a, c]) P ∘ convexMeasureDef_150.symm) =
      fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c := by
    funext P x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  have h_step_hyp_20834 : V ∘ convexMeasureDef_150.symm = Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1 := by
    funext x
    rcases x with ⟨⟩ | ⟨⟩ <;> rfl
  rw [sumDef_588, h_step_hyp_20834] at core_arithmetic_eq_of_has_deriv_lem_2
  have h_step_hyp_18170 : ∀ P ∈ ω.S, ∃ E : Fin 2 → towerBound → ZMod ((P : ℕ) ^ n), CombinatoricsGraphNs150 (tau_2 S) E V ∧ Indep (E 1) (mvpoly_poly_eq_lem_28 (V 0) (E 0)) :=
    fun P hP => (h_prod_le_hyp_18 P hP).2
  have h_step_hyp_46074 : ∀ {m : ℕ} [NeZero m] {E : Fin 2 → towerBound → ZMod m}, (MatrixLinearNs1134 fun o α => E α o) →
      MatrixLinearNs1134 (E 0) ∧ MatrixLinearNs1134 (E 1) := by
    intro m _ E hE
    have h1 := hE.comp (convex_measure_eq_lem_4216 (piFinTwoEquiv fun _ => ZMod m))
    have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (E 0) (E 1)) := by
      convert h1 using 1
      funext o
      rfl
    exact ⟨(convex_measure_iff_lem_102.1 h2).1, (convex_measure_iff_lem_102.1 h2).2.1⟩
  have matrix_linear_le_lem_796 : ∀ {m : ℕ} [NeZero m] {Z : towerBound → ZMod m}, MatrixLinearNs1134 Z → MatrixLinearNs1134 fun o (_ : Unit) => Z o := by
    intro m _ Z IsConvexMeasureExistsPred82
    exact IsConvexMeasureExistsPred82.comp (convex_measure_eq_lem_4216 (Equiv.funUnique Unit (ZMod m)).symm)
  have h_le_hyp_7034 : ArtinGaloisNs2378 ω S n (fun _ => Sum.elim (fun _ : Unit => a) fun _ : Unit => c)
      (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) := by
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [h_step_hyp_62268, h_step_hyp_20186], by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_step_hyp_18170 P hP
    refine ⟨fun x => by rcases x with ⟨⟩ | ⟨⟩; exacts [ha, hc],
      fun x m μ => by rcases x with ⟨⟩ | ⟨⟩; exacts [haS m μ, h_mem_hyp_1054 m μ], hn P hP,
      Sum.elim (fun _ => E 0) (fun _ => E 1), ?_, ?_⟩
    · have h1 := hE.1.comp (convex_measure_eq_lem_4216 (convexMeasureDef_150.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
  have hsub : ArtinGaloisNs2378 ω S n (fun _ _ => a) fun _ : Unit => V 0 := by
    refine ⟨fun _ => h_step_hyp_62268, by norm_num <;> linarith, fun P hP => ?_⟩
    obtain ⟨E, hE, -⟩ := h_step_hyp_18170 P hP
    exact ⟨fun _ => ha, fun _ m μ => haS m μ, hn P hP, fun _ => E 0, matrix_linear_le_lem_796 (h_step_hyp_46074 hE.1).1, fun _ => hE.2 0⟩
  have hind : ∀ P ∈ ω.S, ∃ (E : Unit → towerBound → ZMod ((P : ℕ) ^ n)) (E' : Unit → towerBound → ZMod ((P : ℕ) ^ n)),
      CombinatoricsGraphNs150 (tau_2 S) (Sum.elim E E') (Sum.elim (fun _ : Unit => V 0) fun _ : Unit => V 1) ∧
        Indep (fun o α => E' α o) (mvpoly_poly_eq_lem_28 (fun o (α : Unit) => (fun _ : Unit => V 0) α o) fun o α => E α o) := by
    intro P hP
    obtain ⟨E, hE, hI⟩ := h_step_hyp_18170 P hP
    refine ⟨fun _ => E 0, fun _ => E 1, ⟨?_, ?_⟩, ?_⟩
    · have h1 := hE.1.comp (convex_measure_eq_lem_4216 (convexMeasureDef_150.arrowCongr (Equiv.refl (ZMod ((P : ℕ) ^ n)))))
      convert h1 using 1
      funext o x
      rcases x with ⟨⟩ | ⟨⟩ <;> rfl
    · intro x
      rcases x with ⟨⟩ | ⟨⟩
      · exact hE.2 0
      · exact hE.2 1
    · exact hI.mono (convex_measure_exists_lem_434 (E 1) fun x _ => x)
        (convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 (V 0) (E 0)) fun p => ((fun _ => p.1 : Unit → ℤ), (fun _ => p.2 : Unit → ZMod _)))
  have h_step_hyp_35236 := CombinatoricsGraphNs232.ConvexMeasureNs1088.drop hreg h_le_hyp_7034 hsub hind
    (by have := pow_nonneg (by linarith : (0 : ℝ) ≤ S) 50; linarith) (by linarith) core_arithmetic_eq_of_has_deriv_lem_2
  have hX : MatrixLinearNs1134 fun o (_ : Unit) => U o := matrix_linear_le_lem_796 hU
  have h_eq_hyp_48 : (fun _ : Unit => V 0) = fun α : Unit => core_arithmetic_iff_lem_206 ((fun _ : Unit => U) α) := by
    funext _
    exact hV0
  rw [h_eq_hyp_48] at h_step_hyp_35236
  have h_step_hyp_32506 : ConvexMeasureShapesNs ω S n (fun _ _ => a : Nat.Primes → Unit → ℕ → ℝ → ℝ≥0) :=
    ⟨fun P _ => ⟨fun _ => ha, fun _ m μ => haS m μ⟩, by norm_num <;> linarith, hn⟩
  exact CombinatoricsGraphNs232.artin_galois_prop_of_prime_lem_20 h_step_hyp_32506 hX h_step_hyp_35236

end ConvexMeasureNs1094
end AnalyticZeroFree
