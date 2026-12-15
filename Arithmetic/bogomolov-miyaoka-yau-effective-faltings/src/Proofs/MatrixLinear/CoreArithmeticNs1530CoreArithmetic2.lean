import Proofs.CoreArithmetic.CoreArithmeticNs1530CoreArithmeticIff

noncomputable section
namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
open ArtinGaloisNs1868.V Module

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F]

def core_arithmetic_prop_lem_2 (E : CoreArithmeticNs1746 k F) (S : Finset (CoreArithmeticNs226 k F)) : CoreArithmeticNs1746 k F := E - 2 • ∑ P ∈ S, IsConvexMeasureExistsPred2 P

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F] in
theorem polynomial_rings_ne_zero_lem_460 (E : CoreArithmeticNs1746 k F) (S : Finset (CoreArithmeticNs226 k F)) (P : CoreArithmeticNs226 k F) :
    core_arithmetic_prop_lem_2 E S P = if P ∈ S then E P - 2 else E P := by
  simp only [core_arithmetic_prop_lem_2, Finsupp.sub_apply, Finsupp.smul_apply, Finsupp.finsetSum_apply, Finsupp.single_apply,
    Finset.sum_ite_eq']
  split_ifs <;> simp

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F] in
theorem convex_measure_le_lem_4042 (E : CoreArithmeticNs1746 k F) (S : Finset (CoreArithmeticNs226 k F)) : core_arithmetic_prop_lem_2 E S ≤ E := fun P => by
  rw [polynomial_rings_ne_zero_lem_460]; split_ifs <;> omega

omit [IsAlgClosed k] [CharZero k] [CoreArithmeticNs2252 k F] in
theorem card_deg_le_lem_8 (E : CoreArithmeticNs1746 k F) (S : Finset (CoreArithmeticNs226 k F)) : (core_arithmetic_prop_lem_2 E S).degree = E.degree - 2 * S.card := by
  simp [core_arithmetic_prop_lem_2, map_sub, map_nsmul, map_sum, Finsupp.degree_single]

theorem matrix_linear_le_of_deg_lem (matrix_eq_zero_lem_168 : CoreArithmeticNs50.ConvexMeasureNs280) {E E' : CoreArithmeticNs1746 k F} {P : CoreArithmeticNs226 k F} (hE : E' P = E P)
    (hd : 2 * (genus k F : ℤ) ≤ E'.degree) : ¬ matrixDef_200 E' ≤ matrixDef_200 (E - IsConvexMeasureExistsPred2 P) := fun h => by
  have e : matrixDef_200 (E' - IsConvexMeasureExistsPred2 P) = matrixDef_200 E' := le_antisymm (artin_galois_le_lem_3462 (sub_le_self _ (by simp))) fun x hx => by
    refine artin_galois_iff_lem_392.2 fun Q => ?_
    rcases eq_or_ne Q P with rfl | q
    · simpa [Finsupp.sub_apply, hE] using artin_galois_iff_lem_392.1 (h hx) Q
    · simpa [Finsupp.sub_apply, Finsupp.single_eq_of_ne q] using artin_galois_iff_lem_392.1 hx Q
  have r1 := (matrix_eq_zero_lem_168 k F).1 E' (by omega)
  have r2 := (matrix_eq_zero_lem_168 k F).1 (E' - IsConvexMeasureExistsPred2 P) (by rw [map_sub, Finsupp.degree_single]; omega)
  have e' : tensorLiouvilleDef_12 (E' - IsConvexMeasureExistsPred2 P) = tensorLiouvilleDef_12 E' := congrArg (fun V : Submodule k F => finrank k V) e
  rw [e', map_sub, Finsupp.degree_single] at r2
  omega

theorem matrix_linear_exists_lem_126 {E : CoreArithmeticNs1746 k F} {S T : Finset (CoreArithmeticNs226 k F)} {x : F} (hx : x ∈ matrixDef_200 E)
    (hS : ∀ P ∈ S, P.1 x = WithZero.exp (E P)) (hT : ∀ P ∈ T, P ∉ S → ¬ matrixDef_200 (core_arithmetic_prop_lem_2 E S) ≤ matrixDef_200 (E - IsConvexMeasureExistsPred2 P)) :
    ∃ y ∈ matrixDef_200 E, (∀ P ∈ S ∪ T, P.1 y = WithZero.exp (E P)) ∧
      ∀ P ∈ S, P.1 (y - x) ≤ WithZero.exp (E P - 2) := by
  classical
  set W := (k ∙ x) ⊔ matrixDef_200 (core_arithmetic_prop_lem_2 E S)
  have hW : W ≤ matrixDef_200 E := sup_le ((Submodule.span_singleton_le_iff_mem _ _).2 hx) (artin_galois_le_lem_3462 (convex_measure_le_lem_4042 E S))
  have matrix_linear_exists_of_submodule_lem_12 : ∀ P ∈ S, matrixDef_200 (core_arithmetic_prop_lem_2 E S) ≤ matrixDef_200 (E - IsConvexMeasureExistsPred2 P) := fun P hP => artin_galois_le_lem_3462 fun Q => by
    rw [polynomial_rings_ne_zero_lem_460, Finsupp.sub_apply, Finsupp.single_apply]
    by_cases h : P = Q
    · subst h; simp only [hP, if_true]; omega
    · simp only [h, if_false, sub_zero]; split_ifs <;> omega
  obtain ⟨f, hf, hfe⟩ := matrix_linear_exists_of_submodule_lem_20 hW (S ∪ T) fun P hP c => by
    by_cases h : P ∈ S
    · exact (core_arithmetic_iff_lem_6 hx).2 (hS P h) (c (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)))
    · exact hT P ((Finset.mem_union.1 hP).resolve_left h) h (le_sup_right.trans c)
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hf
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hy
  by_cases s0 : s = 0
  · subst s0
    refine ⟨_, hW hf, hfe, fun P hP => absurd (matrix_linear_exists_of_submodule_lem_12 P hP hz) ?_⟩
    have := (core_arithmetic_iff_lem_6 (hW hf)).2 (hfe P (Finset.mem_union_left _ hP))
    simpa using this
  refine ⟨s⁻¹ • (s • x + z), Submodule.smul_mem _ _ (hW hf), fun P hP => ?_, fun P hP => ?_⟩
  · rw [Algebra.smul_def, map_mul, P.2.2 _ (inv_ne_zero s0), one_mul]
    exact hfe P hP
  · rw [smul_add, smul_smul, inv_mul_cancel₀ s0, one_smul, add_sub_cancel_left, Algebra.smul_def, map_mul,
      P.2.2 _ (inv_ne_zero s0), one_mul]
    have := artin_galois_iff_lem_392.1 hz P
    rwa [polynomial_rings_ne_zero_lem_460, ite_eq_left_iff.mpr (fun h => absurd hP h)] at this

theorem IsCoreArithmeticExistsPred22 (matrix_eq_zero_lem_168 : CoreArithmeticNs50.ConvexMeasureNs280) {E : CoreArithmeticNs1746 k F} {S : Finset (CoreArithmeticNs226 k F)} {τ : CoreArithmeticNs226 k F → F}
    (hτ : ∀ P ∈ S, P.1 (τ P) = WithZero.exp (E P)) (hE : 2 * (genus k F : ℤ) + 2 * S.card + 1 ≤ E.degree) :
    ∃ y₀ ∈ matrixDef_200 E, ∃ y₁ ∈ matrixDef_200 E, y₀ ≠ 0 ∧ (∀ P, P.1 y₀ = WithZero.exp (E P) ∨ P.1 y₁ = WithZero.exp (E P)) ∧
      ∀ P ∈ S, P.1 (y₀ - τ P) ≤ WithZero.exp (E P - 2) ∧
        P.1 (y₁ - τ P * (1 + P.u)) ≤ WithZero.exp (E P - 2) := by
  have hd : 2 * (genus k F : ℤ) ≤ (core_arithmetic_prop_lem_2 E S).degree := by rw [card_deg_le_lem_8]; omega
  have h_not_hyp_26 : ∀ P, P ∉ S → ¬ matrixDef_200 (core_arithmetic_prop_lem_2 E S) ≤ matrixDef_200 (E - IsConvexMeasureExistsPred2 P) := fun P hP =>
    matrix_linear_le_of_deg_lem matrix_eq_zero_lem_168 (by rw [polynomial_rings_ne_zero_lem_460, if_neg hP]) hd
  have lt : ∀ P : CoreArithmeticNs226 k F, WithZero.exp (E P - 2) < WithZero.exp (E P) := fun P => WithZero.exp_lt_exp.2 (by omega)
  have mvpoly_poly_ideal_eq_zero_lem_10 : ∀ a : CoreArithmeticNs226 k F → F, (∀ P ∈ S, P.1 (a P) ≤ WithZero.exp (E P)) →
      ∃ x ∈ matrixDef_200 E, ∀ P ∈ S, P.1 (x - a P) ≤ WithZero.exp (E P - 2) := by
    intro a ha
    have hα : (fun P => if P ∈ S then a P else 0) ∈ MatrixLinearNs2008 E := fun P => by
      by_cases h : P ∈ S
      · simpa [h] using ha P h
      · simp [h]
    obtain ⟨x, hx, h⟩ := (matrix_eq_zero_lem_168 k F).2 E (core_arithmetic_prop_lem_2 E S) (convex_measure_le_lem_4042 E S) (by omega) _ hα
    refine ⟨x, hx, fun P hP => ?_⟩
    have h' : P.1 ((fun P => if P ∈ S then a P else 0) P - x) ≤ WithZero.exp (core_arithmetic_prop_lem_2 E S P) := h P
    rw [Valuation.map_sub_swap]
    simpa [hP, polynomial_rings_ne_zero_lem_460] using h'
  have u1 : ∀ P : CoreArithmeticNs226 k F, P.1 (1 + P.u) = 1 := fun P =>
    Valuation.map_one_add_of_lt _ (by rw [P.artin_galois_ne_zero_lem_570.1, ← WithZero.exp_zero]; exact WithZero.exp_lt_exp.2 (by omega))
  obtain ⟨x₀, hx₀, j₀⟩ := mvpoly_poly_ideal_eq_zero_lem_10 τ fun P hP => (hτ P hP).le
  obtain ⟨x₁, hx₁, j₁⟩ := mvpoly_poly_ideal_eq_zero_lem_10 (fun P => τ P * (1 + P.u)) fun P hP => by rw [map_mul, u1, mul_one, hτ P hP]
  have e₀ : ∀ P ∈ S, P.1 x₀ = WithZero.exp (E P) := fun P hP => by
    rw [← hτ P hP]; exact Valuation.map_eq_of_sub_lt _ ((j₀ P hP).trans_lt (by rw [hτ P hP]; exact lt P))
  have e₁ : ∀ P ∈ S, P.1 x₁ = WithZero.exp (E P) := fun P hP => by
    have : P.1 (τ P * (1 + P.u)) = WithZero.exp (E P) := by rw [map_mul, u1, mul_one, hτ P hP]
    rw [← this]; exact Valuation.map_eq_of_sub_lt _ ((j₁ P hP).trans_lt (by rw [this]; exact lt P))
  obtain ⟨P₀, hP₀⟩ := Infinite.exists_notMem_finset S
  obtain ⟨y₀, hy₀, f₀, g₀⟩ := matrix_linear_exists_lem_126 (T := {P₀}) hx₀ e₀ fun P hP h => by
    rw [Finset.mem_singleton] at hP; subst hP; exact h_not_hyp_26 _ h
  have sumDef_200 : y₀ ≠ 0 := core_arithmetic_ne_zero_lem_280 (f₀ P₀ (by simp))
  have h_step_hyp_7534 : {P : CoreArithmeticNs226 k F | P.1 y₀ ≠ WithZero.exp (E P)}.Finite := ((convex_measure_lt_lem_4 sumDef_200).union E.support.finite_toSet).subset
    fun P h => by
      by_contra c
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, Finset.mem_coe, Finsupp.mem_support_iff] at c
      exact h (by rw [c.1, c.2, WithZero.exp_zero])
  obtain ⟨y₁, hy₁, f₁, g₁⟩ := matrix_linear_exists_lem_126 (T := h_step_hyp_7534.toFinset) hx₁ e₁ fun P _ h => h_not_hyp_26 P h
  refine ⟨y₀, hy₀, y₁, hy₁, sumDef_200, fun P => ?_, fun P hP => ⟨?_, ?_⟩⟩
  · by_cases h : P.1 y₀ = WithZero.exp (E P)
    · exact .inl h
    · exact .inr (f₁ P (Finset.mem_union_right _ (by simpa using h)))
  · rw [show y₀ - τ P = (y₀ - x₀) + (x₀ - τ P) by ring]
    exact Valuation.map_add_le _ (g₀ P hP) (j₀ P hP)
  · rw [show y₁ - τ P * (1 + P.u) = (y₁ - x₁) + (x₁ - τ P * (1 + P.u)) by ring]
    exact Valuation.map_add_le _ (g₁ P hP) (j₁ P hP)

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs1530
