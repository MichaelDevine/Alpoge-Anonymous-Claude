module
public import Proofs.AbelianHeights.AbelianHeightsNs156FieldPolyLe

@[expose] public section

noncomputable section

namespace Corollaries.AbelianHeightsNs156

open MvPolynomial WittSubspaceNs82 CombinatoricsGraphPointsNs

variable {F : Type} [Field F] {d : ℕ} (f : CombinatoricsGraphPointsNs F d) (β : F)

private theorem polynomial_rings_exists_of_deriv_lem_2 {j : ℕ} {a : AlgebraicClosure F}
    (h0 : aeval ![a, 1] (f.mvpolyPolyDef_956 β j) = 0)
    (h1 : aeval ![a, 1] (pderiv 0 (f.mvpolyPolyDef_956 β j)) ≠ 0) : ∃ τ, f.IsDerivNeZeroPred β τ a := by
  classical
  have hex : ∃ s, aeval ![a, 1] (f.mvpolyPolyDef_956 β s) = 0 := ⟨j, h0⟩
  obtain ⟨τ, h_le_hyp_8702, h_step_hyp_56328⟩ : ∃ τ, aeval ![a, 1] (f.mvpolyPolyDef_956 β τ) = 0 ∧
      ∀ s < τ, aeval ![a, 1] (f.mvpolyPolyDef_956 β s) ≠ 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs⟩
  have h_le_hyp_14316 : τ ≤ j := not_lt.mp fun h => h_step_hyp_56328 j h h0
  refine ⟨τ, ⟨h_le_hyp_8702, h_step_hyp_56328⟩, fun core_arithmetic_exists_lem_828 => h1 ?_⟩
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  set y : Fin 2 → AlgebraicClosure F := fun e => aeval ![a, 1] (f.mvpolyPolyMvpolyDef_16 τ e) with hy
  have h_ne_zero_hyp_1830 : y ≠ 0 := by rw [hy, polynomial_rings_eq_lem_5664]; exact polynomial_rings_ne_zero_lem_478 f τ hx
  have h_eq_hyp_9130 : y 0 = algebraMap F _ β * y 1 := by
    have := h_le_hyp_8702
    simp only [mvpolyPolyDef_956, map_sub, map_mul, aeval_C] at this
    rw [sub_eq_zero] at this
    simpa only [hy] using this
  have hy1 : y 1 ≠ 0 := fun h => h_ne_zero_hyp_1830 (by funext e; fin_cases e <;> simp [h_eq_hyp_9130, h])
  have hj : j = (j - τ) + τ := by omega
  have hT : aeval y (f.mvpolyPolyDef_956 β (j - τ)) = 0 := by
    have := h0
    rwa [hj, polynomial_rings_eq_lem_3530, aeval_bind₁] at this
  have hfac := (deriv_eq_of_mvpoly_poly_lem_22 (Ψ := f.mvpolyPolyMvpolyDef_16 τ) (f.polynomial_rings_prop_lem_1546 β (j - τ))
    (x := ![a, 1]) (y := y) (fun e => rfl) hT).1
  have hW : y 1 * aeval ![a, 1] (pderiv 0 (f.mvpolyPolyMvpolyDef_16 τ 0)) -
      y 0 * aeval ![a, 1] (pderiv 0 (f.mvpolyPolyMvpolyDef_16 τ 1)) = 0 := by
    simp only [mvpolyPolyDef_956, map_sub, pderiv_C_mul, map_mul, aeval_C] at core_arithmetic_exists_lem_828
    rw [h_eq_hyp_9130]
    linear_combination y 1 * core_arithmetic_exists_lem_828
  rw [hW, mul_zero, ← polynomial_rings_eq_lem_3530, ← hj] at hfac
  exact (mul_eq_zero.mp hfac).resolve_left hy1

private theorem polynomial_rings_exists_lem_98 {j : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (hx1 : x 1 ≠ 0) (h : f.IsDerivExistsPred10 β j x) : ∃ τ, f.IsDerivNeZeroPred β τ (x 0 / x 1) := by
  have hx : x = x 1 • ![x 0 / x 1, 1] := by
    funext e
    fin_cases e
    · simp
      field_simp
    · simp
  have hG := f.polynomial_rings_prop_lem_1546 β j
  obtain ⟨h0, k, hk⟩ := h
  rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hG] at h0
  rw [hx, polynomial_rings_eq_of_mvpoly_poly_lem_662 hG.pderiv] at hk
  have h_deriv_hyp_28 := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero _ hx1)
  refine polynomial_rings_exists_of_deriv_lem_2 f β h_deriv_hyp_28 fun core_arithmetic_exists_lem_828 => ?_
  have he := deriv_sum_eq_of_mvpoly_poly_lem_152 hG ![x 0 / x 1, 1]
  rw [h_deriv_hyp_28, mul_zero, core_arithmetic_exists_lem_828, mul_zero, zero_add] at he
  have matrix_linear_eq_zero_lem_1192 : aeval ![x 0 / x 1, 1] (pderiv 1 (f.mvpolyPolyDef_956 β j)) = 0 := by simpa using he
  fin_cases k
  · exact hk (by simp [core_arithmetic_exists_lem_828])
  · exact hk (by simp [matrix_linear_eq_zero_lem_1192])

private theorem poly_abs_exists_lem_4 (τ : ℕ) : {a | f.IsDerivNeZeroPred β τ a}.Finite := by
  by_cases hP : polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β τ) = 0
  · refine Set.finite_empty.subset fun a ha => ha.2 ?_
    rw [← abelian_heights_eq_lem_876, ← poly_deriv_eq_of_mvpoly_lem_2, hP]
    simp
  · refine ((polynomial_rings_eq_of_mvpoly_poly_lem_1040 (f.mvpolyPolyDef_956 β τ)).rootSet_finite (AlgebraicClosure F)).subset fun a ha => ?_
    rw [Polynomial.mem_rootSet, abelian_heights_eq_lem_876]
    exact ⟨hP, ha.1.1⟩

private theorem polynomial_rings_exists_lem_376 (h_ncard_lt_hyp : f.IsPrimeSpectrumAbsExistsPred2 β) (L : ℕ) :
    ∃ i ≥ L, ∃ a, f.IsDerivNeZeroPred β i a := by
  by_contra! hL
  have hsub : {P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) |
      P.rep 1 = 0}.Subsingleton := by
    intro P hP Q hQ
    have h_ne_zero_hyp_604 : Q.rep 0 ≠ 0 := fun h0 =>
      Q.rep_nonzero (by funext e; fin_cases e <;> simp_all)
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 0 / Q.rep 0, ?_⟩
    funext e
    fin_cases e <;> simp_all
  have hinj : Set.InjOn
      (fun P : Projectivization (AlgebraicClosure F) (Fin 2 → AlgebraicClosure F) =>
        P.rep 0 / P.rep 1)
      ({P | ∃ i, f.IsDerivExistsPred10 β i P.rep} \ {P | P.rep 1 = 0}) := by
    intro P hP Q hQ hPQ
    have hP1 : P.rep 1 ≠ 0 := hP.2
    have h_step_hyp_9322 : Q.rep 1 ≠ 0 := hQ.2
    rw [← P.mk_rep, ← Q.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨P.rep 1 / Q.rep 1, ?_⟩
    simp only at hPQ
    rw [div_eq_div_iff hP1 h_step_hyp_9322] at hPQ
    funext e
    fin_cases e <;> simp only [Fin.zero_eta, Fin.mk_one, Pi.smul_apply, smul_eq_mul]
    · rw [div_mul_eq_mul_div, div_eq_iff h_step_hyp_9322]
      linear_combination -hPQ
    · exact div_mul_cancel₀ _ h_step_hyp_9322
  refine ((h_ncard_lt_hyp.sdiff hsub.finite).image hinj) (((Set.finite_Iio L).biUnion
    fun τ _ => poly_abs_exists_lem_4 f β τ).subset ?_)
  rintro _ ⟨P, ⟨⟨j, hj⟩, hP1⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := polynomial_rings_exists_lem_98 f β hP1 hj
  refine Set.mem_biUnion (x := τ) ?_ hτ
  by_contra h
  exact hL τ (not_lt.mp h) _ hτ

private theorem polynomial_rings_prop_lem_374 {s : ℕ} {x : Fin 2 → AlgebraicClosure F}
    (h : f.IsDerivExistsPred10 β (s + 1) x) : f.IsDerivExistsPred10 β s (f.abelianHeightsDef_250 x) := by
  obtain ⟨h0, k, hk⟩ := h
  have hT : f.mvpolyPolyDef_956 β (s + 1) = bind₁ f.form (f.mvpolyPolyDef_956 β s) := by
    rw [polynomial_rings_eq_lem_3530, polynomial_rings_eq_lem_4498]
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ G, aeval x (bind₁ f.form G) = aeval (f.abelianHeightsDef_250 x) G := fun G => by
    rw [aeval_bind₁]
    rfl
  refine ⟨by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← hT]; exact h0, ?_⟩
  by_contra! core_arithmetic_eq_lem_7230
  apply hk
  rw [hT, deriv_sum_eq_of_mvpoly_poly_lem_42]
  simp [Fin.sum_univ_two, matrix_linear_eq_of_mvpoly_poly_lem_12, core_arithmetic_eq_lem_7230]

private theorem polynomial_rings_prop_lem_1130 {s : ℕ} (k : ℕ) {x : Fin 2 → AlgebraicClosure F}
    (h : f.IsDerivExistsPred10 β (s + k) x) : f.IsDerivExistsPred10 β s (f.abelianHeightsDef_250^[k] x) := by
  induction k generalizing x with
  | zero => simpa using h
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    exact ih (polynomial_rings_prop_lem_374 f β h)

theorem polynomial_rings_eq_lem_444 : AbelianHeightsStruct30 := by
  intro F _ _ d f β _ h_ncard_lt_hyp i
  obtain ⟨j, hj, a, ha⟩ := polynomial_rings_exists_lem_376 f β h_ncard_lt_hyp i
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  have hx : (![a, 1] : Fin 2 → AlgebraicClosure F) ≠ 0 := fun h => by simpa using congrFun h 1
  refine ⟨f.abelianHeightsDef_250^[k] ![a, 1], polynomial_rings_ne_zero_lem_478 f k hx,
    polynomial_rings_prop_lem_1130 f β k ⟨ha.1.1, 0, ha.2⟩, fun s hs => ?_⟩
  rw [polynomial_rings_eq_lem_790]
  exact ha.1.2 _ (by omega)

end Corollaries.AbelianHeightsNs156
