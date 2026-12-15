import Proofs.ArtinGalois.ConvexMeasureSitesNsMatrixLinearNs332
import Proofs.CombinatoricsGraph.PSumEq18

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.Z.ConvexMeasureSitesNs
open Matrix MvPolynomial Filter Topology PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.L PureShimura.MatrixLinearNs806
open MatrixLinearNs2372 (ConvexMeasureNs1122)
open MatrixLinearNs2372.F (linear_recurrence_le_lem AlgebraicNumbers)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.CombinatoricsGraphNs1064 (IsDiffAbsExistsPred)
variable {M : ℕ} {D : PolynomialRingsNs280} (C : D.LinearRecurrenceNs6) (c₁ : Fin (C.r 3)) (T : Finset (Fin (C.r 3))) (c₀ : Fin (C.r M))

theorem val_eq_lem_110 (O : ValuationSubring ℂ) {a b : ℕ} (d : a ∣ b) (h : O.valuation (b : ℂ) = 1) : O.valuation (a : ℂ) = 1 := by
  obtain ⟨c, rfl⟩ := d
  rw [Nat.cast_mul, map_mul] at h
  exact ((O.valuation_le_one_iff _).2 (natCast_mem O a)).antisymm
    (h.ge.trans (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (natCast_mem O c))))
theorem combinatorics_graph_exists_lem_178 (O : ValuationSubring ℂ) {κ : Type} [Finite κ] {u : κ → ℂ} (h : u ≠ 0) : ∃ a, u a ≠ 0 ∧ ∀ i, u i / u a ∈ O := by
  obtain ⟨b, matrix_linear_eq_lem_4104⟩ := Function.ne_iff.1 h
  haveI : Nonempty κ := ⟨b⟩
  obtain ⟨a, e⟩ := Finite.exists_max fun i => O.valuation (u i)
  have p := (zero_lt_iff.2 (O.valuation.ne_zero_iff.2 matrix_linear_eq_lem_4104)).trans_le (e b)
  exact ⟨a, O.valuation.ne_zero_iff.1 p.ne', fun i => (O.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact (div_le_one₀ p).2 (e i))⟩

def matrixDef_724 : Set (Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ) := {e | ∃ x ∈ D.X, ∃ γ : Fin 2 → matrixLinearDef_768 D.n,
  γ 1 * (γ 0)⁻¹ ∉ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ C.θ 3 x c₁ ≠ 0 ∧ (fun i => e (.inl (some i))) = linear_recurrence_le_lem (C.θ 3) c₁ x ∧
  e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, γ s ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ C.θ M (arithmeticAction (γ s) x) c₀ ≠ 0 ∧
    (fun i => e (.inr (s, i))) = linear_recurrence_le_lem (C.θ M) c₀ (arithmeticAction (γ s) x)}
variable {C c₁ T c₀} (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M)
include M0 LinearRecurrenceNs110
theorem tensor_liouville_ne_zero_lem_10 {e} (h : e ∈ matrixDef_724 C c₁ T c₀) : ∃ b, e (.inr (1, b)) - e (.inr (0, b)) ≠ 0 := by
  obtain ⟨x, m, γ, n, -, -, -, a⟩ := h
  by_contra! k
  obtain ⟨β, b, e⟩ := ((C.base M M0 LinearRecurrenceNs110).1.sep _ (polynomial_rings_mem_lem_224 (a 0).1 m) _ (polynomial_rings_mem_lem_224 (a 1).1 m)).1 (matrix_linear_prop_lem_1048 (a 0).2.1 (a 1).2.1 fun b =>
    (congrFun (a 1).2.2 b).symm.trans ((sub_eq_zero.1 (k b)).trans (congrFun (a 0).2.2 b)))
  have := congrArg Subtype.val (CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem card_abs_eq_lem_4 dvd_rfl m ⟨(γ 1)⁻¹ * (β * γ 0), mul_mem (inv_mem (a 1).1)
    (mul_mem (core_arithmetic_le_lem_6248 LinearRecurrenceNs110 b) (a 0).1)⟩ (by rw [CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, ← e, matrix_linear_eq_lem_4446]))
  rw [inv_mul_eq_one.1 this, mul_inv_cancel_right] at n
  exact n b
theorem polynomial_rings_mem_lem_102 (σ : ℂ ≃+* ℂ) (h : ∀ a ∈ AlgebraicNumbers, σ a = a) : ∀ e ∈ matrixDef_724 C c₁ T c₀, (fun j => σ (e j)) ∈ matrixDef_724 C c₁ T c₀ := by
  rintro e ⟨x, m, γ, n, n1, e1, e2, a⟩
  have ex := C.ex M σ M0 LinearRecurrenceNs110 (h _ (artin_galois_iff_lem_346 C M0 LinearRecurrenceNs110))
  obtain ⟨x', u, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ex.1 x m
  have j := (C.ex 3 σ three_pos dvd_rfl (h _ (artin_galois_iff_lem_346 C three_pos dvd_rfl))).2 _ _ _ linear_recurrence_eq_lem_486 (C.wf _ _ _ _ linear_recurrence_eq_lem_486).2.2.1
  have k : ∀ s, ∃ β ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, MatrixLinearNs774 M (γ s).1 β.1 ∧ MatrixLinearNs2372.F.ArtinGaloisNs4 D.X (C.θ M) σ (arithmeticAction (γ s) x) (arithmeticAction β x') := fun s => by
    obtain ⟨z, v, l1, sqrtNormIntegralDef⟩ := ex.1 _ (polynomial_rings_mem_lem_224 (a s).1 m)
    obtain ⟨β, b, rfl, l⟩ := (matrixLinearDef_1564 C).matrix_linear_eq_lem_120 linear_recurrence_eq_lem_486 (a s).1 l1
    have := core_arithmetic_dvd_lem_168 (matrix_eq_lem_450 (matrix_dvd_lem_12 sqrtNormIntegralDef artin_galois_eq_lem_6518)) (core_arithmetic_dvd_lem_168 (l M M0) (matrix_dvd_lem_12 artin_galois_eq_lem_6518 linear_recurrence_eq_lem_500))
    rw [one_mul, mul_one] at this
    exact ⟨β, b, this, ex.2 _ _ _ l1 sqrtNormIntegralDef⟩
  choose β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 using k
  exact ⟨x', j.2.1, β, fun w => n ((core_arithmetic_iff_lem_334 (a 1).1 (a 0).1).2 (core_arithmetic_dvd_lem_168 (polynomial_rings_eq_lem_4406 1) (core_arithmetic_dvd_lem_168 ((core_arithmetic_iff_lem_334 (mvpoly_poly_eq_lem_1986 1) (mvpoly_poly_eq_lem_1986 0)).1 w)
    (matrix_eq_lem_450 (polynomial_rings_eq_lem_4406 0))))), (artin_galois_eq_zero_lem_948 j _).2 n1, _root_.funext fun i => (congrArg σ (congrFun e1 i)).trans (artin_galois_exists_lem_230 j _ i),
    by rw [← map_prod σ, ← map_mul, e2, map_one], fun s => ⟨mvpoly_poly_eq_lem_1986 s, (artin_galois_eq_zero_lem_948 (polynomial_rings_eq_lem_3516 s) _).2 (a s).2.1,
      _root_.funext fun i => (congrArg σ (congrFun (a s).2.2 i)).trans (artin_galois_exists_lem_230 (polynomial_rings_eq_lem_3516 s) _ i)⟩⟩
theorem closed_eq_lem_14 (c : ComplexAnalyticNs30 D) (hT : T ∈ C.𝒯 3) : IsClosed (matrixDef_724 C c₁ T c₀) := by
  refine isClosed_iff_ultrafilter.2 fun z 𝒰 le hE => ?_
  obtain ⟨p, hp⟩ := Eventually.choice (l := 𝒰.toFilter) (r := fun (e : Option (Fin (C.r 3)) ⊕ Fin 2 × Fin (C.r M) → ℂ)
    (p : IsPolynomialRingsEqPred490 D.n ℝ × (Fin 2 → matrixLinearDef_768 D.n)) => p.1 ∈ D.X ∧
    p.2 1 * (p.2 0)⁻¹ ∉ D.core_arithmetic_eq_of_matrix_lem_476 M ∧ C.θ 3 p.1 c₁ ≠ 0 ∧ (fun i => e (Sum.inl (some i))) = linear_recurrence_le_lem (C.θ 3) c₁ p.1 ∧
    e (.inl none) * ∏ i ∈ T, e (.inl (some i)) = 1 ∧ ∀ s, p.2 s ∈ D.core_arithmetic_eq_of_matrix_lem_476 3 ∧ C.θ M (arithmeticAction (p.2 s) p.1) c₀ ≠ 0 ∧
      (fun i => e (.inr (s, i))) = linear_recurrence_le_lem (C.θ M) c₀ (arithmeticAction (p.2 s) p.1))
    (Eventually.mono (f := 𝒰.toFilter) (p := fun e => e ∈ matrixDef_724 C c₁ T c₀) hE fun e he => by
      obtain ⟨x, m, γ, a⟩ := he
      exact ⟨(x, γ), m, a⟩)
  have t := tendsto_pi_nhds.1 (tendsto_id'.2 le)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := tendsto_nhds_unique_of_eventuallyEq
    ((t _).mul (tendsto_finset_prod T fun i _ => t _)) tendsto_const_nhds (hp.mono fun _ a => a.2.2.2.2.1)
  obtain ⟨g, y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50, h_eventually_hyp_96⟩ := tendsto_eventually_of_prod_lem c (polynomial_rings_eq_lem_3516 C) three_pos 𝒰 (z := fun e => (p e).1) (hp.mono fun _ a => ⟨a.1, a.2.2.1⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inl (some i))).congr' (hp.mono fun _ a => a.2.2.2.1)) hT (right_ne_zero_of_mul_eq_one e2)
  choose β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun s => IsSubmoduleIffPred M0 𝒰 (g := fun e => (p e).2 s * (g e)⁻¹)
    ((hp.and y2).mono fun _ a => mul_mem (a.1.2.2.2.2.2 s).1 (inv_mem a.2))
  refine ⟨y, core_arithmetic_le_lem_1694, β, fun w => ?_, IsWittSubspaceLtPred50, h_eventually_hyp_96.symm, e2, fun s => ⟨mvpoly_poly_eq_lem_1986 s, (polynomial_rings_ne_zero_of_tendsto_lem c (C.base M M0 LinearRecurrenceNs110).1 (polynomial_rings_mem_lem_224 (mvpoly_poly_eq_lem_1986 s) core_arithmetic_le_lem_1694)
    (tendsto_eq_lem_170 (mvpoly_poly_eq_lem_1986 s) h_val_hyp_172) (x := fun e => arithmeticAction ((p e).2 s) (p e).1) ((hp.and (polynomial_rings_eq_lem_4406 s)).mono fun e a => ⟨(a.1.2.2.2.2.2 s).2.1, ?_⟩)
    ((tendsto_pi_nhds.2 fun i => t (.inr (s, i))).congr' (hp.mono fun _ a => (a.2.2.2.2.2 s).2.2))).imp_right Eq.symm⟩⟩
  · obtain ⟨e, a, a0, a1⟩ := (hp.and ((polynomial_rings_eq_lem_4406 0).and (polynomial_rings_eq_lem_4406 1))).exists
    refine a.2.1 ?_
    convert mul_mem (mul_mem (inv_mem a1) w) a0 using 1
    group
  · have := core_arithmetic_prop_lem_226 (C.base M M0 LinearRecurrenceNs110).1 a.2 (polynomial_rings_mem_lem_224 (a.1.2.2.2.2.2 s).1 a.1.1)
    rwa [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, show β s * ((p e).2 s * (g e)⁻¹)⁻¹ * (p e).2 s = β s * g e by group, CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950] at this
theorem polynomial_rings_exists_lem_568 (cn : IsDiffAbsExistsPred) (c : ComplexAnalyticNs30 D) : ∀ e ∈ matrixDef_724 C c₁ T c₀, ∃ h, eval e h ≠ 0 ∧
    ∀ z, MatrixLinearNs332 (matrixDef_724 C c₁ T c₀) z → eval z h ≠ 0 → z ∈ matrixDef_724 C c₁ T c₀ := fun e he => by
  have B := (C.base M M0 LinearRecurrenceNs110).1
  obtain ⟨b, hb⟩ := tensor_liouville_ne_zero_lem_10 M0 LinearRecurrenceNs110 he
  obtain ⟨x, m, γ, -, -, -, -, a⟩ := he
  choose S s1 s2 using fun s => B.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 _ (polynomial_rings_mem_lem_224 (a s).1 m)
  refine ⟨(∏ s, ∏ i ∈ S s, MvPolynomial.X (.inr (s, i))) * (MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))),
    ?_, fun z hz h => ?_⟩
  · simp only [map_mul, map_prod, map_sub, eval_X]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => Finset.prod_ne_zero_iff.2 fun i w =>
      (congrFun (a s).2.2 i).trans_ne (div_ne_zero (Finset.prod_ne_zero_iff.1 (s2 s) i w) (a s).2.1)) hb
  simp only [map_mul, map_prod, map_sub, eval_X] at h
  have o : z (.inl (some c₁)) = 1 := by
    simpa only [eval_X, map_one] using hz.eq (MvPolynomial.X (.inl (some c₁))) 1 fun e ⟨x, _, _, _, n, w, _⟩ => by
      rw [eval_X, map_one]; exact (congrFun w c₁).trans (div_self n)
  have e2 : z (.inl none) * ∏ i ∈ T, z (.inl (some i)) = 1 := by
    simpa only [map_mul, map_prod, eval_X, map_one] using hz.eq (MvPolynomial.X (.inl none) *
      ∏ i ∈ T, MvPolynomial.X (.inl (some i))) 1 fun e ⟨x, _, _, _, _, _, w, _⟩ => by
        simpa only [map_mul, map_prod, eval_X, map_one] using w
  have k : ∀ s, ∃ y ∈ D.X, C.θ M y c₀ ≠ 0 ∧ (fun i => z (.inr (s, i))) = linear_recurrence_le_lem (C.θ M) c₀ y ∧
      (fun i => z (.inl (some i))) = linear_recurrence_le_lem (C.θ 3) c₁ y := fun s => by
    obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := artin_galois_exists_of_abs_prod_lem B (hz.map (fun i => .inr (s, i)) fun e ⟨x, m, γ, _, _, _, _, a⟩ =>
      ⟨_, polynomial_rings_mem_lem_224 (a s).1 m, (a s).2⟩) ⟨_, s1 s, Finset.prod_ne_zero_iff.1 (left_ne_zero_of_mul h) s (Finset.mem_univ _)⟩
    exact ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, (artin_galois_eq_of_abs_lem_20 cn c core_arithmetic_eq_lem_15778 (fun γ g => ⟨γ, core_arithmetic_le_lem_6248 LinearRecurrenceNs110 g, (one_mul _).trans (mul_one _).symm⟩) C M0 LinearRecurrenceNs110
      (hz.map (Sum.elim (fun i => .inr (s, i)) fun i => .inl (some i)) fun e ⟨x, m, γ, _, _, w, _, a⟩ =>
        ⟨_, polynomial_rings_mem_lem_224 (a s).1 m, (a s).2.1, (a s).2.2, w.trans ((congrArg _ (submodule_eq_lem_66 _)).trans
          (mvpoly_poly_iff_lem_150 (core_arithmetic_prop_lem_226 (polynomial_rings_eq_lem_3516 C) (a s).1 m))).symm⟩) core_arithmetic_le_lem_1694 y2 h_val_hyp_172).trans (congrArg _ (submodule_eq_lem_66 y))⟩
  choose y core_arithmetic_le_lem_1694 y2 h_val_hyp_172 IsWittSubspaceLtPred50 using k
  have n : ∀ s, C.θ 3 (y s) c₁ ≠ 0 := fun s => (div_ne_zero_iff.1 (((congrFun (IsWittSubspaceLtPred50 s) c₁).symm.trans o).trans_ne one_ne_zero)).1
  choose β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun s => ((polynomial_rings_eq_lem_3516 C).sep _ (core_arithmetic_le_lem_1694 0) _ (core_arithmetic_le_lem_1694 s)).1 (matrix_linear_prop_lem_1048 (n 0) (n s) (congrFun ((IsWittSubspaceLtPred50 s).symm.trans (IsWittSubspaceLtPred50 0))))
  refine ⟨y 0, core_arithmetic_le_lem_1694 0, β, fun w => right_ne_zero_of_mul h (sub_eq_zero.2 ?_), n 0, IsWittSubspaceLtPred50 0, e2, fun s =>
    ⟨mvpoly_poly_eq_lem_1986 s, by rw [← polynomial_rings_eq_lem_4406]; exact ⟨y2 s, h_val_hyp_172 s⟩⟩⟩
  have := mvpoly_poly_iff_lem_150 (c₀ := c₀) (core_arithmetic_prop_lem_226 B w (polynomial_rings_mem_lem_224 (mvpoly_poly_eq_lem_1986 0) (core_arithmetic_le_lem_1694 0)))
  rw [← CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_24950, inv_mul_cancel_right, ← polynomial_rings_eq_lem_4406, ← polynomial_rings_eq_lem_4406, ← h_val_hyp_172, ← h_val_hyp_172] at this
  exact congrFun this b
omit M0 LinearRecurrenceNs110

theorem deriv_eq_of_has_deriv_lem (cn : IsDiffAbsExistsPred) (ch : ComplexAnalyticNs6.IsDiffExistsPred10) (deriv_norm_integral_le_lem_2 : MvpolyPolyStruct118) (euclid_norm_eq_lem_8 : MvpolyPolyIdealStruct154) : IsPrimeValLtPred := by
  intro D C M M0 LinearRecurrenceNs110
  obtain ⟨c, -⟩ := ch D
  choose N MatrixLinearNs996 hN using fun t : Fin (C.r 3) × C.𝒯 3 × Fin (C.r M) => euclid_norm_eq_lem_8 _ _ (matrixDef_724 C t.1 t.2.1.1 t.2.2)
    (fun b => MvPolynomial.X (.inr (1, b)) - MvPolynomial.X (.inr (0, b))) (polynomial_rings_mem_lem_102 M0 LinearRecurrenceNs110) fun z hz => by
      simpa only [map_sub, aeval_X] using tensor_liouville_ne_zero_lem_10 M0 LinearRecurrenceNs110 ((deriv_norm_integral_le_lem_2 _).2 _ (closed_eq_lem_14 M0 LinearRecurrenceNs110 c t.2.1.2) (polynomial_rings_exists_lem_568 M0 LinearRecurrenceNs110 cn c) hz)
  refine ⟨∏ t, N t, Finset.prod_pos fun t _ => MatrixLinearNs996 t, fun x m γ g O c₀ v nb n n' h => by_contra fun w => ?_⟩
  obtain ⟨c₁, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := combinatorics_graph_exists_lem_178 O ((polynomial_rings_eq_lem_3516 C).model.ne x m)
  obtain ⟨T, hT, linear_recurrence_eq_lem_320⟩ : ∃ T ∈ C.𝒯 3, 1 ≤ O.valuation (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁) := by
    by_contra! k
    exact nb ⟨c₁, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_486, k⟩
  obtain ⟨b, hb⟩ := hN (c₁, ⟨T, hT⟩, c₀) O (val_eq_lem_110 O (Finset.dvd_prod_of_mem _ (Finset.mem_univ _)) v)
    (Sum.elim (fun o => o.elim (∏ i ∈ T, C.θ 3 x i / C.θ 3 x c₁)⁻¹ (linear_recurrence_le_lem (C.θ 3) c₁ x))
      fun p => linear_recurrence_le_lem (C.θ M) c₀ (![x, arithmeticAction γ x] p.1) p.2)
    ⟨x, m, ![1, γ], fun a => w (by simpa using a), linear_recurrence_eq_lem_486, rfl,
      inv_mul_cancel₀ (O.valuation.ne_zero_iff.1 (zero_lt_one.trans_le linear_recurrence_eq_lem_320).ne'), Fin.forall_fin_two.2
        ⟨⟨one_mem _, (congrArg (C.θ M · c₀) (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 x)).trans_ne n, 
          congrArg (linear_recurrence_le_lem (C.θ M) c₀) (CombinatoricsGraphNs1064.P.core_arithmetic_eq_lem_248 x).symm⟩, g, n', rfl⟩⟩ (by
      rintro ((_ | i) | ⟨s, i⟩)
      · exact (O.valuation_le_one_iff _).1 ((map_inv₀ _ _).trans_le (inv_le_one_of_one_le₀ linear_recurrence_eq_lem_320))
      · exact linear_recurrence_eq_lem_500 i
      · revert s
        exact Fin.forall_fin_two.2 ⟨(h i).1, Set.mem_of_eq_of_mem (sub_add_cancel _ _).symm
          (add_mem ((O.valuation_le_one_iff _).1 (h i).2.le) (h i).1)⟩)
  rw [map_sub (aeval _), aeval_X, aeval_X] at hb
  exact (h b).2.ne hb

end PureShimura.Z.ConvexMeasureSitesNs
