import Proofs.CoreArithmetic.CCoreArithmetic2816
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs948MvpolyPolySupp
import Proofs.ArtinGalois.AComp
import Proofs.MatrixLinear.AMatrixLinearEqPart6

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open MvPolynomial
theorem matrix_linear_eq_lem_6852 (e : ℕ) : PureShimuraBounds.PolynomialRingsNs78.C.coreArithmeticDef_2816 e (2 * e + 5) := by
  intro R _ _ V x δ 𝔇 d hR m φ κ Y C₀ hφ h_step_hyp_24646 hY
  obtain ⟨-, -, -, diff_deriv_eq_lem_12, hh, -, -⟩ := hR
  have hxi : ∀ i, δ i (x i) = aeval x 𝔇 := fun i => (diff_deriv_eq_lem_12 i).2.1
  have hxl : ∀ i l, l ≠ i → δ i (x l) = 0 := fun i l h => (diff_deriv_eq_lem_12 i).2.2 l h
  have hG : ∀ i a, ∃ P : Fin m → MvPolynomial (Fin (e + 1)) ℂ, δ i (φ a) = mvpolyPolySumDef_18 x φ P ∧
      (∀ b, IsMvpolyPolySuppMemPred (P b) (κ b) (κ a + d)) ∧ ∀ b, IsMvpolyPolyCoeffMemPred PolynomialRingsNs2 (P b) :=
    fun i a => mvpoly_poly_eq_lem_892 x φ κ PolynomialRingsNs2 (κ a + d) _ ((hφ a).2 i)
  choose Q hQ h_step_hyp_16638 hQs using hG
  have hQi : ∀ i a b μ, IsIntegral ℚ ((Q i a b).coeff μ) := fun i a b μ => hQs i a b μ
  choose M prop_fld_1538 hM using fun i a b => combinatorics_graph_le_of_mvpoly_poly_lem_28 (Q i a b) (hQi i a b)
  let L : ℝ := ∑ i, ∑ a, ∑ b, M i a b
  have h_le_hyp_4022 : 0 ≤ L := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => prop_fld_1538 i a b
  have hL : ∀ τ i a, ∑ b, mvpolyPolySuppDef_98 τ (Q i a b) ≤ L := fun τ i a =>
    (Finset.sum_le_sum fun b _ => hM i a b τ).trans
      ((Finset.single_le_sum (f := fun a' => ∑ b, M i a' b)
        (fun a' _ => Finset.sum_nonneg fun b _ => prop_fld_1538 i a' b) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun i' => ∑ a', ∑ b, M i' a' b)
          (fun i' _ => Finset.sum_nonneg fun a' _ => Finset.sum_nonneg fun b _ => prop_fld_1538 i' a' b) (Finset.mem_univ i)))
  have h_step_hyp_53248 : IsMvpolyPolySuppMemPred 𝔇 0 (d + 1) := combinatorics_graph_eq_of_mvpoly_poly_lem_28 𝔇 (d + 1) hh
  have h_le_hyp_15240 : (0 : ℝ) ≤ (𝔇.support.card : ℝ) := Nat.cast_nonneg _
  have hA : ∀ τ : ℂ ≃+* ℂ, mvpolyPolySuppDef_98 τ 𝔇 ≤ (𝔇.support.card : ℝ) * Real.exp Y := fun τ => by
    unfold mvpolyPolySuppDef_98
    calc ∑ μ ∈ 𝔇.support, ‖τ (𝔇.coeff μ)‖ ≤ ∑ μ ∈ 𝔇.support, Real.exp Y :=
          Finset.sum_le_sum fun μ _ => (h_step_hyp_24646 μ).2 τ
      _ = (𝔇.support.card : ℝ) * Real.exp Y := by rw [Finset.sum_const, nsmul_eq_mul]
  have h_step_hyp_34548 : (𝔇.support.card : ℝ) ≤ (d + 2 : ℝ) ^ (e + 1) := by
    have h1 := card_supp_le_of_mvpoly_poly_lem_14 𝔇 (d + 1) h_step_hyp_53248
    rw [Fintype.card_fin] at h1
    have h2 : (𝔇.support.card : ℝ) ≤ ((d + 1 + 1) ^ (e + 1) : ℕ) := by exact_mod_cast h1
    refine h2.trans (le_of_eq ?_); push_cast; ring
  let Sf : Finset ℂ := 𝔇.support.image (fun μ => 𝔇.coeff μ) ∪ Finset.univ.biUnion
    (fun t : Fin (e + 1) × Fin m × Fin m => (Q t.1 t.2.1 t.2.2).support.image (fun μ => (Q t.1 t.2.1 t.2.2).coeff μ))
  have h_finite_hyp_88 : ∀ z ∈ Sf, IsIntegral ℚ z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h | h
    · obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact (h_step_hyp_24646 μ).1.tower_top
    · obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp h
      obtain ⟨μ, _, rfl⟩ := Finset.mem_image.mp h
      exact hQi _ _ _ μ
  let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Sf : Set ℂ)
  have hfin : FiniteDimensional ℚ K := by
    have : Finite (Sf : Set ℂ) := Sf.finite_toSet.to_subtype
    exact IntermediateField.finiteDimensional_adjoin fun z hz => h_finite_hyp_88 z hz
  let CoreArithmeticNs1442 : Subring ℂ := K.toSubalgebra.toSubring
  have h_step_hyp_57200 : IsMvpolyPolyCoeffMemPred CoreArithmeticNs1442 𝔇 := fun μ => by
    by_cases hμ : μ ∈ 𝔇.support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hμ))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem CoreArithmeticNs1442
  have h_step_hyp_35326 : ∀ i a b, IsMvpolyPolyCoeffMemPred CoreArithmeticNs1442 (Q i a b) := fun i a b μ => by
    by_cases hμ : μ ∈ (Q i a b).support
    · exact IntermediateField.subset_adjoin ℚ (Sf : Set ℂ) (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨(i, a, b), Finset.mem_univ _, Finset.mem_image_of_mem (fun μ => (Q i a b).coeff μ) hμ⟩))
    · rw [MvPolynomial.notMem_support_iff.mp hμ]; exact zero_mem CoreArithmeticNs1442
  refine ⟨C₀ + L, K, hfin, ?_⟩
  intro k g hg l
  obtain ⟨a, μ, hμ, rfl⟩ := hg
  let P₀ : Fin m → MvPolynomial (Fin (e + 1)) ℂ := Pi.single a (monomial μ 1)
  have h_step_hyp_13654 : mvpolyPolySumDef_18 x φ P₀ = aeval x (monomial μ (1 : ℂ)) * φ a := by
    unfold mvpolyPolySumDef_18
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb])
      (fun h => absurd (Finset.mem_univ a) h)]
    simp [P₀]
  have h0 : ∀ b, IsMvpolyPolySuppMemPred (P₀ b) (κ b) k := by
    intro b
    by_cases hb : b = a
    · subst hb
      intro ν hν
      simp only [P₀, Pi.single_eq_same] at hν
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hν)]
      exact hμ
    · simp only [P₀, Pi.single_eq_of_ne hb]; exact mvpoly_poly_eq_lem_2058 _ _
  have h_step_hyp_48054 : ∀ b, IsMvpolyPolyCoeffMemPred CoreArithmeticNs1442 (P₀ b) := by
    intro b ν
    by_cases hb : b = a
    · subst hb
      simp only [P₀, Pi.single_eq_same, coeff_monomial]
      split_ifs
      · exact one_mem CoreArithmeticNs1442
      · exact zero_mem CoreArithmeticNs1442
    · simp only [P₀, Pi.single_eq_of_ne hb, MvPolynomial.coeff_zero]; exact zero_mem CoreArithmeticNs1442
  have h_deg_tot_deg_le_hyp := combinatorics_graph_eq_of_mvpoly_poly_lem_18 x δ 𝔇 φ Q hxi hxl hQ P₀ l
  rw [h_step_hyp_13654] at h_deg_tot_deg_le_hyp
  have h_step_hyp_53824 := combinatorics_graph_prop_of_mvpoly_poly_lem_140 𝔇 Q κ d h_step_hyp_53248 h_step_hyp_16638 k P₀ h0 l
  refine ⟨?_, ?_⟩
  · rw [← h_deg_tot_deg_le_hyp]
    exact combinatorics_graph_prop_of_mvpoly_poly_lem_112 x φ κ CoreArithmeticNs1442 K (fun c hc => hc) _ _ h_step_hyp_53824 (combinatorics_graph_prop_of_mvpoly_poly_lem_134 CoreArithmeticNs1442 𝔇 Q h_step_hyp_57200 h_step_hyp_35326 P₀ h_step_hyp_48054 l)
  · intro τ χ hχ
    have hr0 : IsMvpolyPolyDerivEqZeroPred τ P₀ ≤ 1 := by
      unfold IsMvpolyPolyDerivEqZeroPred
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [P₀, Pi.single_eq_of_ne hb, mvpoly_poly_eq_zero_lem_78])
        (fun h => absurd (Finset.mem_univ a) h)]
      simp only [P₀, Pi.single_eq_same]
      exact (mvpoly_poly_supp_le_lem_34 τ μ 1).trans (by simp)
    have core_arithmetic_le_of_exp_norm_lem := combinatorics_graph_le_of_mvpoly_poly_lem_48 τ 𝔇 Q κ d ((𝔇.support.card : ℝ) * Real.exp Y) L h_step_hyp_53248 h_step_hyp_16638 (hA τ) (hL τ) h_le_hyp_4022 k P₀ h0 l
    have hb := exp_norm_le_of_mvpoly_poly_lem_2 x φ κ τ χ hχ C₀ (fun b => (hφ b).1 τ χ hχ) _ _ h_step_hyp_53824
    have h_ne_zero_hyp_1696 : (0 : ℝ) ≤ (2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1 :=
      add_nonneg (mul_nonneg (by positivity) (mul_nonneg h_le_hyp_15240 (Real.exp_pos _).le)) zero_le_one
    have hF : 0 < linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l := Finset.prod_pos fun i _ => Nat.factorial_pos _
    have h_le_hyp_9768 : (l.length.factorial : ℝ) ≤ (e + 1 : ℝ) ^ l.length * (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℕ) := by
      have := card_prod_le_lem_34 l
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have hT : (1 : ℝ) ≤ Y ^ (2 * e + 5) :=
      one_le_pow₀ (by have : (0 : ℝ) ≤ d := Nat.cast_nonneg d; linarith)
    have hq := exp_le_lem_376 e d Y _ hY h_le_hyp_15240 h_step_hyp_34548
    have core_arithmetic_eq_of_has_deriv_lem_2 := exp_le_lem_490 l.length k (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l) e _ L (Y ^ (2 * e + 5)) hF h_le_hyp_9768 h_ne_zero_hyp_1696 h_le_hyp_4022 hT hq
    have hc : ‖τ (((1 : ℕ) : ℂ) ^ (2 * l.length) / (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℂ))‖ = 1 / (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℝ) := by
      rw [map_div₀, map_pow, map_natCast, map_natCast]; simp
    unfold polynomial_rings_le_of_nat_deg_lem
    rw [Algebra.smul_def, map_mul, hχ, ← h_deg_tot_deg_le_hyp, norm_mul, hc]
    have hB0 : 0 ≤ ‖χ ∘ x‖ ^ (k + l.length * d) := by positivity
    calc 1 / (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℝ) * ‖χ (mvpolyPolySumDef_18 x φ (mvpolyPolyDef_628 𝔇 Q P₀ l))‖
        ≤ 1 / (linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l : ℝ) * (Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length * 1) * ‖χ ∘ x‖ ^ (k + l.length * d)) := by
          refine mul_le_mul_of_nonneg_left (hb.trans ?_) (by positivity)
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (core_arithmetic_le_of_exp_norm_lem.trans ?_) (Real.exp_pos _).le) hB0
          exact mul_le_mul_of_nonneg_left hr0 (by positivity)
      _ = Real.exp C₀ * ((((2 * d + 1) * ((𝔇.support.card : ℝ) * Real.exp Y) + 1) *
            (k + l.length + L)) ^ l.length / linear_recurrence_eq_zero_of_submodule_matrix_lem_2 l) * ‖χ ∘ x‖ ^ (k + l.length * d) := by ring
      _ ≤ Real.exp C₀ * Real.exp (L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left core_arithmetic_eq_of_has_deriv_lem_2 (Real.exp_pos _).le) hB0
      _ = Real.exp (C₀ + L + (k + l.length) * Y ^ (2 * e + 5)) * ‖χ ∘ x‖ ^ (k + l.length * d) := by
          rw [← Real.exp_add]; congr 2; ring
end PureShimura.CombinatoricsGraphNs948
namespace PureShimura.CombinatoricsGraphNs948.A
open Polynomial IntermediateField Module
attribute [local instance] MvPolynomial.algebraMvPolynomial
set_option maxSynthPendingDepth 3
theorem matrix_linear_eq_lem_980 (fin : IsMvpolyPolyMatrixEventuallyPred) (polynomial_rings_eq_lem_7418 : IsArtinGaloisExistsPred50) {e c : ℕ} (abs_ne_zero_of_mvpoly_poly_lem_22 : PureShimuraBounds.PolynomialRingsNs78.C.coreArithmeticDef_2816 e c) : PureShimuraBounds.PolynomialRingsNs78.C.coreArithmeticDef_810 e (c + 3) := by
  obtain ⟨⟨_, fin⟩, _, polynomial_rings_eq_lem_7418⟩ := And.intro (fin e) (polynomial_rings_eq_lem_7418 e)
  intro R _ _ V x δ 𝔇 d h Δ ν Y cl hz le
  obtain ⟨f1, m, φ, κ, f2, linear_recurrence_eq_lem_228⟩ := fin R V x δ 𝔇 d h ν cl.1
  choose C₀ hC using fun a => polynomial_rings_exists_lem_242 h (f2 a).1 (polynomial_rings_le_lem_1484 mvpoly_poly_le_lem_218 (f2 a).2)
  have convexMeasureDef_642 := Real.log_natCast_nonneg ν
  have d0 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h_ne_zero_hyp_52 : (0 : ℝ) ≤ Δ := Δ.cast_nonneg
  obtain ⟨C₁, b⟩ := (Set.finite_range C₀).bddAbove
  obtain ⟨C, K, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := abs_ne_zero_of_mvpoly_poly_lem_22 R V x δ 𝔇 d h m φ κ Y C₁ (fun a => ⟨fun τ χ t => (hC a τ χ t).trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.2 (b ⟨a, rfl⟩)) (by positivity)), fun i => linear_recurrence_eq_lem_228 _ _ ((h.deriv_sum_eq_of_coeff_lem i).1 _ _ (f2 a).1)
      (f1 i _ (polynomial_rings_le_lem_1484 mvpoly_poly_le_lem_218 (f2 a).2))⟩) hz (by linarith)
  obtain ⟨n, n0, n1, polynomial_rings_not_lem_24⟩ := polynomial_rings_eq_lem_7418 R V x δ 𝔇 d h Δ ν m φ κ cl f2
  refine ⟨m, φ, κ, n, C, K, ⟨n0, linear_recurrence_eq_lem_486, fun a => (f2 a).2⟩, fun k => ⟨fun r a i => AddSubmonoid.closure_mono
    (by exact fun _ ⟨c, _, u⟩ => ⟨c, trivial, u⟩) (linear_recurrence_eq_lem_228 k r a i), fun g hg => ⟨⟨abs_mem_lem_98 h (fun a => (f2 a).1) hg, fun l =>
      ⟨polynomial_rings_not_lem_24 k g hg l, fun τ χ t => ?_⟩⟩, fun l => (linear_recurrence_eq_lem_500 k g hg l).1⟩⟩⟩
  have y2 : 2 ≤ Y := by linarith
  have core_arithmetic_le_lem_1694 : 1 ≤ Y ^ c := one_le_pow₀ (by linarith)
  have ln : Real.log n ≤ Y ^ 2 / 4 := (Real.log_le_log (Nat.cast_pos.2 n0) (Nat.cast_le.2 n1)).trans (by
    rw [Nat.cast_pow, Real.log_pow]; nlinarith [sq_nonneg (Δ - Real.log ν)])
  have h_val_hyp_172 : Y ^ c + Y ^ 2 / 2 ≤ Y ^ (c + 3) := by
    rw [pow_add]; nlinarith [mul_le_mul_of_nonneg_left (show 1 + Y ^ 2 / 2 ≤ Y ^ 3 by nlinarith) (zero_le_one.trans core_arithmetic_le_lem_1694), sq_nonneg Y]
  rw [show polynomial_rings_le_of_nat_deg_lem x δ 𝔇 n l g = (n : R) ^ (2 * l.length) * polynomial_rings_le_of_nat_deg_lem x δ 𝔇 1 l g by
    rw [polynomial_rings_le_of_nat_deg_lem, polynomial_rings_le_of_nat_deg_lem, ← map_natCast (algebraMap ℂ R), ← map_pow, ← Algebra.smul_def, smul_smul, Nat.cast_one, one_pow, mul_one_div],
    map_mul, map_pow, map_natCast, norm_mul, norm_pow, Complex.norm_natCast, ← Real.exp_log (Nat.cast_pos.2 n0), ← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_left ((linear_recurrence_eq_lem_500 k g hg l).2 τ χ t) (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left ln l.length.cast_nonneg, mul_le_mul_of_nonneg_left h_val_hyp_172 l.length.cast_nonneg,
    mul_le_mul_of_nonneg_left h_val_hyp_172 k.cast_nonneg, mul_nonneg k.cast_nonneg (sq_nonneg Y)]
end PureShimura.CombinatoricsGraphNs948.A
namespace PureShimura.CombinatoricsGraphNs948.A
open MvPolynomial Module
set_option maxSynthPendingDepth 3
theorem matrix_linear_exists_lem_576 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {S : WittSubspaceNs1120} (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (h_step_hyp_16790 : IsSumIffPred12) (matrix_linear_exists_lem_284 : IsCardEqPred4 S) {n : ℕ} (_ : n ≤ submoduleAbsDef_18) :
    ∃ c ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, PureShimuraBounds.PolynomialRingsNs78.C.coreArithmeticDef_2320 S n c := by
  obtain ⟨c, complexAnalyticDef_134, hc⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_5634 (.X * 3 ^ n ^ 2 * .X ^ n * (n + 2) ^ (n + 1))
  simp only [map_add, map_mul, map_pow, map_natCast, map_ofNat, Polynomial.aeval_X] at hc
  refine ⟨c, complexAnalyticDef_134.trans (by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_natCast, Polynomial.eval_ofNat, Polynomial.eval_one, Polynomial.eval_X, Nat.cast_id]; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun D Γ M w Ξ Y s 𝔇 β h x _ deriv_norm_integral_le_lem_2 ch dl _ => ?_⟩
  obtain ⟨lv, MvpolyPolyCardStruct14⟩ := ch.core_arithmetic_eq_of_matrix_lem_476
  have core_arithmetic_le_lem_1308 := lv.2.2.1.trans lv.2.2.2
  have combinatoricsGraphDef_88 : ∀ Γ, PolynomialRingsNs606.ConvexMeasureCellNs8 D Γ M → ∃ δ, PolynomialRingsNs748 (complexAnalyticDef_90 M w Γ) x δ 𝔇 (𝔇.totalDegree - 1) := fun Γ l => by
    obtain ⟨x', δ, a, b⟩ := matrix_linear_exists_lem_284 D Γ M w Ξ Y s 𝔇 β h ⟨ch.emb, ch.polynomial_rings_eq_lem_2490, l, MvpolyPolyCardStruct14⟩
    exact ⟨δ, (funext fun i => Subtype.ext ((a i).1.trans (dl i).1.symm) : x' = x) ▸ b⟩
  obtain ⟨⟨δ, h_le_hyp_3450⟩, _, matrix_linear_le_lem_238⟩ := And.intro (combinatoricsGraphDef_88 _ ⟨lv.1, lv.2.1, le_rfl, core_arithmetic_le_lem_1308⟩) (combinatoricsGraphDef_88 _ ⟨lv.1, lv.2.1, core_arithmetic_le_lem_1308, le_rfl⟩)
  have ext : ∀ {a b : PolynomialRingsNs1660 D M w}, (∀ y t, matrixLinearDef_252 y t a = matrixLinearDef_252 y t b) → a = b := fun e => Subtype.ext (funext fun p => e p.1 p.2)
  obtain ⟨polynomial_rings_lt_lem_158, abelianHeightsDef_260, -⟩ := matrix_linear_le_lem_4 ch
  obtain ⟨_, Δ, z, h_step_hyp_33834, em, -⟩ := ch.emb
  have matrixLinearDef_510 : ∀ N, 0 < N → D.core_arithmetic_eq_of_matrix_lem_476 N ≤ D.core_arithmetic_eq_of_matrix_lem_476 3 → ∀ k n (f : Fin n → PolynomialRingsNs1660 D M w), (∀ i, f i ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 N) k) →
      LinearIndependent ℂ f → n ≤ Δ * N ^ D.n ^ 2 * (w * k + 1) ^ W.deriv_eq_zero_lem D := fun N MatrixLinearNs996 l k n f m i =>
    em.dim N _ n (fun i => polynomial_rings_eq_lem_74 (f i)) MatrixLinearNs996 (fun i => (((h_step_hyp_16790 D M w).2.2.2.2 _ l k _).1 (m i)).1) (Fintype.linearIndependent_iff.2
      fun a e => Fintype.linearIndependent_iff.1 i a (ext fun y t => by
        rw [hom h_step_hyp_16790 _ l k _ (sum_mem fun i _ => Submodule.smul_mem _ _ (m i)), map_zero]
        exact mul_eq_zero_of_right _ (by simpa [matrix_linear_eq_lem_10554 y.2] using congrFun e y)))
  obtain ⟨I, _, ε, -, ⟨i₀, e₀⟩, tensor_liouville_eq_lem⟩ := expDef_4 (w := w) cn matrix_linear_le_lem_368 h_step_hyp_16790 ⟨lv.1, lv.2.1, core_arithmetic_le_lem_1308, le_rfl⟩
  have en := (finrank_submodule_le_lem_8 D).trans deriv_norm_integral_le_lem_2
  have y2 := MvpolyPolyCardStruct14.2.1
  refine ⟨Δ * 3 ^ D.n ^ 2 * w ^ W.deriv_eq_zero_lem D * (W.deriv_eq_zero_lem D + 2) ^ (W.deriv_eq_zero_lem D + 1), le_trans ?_ (hc Y y2), fun f _ => matrix_linear_eq_lem_9946 h_le_hyp_3450 polynomial_rings_lt_lem_158 ?_
    (matrixLinearDef_510 M lv.1 core_arithmetic_le_lem_1308) f fun _ => (h_step_hyp_16790 D M w).2.2.1.ge trivial, (⨆ k, complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 3) k).toSubalgebra
      (Submodule.mem_iSup_of_mem 0 matrix_linear_le_lem_238.matrixLinearDef_1292.1) fun a b u v => ?_, fun i => Submodule.mem_iSup_of_mem 1 (matrix_linear_le_lem_238.matrixLinearDef_1292.2.1 i),
    matrix_linear_eq_lem_9946 matrix_linear_le_lem_238 polynomial_rings_lt_lem_158 le_rfl (matrixLinearDef_510 3 three_pos le_rfl), fun k r m => ?_⟩
  · push_cast
    exact mul_le_mul (mul_le_mul (by gcongr; norm_num) ((pow_le_pow_left₀ w.cast_nonneg abelianHeightsDef_260 _).trans
      (pow_le_pow_right₀ (by linarith) en)) (by positivity) (by positivity)) (by exact_mod_cast pow_le_pow (by omega) (by omega) (by omega))
      (by positivity) (by positivity)
  · calc _ = Δ * 1 * w ^ W.deriv_eq_zero_lem D * (W.deriv_eq_zero_lem D + 2) ^ (W.deriv_eq_zero_lem D + 1) * M ^ D.n ^ 2 := by ring
      _ ≤ _ := by gcongr; exact Nat.one_le_pow _ _ three_pos
  · exact ((Submodule.iSup_mul _ _).trans_le (iSup_le fun i => (Submodule.mul_iSup _ _).trans_le (iSup_le fun j =>
      Submodule.mul_le.2 fun a u b v => Submodule.mem_iSup_of_mem _ (matrix_linear_le_lem_238.matrixLinearDef_1292.2.2 i j a u b v)))) (Submodule.mul_mem_mul u v)
  replace m : r ∈ complexAnalyticDef_90 M w (D.core_arithmetic_eq_of_matrix_lem_476 M) k := Submodule.span_mono (by exact fun _ ⟨f, a, b⟩ => ⟨f, PolynomialRingsNs606.PolynomialRingsNs1828.polynomial_rings_exists_lem_530 lv.2.2.1 a, b⟩) m
  choose v core_arithmetic_eq_lem_15176 using (tensor_liouville_eq_lem k r m).2
  refine ⟨_, Multiset.mem_map.2 ⟨i₀, Finset.mem_univ_val _, ext fun y t => (core_arithmetic_eq_lem_15176 i₀ y t).trans (e₀ k r m y t)⟩,
    matrix_linear_ne_of_mvpoly_poly_lem _ v fun j => ?_⟩
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := (tensor_liouville_eq_lem _ _ (abs_exists_lem_200 h_le_hyp_3450 m j)).1
  exact (ext fun y t => by simp only [core_arithmetic_eq_lem_20322, map_sum, map_pow, core_arithmetic_eq_lem_15176] : u = ∑ i, v i ^ j) ▸ Submodule.mem_iSup_of_mem _ u1
end PureShimura.CombinatoricsGraphNs948.A
