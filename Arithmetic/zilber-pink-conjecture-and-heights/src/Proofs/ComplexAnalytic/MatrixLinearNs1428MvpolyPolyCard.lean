import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428CardNormLe
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsMvpoly
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
open MvPolynomial
theorem mvpoly_poly_card_mem_lem_12 : MvpolyPolyIdealStruct112 := by
  intro A κ _ CombinatoricsGraphNs270 θ 𝒰 c₀ hc
  have hπ : (∏ k ∈ 𝒰, (X k : MvPolynomial κ ℂ)).IsHomogeneous 𝒰.card := by
    simpa using IsHomogeneous.prod 𝒰 (fun i => (X i : MvPolynomial κ ℂ)) (fun _ => 1) fun i _ => isHomogeneous_X ℂ i
  set D : MvPolynomial κ ℂ := X c₀ * ∏ k ∈ 𝒰, X k with hD
  have h_eq_hyp_6942 : D.IsHomogeneous (1 + 𝒰.card) := (isHomogeneous_X ℂ c₀).mul hπ
  have coeff_ne_zero_of_val_lem : ∀ T ∈ absProdDef CombinatoricsGraphNs270 θ 𝒰, θ T c₀ ≠ 0 := fun T h => Finset.prod_ne_zero_iff.1 h.2 _ hc
  have h_step_hyp_47186 : ∀ T, eval (θ T) D = θ T c₀ * ∏ k ∈ 𝒰, θ T k := fun T => by simp [hD]
  have h_step_hyp_20834 : ∀ j, ∃ Q : MvPolynomial κ ℂ, Q.IsHomogeneous (1 + 𝒰.card) ∧
      ∀ T ∈ absProdDef CombinatoricsGraphNs270 θ 𝒰, eval (θ T) Q = eval (θ T) D * cardProdDef θ c₀ 𝒰 T j := by
    rintro (_ | k)
    · refine ⟨X c₀ ^ (1 + 𝒰.card), isHomogeneous_X_pow _ _, fun T h => ?_⟩
      rw [h_step_hyp_47186, mul_assoc, show cardProdDef θ c₀ 𝒰 T none = θ T c₀ ^ 𝒰.card / ∏ k ∈ 𝒰, θ T k from rfl,
        mul_div_cancel₀ _ h.2, map_pow, eval_X, pow_add, pow_one]
    · refine ⟨X k * ∏ k ∈ 𝒰, X k, (isHomogeneous_X ℂ k).mul hπ, fun T h => ?_⟩
      rw [h_step_hyp_47186, mul_right_comm, show cardProdDef θ c₀ 𝒰 T (some k) = θ T k / θ T c₀ from rfl, mul_div_cancel₀ _ (coeff_ne_zero_of_val_lem T h)]
      simp
  have polynomial_rings_eq_lem_148 : ∀ f : MvPolynomial (Option κ) ℂ, ∃ (n : ℕ) (Q : MvPolynomial κ ℂ), Q.IsHomogeneous ((1 + 𝒰.card) * n) ∧
      ∀ T ∈ absProdDef CombinatoricsGraphNs270 θ 𝒰, eval (θ T) Q = eval (θ T) D ^ n * eval (cardProdDef θ c₀ 𝒰 T) f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨0, C a, isHomogeneous_C _ _, fun T _ => by simp⟩
    | add p q hp hq =>
      obtain ⟨n, P, h1, h2⟩ := hp
      obtain ⟨n', Q, h3, h4⟩ := hq
      refine ⟨n + n', P * D ^ n' + D ^ n * Q, by
        rw [mul_add]; exact (h1.mul (h_eq_hyp_6942.pow n')).add ((h_eq_hyp_6942.pow n).mul h3), fun T h => ?_⟩
      simp only [map_add, map_mul, map_pow, h2 T h, h4 T h]
      ring
    | mul_X p j hp =>
      obtain ⟨n, P, h1, h2⟩ := hp
      obtain ⟨Q, h3, h4⟩ := h_step_hyp_20834 j
      refine ⟨n + 1, P * Q, by rw [mul_add, mul_one]; exact h1.mul h3, fun T h => ?_⟩
      simp only [map_mul, h2 T h, h4 T h, eval_X]
      ring
  have finrank_card_le_lem_54 : ∀ f : MvPolynomial (Option κ) ℂ, ∃ Φ ∈ F.polynomial_rings_iff_lem_218 θ, ∀ T ∈ CombinatoricsGraphNs270,
      (Φ T ≠ 0 ↔ T ∈ absProdDef CombinatoricsGraphNs270 θ 𝒰 ∧ eval (cardProdDef θ c₀ 𝒰 T) f ≠ 0) := fun f => by
    obtain ⟨n, Q, h1, h2⟩ := polynomial_rings_eq_lem_148 f
    refine ⟨fun T => eval (θ T) (D * Q), ⟨_, _, h_eq_hyp_6942.mul h1, fun _ => trivial, rfl⟩, fun T hT => ⟨fun h => ?_, fun h => ?_⟩⟩
    · simp only [map_mul (eval (θ T)) D, mul_ne_zero_iff] at h
      have hO : T ∈ absProdDef CombinatoricsGraphNs270 θ 𝒰 := ⟨hT, right_ne_zero_of_mul (h_step_hyp_47186 T ▸ h.1)⟩
      exact ⟨hO, right_ne_zero_of_mul (h2 T hO ▸ h.2)⟩
    · have h3 : eval (θ T) D ≠ 0 := h_step_hyp_47186 T ▸ mul_ne_zero (coeff_ne_zero_of_val_lem T h.1) h.1.2
      simp only [map_mul (eval (θ T)) D, h2 T h.1]
      exact mul_ne_zero h3 (mul_ne_zero (pow_ne_zero _ h3) h.2)
  refine ⟨finrank_card_le_lem_54, fun h_step_hyp_6472 W hW ⟨MatrixLinearNs2180, val_fld_2864⟩ => ?_⟩
  have mvpolyPolyCoeffDef_20 : ∀ k (P : MvPolynomial κ ℂ), P.IsHomogeneous k → ∀ T ∈ absProdDef CombinatoricsGraphNs270 θ 𝒰,
      (eval (cardProdDef θ c₀ 𝒰 T) (rename some P) = 0 ↔ eval (θ T) P = 0) := fun k P hP T h => by
    rw [eval_rename, show cardProdDef θ c₀ 𝒰 T ∘ some = (θ T c₀)⁻¹ • θ T from funext fun k => div_eq_inv_mul _ _, artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP,
      mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero (coeff_ne_zero_of_val_lem T h)))]
  have hmem : ∀ f, f ∈ vanishingIdeal ℂ (cardProdDef θ c₀ 𝒰 '' (W ∩ absProdDef CombinatoricsGraphNs270 θ 𝒰)) ↔
      ∀ T ∈ W ∩ absProdDef CombinatoricsGraphNs270 θ 𝒰, eval (cardProdDef θ c₀ 𝒰 T) f = 0 := fun f =>
    ⟨fun h T hT => h _ ⟨T, hT, rfl⟩, by rintro h _ ⟨T, hT, rfl⟩; exact h T hT⟩
  obtain ⟨𝒯, h_step_hyp_14498, h_eq_hyp_1750⟩ := hW.1
  have h_eq_hyp_8822 : ∀ T ∈ W, T ∈ CombinatoricsGraphNs270 := fun T h => (h_eq_hyp_1750 ▸ h : T ∈ {τ ∈ CombinatoricsGraphNs270 | ∀ f ∈ 𝒯, f τ = 0}).1
  refine ⟨vanishingIdeal ℂ (cardProdDef θ c₀ 𝒰 '' (W ∩ absProdDef CombinatoricsGraphNs270 θ 𝒰)), ⟨fun h => ?_, fun {f f'} h => ?_⟩, fun z hz => ?_,
    fun T hT => ⟨fun h => ?_, fun h f hf => (hmem f).1 hf T ⟨h, hT⟩⟩⟩
  · simpa using (hmem 1).1 (h ▸ Submodule.mem_top) MatrixLinearNs2180 val_fld_2864
  · obtain ⟨Φ, h1, h2⟩ := finrank_card_le_lem_54 f
    obtain ⟨Φ', h3, h4⟩ := finrank_card_le_lem_54 f'
    refine (hW.2.2 _ _ ⟨{Φ}, Set.singleton_subset_iff.2 h1, rfl⟩ ⟨{Φ'}, Set.singleton_subset_iff.2 h3, rfl⟩
      fun T hT => ?_).imp (fun h5 => (hmem f).2 fun T hT => by_contra fun core_arithmetic_eq_lem_23628 =>
        (h2 T hT.2.1).2 ⟨hT.2, core_arithmetic_eq_lem_23628⟩ ((h5 hT.1).2 Φ rfl)) fun h5 => (hmem f').2 fun T hT => by_contra fun core_arithmetic_eq_lem_23628 =>
        (h4 T hT.2.1).2 ⟨hT.2, core_arithmetic_eq_lem_23628⟩ ((h5 hT.1).2 Φ' rfl)
    by_cases h5 : Φ T = 0
    · exact Or.inl ⟨h_eq_hyp_8822 T hT, fun _ h => h ▸ h5⟩
    · refine Or.inr ⟨h_eq_hyp_8822 T hT, fun _ h' => h' ▸ by_contra fun core_arithmetic_eq_lem_23628 => ?_⟩
      obtain ⟨h7, h_dvd_hyp_98⟩ := (h2 T (h_eq_hyp_8822 T hT)).1 h5
      exact mul_ne_zero h_dvd_hyp_98 ((h4 T (h_eq_hyp_8822 T hT)).1 core_arithmetic_eq_lem_23628).2 (map_mul (eval _) f f' ▸ (hmem _).1 h T ⟨hT, h7⟩)
  · have hz' : ∀ f, (∀ T ∈ absProdDef CombinatoricsGraphNs270 θ 𝒰, eval (cardProdDef θ c₀ 𝒰 T) f = 0) → eval z f = 0 := fun f h =>
      hz f ((hmem f).2 fun T hT => h T hT.2)
    have matrix_linear_mem_lem_1776 : z (some c₀) = 1 := by
      have := hz' (X (some c₀) - 1) fun T h => by simp [cardProdDef, F.linear_recurrence_le_lem, coeff_ne_zero_of_val_lem T h]
      rwa [(eval z).map_sub, eval_X, (eval z).map_one, sub_eq_zero] at this
    have matrix_linear_ne_zero_lem_38 : z none * ∏ k ∈ 𝒰, z (some k) = 1 := by
      have := hz' (X none * ∏ k ∈ 𝒰, X (some k) - 1) fun T h => by
        have h1 := coeff_ne_zero_of_val_lem T h
        have h2 := h.2
        simp only [map_sub, map_mul, map_prod, map_one, eval_X, cardProdDef, Option.elim, F.linear_recurrence_le_lem, Finset.prod_div_distrib,
          Finset.prod_const]
        field_simp
        ring
      rw [(eval z).map_sub, (eval z).map_mul, eval_prod, (eval z).map_one, sub_eq_zero] at this
      simpa only [eval_X] using this
    obtain ⟨T, hT, s, -, h⟩ := h_step_hyp_6472 (z ∘ some) (right_ne_zero_of_mul_eq_one matrix_linear_ne_zero_lem_38) fun k P hP h0 => by
      rw [← eval_rename]
      exact hz' _ fun T hT => (mvpolyPolyCoeffDef_20 k P hP T hT).2 (h0 T hT.1)
    have h1 : ∀ k, z (some k) = s * θ T k := congrFun h
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_const] at matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
    have h2 : ∏ k ∈ 𝒰, θ T k ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul_eq_one matrix_linear_ne_zero_lem_38)
    have h3 : s ^ 𝒰.card * θ T c₀ ^ 𝒰.card = 1 := by rw [← mul_pow, matrix_linear_mem_lem_1776, one_pow]
    refine ⟨T, ⟨hT, h2⟩, funext ?_⟩
    rintro (_ | k)
    · refine (div_eq_iff h2).2 ?_
      linear_combination (-θ T c₀ ^ 𝒰.card) * matrix_linear_ne_zero_lem_38 + (z none * ∏ k ∈ 𝒰, θ T k) * h3
    · refine (div_eq_iff (right_ne_zero_of_mul_eq_one matrix_linear_mem_lem_1776)).2 ?_
      rw [h1]
      linear_combination (-θ T k) * matrix_linear_mem_lem_1776
  · rw [h_eq_hyp_1750]
    refine ⟨hT.1, fun Φ hΦ => ?_⟩
    obtain ⟨k, P, hP, -, rfl⟩ := h_step_hyp_14498 hΦ
    exact (mvpolyPolyCoeffDef_20 k P hP T hT).1 (h _ ((hmem _).2 fun T' hT' => (mvpolyPolyCoeffDef_20 k P hP T' hT'.2).2
      ((h_eq_hyp_1750 ▸ hT'.1 : T' ∈ {τ ∈ CombinatoricsGraphNs270 | ∀ f ∈ 𝒯, f τ = 0}).2 _ hΦ)))
end

open Module in
theorem matrix_linear_eq_zero_lem_1490 {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (φ : ι → Dual ℂ (κ → ℂ)) (h : ∀ z : κ → ℂ, (∀ i, φ i z = 0) → z = 0) :
    ∃ f : κ → ι, ∀ z : κ → ℂ, (∀ p, φ (f p) z = 0) → z = 0 := by
  let T : (κ → ℂ) →ₗ[ℂ] ι → ℂ := LinearMap.pi φ
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun z hz => h z fun i => congrFun hz i
  have h_mem_hyp_2074 : Submodule.span ℂ (Set.range φ) = ⊤ := by
    refine Submodule.eq_top_iff'.mpr fun ψ => ?_
    obtain ⟨χ, rfl⟩ := LinearMap.dualMap_surjective_of_injective hT ψ
    have hχ : T.dualMap χ = ∑ i, χ (fun j => if i = j then 1 else 0) • φ i := by
      refine LinearMap.ext fun z => ?_
      simp [LinearMap.dualMap_apply, LinearMap.pi_apply_eq_sum_univ χ (T z), T, mul_comm]
    rw [hχ]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨μ, a, -, hs, hli⟩ := exists_linearIndependent' ℂ φ
  let B : Basis μ ℂ (Dual ℂ (κ → ℂ)) := Basis.mk hli (by rw [hs, h_mem_hyp_2074])
  let e : μ ≃ κ := B.indexEquiv (Pi.basisFun ℂ κ).dualBasis
  refine ⟨fun p => a (e.symm p), fun z hz => ?_⟩
  have hB : ∀ k, Dual.eval ℂ (κ → ℂ) z (B k) = 0 := fun k => by
    simpa [B] using hz (e k)
  have h0 : Dual.eval ℂ (κ → ℂ) z = 0 := B.ext fun k => by simpa using hB k
  exact (forall_dual_apply_eq_zero_iff ℂ z).mp fun ψ => by
    simpa using LinearMap.congr_fun h0 ψ


theorem complex_analytic_prop_of_exp_norm_lem {F : ℂ → ℂ} (C C' : ℝ) (n : ℕ) (hC' : 0 ≤ C')
    (h : ∀ u : ℂ, |u.re| ≤ 1 → 1 ≤ u.im → ‖F u‖ ≤ C * (C' * Real.exp (C' * u.im)) ^ n) : AbelianHeightsNs380 F := by
  refine ⟨|C| * C' ^ n + n * C', fun u h1 h2 => (h u h1 h2).trans ?_⟩
  rw [mul_pow, ← Real.exp_nat_mul, ← mul_assoc, ← mul_assoc]
  exact mul_le_mul ((mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans
    (le_add_of_nonneg_right (by positivity))) (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) (by linarith))) (Real.exp_pos _).le (by positivity)

theorem complex_analytic_eq_of_norm_lem_4 {F F' H : ℂ → ℂ} (h : AbelianHeightsNs380 F) (h' : AbelianHeightsNs380 F') (hH : ∀ u ∈ MatrixLinearNs4, ‖H u‖ ≤ ‖F u‖ * ‖F' u‖) : AbelianHeightsNs380 H := by
  obtain ⟨C, h⟩ := h
  obtain ⟨C', h'⟩ := h'
  have k : ∀ (A : ℝ) (u : ℂ), A ≤ |C| + |C'| → 1 ≤ u.im →
      A * Real.exp (A * u.im) ≤ (|C| + |C'|) * Real.exp ((|C| + |C'|) * u.im) := fun A u h1 h2 =>
    mul_le_mul h1 (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right h1 (by linarith))) (Real.exp_pos _).le (by positivity)
  refine complex_analytic_prop_of_exp_norm_lem 1 (|C| + |C'|) 2 (by positivity) fun u h1 h2 => (hH u (lt_of_lt_of_le one_pos h2)).trans ?_
  rw [one_mul, sq]
  exact mul_le_mul ((h u h1 h2).trans (k C u (by linarith [le_abs_self C, abs_nonneg C']) h2))
    ((h' u h1 h2).trans (k C' u (by linarith [le_abs_self C', abs_nonneg C]) h2)) (norm_nonneg _) (by positivity)

theorem complex_analytic_eq_lem_934 : IsComplexAnalyticEqPred130 := by
  intro _ complex_analytic_eq_lem_702 IsMatrixLinearLePred76 h_step_hyp_50148 core_arithmetic_eq_lem_23120 complex_analytic_eq_of_analytic_deriv_lem g r M c 𝒯 hG 𝒰 h_eq_hyp_6070 c₀ hc₀ U ⟨hΓ, h_step_hyp_61992, hx⟩ hU
  classical
  obtain ⟨complex_analytic_eq_lem_858, h_exp_le_hyp_16, 𝓗, hH, matrix_linear_eq_lem_10524, diff_deriv_eq_lem_12, h_step_hyp_7972, -⟩ := IsMatrixLinearLePred76 g r
  set θ : complexAnalyticDef_90 (g + r) → ℂ := fun v => ∏ k ∈ 𝒰, co M (sym v) k with hθ
  have hmem : ∀ v, v ∈ U.Ω ↔ v ∈ MatrixLinearNs1970 g r ∧ θ v ≠ 0 := fun v => by rw [h_step_hyp_61992]; rfl
  have h_le_hyp_7252 : θ ∈ 𝓗 := prod_mem_lem_256 _ fun k => h_step_hyp_7972 M k
  have h_eq_hyp_6708 : ∀ k, θ ^ k ∈ 𝓗 := fun k => 𝓗.pow_mem h_le_hyp_7252 k
  let 𝓜 : Subalgebra ℂ (complexAnalyticDef_90 (g + r) → ℂ) :=
    { carrier := {φ | ∃ (k : ℕ) (F : complexAnalyticDef_90 (g + r) → ℂ), F ∈ 𝓗 ∧ ∀ v ∈ U.Ω, φ v * θ v ^ k = F v}
      mul_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * F', 𝓗.mul_mem hF hF', fun v core_arithmetic_eq_lem_15176 => ?_⟩
        simp only [Pi.mul_apply, ← h v core_arithmetic_eq_lem_15176, ← h' v core_arithmetic_eq_lem_15176]
        ring
      add_mem' := by
        rintro φ ψ ⟨k, F, hF, h⟩ ⟨k', F', hF', h'⟩
        refine ⟨k + k', F * θ ^ k' + F' * θ ^ k, 𝓗.add_mem (𝓗.mul_mem hF (h_eq_hyp_6708 _)) (𝓗.mul_mem hF' (h_eq_hyp_6708 _)),
          fun v core_arithmetic_eq_lem_15176 => ?_⟩
        simp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, ← h v core_arithmetic_eq_lem_15176, ← h' v core_arithmetic_eq_lem_15176]
        ring
      algebraMap_mem' := fun c => ⟨0, _, 𝓗.algebraMap_mem c, fun v _ => by simp⟩ }
  have h_mem_hyp_3236 : ∀ F ∈ 𝓗, ∀ v ∈ U.Ω, AnalyticAt ℂ F v := fun F hF v core_arithmetic_eq_lem_15176 => ((hH F).1 hF).1 v ((hmem v).1 core_arithmetic_eq_lem_15176).1
  have han : ∀ φ ∈ 𝓜, AnalyticOnNhd ℂ φ U.Ω := by
    rintro φ ⟨k, F, hF, h⟩ v core_arithmetic_eq_lem_15176
    refine ((h_mem_hyp_3236 F hF v core_arithmetic_eq_lem_15176).div (h_mem_hyp_3236 _ (h_eq_hyp_6708 k) v core_arithmetic_eq_lem_15176) (pow_ne_zero k ((hmem v).1 core_arithmetic_eq_lem_15176).2)).congr ?_
    filter_upwards [U.isOpen.mem_nhds core_arithmetic_eq_lem_15176] with y hy
    rw [Pi.div_apply, ← h y hy, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero k ((hmem y).1 hy).2)]
  have coeff_ne_zero_of_val_lem : ∀ v ∈ U.Ω, ∀ k ∈ 𝒰, co M (sym v) k ≠ 0 := fun v core_arithmetic_eq_lem_15176 => Finset.prod_ne_zero_iff.1 ((hmem v).1 core_arithmetic_eq_lem_15176).2
  have hsub : ∀ F ∈ 𝓗, F ∈ 𝓜 := fun F hF => ⟨0, F, hF, fun v _ => by simp⟩
  have hinv : ∀ k ∈ 𝒰, (fun v => (co M (sym v) k)⁻¹) ∈ 𝓜 := fun k hk =>
    ⟨1, _, prod_mem_lem_256 (𝒰.erase k) fun j => h_step_hyp_7972 M j, fun v core_arithmetic_eq_lem_15176 => by
      simp only [pow_one, hθ, ← Finset.mul_prod_erase _ _ hk, inv_mul_cancel_left₀ (coeff_ne_zero_of_val_lem v core_arithmetic_eq_lem_15176 k hk)]⟩
  have t1 : ∀ F ∈ 𝓗, ArtinGaloisNs2378 U F := fun F hF β hβ => by
    obtain ⟨-, C, n, h⟩ := (hH F).1 hF
    obtain ⟨C', h1, h2⟩ := core_arithmetic_eq_lem_23120 g r _ U hU β hβ
    exact complex_analytic_prop_of_exp_norm_lem C C' n (by linarith) fun u a b => h _ (hU.mem _ (hβ.2.1 (lt_of_lt_of_le one_pos b))) _
      (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by positivity))) (h2 u a b)
  have t2 : ∀ k ∈ 𝒰, ArtinGaloisNs2378 U fun v => (co M (sym v) k)⁻¹ := fun k hk β hβ => by
    obtain ⟨C, n, h⟩ := h_step_hyp_50148 g M 𝒯 hG.polynomial_rings_prop_lem_952
    obtain ⟨C', h1, h2⟩ := core_arithmetic_eq_lem_23120 g r _ U hU β hβ
    refine complex_analytic_eq_of_norm_lem_4 (complex_analytic_prop_of_norm_lem (φ := fun v => (((2 + ‖U.x v‖) ^ (𝒰.card + 1) : ℝ) : ℂ)) 1 (𝒰.card + 1) zero_le_one
      (fun v _ => by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), one_mul]) β hβ)
      (complex_analytic_prop_of_exp_norm_lem (F := fun u => ((‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym (β u)))‖⁻¹ : ℝ) : ℂ)) C C' n (by linarith) fun u a b => ?_) fun u hu => ?_
    · have hm := hU.mem _ (hβ.2.1 (lt_of_lt_of_le one_pos b))
      have h0 : sym (mvpolyPolySuppDef_10 (tau_2 (sym (β u)))) = tau_2 (sym (β u)) := matrix_eq_lem_2478 hm.2.1
      have := h (mvpolyPolySuppDef_10 (tau_2 (sym (β u)))) (by show sym _ ∈ absDef_314 g; rw [h0]; exact hm.2) _
        (one_le_mul_of_one_le_of_one_le h1 (Real.one_le_exp (by positivity))) (h2 u a b).1
      rwa [Complex.norm_real, Real.norm_of_nonneg (by positivity), ← h0]
    · have core_arithmetic_eq_lem_15176 := hβ.2.1 hu
      obtain ⟨j, hj⟩ := h_eq_hyp_6070.2 none
      have h3 : 0 < ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym (β u)))‖ := norm_pos_iff.2 fun h0 => coeff_ne_zero_of_val_lem _ core_arithmetic_eq_lem_15176 _ hj (by rw [matrix_linear_eq_lem_7618, h0]; rfl)
      have h4 : ‖matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M (tau_2 (sym (β u)))‖ ≤ ‖co M (sym (β u))‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => matrix_linear_eq_lem_7618 M _ j ▸ norm_le_pi_norm _ _
      have h5 := (card_norm_le_lem_34 (X := absDef_574 g r) (θ := co M) (T := sym (β u)) hc₀ ((hmem _).1 core_arithmetic_eq_lem_15176)).2 k hk
      rw [Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
        norm_inv, ← div_eq_mul_inv, le_div_iff₀ h3, inv_mul_le_iff₀ (norm_pos_iff.2 (coeff_ne_zero_of_val_lem _ core_arithmetic_eq_lem_15176 k hk)), mul_comm, hx]
      exact h4.trans h5
  have matrix_linear_le_lem_2088 : ∀ φ ψ, ArtinGaloisNs2378 U φ → ArtinGaloisNs2378 U ψ → ArtinGaloisNs2378 U (φ * ψ) := fun φ ψ h h' β hβ =>
    complex_analytic_eq_of_norm_lem_4 (h β hβ) (h' β hβ) fun u _ => norm_mul_le _ _
  have matrix_linear_lt_lem_352 : ArtinGaloisNs2378 U (∏ k ∈ 𝒰, fun v => (co M (sym v) k)⁻¹) := Finset.prod_induction _ _ matrix_linear_le_lem_2088 (t1 1 𝓗.one_mem) t2
  have matrix_linear_eq_lem_12402 : ∀ φ ∈ 𝓜, ArtinGaloisNs2378 U φ := by
    rintro φ ⟨k, F, hF, h⟩ β hβ
    have h1 : ArtinGaloisNs2378 U ((∏ k ∈ 𝒰, fun v => (co M (sym v) k)⁻¹) ^ k) := by
      clear h
      induction k with
      | zero => exact t1 1 𝓗.one_mem
      | succ k ih => rw [pow_succ]; exact matrix_linear_le_lem_2088 _ _ ih matrix_linear_lt_lem_352
    refine complex_analytic_eq_of_norm_lem_4 (t1 F hF β hβ) (h1 β hβ) fun u hu => le_of_eq ?_
    rw [← norm_mul, ← h _ (hβ.2.1 hu), Pi.pow_apply, Finset.prod_apply, Finset.prod_inv_distrib, inv_pow,
      mul_inv_cancel_right₀ (pow_ne_zero _ ((hmem _).1 (hβ.2.1 hu)).2)]
  refine ⟨𝓜, fun F hF => hsub F ((hH F).2 hF), hinv, fun φ hφ => ⟨matrix_linear_eq_lem_12402 φ hφ, ?_⟩, fun P f hP ⟨v1, hv1, hch⟩ =>
    ⟨han, ?_, fun p => ⟨hsub _ (matrix_linear_eq_lem_10524 p), hx ▸ 𝓜.mul_mem (hsub _ (h_step_hyp_7972 M (f p))) (hinv _ hc₀)⟩,
      fun φ hφ hi => (complex_analytic_eq_of_analytic_deriv_lem _ _ U P _ hP hU.conn).2 v1 hv1 hch φ (han φ hφ) hi (matrix_linear_eq_lem_12402 φ hφ), (complex_analytic_eq_of_analytic_deriv_lem _ _ U P _ hP hU.conn).1⟩⟩
  · obtain ⟨k, F, hF, h⟩ := hφ
    convert complex_analytic_eq_lem_702 _ _ (θ * F) complex_analytic_eq_lem_858 h_exp_le_hyp_16 ((hH _).1 (𝓗.mul_mem h_le_hyp_7252 hF)).1 using 1
    ext v
    refine ⟨fun core_arithmetic_eq_lem_15176 => ⟨((hmem v).1 core_arithmetic_eq_lem_15176.1).1, mul_ne_zero ((hmem v).1 core_arithmetic_eq_lem_15176.1).2
      (h v core_arithmetic_eq_lem_15176.1 ▸ mul_ne_zero core_arithmetic_eq_lem_15176.2 (pow_ne_zero _ ((hmem v).1 core_arithmetic_eq_lem_15176.1).2))⟩, fun core_arithmetic_eq_lem_15176 => ?_⟩
    have h1 := (hmem v).2 ⟨core_arithmetic_eq_lem_15176.1, left_ne_zero_of_mul core_arithmetic_eq_lem_15176.2⟩
    exact ⟨h1, left_ne_zero_of_mul (h v h1 ▸ right_ne_zero_of_mul core_arithmetic_eq_lem_15176.2)⟩
  · intro φ hφ z
    obtain ⟨k, F, hF, h⟩ := id hφ
    refine ⟨k + k, _, 𝓗.sub_mem (𝓗.mul_mem (diff_deriv_eq_lem_12 F hF z) (h_eq_hyp_6708 k)) (𝓗.mul_mem hF (diff_deriv_eq_lem_12 _ (h_eq_hyp_6708 k) z)), fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have h1 : F =ᶠ[𝓝 v] φ * θ ^ k := Filter.mem_of_superset (U.isOpen.mem_nhds core_arithmetic_eq_lem_15176) fun y hy => (h y hy).symm
    simp only [Pi.sub_apply, Pi.mul_apply]
    rw [h1.fderiv_eq, fderiv_mul (han φ hφ v core_arithmetic_eq_lem_15176).differentiableAt (h_mem_hyp_3236 _ (h_eq_hyp_6708 k) v core_arithmetic_eq_lem_15176).differentiableAt, ← h v core_arithmetic_eq_lem_15176]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Pi.pow_apply]
    ring

end OptimalSubvarieties.MatrixLinearNs1428
