import Proofs.MvPolynomial.MvpolyAlgHomComplex8
import Proofs.Measure.MeasureIntegralMvpolyLe2
import Proofs.MvPolynomial.MvpolyComplexAnalytic2

open MvPolynomial Metric Filter Topology aux_sym_5167 aux_sym_5167.AuxNs5459

namespace aux_sym_7646
open MvpolyComplexNs6

theorem aux_lem_17264 : auxDef_8798 → algHomComplexFrequentlyDef → expDef_46 → complexEventuallyNhdsDef_18 → auxDef_419 → algHomComplexAnalyticDef := by
  intro aux_sym_3644 dp aux_sym_7758 aux_sym_7755 cp E _ _ p m A τ δ₀ δ y aux_sym_8407 aux_sym_6691 aux_sym_5404 W π B c ⟨φ₀, p0⟩ aux_sym_8744 sh
  have aux_sym_7269 : ∀ φ : A →ₐ[ℂ] ℂ, ∃ R, 1 ≤ R ∧ ∀ i, ‖φ (y i)‖ ≤ R := fun φ => ⟨1 + ‖fun i => φ (y i)‖, le_add_of_nonneg_right (norm_nonneg _),
    fun i => (norm_le_pi_norm (fun i => φ (y i)) i).trans (le_add_of_nonneg_left zero_le_one)⟩
  have aux_sym_5737 : ∀ φ, 0 ≤ W φ := fun φ => let ⟨R, a, b⟩ := aux_sym_7269 φ; (aux_sym_8744 φ R a b).1
  have den : ∀ g : A, g ≠ 0 → ∃ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 ∧ 0 < W φ := fun g aux_sym_6713 => by
    obtain ⟨B₀, c₀, aux_sym_10729, aux_sym_3644⟩ := aux_sym_3644 ℂ E p m A τ δ₀ δ y aux_sym_8407 aux_sym_6691 aux_sym_5404
    obtain ⟨R, aux_sym_6736, hR⟩ := aux_sym_7269 φ₀
    obtain ⟨Φ, s, e, -⟩ := aux_sym_3644 φ₀ R aux_sym_6736 hR
    have m₀ := mem_ball_self (x := fun i => φ₀ (τ i)) (show 0 < (B₀ * R ^ c₀)⁻¹ by positivity)
    have ev := (sh _ Φ s _ m₀).1.eventually (lt_mem_nhds (show 0 < W (Φ fun i => φ₀ (τ i)) from e.symm ▸ p0))
    obtain ⟨w, hw⟩ := (((dp ℂ E p m A τ δ₀ δ y aux_sym_8407 aux_sym_6691 aux_sym_5404 g aux_sym_6713).2 _ Φ s _ m₀).and_eventually ev).exists
    exact ⟨Φ w, hw⟩
  have step : ∀ g₀ : A, g₀ ≠ 0 → (∃ f : A, f ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ f ≠ 0 → 0 < W φ) ∧ ((∀ φ : A →ₐ[ℂ] ℂ, φ g₀ ≠ 0 → 0 < W φ) →
      ∃ f g : A, g ≠ 0 ∧ ∀ φ : A →ₐ[ℂ] ℂ, φ g ≠ 0 → 0 < W φ ∧ π φ = φ f / φ g) := fun g₀ h0 => by
    obtain ⟨Z, ev, g₁, B', c', g1, h1, h2, h3, h4⟩ := cp E p m A τ δ₀ δ y aux_sym_8407 aux_sym_6691 aux_sym_5404 g₀ h0
    obtain ⟨B'', d, -, hd⟩ := AuxNs537.aux_sym_1741 Z.aux_sym_8326
    have u0 : ∀ q ∈ Z.aux_sym_8060, (eval q.1 Z.aux_sym_8326 ^ ((d + c') * c))⁻¹ ≠ 0 := fun q hq => inv_ne_zero (pow_ne_zero _ hq.2)
    have aux_sym_1771 : ∀ U t, Z.auxDef_2664 U t → ContinuousOn (fun ξ => W (ev (ξ, t ξ)) * ‖(eval ξ Z.aux_sym_8326 ^ ((d + c') * c))⁻¹‖) U := fun U t s ξ hξ =>
      ((sh U _ (h2 U t s) ξ hξ).1.mul (aux_sym_5420 Z.aux_sym_8326 _ (s.2.2 ξ hξ).2).continuousAt.norm).continuousWithinAt
    obtain ⟨S, ⟨q₀, m₀, S0⟩, S1, aux_sym_7370⟩ := aux_sym_7755 p ((d + c') * c + c) Z (fun q => W (ev q) * ‖(eval q.1 Z.aux_sym_8326 ^ ((d + c') * c))⁻¹‖) (fun q => π (ev q))
      (|B| * (|B''| + |B'|) ^ c)
      ⟨fun q _ => mul_nonneg (aux_sym_5737 _) (norm_nonneg _), by
        obtain ⟨φ, a, b⟩ := den g₁ g1
        obtain ⟨q, hq, rfl⟩ := h3 φ a
        exact ⟨q, hq, mul_pos b (norm_pos_iff.2 (u0 q hq))⟩, aux_sym_1771, fun ε ε0 U t s =>
        ⟨⟨(((aux_sym_1771 U t s).sup continuousOn_const).log fun ξ _ => (lt_max_of_lt_right ε0).ne').upperSemicontinuousOn,
          fun ξ _ => ⟨Real.log ε, .of_forall fun _ => Real.log_le_log ε0 (le_max_right _ _)⟩⟩,
        fun ξ hξ ψ a b v => aux_sym_7758 p _ ψ ξ v 0 (aux_sym_105 a ξ) b
          (norm_exp_of_complex_lem_3 (W := fun ξ => W (ev (ξ, t ξ))) (aux_sym_5420 Z.aux_sym_8326 _ (s.2.2 ξ hξ).2) (u0 _ (s.2.2 ξ hξ)) ε0 v fun h => ((sh U _ (h2 U t s) ξ hξ).2.2 h).2 v)⟩⟩
      (fun U t s ξ hξ w => by
        obtain ⟨C, hC⟩ := (sh U _ (h2 U t s) ξ hξ).2.1 ((mul_eq_zero.1 w).resolve_right (norm_ne_zero_iff.2 (u0 _ (s.2.2 ξ hξ))))
        exact eventually_nhds_le_of_complex_lem_2 (W := fun ξ => W (ev (ξ, t ξ))) (aux_sym_5420 Z.aux_sym_8326 _ (s.2.2 ξ hξ).2).continuousAt hC)
      fun q hq => aux_sym_6938 hq.2 (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (h1 q hq).2 (hd q.1) fun R a b => (aux_sym_8744 (ev q) R a b).2
    obtain ⟨f, g, -, e, aux_sym_1305⟩ := h4 S
    have aux_sym_1305 : f ≠ 0 := fun h => S0 (aux_sym_1305 h q₀ m₀)
    refine ⟨⟨f * g₁, mul_ne_zero aux_sym_1305 g1, fun φ h => ?_⟩, fun pos => ?_⟩
    · rw [map_mul, mul_ne_zero_iff] at h
      obtain ⟨q, hq, rfl⟩ := h3 φ h.2
      refine (aux_sym_5737 _).lt_of_ne' fun w => h.1 ?_
      rw [e q hq, S1 q hq (mul_eq_zero_of_left w _), mul_zero]
    · obtain ⟨S', hS'⟩ := aux_sym_7370 (fun U t s ξ hξ => ((sh U _ (h2 U t s) ξ hξ).2.2 (pos _ (h1 _ (s.2.2 ξ hξ)).1)).1.differentiableAt.differentiableWithinAt)
        fun q hq => mul_pos (pos _ (h1 q hq).1) (norm_pos_iff.2 (u0 q hq))
      obtain ⟨f', g', aux_sym_6713, e', -⟩ := h4 S'
      refine ⟨f' * g * g₁, g' * f * g₁, mul_ne_zero (mul_ne_zero aux_sym_6713 aux_sym_1305) g1, fun φ h => ?_⟩
      obtain ⟨q, hq, rfl⟩ := h3 φ (right_ne_zero_of_mul (map_mul φ _ g₁ ▸ h))
      refine ⟨pos _ (h1 q hq).1, eq_div_of_mul_eq h ?_⟩
      simp only [map_mul, e q hq, e' q hq, hS' q hq]
      ring
  obtain ⟨f, aux_sym_1305, h⟩ := (step 1 one_ne_zero).1
  exact (step f aux_sym_1305).2 h

end aux_sym_7646
