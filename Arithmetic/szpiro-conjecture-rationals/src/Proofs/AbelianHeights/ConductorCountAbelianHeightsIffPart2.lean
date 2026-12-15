module
public import Proofs.WittSubspace.ConductorCountAbelianHeightsNs274

@[expose] public section

namespace Corollaries.ConductorCount

open WeierstrassCurve

private lemma abelian_heights_iff_of_ideal_lem_2 {R : Type*} [CommRing R] {q d a b : R} (hq : q ∣ d)
    (h : Ideal.Quotient.mk (Ideal.span {d}) a = Ideal.Quotient.mk (Ideal.span {d}) b) :
    q ∣ a ↔ q ∣ b := by
  have hab : q ∣ a - b := hq.trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  exact ⟨fun ha => by simpa using dvd_sub ha hab, fun hb => by simpa using dvd_add hb hab⟩

private lemma abelian_heights_iff_of_prime_val_lem {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : x.valuation = y.valuation) (j : ℕ) :
    (p : ℤ_[p]) ^ j ∣ x ↔ (p : ℤ_[p]) ^ j ∣ y := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx, PadicInt.mem_span_pow_iff_le_valuation y hy, h]

theorem abelian_heights_eq_lem_2706 : IsPrimeValNeZeroPred6 := by
  intro p _ W W' κ T hT h_eq_hyp_2502 h₁ h₂ h₃ h₄ h₆ h_step_hyp_55418 core_arithmetic_eq_lem_15176 hΔ hW
  set f := Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ T})
  have h_eq_zero_hyp_52 : f W'.a₄ = f W.a₄ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₄)
  have h_ne_zero_hyp_1466 : f W'.a₆ = f W.a₆ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₆)
  have mvpoly_poly_coeff_eq_lem_106 : W'.map f = W.map f := by
    ext <;> simp [h₁, h₂, h₃, h_eq_zero_hyp_52, h_ne_zero_hyp_1466]
  have hb₂ : W'.b₂ = W.b₂ := by simp [b₂, h₁, h₂]
  have h_eq_hyp_7738 : f W'.b₆ = f W.b₆ := by simpa using congrArg b₆ mvpoly_poly_coeff_eq_lem_106
  have h_eq_hyp_9462 : f W'.b₈ = f W.b₈ := by simpa using congrArg b₈ mvpoly_poly_coeff_eq_lem_106
  have hc₄ : f W'.c₄ = f W.c₄ := by simpa using congrArg c₄ mvpoly_poly_coeff_eq_lem_106
  have hdisc : f (cubicDisc W') = f (cubicDisc W) := by
    simp only [cubicDisc, map_sub, map_add, map_mul, map_pow, map_ofNat, h₂, h_eq_zero_hyp_52, h_ne_zero_hyp_1466]
  have h_step_hyp_34564 : f (W'.a₄ ^ 2 - 4 * W.a₂ * W'.a₆) = f (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, h_eq_zero_hyp_52, h_ne_zero_hyp_1466]
  have tr := fun {a b : ℤ_[p]} (h : f a = f b) {q : ℤ_[p]} (hq : q ∣ (p : ℤ_[p]) ^ T) =>
    abelian_heights_iff_of_ideal_lem_2 hq h
  have h_mvpoly_poly_hyp_140 := abelian_heights_iff_of_prime_val_lem h_step_hyp_55418 hΔ core_arithmetic_eq_lem_15176
  cases κ
  case val_fld_2836 n =>
    have hn := h_eq_hyp_2502 n rfl
    cases n <;>
      simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
        only [IsAbsEqZeroPred26, HasStarOrders, SatisfiesStarCondition, HasCoefficientOrders, h₁, h₂, h₃,
          tr h_eq_zero_hyp_52, tr h_ne_zero_hyp_1466, tr h_eq_hyp_7738, tr h_step_hyp_34564, tr hdisc] at hW ⊢ <;>
      exact hW
  all_goals
    simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
      only [IsAbsEqZeroPred26, HasCuspAtOrigin, HasCoefficientOrders, h₁, h₂, h₃, hb₂, h_mvpoly_poly_hyp_140,
        tr h_eq_zero_hyp_52, tr h_ne_zero_hyp_1466, tr h_eq_hyp_7738, tr h_eq_hyp_9462, tr hc₄] at hW ⊢
    exact hW

end Corollaries.ConductorCount
